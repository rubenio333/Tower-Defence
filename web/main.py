"""
Tower Defence in Python (pygame)

Installation:  pip install pygame      (pygame 2.x wird benötigt)
Start:         python tower_defence.py

Ziel: Überlebe 60 Wellen und besiege den Endboss in Welle 60!
Danach kannst du wählen: Sieg feiern (Hauptmenü) oder im Endlos-Modus weiterspielen.

Neu in dieser Version:
  - Türme und Fähigkeiten werden im Codex mit Tokens (und XP) freigeschaltet
  - Kartenmenü: "Spiel starten" öffnet die Kartenauswahl (mit Vorschaubildern)
  - Eigene Karten: mit dem Karten-Editor (map_editor.html im Browser öffnen) Karten bauen,
    als .json exportieren und in den Ordner  maps  neben dieses Skript legen.
    Karten können mehrere Eingänge (Pfade), eigene Farben, Teiche und eigene Bilder enthalten.
  - Spielstände merken sich ihre Karte
  - Mehrere benannte Spielstände, Zurücksetzen, Blitzturm, neue Gegner, Codex, 30 Wellen ...

Steuerung:
  Turmleiste unten (oder 1-4)    -> Turm zum Bauen auswählen
  Maus über die Turmleiste       -> Infos zum Turm (Level 1 und Max-Level)
  Knopf unten rechts             -> nächste Welle starten (oder Leertaste)
  Linksklick auf die Karte       -> Turm frei platzieren (nicht auf dem Weg, nicht im Teich)
  Linksklick auf einen Turm      -> Infos + Reichweite anzeigen, Upgrade / Verkauf
  U                              -> ausgewählten Turm upgraden
  T (oder Knopf "Ziel")          -> Zielart des Turms: Vorderster / Hinterster / Stärkster / Schwächster
  Knopf "Auto" (oder A)          -> Wellen automatisch starten
  Knopf "Tempo" (oder F)         -> doppelte Geschwindigkeit an/aus
  Knopf "Speichern" (oder S)     -> Spielstand mit Namen speichern (nur zwischen den Wellen)
  Knopf "Codex" (oder I)         -> Türme und Gegner nachschlagen
  Rechtsklick                    -> Auswahl aufheben
  LEERTASTE                      -> nächste Welle starten
  R                              -> Neustart (nach Game Over / Sieg)
  C                              -> nach dem Sieg im Endlos-Modus weiterspielen
  F11                            -> Vollbild an/aus
  ESC                            -> zurück ins Hauptmenü (dort: Spiel fortsetzen bzw. beenden)

Die Spielstände liegen in der Datei  tower_defence_save.json  neben diesem Skript.
"""
import base64
import io
import json
import math
import os
import random
import asyncio
import sys
import time
import pygame

# ---------------------------------------------------------------- Einstellungen
WIDTH, HEIGHT = 900, 600        # logische Spielgröße (wird im Vollbild automatisch skaliert)
FPS = 60
TOWER_SPACING = 36          # Mindestabstand zwischen zwei Türmen

START_GOLD = 175            # (wird von der gewählten Karte überschrieben)
START_LIVES = 15
AUTO_DELAY = 1.5            # Sekunden Pause, bevor Autostart die nächste Welle beginnt
MID_BOSS_WAVE = 40          # erster großer Boss (Kriegsfürst)
BOSS_WAVE = 60              # In dieser Welle erscheint der Endboss

_HERE = os.path.dirname(os.path.abspath(__file__))
SAVE_PATH = os.path.join(_HERE, "tower_defence_save.json")
MAPS_DIR = os.path.join(_HERE, "maps")
MAX_SAVES = 8               # so viele benannte Spielstände gibt es
MAX_NAME = 18               # maximale Länge eines Namens

# Upgrades
MAX_LEVEL = 4
UPGRADE_FACTOR = 1.6        # Upgrade-Kosten = Grundpreis * Faktor * aktuelles Level
SELL_RATIO = 0.7            # Verkauf bringt 70 % des investierten Golds zurück

# Aktuelle Karte (wird von apply_map() gesetzt)
PATHS = []                  # Liste von Pfaden, jeder Pfad = Liste von (x, y) - jeder Pfad ist ein Eingang
PATH_WIDTH = 40
PONDS = []                  # Teiche: ((Mittelpunkt), Radius) - hier kann nicht gebaut werden
OBSTACLES = []              # alles, worauf nicht gebaut werden darf (Teiche + blockierende Objekte)
MAPCFG = {}
REF_PATH_LEN = 2300.0       # Weglänge der Standardkarte (Referenz für die Balance)
PATH_F = 1.0                # kurze Wege -> weniger Gegner pro Welle (1.0 = Standardlänge oder länger)
MAP_BOSS_F = 1.0            # Lebens-Faktor der Bosse auf der aktuellen Karte
MAP_SPEED_F = 1.0           # kurze Wege -> Gegner etwas langsamer

# Menü / Info-Panel
PANEL_W = 200
ARROW_W, ARROW_H = 26, 70
INFO_RECT = pygame.Rect(WIDTH - 176, 45, 172, 404)

# Farben
GREEN = (60, 130, 70)
BROWN = (150, 120, 80)
WHITE = (240, 240, 240)
RED = (210, 60, 60)
ORANGE = (240, 150, 40)
BLUE = (60, 110, 220)
GRAY = (95, 95, 105)
YELLOW = (240, 210, 60)
GOLD = (235, 195, 60)
STEEL = (170, 175, 195)
BLACK = (20, 20, 20)
PANEL_BG = (35, 40, 55)
PANEL_BORDER = (90, 100, 130)
LIGHT_GREEN = (120, 230, 120)
LIGHT_RED = (230, 100, 100)
DIM = (170, 170, 185)
SKIN = (238, 200, 160)
HAIR = (90, 60, 35)
STRING = (235, 235, 225)
ICE = (150, 220, 255)
ICE_DARK = (40, 90, 150)

# Auf wen ein Turm schießt (Schlüssel, Anzeigename)
TARGET_MODES = [("first", "Vorderster"), ("last", "Hinterster"), ("strong", "Stärkster"), ("weak", "Schwächster")]

# Fähigkeiten des Schützen: bis zu MAX_SKILLS davon lassen sich kombinieren (Preis in Gold)
MAX_SKILLS = 4
ARCHER_SKILLS = [
    dict(key="double", name="Doppelpfeil", cost=200,
         desc="Schießt 2 Pfeile pro Schuss in einem Fächer vor dem Schützen."),
    dict(key="triple", name="Dreifachpfeil", cost=400, needs="double",
         desc="Schießt 3 Pfeile pro Schuss. Benötigt den Doppelpfeil."),
    dict(key="range", name="Weitsicht", cost=50,
         desc="Die Reichweite steigt um 30 %."),
    dict(key="rapid", name="Schnellfeuer", cost=500,
         desc="Der Turm schießt 50 % schneller."),
    dict(key="explode", name="Sprengpfeil", cost=500,
         desc="Der Pfeil explodiert beim Treffer und verletzt auch Gegner in der Nähe."),
    dict(key="pierce", name="Durchschlag", cost=250,
         desc="Der Pfeil durchschlägt das erste Ziel und trifft auch noch das dahinter."),
    dict(key="homing", name="Lenkpfeil", cost=600,
         desc="Pfeile verfolgen ihr Ziel. Mit Durchschlag suchen sie sich danach gezielt das nächste."),
    dict(key="shock", name="Schockpfeil", cost=1500,
         desc="Getroffene Gegner sind 1 s gelähmt (höchstens alle 2,5 s). Bosse und Geister sind immun."),
]

# Fähigkeiten der Kanone (bis zu MAX_SKILLS kombinierbar)
CANNON_SKILLS = [
    dict(key="heavy", name="Schwere Kugeln", cost=150,
         desc="Die Kugeln machen 10 % mehr Schaden."),
    dict(key="tnt", name="TNT-Kugeln", cost=300,
         desc="Die Explosion hat einen deutlich größeren Radius (+40 %)."),
    dict(key="range", name="Weitsicht", cost=500,
         desc="Die Reichweite steigt um 20 %."),
    dict(key="pierce1", name="Durchschlag I", cost=500,
         desc="Die Kugel fliegt durch den ersten Gegner und trifft bis zu 2 Gegner."),
    dict(key="fire", name="Feuerkugeln", cost=600,
         desc="Getroffene Gegner brennen 5 s lang und nehmen dabei Schaden."),
    dict(key="pierce2", name="Durchschlag II", cost=1500, needs="pierce1",
         desc="Die Kugel trifft bis zu 4 Gegner. Benötigt Durchschlag I."),
    dict(key="rapid", name="Schnellfeuer", cost=2000,
         desc="Der Turm schießt 50 % schneller."),
    dict(key="bossshock", name="Boss-Schocker", cost=3000,
         desc="Alle 15 s wird ein Boss in Reichweite 5 s lang betäubt."),
]
SKILL_LISTS = {"archer": ARCHER_SKILLS, "cannon": CANNON_SKILLS}

# ---- Freischalt-System: Türme kosten Tokens, Fähigkeiten kosten XP des Turmtyps + Tokens
TOWER_UNLOCK_TOKENS = {"cannon": 40, "frost": 80, "tesla": 140}   # der Schütze ist von Anfang an frei
XP_PER_DAMAGE = 0.04        # XP des Turmtyps pro Schadenspunkt (Schaden während der Runden, bleibt gespeichert)


def skill_unlock_cost(sk):
    """(XP, Tokens) zum Freischalten einer Fähigkeit im Codex - stärkere (= teurere) Fähigkeiten kosten mehr."""
    return int(round((100 + sk["cost"] * 1.4) / 10.0)) * 10, max(4, int(round(sk["cost"] ** 0.6)))


def skill_def(style, key):
    for sk in SKILL_LISTS.get(style, ()):
        if sk["key"] == key:
            return sk
    return None

# Aussehen des Bogenschützen pro Level (Kleidung wird mit jedem Level prächtiger)
ARCHER_TUNIC = {1: (60, 110, 220), 2: (45, 150, 90), 3: (110, 85, 200), 4: (55, 45, 85)}
ARCHER_BOW = {1: (85, 50, 22), 2: (150, 95, 45), 3: (150, 160, 185), 4: (255, 235, 140)}

# ---------------------------------------------------------------- Typen
TOWER_TYPES = [
    dict(name="Schütze", style="archer", cost=50, range=140, cooldown=0.6, damage=12, splash=0, growth=1.25,
         bullet_speed=450, bullet_style="arrow", bullet_color=YELLOW, bullet_size=4, muzzle=27,
         color=BLUE, desc=["Schnell", "Einzelziel"]),
    dict(name="Kanone", style="cannon", cost=100, range=170, cooldown=1.6, damage=30, splash=55, growth=1.55,
         shots=(1, 1, 2, 3), shot_share=(1.0, 1.0, 0.6, 0.45),   # Kugeln pro Salve / Schadensanteil je Kugel
         bullet_speed=300, bullet_style="ball", bullet_color=BLACK, bullet_size=7, muzzle=27,
         color=GRAY, desc=["Langsam", "Flächenschaden"]),
    # slow: so viel Prozent (0.35 = 35 %) werden Gegner langsamer, slow_time: Sekunden
    dict(name="Frostturm", style="frost", cost=90, range=150, cooldown=0.9, damage=8, splash=38,
         slow=0.35, slow_time=2.0,
         bullet_speed=380, bullet_style="orb", bullet_color=ICE, bullet_size=5, muzzle=22,
         color=(110, 200, 245), desc=["Verlangsamt", "Flächen-Frost"]),
    # chain: so viele Gegner trifft der Blitz (pro Level +1), chain_range: Sprungweite
    dict(name="Blitzturm", style="tesla", cost=130, range=135, cooldown=1.1, damage=20, splash=0,
         chain=3, chain_range=85,
         bullet_speed=0, bullet_style="bolt", bullet_color=(190, 170, 255), bullet_size=0, muzzle=22,
         color=(150, 110, 240), desc=["Kettenblitz", "Durchschlägt Rüstung"]),
]

TOWER_INFO = [
    "Der Schütze feuert schnell auf ein einzelnes Ziel. Seine Pfeile fliegen gerade (mit Vorhalt). "
    "Für Gold kannst du bis zu 4 von 8 Fähigkeiten kombinieren: Doppel-/Dreifachpfeil, Weitsicht, "
    "Schnellfeuer, Sprengpfeil, Durchschlag, Lenkpfeil und Schockpfeil - das Aussehen ändert sich mit.",
    "Die Kanone schießt langsam, aber ihre Kugeln fliegen gerade und richten beim Aufprall Flächenschaden an. "
    "Auf Level 3 und 4 bekommt sie mehrere Rohre und feuert die Kugeln kurz nacheinander. Dazu gibt es 8 "
    "Fähigkeiten (bis zu 4 kombinierbar): Schwere und TNT-Kugeln, Weitsicht, Durchschlag I/II, Feuerkugeln, "
    "Schnellfeuer und den Boss-Schocker. Gegen gepanzerte Gegner macht die Kanone 25 % Extra-Schaden.",
    "Der Frostturm verlangsamt getroffene Gegner im Umkreis. Dadurch haben alle anderen Türme "
    "mehr Zeit zum Zielen. Verlangsamung und Dauer steigen mit dem Level.",
    "Der Blitzturm entlädt einen Kettenblitz, der von Gegner zu Gegner springt (jedes Ziel "
    "bekommt etwas weniger Schaden). Seine Blitze durchschlagen einen Großteil der Rüstung.",
]

# armor: Rüstung zieht von jedem Treffer Schaden ab (mindestens 30 % des Schadens bleiben)
# leak:  so viele Leben kostet es, wenn der Gegner das Ziel erreicht
# In welcher Welle ein Gegnertyp zum ersten Mal erscheint (gleichmäßig über die 30 Wellen verteilt)
BOSS_WAVES = {MID_BOSS_WAVE: "boss", BOSS_WAVE: "overlord"}     # Welle -> Boss-Typ
BOSS_KINDS = ("boss", "overlord")
FIRST_WAVE = dict(normal=1, fast=3, tank=6, healer=10, berserker=14, ghost=19, splitter=24, phaser=29, shield=34,
                  boss=MID_BOSS_WAVE, necro=45, jammer=52, overlord=BOSS_WAVE)

# hp = feste Lebenspunkte (wachsen NICHT mit der Wellennummer); Rüstung, Tempo und Belohnung wachsen weiter
ENEMY_TYPES = {
    "normal": dict(color=RED, radius=13, hp=60, speed_mult=1.0, reward=10, leak=1, armor=0, armor_wave=0),
    "fast":   dict(color=ORANGE, radius=9, hp=36, speed_mult=1.9, reward=8, leak=1, armor=0, armor_wave=0),
    "tank":   dict(color=(110, 118, 135), radius=16, hp=480, speed_mult=0.6, reward=25, leak=2,
                   armor=2, armor_wave=0.18),
    # Heiler: heilt alle Gegner in seiner Nähe (5 % ihrer Maximal-Leben pro Sekunde)
    "healer": dict(color=(80, 190, 110), radius=12, hp=260, speed_mult=0.85, reward=20, leak=1,
                   armor=1, armor_wave=0.1),
    # Berserker: wird schneller, je mehr Leben er verliert (bis +90 %)
    "berserker": dict(color=(190, 60, 48), radius=14, hp=520, speed_mult=0.9, reward=36, leak=2,
                      armor=2, armor_wave=0.12),
    # Geist: schnell und immun gegen Verlangsamung
    "ghost":  dict(color=(160, 190, 230), radius=12, hp=330, speed_mult=1.35, reward=18, leak=1,
                   armor=0, armor_wave=0),
    # Teiler: zerfällt beim Tod in zwei schnelle Läufer
    "splitter": dict(color=(215, 170, 60), radius=14, hp=900, speed_mult=0.8, reward=22, leak=1,
                     armor=1, armor_wave=0.1),
    # Phasenläufer: springt alle paar Sekunden 110 Pixel den Weg entlang
    "phaser": dict(color=(220, 80, 200), radius=12, hp=750, speed_mult=1.05, reward=26, leak=1,
                   armor=0, armor_wave=0.05),
    # Schildträger: Energieschild (60 % der Leben), lädt sich nach 3 s ohne Beschuss wieder auf
    "shield": dict(color=(70, 105, 205), radius=14, hp=1400, speed_mult=0.75, reward=32, leak=2,
                   armor=0, armor_wave=0.1),
    "boss":   dict(color=(120, 40, 150), radius=26, hp=26000, speed_mult=0.35, reward=500, leak=10,
                   armor=6, armor_wave=0.15),
    # Totenbeschwörer: erweckt gefallene Gegner in seiner Nähe als Skelette wieder (höchstens 6-mal)
    "necro": dict(color=(110, 60, 150), radius=15, hp=2400, speed_mult=0.7, reward=60, leak=2,
                  armor=3, armor_wave=0.06),
    # Störsender: Türme in seiner Nähe schießen nur halb so schnell
    "jammer": dict(color=(70, 190, 215), radius=13, hp=1800, speed_mult=0.8, reward=50, leak=2,
                   armor=2, armor_wave=0.05),
    # Endboss (Welle 60)
    "overlord": dict(color=(60, 30, 80), radius=32, hp=90000, speed_mult=0.3, reward=2000, leak=15,
                     armor=10, armor_wave=0.1),
}

ENEMY_INFO = {
    "normal": dict(name="Rekrut", wave=FIRST_WAVE["normal"],
                   text="Der einfache Fußsoldat. Weder schnell noch zäh - aber es werden immer mehr."),
    "fast": dict(name="Läufer", wave=FIRST_WAVE["fast"],
                 text="Rennt fast doppelt so schnell wie ein Rekrut, hält aber nur wenig aus. "
                      "Frostturm und Blitze helfen."),
    "tank": dict(name="Panzer", wave=FIRST_WAVE["tank"],
                 text="Langsam, sehr zäh und gepanzert: Jeder Treffer wird um die Rüstung gekürzt. "
                      "Schafft er es durch, kostet das 2 Leben."),
    "healer": dict(name="Heiler", wave=FIRST_WAVE["healer"],
                   text="Heilt alle Gegner in seiner Nähe (3 % ihrer Maximal-Leben pro Sekunde). "
                        "Schalte ihn zuerst aus!"),
    "berserker": dict(name="Berserker", wave=FIRST_WAVE["berserker"],
                      text="Je mehr Leben er verliert, desto wütender und schneller wird er (bis zu +90 %). "
                           "Lähme oder verlangsame ihn früh - mit Frost oder Schock - und ziele auf ihn, bevor er rast."),
    "ghost": dict(name="Geist", wave=FIRST_WAVE["ghost"],
                  text="Schnell und immun gegen Frost - er lässt sich nicht verlangsamen. "
                       "Setze auf hohen Schaden und Blitze."),
    "splitter": dict(name="Teiler", wave=FIRST_WAVE["splitter"],
                     text="Zerfällt beim Tod in zwei schnelle Läufer. Flächenschaden räumt die "
                          "Reste sofort auf."),
    "phaser": dict(name="Phasenläufer", wave=FIRST_WAVE["phaser"],
                   text="Springt alle paar Sekunden ein Stück den Weg entlang - kurz vorher flackert er. "
                        "So überholt er seine Gruppe und ist schneller durch, als man denkt. Frost verzögert seine Sprünge."),
    "shield": dict(name="Schildträger", wave=FIRST_WAVE["shield"],
                   text="Hüllt sich in ein Energieschild, das Schaden schluckt. Bleibt er ein paar "
                        "Sekunden unbeschossen, lädt es sich wieder auf - halte ihn unter Dauerfeuer!"),
    "boss": dict(name="Kriegsfürst Morgrim", wave=FIRST_WAVE["boss"],
                 text="Der erste große Boss. Starke Rüstung, ruft regelmäßig Helfer (auch Heiler) "
                      "und wird bei halbem Leben wütend und schneller."),
    "necro": dict(name="Totenbeschwörer", wave=FIRST_WAVE["necro"],
                  text="Erweckt gefallene Gegner in seiner Nähe als Skelette mit 40 % Leben wieder (alle 3,5 s eine Leiche im Umkreis, höchstens "
                       "8-mal). Schalte ihn zuerst aus - oder töte die anderen außerhalb seiner Reichweite."),
    "jammer": dict(name="Störsender", wave=FIRST_WAVE["jammer"],
                   text="Seine Störwellen halbieren die Feuerrate aller Türme im Umkreis. Erledige ihn aus der "
                        "Ferne, bevor er deine Türme erreicht."),
    "overlord": dict(name="Endboss", wave=FIRST_WAVE["overlord"],
                     text="Der Herrscher der Horde. Gewaltige Rüstung und Lebenspunkte, ruft ständig Verstärkung "
                          "(Berserker, Geister, Heiler, Schildträger) und wird bei halbem Leben wütend."),
}

# Dekorations-Türme im Hauptmenü: (Turmtyp-Index, Position, Level)
DEMO_TOWERS = [(0, (330, 190), 2), (1, (480, 200), 3), (2, (600, 205), 4), (0, (110, 400), 4),
               (1, (450, 405), 2), (2, (660, 420), 1), (0, (790, 210), 3), (3, (90, 205), 3),
               (3, (560, 400), 4)]

# ---------------------------------------------------------------- Karten
DEFAULT_COLORS = dict(grass="#428846", path="#bea072", water="#3770b2")

# Fest eingebaute Karten (im gleichen Format wie die .json-Dateien aus dem Karten-Editor)
BUILTIN_MAPS = [
    dict(id="forest", name="Waldweg",
         paths=[[(0, 100), (700, 100), (700, 300), (200, 300), (200, 500), (900, 500)]],
         ponds=[dict(x=800, y=425, r=44)], seed=11, gold=250, lives=15),
    dict(id="twin", name="Zwei Tore",
         paths=[[(0, 100), (300, 100), (300, 300), (900, 300)], [(0, 500), (300, 500), (300, 300), (900, 300)]],
         ponds=[dict(x=620, y=170, r=40), dict(x=620, y=430, r=40)],
         colors=dict(grass="#4a8a58", path="#c4b080", water="#3a78b8"), seed=7, gold=250, lives=15),
]


def _num(v, lo, hi, default):
    try:
        return max(lo, min(hi, float(v)))
    except (TypeError, ValueError):
        return default


def parse_color(c, default):
    """'#rrggbb' oder [r, g, b] -> (r, g, b)."""
    try:
        if isinstance(c, str) and c.startswith("#") and len(c) == 7:
            return tuple(int(c[i:i + 2], 16) for i in (1, 3, 5))
        if isinstance(c, (list, tuple)) and len(c) == 3:
            return tuple(max(0, min(255, int(v))) for v in c)
    except (ValueError, TypeError):
        pass
    return default


def parse_map(d, map_id, fallback_name):
    """Prüft und normalisiert eine Karte. Gibt None zurück, wenn die Datei unbrauchbar ist."""
    try:
        paths = []
        for p in d["paths"]:
            pts = [(_num(x, -60, WIDTH + 60, 0), _num(y, -60, HEIGHT + 60, 0)) for x, y in p]
            if len(pts) >= 2:
                paths.append(pts)
        if not paths:
            return None
        col = d.get("colors") or {}
        colors = {k: parse_color(col.get(k), parse_color(v, (0, 0, 0))) for k, v in DEFAULT_COLORS.items()}
        deco = d.get("decor") or {}
        decor = dict(trees=int(_num(deco.get("trees"), 0, 60, 18)), rocks=int(_num(deco.get("rocks"), 0, 60, 18)),
                     bushes=int(_num(deco.get("bushes"), 0, 60, 16)), flowers=int(_num(deco.get("flowers"), 0, 400, 150)),
                     tufts=int(_num(deco.get("tufts"), 0, 900, 420)))
        ponds = [((_num(o["x"], 0, WIDTH, 0), _num(o["y"], 0, HEIGHT, 0)), _num(o["r"], 10, 200, 40))
                 for o in (d.get("ponds") or [])]
        objects = []
        for o in d.get("objects") or []:
            t = o.get("type", "image")
            ob = dict(type=t, x=_num(o["x"], -50, WIDTH + 50, 0), y=_num(o["y"], -50, HEIGHT + 50, 0),
                      rot=_num(o.get("rot", 0), -360, 360, 0), block=bool(o.get("block", False)))
            if t == "image":
                ob.update(img=str(o.get("img", "")), w=_num(o.get("w"), 4, 600, 64), h=_num(o.get("h"), 4, 600, 64))
            elif t in ("tree", "rock", "bush"):
                ob["r"] = _num(o.get("r"), 4, 100, 16)
            else:
                continue
            objects.append(ob)
        images = {str(k): v for k, v in (d.get("images") or {}).items() if isinstance(v, str)}
        return dict(id=map_id, name=str(d.get("name") or fallback_name)[:24], paths=paths,
                    path_width=int(_num(d.get("path_width"), 20, 80, 40)), colors=colors, decor=decor,
                    seed=int(_num(d.get("seed"), 0, 99999, 11)), gold=int(_num(d.get("gold"), 50, 5000, 250)),
                    lives=int(_num(d.get("lives"), 1, 200, 15)), ponds=ponds, objects=objects, images=images,
                    surfaces=None, file=None, mtime=0)
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def block_radius(o):
    """Wie groß der gesperrte Bereich um ein blockierendes Objekt ist."""
    if o["type"] == "image":
        return max(o["w"], o["h"]) * 0.4
    return o["r"] * (0.9 if o["type"] == "rock" else 0.8)


def apply_map(m):
    """Macht eine Karte zur aktuellen Karte (setzt die globalen Karten-Werte)."""
    global PATHS, PATH_WIDTH, PONDS, OBSTACLES, MAPCFG, START_GOLD, START_LIVES, PATH_F, MAP_BOSS_F, MAP_SPEED_F
    MAPCFG = m
    PATHS = m["paths"]
    PATH_WIDTH = m["path_width"]
    PONDS = m["ponds"]
    OBSTACLES = list(m["ponds"]) + [((o["x"], o["y"]), block_radius(o)) for o in m["objects"] if o["block"]]
    n = max(1, len(PATHS))
    lens = [sum(dist(p[i], p[i + 1]) for i in range(len(p) - 1)) for p in PATHS]
    avg = sum(lens) / len(lens)
    PATH_F = max(0.4, min(1.0, (avg / REF_PATH_LEN) ** 0.9))               # kurzer Weg -> weniger Gegner
    MAP_SPEED_F = 0.8 + 0.2 * PATH_F                                       # kurzer Weg -> etwas langsamere Gegner
    MAP_BOSS_F = max(0.35, PATH_F * max(0.6, 1 - 0.12 * (n - 1)))          # Bosse: kurzer Weg / viele Eingänge = weniger Leben
    START_GOLD = int(m["gold"] * (1 + 0.3 * (n - 1)))                      # mehr Eingänge = mehr Startgold und Leben
    START_LIVES = int(round(m["lives"] * (1 + 0.15 * (n - 1))))


def map_images(m):
    """Dekodiert die in der Karte eingebetteten Bilder (einmal pro Karte)."""
    if m.get("surfaces") is None:
        out = {}
        for k, v in m["images"].items():
            try:
                raw = v.split(",", 1)[1] if v.startswith("data:") else v
                out[k] = pygame.image.load(io.BytesIO(base64.b64decode(raw))).convert_alpha()
            except (pygame.error, ValueError, IndexError, TypeError):
                pass
        m["surfaces"] = out
    return m["surfaces"]


LAST_UPGRADE_MULT = 2.2     # das letzte Upgrade (3 -> 4) kostet deutlich mehr


def upgrade_cost(base, level):
    """Preis des Upgrades von 'level' auf 'level + 1'."""
    c = base * UPGRADE_FACTOR * level
    if level == MAX_LEVEL - 1:
        c *= LAST_UPGRADE_MULT
    return int(c)


def level_stats(ttype, level):
    """Werte eines Turmtyps auf einem bestimmten Level.
    Pro Level: +40 % Schaden, +8 % Reichweite, -10 % Abklingzeit, +10 % Flächenradius,
    beim Frostturm außerdem +8 % Verlangsamung und +0,3 s Dauer, beim Blitzturm +1 Ziel."""
    k = level - 1
    has_slow = bool(ttype.get("slow"))
    return dict(
        damage=ttype["damage"] * ttype.get("growth", 1.4) ** k * (ttype["shot_share"][k] if ttype.get("shot_share") else 1.0),
        range=ttype["range"] * (1 + 0.08 * k),
        cooldown=ttype["cooldown"] * 0.9 ** k,
        splash=ttype["splash"] * (1 + 0.1 * k) if ttype["splash"] else 0,
        slow=min(0.75, ttype["slow"] + 0.08 * k) if has_slow else 0,
        slow_time=ttype["slow_time"] + 0.3 * k if has_slow else 0,
        chain=ttype["chain"] + k if ttype.get("chain") else 0,
        shots=ttype["shots"][k] if ttype.get("shots") else 1,
        multi=bool(ttype.get("shots")),
    )


def stat_rows(cur, nxt=None):
    """Tabellenzeilen (Name, Wert jetzt, Wert danach) für Info-Panel, Tooltip und Codex."""
    def row(label, fn):
        return (label, fn(cur), fn(nxt) if nxt else None)

    rows = [row("Schaden/Kugel" if cur["multi"] else "Schaden", lambda s: f"{s['damage']:.0f}"),
            row("Reichweite", lambda s: f"{s['range']:.0f}"),
            row("Feuerrate", lambda s: f"{1 / s['cooldown']:.1f}/s")]
    if cur["multi"]:
        rows.append(row("Kugeln", lambda s: f"{s['shots']}"))
    if cur["splash"]:
        rows.append(row("Fläche", lambda s: f"{s['splash']:.0f}"))
    if cur["slow"]:
        rows.append(row("Verlangs.", lambda s: f"{s['slow'] * 100:.0f} %"))
    if cur["chain"]:
        rows.append(row("Ziele", lambda s: f"{s['chain']}"))
    rows.append(row("DPS", lambda s: f"{s['damage'] * s['shots'] / s['cooldown']:.1f}"))
    return rows


# Wellen-Themen: pool = Gegnertypen mit Gewicht (None = Mischung aus allem), count = Faktor auf das Lebens-Budget,
# gap = Abstand zwischen den Gegnern, need/max = ab/bis zu welcher Welle das Thema vorkommen kann,
# lead = Gegner-Premiere (in dessen erster Welle gibt es genau dieses Thema, etwas kleiner)
WAVE_THEMES = [
    dict(key="mix", name="Gemischter Angriff", need=1, count=1.0, gap=1.0, pool=None, lead=None),
    dict(key="recruits", name="Rekruten-Marsch", need=1, max=10, count=0.8, gap=0.9, pool=dict(normal=9, fast=1), lead=None),
    dict(key="swarm", name="Läufer-Schwarm", need=3, max=20, count=0.75, gap=0.5, pool=dict(fast=8, normal=2), lead="fast"),
    dict(key="tanks", name="Panzer-Kolonne", need=6, count=0.9, gap=1.5, pool=dict(tank=5, normal=4, fast=1), lead="tank"),
    dict(key="vanguard", name="Vorhut und Brecher", need=6, max=30, count=0.9, gap=0.8,
         pool=dict(fast=6, tank=2, normal=2), lead=None),
    dict(key="medic", name="Gepanzerter Konvoi", need=10, count=0.9, gap=1.1,
         pool=dict(tank=1, healer=2, normal=7), lead="healer"),
    dict(key="berserkers", name="Berserker-Horde", need=14, count=0.9, gap=0.9,
         pool=dict(berserker=3, normal=6, fast=1), lead="berserker"),
    dict(key="ghosts", name="Geister-Nacht", need=19, count=0.95, gap=0.8, pool=dict(ghost=8, fast=2), lead="ghost"),
    dict(key="splitters", name="Teiler und Rekruten", need=24, count=0.9, gap=0.9,
         pool=dict(splitter=6, normal=4), lead="splitter"),
    dict(key="chaos", name="Chaos-Welle", need=24, count=0.9, gap=0.7,
         pool=dict(normal=1, fast=1, tank=1, healer=1, berserker=1, ghost=1, splitter=1, phaser=1, shield=1,
                   necro=1, jammer=1), lead=None),
    dict(key="phasers", name="Phasen-Sturm", need=29, count=0.9, gap=0.9, pool=dict(phaser=6, fast=3, normal=1),
         lead="phaser"),
    dict(key="elite", name="Elite-Einheit", need=29, count=1.0, gap=1.2,
         pool=dict(tank=1, shield=3, splitter=3, phaser=2, berserker=3), lead=None),
    dict(key="shields", name="Schild-Wall", need=34, count=0.95, gap=1.1, pool=dict(shield=5, normal=3, healer=2),
         lead="shield"),
    dict(key="necro", name="Totenbeschwörer-Zug", need=45, count=0.9, gap=1.1,
         pool=dict(necro=2, tank=2, normal=4, berserker=1), lead="necro"),
    dict(key="jammer", name="Störsender-Konvoi", need=52, count=0.9, gap=1.0,
         pool=dict(jammer=2, shield=2, phaser=2, normal=3), lead="jammer"),
]


def eff_hp(kind):
    """Wie viel 'Leben' ein Gegner für das Wellen-Budget zählt (Schild und Teiler-Nachwuchs eingerechnet)."""
    t = ENEMY_TYPES[kind]
    return t["hp"] * (1.6 if kind == "shield" else (1.7 if kind == "splitter" else (1.3 if kind == "necro" else 1.0)))


def wave_budget(wave):
    """Gesamtleben, das eine Welle auf EINEM Eingang etwa hat - steigt gleichmäßig an."""
    return 260 + 150 * wave + 3.4 * wave * wave


def wave_income(wave):
    """Gold, das eine Welle (auf einem Eingang) insgesamt einbringt. Bewusst begrenzt, damit man nicht in Geld ertrinkt:
    das Gold wird nach Leben auf die Gegner der Welle verteilt."""
    w = min(wave, MID_BOSS_WAVE)                            # ab Welle 40 steigen die Einnahmen nicht mehr
    return 90 + 15 * w + 0.3 * w * w


def _pick_theme(wave):
    rng = random.Random(wave * 7919 + 17)
    cands = [t for t in WAVE_THEMES if t["need"] <= wave <= t.get("max", 999)]
    mix = WAVE_THEMES[0]
    others = [t for t in cands if t is not mix]
    if not others or rng.random() < 0.25:
        return mix
    return rng.choice(others)


def wave_theme(wave):
    """Thema einer Welle: immer dasselbe für dieselbe Wellennummer, aber abwechslungsreich.
    In der Welle, in der ein Gegnertyp zum ersten Mal erscheint, bekommt er seinen großen Auftritt."""
    if wave in BOSS_WAVES:
        return dict(key="boss", name="Boss-Welle", need=1, count=1.0, gap=1.0, pool=None, lead=None)
    for t in WAVE_THEMES:
        if t["lead"] and FIRST_WAVE.get(t["lead"]) == wave:
            return t
    th = _pick_theme(wave)
    if wave > 1 and th is _pick_theme(wave - 1) and th["key"] != "mix":      # nie zweimal dasselbe Thema hintereinander
        cands = [t for t in WAVE_THEMES if t["need"] <= wave <= t.get("max", 999) and t is not th]
        th = cands[wave % len(cands)]
    return th


def wave_plan(wave):
    """Liste der Gegnertypen einer Welle in Spawn-Reihenfolge. Die Welle wird mit Gegnern des Themas gefüllt,
    bis ihr Lebens-Budget erreicht ist (Premieren-Wellen sind kleiner, mehr Eingänge = mehr Gegner)."""
    th = wave_theme(wave)
    fw = FIRST_WAVE
    pm = (1 + 0.4 * (max(1, len(PATHS)) - 1) * min(1.0, wave / 12)) * PATH_F       # viele Eingänge werden erst allmählich schwerer
    boss = BOSS_WAVES.get(wave)                             # Boss-Typ dieser Welle (oder None)
    premiere = bool(th["lead"]) and fw.get(th["lead"]) == wave
    budget = wave_budget(wave) * th["count"] * pm * (0.7 if premiere else 1.0) * (0.45 if boss else 1.0)
    if th["pool"] is None:                                  # Mischung: Rekruten werden mit der Zeit seltener
        mixw = dict(normal=max(1.5, 8 - wave * 0.2), fast=3, tank=1.0, healer=1.0, berserker=1.5, ghost=1.5,
                    splitter=1.5, phaser=1.5, shield=1.2, necro=1.0, jammer=1.0)
        pool = {k: v for k, v in mixw.items() if fw.get(k, 1) <= wave}
    else:
        pool = {k: v for k, v in th["pool"].items() if fw.get(k, 1) <= wave}
    kinds, weights = list(pool), list(pool.values())
    rng = random.Random(wave * 131 + 5)
    plan, total, cap = [], 0.0, int(70 * pm)
    while (total < budget or len(plan) < 5) and len(plan) < cap:
        k = rng.choices(kinds, weights)[0]
        plan.append(k)
        total += eff_hp(k)
    if boss:
        plan.insert(min(22, len(plan)), boss)               # der Boss kommt mitten in der Welle
    return plan


# ---------------------------------------------------------------- Hilfsfunktionen
def dist(a, b):
    return math.hypot(a[0] - b[0], a[1] - b[1])


def dist_point_segment(p, a, b):
    """Abstand eines Punkts p zur Strecke a-b."""
    ax, ay = a
    bx, by = b
    dx, dy = bx - ax, by - ay
    length_sq = dx * dx + dy * dy
    if length_sq == 0:
        return dist(p, a)
    t = max(0, min(1, ((p[0] - ax) * dx + (p[1] - ay) * dy) / length_sq))
    return dist(p, (ax + t * dx, ay + t * dy))


def path_distance(pos):
    """Kleinster Abstand einer Position zu irgendeinem Weg."""
    return min(dist_point_segment(pos, path[i], path[i + 1]) for path in PATHS for i in range(len(path) - 1))


def on_path(pos):
    """Liegt die Position (zu nah) auf dem Weg?"""
    return path_distance(pos) < PATH_WIDTH / 2 + 16


def in_obstacle(pos, margin=16):
    return any(dist(pos, c) < r + margin for c, r in OBSTACLES)


_REMAIN = {}


def path_remaining(path):
    """rem[i] = Weglänge vom Wegpunkt i bis zum Ziel (wird je Pfad einmal berechnet)."""
    key = id(path)
    if key not in _REMAIN:
        rem = [0.0] * len(path)
        for i in range(len(path) - 2, -1, -1):
            rem[i] = rem[i + 1] + dist(path[i], path[i + 1])
        _REMAIN[key] = (path, rem)          # Pfad mit aufheben, damit die id nicht neu vergeben wird
    return _REMAIN[key][1]


def add_c(c, d):
    return tuple(max(0, min(255, int(v + x))) for v, x in zip(c, d))


def mul_c(c, f):
    return tuple(max(0, min(255, int(v * f))) for v in c)


def wrap_text(text, font, width):
    """Bricht einen Text in Zeilen um, die in die Breite passen."""
    lines, cur = [], ""
    for word in text.split():
        test = (cur + " " + word).strip()
        if font.size(test)[0] <= width or not cur:
            cur = test
        else:
            lines.append(cur)
            cur = word
    if cur:
        lines.append(cur)
    return lines


# ---------------------------------------------------------------- Oberfläche: Verläufe, Schatten
_GRADS = {}
_SHADOW_CACHE = {}


def rounded_gradient(size, top, bottom, radius):
    """Abgerundetes Rechteck mit senkrechtem Farbverlauf (wird zwischengespeichert)."""
    key = (size, top, bottom, radius)
    if key not in _GRADS:
        w, h = size
        surf = pygame.Surface(size, pygame.SRCALPHA)
        for y in range(h):
            t = y / max(1, h - 1)
            col = tuple(int(top[i] + (bottom[i] - top[i]) * t) for i in range(len(top)))
            pygame.draw.line(surf, col, (0, y), (w, y))
        mask = pygame.Surface(size, pygame.SRCALPHA)
        pygame.draw.rect(mask, (255, 255, 255, 255), mask.get_rect(), border_radius=radius)
        surf.blit(mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
        _GRADS[key] = surf
    return _GRADS[key]


def soft_shadow(size, radius):
    key = (size, radius)
    if key not in _SHADOW_CACHE:
        surf = pygame.Surface(size, pygame.SRCALPHA)
        pygame.draw.rect(surf, (0, 0, 0, 80), surf.get_rect(), border_radius=radius)
        _SHADOW_CACHE[key] = surf
    return _SHADOW_CACHE[key]


_TINT_CACHE = {}


def tint_rect(size, color, radius):
    """Halbtransparent gefülltes, abgerundetes Rechteck (z. B. für Hervorhebungen)."""
    key = (size, color, radius)
    if key not in _TINT_CACHE:
        surf = pygame.Surface(size, pygame.SRCALPHA)
        pygame.draw.rect(surf, color, surf.get_rect(), border_radius=radius)
        _TINT_CACHE[key] = surf
    return _TINT_CACHE[key]


# ---------------------------------------------------------------- Speichern / Laden
def load_data():
    """Liest die Speicherdatei (Spielstände + Codex-Fortschritt). Leeres dict, wenn es keine gibt."""
    try:
        with open(SAVE_PATH, encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def write_data(data):
    try:
        tmp = SAVE_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f)
        os.replace(tmp, SAVE_PATH)
        return True
    except OSError:
        return False


# ---------------------------------------------------------------- Karte (wird einmal vorgerendert)
def draw_tree(surf, x, y, r, rng):
    pygame.draw.circle(surf, (28, 84, 44), (x, y), r)
    for _ in range(5):
        a = rng.uniform(0, math.tau)
        d = r * rng.uniform(0.25, 0.6)
        pygame.draw.circle(surf, (40, 110, 58), (int(x + math.cos(a) * d), int(y + math.sin(a) * d)), int(r * 0.55))
    pygame.draw.circle(surf, (70, 150, 80), (int(x - r * 0.3), int(y - r * 0.3)), max(2, int(r * 0.35)))
    pygame.draw.circle(surf, (18, 62, 34), (x, y), r, 2)


def draw_bush(surf, x, y, r, rng):
    for dx, dy in ((-r * 0.5, 0), (r * 0.5, 0), (0, -r * 0.4), (0, r * 0.3)):
        pygame.draw.circle(surf, (44, 116, 60), (int(x + dx), int(y + dy)), int(r * 0.7))
    pygame.draw.circle(surf, (66, 145, 78), (int(x - r * 0.2), int(y - r * 0.3)), int(r * 0.4))
    for _ in range(3):                                     # kleine rote Beeren
        pygame.draw.circle(surf, (210, 50, 70), (int(x + rng.uniform(-r, r) * 0.6), int(y + rng.uniform(-r, r) * 0.6)), 1)


def draw_rock(surf, x, y, r, shadow=(50, 95, 55)):
    pygame.draw.ellipse(surf, shadow, (x - r, y - r * 0.5 + 3, r * 2, r * 1.4))           # Schatten
    pygame.draw.ellipse(surf, (135, 135, 146), (x - r, y - r * 0.7, r * 2, r * 1.4))
    pygame.draw.ellipse(surf, (178, 178, 190), (x - r * 0.6, y - r * 0.55, r * 0.9, r * 0.55))
    pygame.draw.ellipse(surf, (82, 82, 94), (x - r, y - r * 0.7, r * 2, r * 1.4), 2)


def draw_pond(surf, rng, cx, cy, r, water):
    cx, cy = int(cx), int(cy)
    pygame.draw.circle(surf, (205, 190, 140), (cx, cy), int(r + 6))                 # Sandufer
    pygame.draw.circle(surf, (170, 150, 105), (cx, cy), int(r + 6), 2)
    pygame.draw.circle(surf, water, (cx, cy), int(r))
    pygame.draw.circle(surf, add_c(water, (17, 23, 22)), (cx - 5, cy - 5), int(r * 0.8))
    pygame.draw.circle(surf, add_c(water, (41, 48, 42)), (cx - 10, cy - 10), int(r * 0.45))
    ripple = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
    for rr in (int(r * 0.55), int(r * 0.8)):
        pygame.draw.circle(ripple, (255, 255, 255, 60), (cx + 4, cy + 6), rr, 1)
    surf.blit(ripple, (0, 0))
    if r > 25:
        for dx, dy in ((14, 12), (-18, 16), (20, -14)):                            # Seerosen
            pygame.draw.ellipse(surf, (50, 140, 70), (cx + dx - 7, cy + dy - 5, 14, 10))
            pygame.draw.circle(surf, (250, 170, 200), (cx + dx, cy + dy - 1), 2)
    for k in range(9):                                                         # Schilf am Ufer
        a = rng.uniform(math.pi * 0.1, math.pi * 1.9)
        bx, by = cx + math.cos(a) * (r + 4), cy + math.sin(a) * (r + 4)
        pygame.draw.line(surf, (60, 120, 60), (bx, by), (bx + 1, by - 9), 2)
        pygame.draw.line(surf, (110, 75, 40), (bx + 1, by - 9), (bx + 1, by - 12), 3)


def draw_path_surface(surf, rng, center):
    """Wege: dunkler Rand, sandige Mitte, Randsteine und Kiesel (für alle Pfade)."""
    mid, edge = mul_c(center, 0.77), mul_c(center, 0.52)
    for width, color in ((PATH_WIDTH + 12, edge), (PATH_WIDTH + 4, mid), (PATH_WIDTH - 6, center)):
        for path in PATHS:
            pygame.draw.lines(surf, color, False, path, width)
            for p in path[1:-1]:
                pygame.draw.circle(surf, color, (int(p[0]), int(p[1])), width // 2)
    for path in PATHS:
        for i in range(len(path) - 1):                                              # Randsteine
            a, b = path[i], path[i + 1]
            length = dist(a, b)
            if length < 2:
                continue
            nx, ny = -(b[1] - a[1]) / length, (b[0] - a[0]) / length
            steps = max(1, int(length / 12))
            for k in range(steps):
                t = (k + rng.random() * 0.6) / steps
                px, py = a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t
                for side in (-1, 1):
                    off = side * (PATH_WIDTH / 2 + 5 + rng.random() * 2)
                    p = (px + nx * off, py + ny * off)
                    if path_distance(p) > PATH_WIDTH / 2 + 3:
                        rr = rng.randint(2, 4)
                        pygame.draw.circle(surf, (150, 146, 136), p, rr)
                        pygame.draw.circle(surf, (96, 92, 86), p, rr, 1)
    pebbles = [mul_c(center, 0.86), add_c(center, (20, 20, 18)), mul_c(center, 0.75)]
    for _ in range(160):                                                        # Kiesel auf dem Weg
        path = rng.choice(PATHS)
        i = rng.randrange(len(path) - 1)
        a, b = path[i], path[i + 1]
        length = dist(a, b)
        if length < 2:
            continue
        t = rng.random()
        nx, ny = -(b[1] - a[1]) / length, (b[0] - a[0]) / length
        off = rng.uniform(-13, 13)
        p = (a[0] + (b[0] - a[0]) * t + nx * off, a[1] + (b[1] - a[1]) * t + ny * off)
        pygame.draw.circle(surf, rng.choice(pebbles), p, rng.randint(1, 2))


def _unit(p, q):
    """Einheitsvektor von p nach q."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    length = math.hypot(dx, dy) or 1.0
    return dx / length, dy / length


def draw_gate(surf, p, q):
    """Portal am Anfang eines Wegs, aus dem die Gegner kommen (p = Start, q = nächster Punkt)."""
    dx, dy = _unit(p, q)
    nx, ny = -dy, dx
    glow = pygame.Surface((100, 100), pygame.SRCALPHA)
    for r, a in ((48, 36), (36, 56), (24, 88)):
        pygame.draw.circle(glow, (160, 70, 220, a), (50, 50), r)
    surf.blit(glow, (int(p[0]) - 50, int(p[1]) - 50))
    off = PATH_WIDTH / 2 + 13
    for s in (-1, 1):
        cx, cy = int(p[0] + nx * s * off + dx * 8), int(p[1] + ny * s * off + dy * 8)
        rect = pygame.Rect(cx - 14, cy - 12, 28, 24)
        pygame.draw.rect(surf, (118, 118, 132), rect, border_radius=4)
        pygame.draw.rect(surf, (150, 150, 165), (rect.x, rect.y, 28, 7), border_radius=4)
        pygame.draw.rect(surf, (66, 66, 80), rect, 2, border_radius=4)
        pygame.draw.circle(surf, (205, 130, 255), (rect.x + 21, rect.y + 13), 3)            # violette Fackel
        pygame.draw.circle(surf, (245, 215, 255), (rect.x + 21, rect.y + 13), 1)


def draw_castle(surf, p, q):
    """Zwei Wachtürme am Ende eines Wegs - hier darf kein Gegner durch (p = Ende, q = vorheriger Punkt)."""
    dx, dy = _unit(q, p)
    nx, ny = -dy, dx
    off = PATH_WIDTH / 2 + 17
    for s in (-1, 1):
        cx, cy = int(p[0] + nx * s * off - dx * 18), int(p[1] + ny * s * off - dy * 18)
        r = pygame.Rect(cx - 19, cy - 16, 38, 32)
        pygame.draw.rect(surf, (156, 156, 170), r, border_radius=3)
        pygame.draw.rect(surf, (186, 186, 200), (r.x, r.y, r.w, 9), border_radius=3)
        pygame.draw.rect(surf, (76, 76, 92), r, 2, border_radius=3)
        for k in range(4):                                                      # Zinnen
            pygame.draw.rect(surf, (120, 120, 136), (r.x + 3 + k * 9, r.y + 12, 6, 5))
        pygame.draw.line(surf, (90, 60, 30), (r.x + 8, r.y + 4), (r.x + 8, r.y - 13), 2)   # Fahnenstange
        pygame.draw.polygon(surf, (200, 40, 50), [(r.x + 9, r.y - 13), (r.x + 22, r.y - 9), (r.x + 9, r.y - 5)])


def build_background():
    """Zeichnet die aktuelle Karte einmal vor (Gras, Wege, Teiche, Bäume, Blumen, eigene Objekte ...)."""
    m = MAPCFG
    colors, deco = m["colors"], m["decor"]
    rng = random.Random(m["seed"])
    surf = pygame.Surface((WIDTH, HEIGHT))
    gr = colors["grass"]

    # Gras: Kacheln mit leichter Helligkeitsvariation + weiche Flecken
    for gx in range(0, WIDTH, 20):
        for gy in range(0, HEIGHT, 20):
            v = rng.randint(-7, 7)
            surf.fill(add_c(gr, (v, v, v)), (gx, gy, 20, 20))
    overlay = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
    light, dark = add_c(gr, (34, 34, 22)), add_c(gr, (-30, -38, -16))
    for _ in range(70):
        w, h = rng.randint(60, 170), rng.randint(40, 110)
        col = (*light, 34) if rng.random() < 0.5 else (*dark, 34)
        pygame.draw.ellipse(overlay, col, (rng.randint(-40, WIDTH), rng.randint(-40, HEIGHT), w, h))
    surf.blit(overlay, (0, 0))

    def free(p, margin):
        return path_distance(p) > PATH_WIDTH / 2 + margin and not in_obstacle(p, margin)

    def near_edge(p, d):
        return min(p[0], WIDTH - p[0], p[1], HEIGHT - p[1]) < d

    for (cx, cy), r in PONDS:
        draw_pond(surf, rng, cx, cy, r, colors["water"])

    # Grasbüschel und Blumen
    tuft_a, tuft_b = mul_c(gr, 0.55), add_c(gr, (32, 32, 18))
    for _ in range(deco["tufts"]):
        p = (rng.randint(0, WIDTH), rng.randint(0, HEIGHT))
        if free(p, 8):
            col = tuft_a if rng.random() < 0.5 else tuft_b
            for dx in (-2, 0, 2):
                pygame.draw.line(surf, col, p, (p[0] + dx, p[1] - rng.randint(4, 7)), 1)
    for _ in range(deco["flowers"]):
        p = (rng.randint(0, WIDTH), rng.randint(0, HEIGHT))
        if free(p, 8):
            pygame.draw.circle(surf, rng.choice([(245, 245, 245), (250, 215, 70), (240, 120, 170), (160, 140, 240)]), p, 2)
            pygame.draw.circle(surf, (250, 220, 80), p, 1)

    draw_path_surface(surf, rng, colors["path"])

    # Steine und Büsche
    rock_shadow = mul_c(gr, 0.76)
    for _ in range(deco["rocks"]):
        p = (rng.randint(10, WIDTH - 10), rng.randint(60, HEIGHT - 10))
        if free(p, 18):
            draw_rock(surf, p[0], p[1], rng.randint(4, 8), rock_shadow)
    for _ in range(deco["bushes"]):
        p = (rng.randint(10, WIDTH - 10), rng.randint(60, HEIGHT - 10))
        if free(p, 24) and near_edge(p, 150):
            draw_bush(surf, p[0], p[1], rng.randint(8, 11), rng)

    # Bäume nur an den Rändern, damit die Bauflächen frei bleiben
    trees, tries = [], 0
    while len(trees) < deco["trees"] and tries < 800:
        tries += 1
        p = (rng.randint(8, WIDTH - 8), rng.randint(70, HEIGHT - 4))
        if not near_edge(p, 130):
            continue
        if not free(p, 36) or any(dist(p, t[:2]) < 34 for t in trees):
            continue
        trees.append((p[0], p[1], rng.randint(14, 20)))
    shadows = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
    for x, y, r in trees:
        pygame.draw.circle(shadows, (0, 0, 0, 55), (x + 5, y + 7), r)
    surf.blit(shadows, (0, 0))
    for x, y, r in sorted(trees, key=lambda t: t[1]):
        draw_tree(surf, x, y, r, rng)

    # Eigene Objekte aus dem Karten-Editor (von oben nach unten gezeichnet)
    images = map_images(m)
    for o in sorted(m["objects"], key=lambda o: o["y"]):
        x, y = int(o["x"]), int(o["y"])
        if o["type"] == "tree":
            draw_tree(surf, x, y, int(o["r"]), rng)
        elif o["type"] == "bush":
            draw_bush(surf, x, y, int(o["r"]), rng)
        elif o["type"] == "rock":
            draw_rock(surf, x, y, o["r"], rock_shadow)
        else:
            img = images.get(o["img"])
            if img is not None:
                img = pygame.transform.smoothscale(img, (max(2, int(o["w"])), max(2, int(o["h"]))))
                if o["rot"]:
                    img = pygame.transform.rotate(img, -o["rot"])      # Editor: Uhrzeigersinn
                surf.blit(img, img.get_rect(center=(x, y)))

    # Portale an jedem Eingang, Wachtürme an jedem Ziel
    ends = set()
    for path in PATHS:
        draw_gate(surf, path[0], path[1])
        end = (round(path[-1][0]), round(path[-1][1]))
        if end not in ends:
            ends.add(end)
            draw_castle(surf, path[-1], path[-2])
    return surf


# ---------------------------------------------------------------- Türme zeichnen
def draw_aura(screen, x, y, color, tick, radius=26):
    """Pulsierender leuchtender Ring (für Level-4-Türme und den Boss)."""
    pulse = 0.5 + 0.5 * math.sin(tick * 4)
    surf = pygame.Surface((90, 90), pygame.SRCALPHA)
    r = int(radius + 3 * pulse)
    pygame.draw.circle(surf, (*color, int(45 + 35 * pulse)), (45, 45), r)
    pygame.draw.circle(surf, (*color, int(130 + 60 * pulse)), (45, 45), r, 2)
    screen.blit(surf, (int(x) - 45, int(y) - 45))


def draw_archer(screen, x, y, angle, pull, level, tick, skills=()):
    """Bogenschütze von oben gesehen.
    angle = Zielrichtung, pull = Spannung des Bogens (0..1), level = 1..4 (Aussehen)."""
    cs, sn = math.cos(angle), math.sin(angle)

    def P(a, s=0.0):
        """Punkt im Schützen-Koordinatensystem: a = nach vorn, s = zur Seite."""
        return (x + cs * a - sn * s, y + sn * a + cs * s)

    def circ(col, p, r, w=0):
        pygame.draw.circle(screen, col, (int(p[0]), int(p[1])), int(r), w)

    tunic = ARCHER_TUNIC[level]
    dark = tuple(int(c * 0.6) for c in tunic)
    sk = skills

    # Aura: Level 4 golden - Fähigkeiten färben sie um (Schock gelb, Lenkpfeil grün, Sprengpfeil orange)
    aura = (255, 235, 90) if "shock" in sk else ((90, 235, 170) if "homing" in sk else
                                                 ((255, 130, 50) if "explode" in sk else None))
    if level >= 4 or aura:
        draw_aura(screen, x, y, aura or (255, 200, 60), tick)

    # Plattform: Holz -> Holz mit Ring -> Stein -> Stein mit Goldrand
    if level == 1:
        circ((165, 130, 90), (x, y), 15); circ((185, 150, 105), (x, y), 11); circ((90, 65, 40), (x, y), 15, 2)
    elif level == 2:
        circ((165, 130, 90), (x, y), 15); circ((120, 90, 55), (x, y), 12, 2)
        circ((185, 150, 105), (x, y), 9); circ((90, 65, 40), (x, y), 15, 2)
    elif level == 3:
        circ((130, 135, 148), (x, y), 16); circ((158, 163, 176), (x, y), 12); circ((70, 75, 88), (x, y), 16, 2)
    else:
        circ((115, 120, 138), (x, y), 16); circ((145, 150, 168), (x, y), 12); circ(GOLD, (x, y), 16, 3)

    # Level 4: wehender Umhang hinter dem Schützen
    if level >= 4:
        wave = math.sin(tick * 5) * 2
        cape = [P(0, 8), P(-5, 11), P(-16, 10 + wave), P(-21, wave), P(-16, -10 + wave), P(-5, -11), P(0, -8)]
        pygame.draw.polygon(screen, (175, 30, 38), cape)
        pygame.draw.polygon(screen, (110, 15, 25), cape, 2)

    # ab Level 2: Köcher mit Pfeilen auf dem Rücken
    if level >= 2:
        pygame.draw.line(screen, (110, 70, 35), P(-4, -7), P(-12, -11), 5)
        for k, off in enumerate((-1.5, 0, 1.5)):
            circ(RED if level < 3 else (GOLD if level == 4 else (120, 205, 255)), P(-13.5, -11 + off * 1.6), 1.5)

    # Bogen: wird mit jedem Level größer und edler
    half = 15 + 1.5 * (level - 1) + (4 if "range" in sk else 0)          # Weitsicht: größerer Bogen
    bow_d = 21 + (level - 1) + (2 if "range" in sk else 0)
    tips_a = bow_d - 7 - 3 * pull                # Bogenspitzen biegen sich beim Spannen nach hinten
    nock_a = tips_a + (6 - tips_a) * pull        # Hand mit Sehne wird zum Gesicht gezogen
    pts = [P(bow_d - (7 + 3 * pull) * (k / 6) ** 2, half * (k / 6)) for k in range(-6, 7)]
    bow_col = ARCHER_BOW[level]
    if level == 4:
        pygame.draw.lines(screen, (255, 160, 50), False, pts, 8)       # Leuchten
    elif level == 3:
        pygame.draw.lines(screen, (55, 65, 95), False, pts, 6)         # dunkler Rand
    if "range" in sk:
        pygame.draw.lines(screen, (110, 210, 255), False, pts, 7)      # bläuliches Leuchten
    pygame.draw.lines(screen, bow_col, False, pts, 4 if level < 4 else 3)
    if level >= 2:
        for tip in (pts[0], pts[-1]):                                   # Metallkappen an den Spitzen
            circ((200, 200, 210) if level == 2 else ((120, 205, 255) if level == 3 else (255, 245, 190)), tip, 2.5)
    nock = P(nock_a)
    pygame.draw.lines(screen, (255, 255, 200) if level == 4 else STRING, False, [pts[0], nock, pts[-1]], 1)

    # Arme: Bogenarm (gestreckt) und Zugarm (angewinkelt); ab Level 3 mit Handschuhen
    hand_col = SKIN if level < 3 else (STEEL if level == 3 else GOLD)
    shoulder_l, shoulder_r = P(0, 8), P(0, -8)
    grip = P(bow_d - 1, 0)
    pygame.draw.line(screen, tunic, shoulder_l, grip, 5)
    circ(hand_col, grip, 3)
    elbow = P(nock_a * 0.5 - 1, -11)
    pygame.draw.lines(screen, tunic, False, [shoulder_r, elbow, nock], 5)
    circ(hand_col, nock, 3)

    # eingelegter Pfeil
    if pull > 0.04:
        head_col = {1: (200, 200, 210), 2: (235, 235, 245), 3: (120, 205, 255), 4: (255, 150, 50)}[level]
        if "shock" in sk:
            head_col = (255, 235, 90)
        elif "explode" in sk:
            head_col = (255, 120, 40)
        elif "homing" in sk:
            head_col = (100, 240, 180)
        shaft_col = (150, 110, 70) if level < 3 else (210, 220, 240)
        tip_a = min(nock_a + 17, bow_d + 4) + (4 if "pierce" in sk else 0)
        n_arr = 3 if "triple" in sk else (2 if "double" in sk else 1)
        for j in range(n_arr):                               # Doppel-/Dreifachpfeil: mehrere Pfeile nebeneinander
            so = (j - (n_arr - 1) / 2) * 4.5
            pygame.draw.line(screen, shaft_col, P(nock_a, so), P(tip_a, so), 2)
            wid, hl = (1.4, 10) if "pierce" in sk else (2.5, 4 + (level >= 3) * 2)
            pygame.draw.polygon(screen, head_col, [P(tip_a + hl, so), P(tip_a, so + wid), P(tip_a, so - wid)])
            if "explode" in sk:
                circ((255, 90, 30), P(tip_a + 1, so), 3)
                circ((255, 225, 130), P(tip_a + 1, so), 1.5)
            pygame.draw.line(screen, RED, P(nock_a + 1, so), P(nock_a - 2, so + 2.5), 1)
            pygame.draw.line(screen, RED, P(nock_a + 1, so), P(nock_a - 2, so - 2.5), 1)

    # Schultern (Oberkörper); ab Level 3 mit Schulterpanzern
    pygame.draw.line(screen, tunic, shoulder_l, shoulder_r, 10)
    circ(tunic, shoulder_l, 5)
    circ(tunic, shoulder_r, 5)
    if level >= 3:
        plate = STEEL if level == 3 else GOLD
        for sh in (shoulder_l, shoulder_r):
            circ(plate, sh, 6)
            circ(dark, sh, 6, 2)
        pygame.draw.line(screen, plate, P(-1, 7), P(-1, -7), 3)         # Rückenplatte

    # Kopf: Haare -> Kapuze -> Stahlhelm -> Goldhelm mit rotem Federbusch
    if level == 1:
        circ(SKIN, (x, y), 6)
        circ(HAIR, P(-2.5), 5)
    elif level == 2:
        circ(dark, (x, y), 7)
        circ(SKIN, P(3.5), 3.5)
    elif level == 3:
        circ((140, 146, 165), (x, y), 7)
        circ((60, 65, 80), (x, y), 7, 2)
        pygame.draw.line(screen, (215, 220, 235), P(-6), P(6), 2)
    else:
        circ(GOLD, (x, y), 7)
        circ((140, 100, 20), (x, y), 7, 2)
        pygame.draw.line(screen, (200, 30, 40), P(-13), P(5), 4)       # Federbusch
        pygame.draw.line(screen, (255, 235, 150), P(-4), P(5), 1)

    # --- Fähigkeiten: sichtbare Extras je nach Kombination
    if "homing" in sk:                                       # grüne Runen kreisen um den Turm
        for k in range(5):
            a = tick * 2 + k * math.tau / 5
            circ((90, 235, 170), (x + math.cos(a) * 19, y + math.sin(a) * 19), 1.8)
    if "shock" in sk and random.random() < 0.7:              # Funken am Bogen
        zap(screen, P(bow_d, -half * 0.8), P(bow_d, half * 0.8), (255, 240, 120), 1, 3, 4)
    if "explode" in sk:                                      # glimmende Sprengköpfe im Köcher
        for off in (-1.5, 0, 1.5):
            circ((255, 120 + int(60 * math.sin(tick * 6 + off)), 40), P(-13.5, -11 + off * 1.6), 1.7)
    if "rapid" in sk:                                        # Tempo-Streifen hinter dem Schützen
        for s_ in (-6, 0, 6):
            pygame.draw.line(screen, (255, 235, 160), P(-9, s_), P(-17 - abs(s_) * 0.3, s_), 1)
    if "pierce" in sk:                                       # silberne Zierspitze am Bogen
        pygame.draw.polygon(screen, (225, 235, 250), [P(bow_d + 6, 0), P(bow_d + 1, 2.5), P(bow_d + 1, -2.5)])


# Farbpaletten der Kanone pro Level: Eisen -> Bronze -> Stahl mit Rot -> Obsidian mit Gold
CANNON_PAL = {
    1: dict(metal=(78, 84, 96), hi=(145, 152, 170), shade=(48, 52, 62), band=(45, 48, 58), lip=(110, 117, 133),
            wood=(120, 82, 45), wood_edge=(60, 38, 18), wheel_rim=(95, 62, 32)),
    2: dict(metal=(160, 108, 48), hi=(235, 185, 95), shade=(110, 70, 30), band=(60, 60, 70), lip=(215, 155, 75),
            wood=(110, 75, 40), wood_edge=(55, 55, 65), wheel_rim=(140, 140, 150)),
    3: dict(metal=(108, 118, 140), hi=(205, 215, 235), shade=(70, 78, 98), band=(190, 55, 55), lip=(225, 100, 90),
            wood=(78, 80, 98), wood_edge=(40, 42, 55), wheel_rim=(175, 182, 200)),
    4: dict(metal=(46, 40, 58), hi=(115, 100, 140), shade=(28, 24, 36), band=GOLD, lip=(245, 210, 90),
            wood=(52, 45, 65), wood_edge=GOLD, wheel_rim=GOLD),
}


def cannon_barrels(level):
    """(Seitenversatz, Anfangsbreite, Endbreite, Länge) jedes Rohrs - auch zum Abfeuern der Kugeln genutzt."""
    base_len = 27 + 2 * (level - 1)
    return {
        1: [(0, 5.0, 3.8, base_len)],
        2: [(0, 5.6, 4.2, base_len)],
        3: [(-5.5, 3.8, 3.0, base_len), (5.5, 3.8, 3.0, base_len)],
        4: [(-8, 3.4, 2.8, base_len - 3), (0, 5.0, 4.0, base_len + 4), (8, 3.4, 2.8, base_len - 3)],
    }[level]


def draw_cannon(screen, x, y, angle, level, recoil, tick, skills=()):
    """Kanone von oben: gemauerter Sockel, Drehscheibe, Lafette mit Rädern, schattierte Rohre,
    Kugelstapel, Mündungsfeuer mit Rauch. Level 1 Eisen, 2 Bronze mit Nieten, 3 Stahl-Doppelrohr,
    4 Obsidian-Dreifachrohr mit Glut und Gold. Jedes Rohr feuert eine eigene Kugel."""
    cs, sn = math.cos(angle), math.sin(angle)
    pal = CANNON_PAL[level]
    sk = skills
    if "heavy" in sk:                                            # dunkler Panzerstahl
        pal = dict(pal, metal=tuple(int(v * 0.72) for v in pal["metal"]), hi=tuple(int(v * 0.8) for v in pal["hi"]))
    if "tnt" in sk:                                              # rote Bänder
        pal = dict(pal, band=(200, 45, 40), lip=(235, 80, 60))
    if "fire" in sk:                                             # glühende Mündungswülste
        pal = dict(pal, lip=(255, 150, 50))

    def P(a, s=0.0):
        """Punkt im Kanonen-Koordinatensystem: a = nach vorn, s = zur Seite."""
        return (x + cs * a - sn * s, y + sn * a + cs * s)

    def circ(col, p, r, w=0):
        pygame.draw.circle(screen, col, (int(p[0]), int(p[1])), max(1, int(r)), w)

    pulse = 0.5 + 0.5 * math.sin(tick * 6)

    skill_aura = (255, 90, 30) if "fire" in sk else ((170, 120, 255) if "bossshock" in sk else None)
    if level >= 4 or skill_aura:
        draw_aura(screen, x, y, skill_aura or (255, 120, 40), tick, radius=28)

    # --- Steinsockel mit Mauerwerk
    stone = {1: ((124, 128, 138), (150, 154, 164)), 2: ((124, 128, 138), (152, 156, 166)),
             3: ((98, 102, 120), (128, 132, 152)), 4: ((66, 58, 84), (96, 88, 116))}[level]
    circ(stone[0], (x, y), 19)
    circ(stone[1], (x, y), 15)
    seam = tuple(int(c * 0.6) for c in stone[0])
    for k in range(10):
        a = k * math.tau / 10 + 0.3
        pygame.draw.line(screen, seam, (x + math.cos(a) * 15, y + math.sin(a) * 15),
                         (x + math.cos(a) * 19, y + math.sin(a) * 19), 1)
    if level == 4:
        circ(GOLD, (x, y), 19, 3)
        for k in range(8):                                   # glühende Runen im Sockel
            a = k * math.tau / 8 + tick * 0.5
            circ((255, int(130 + 90 * pulse), 40), (x + math.cos(a) * 16.5, y + math.sin(a) * 16.5), 1.6)
    else:
        circ((175, 55, 55) if level == 3 else (70, 72, 80), (x, y), 19, 2)
        if level >= 2:
            for k in range(10):
                a = k * math.pi / 5
                circ((205, 205, 218), (x + math.cos(a) * 17, y + math.sin(a) * 17), 1.3)

    # --- Kugelstapel hinten auf dem Sockel
    ball_col = (215, 50, 45) if "tnt" in sk else ((255, 140, 40) if level >= 4 else (35, 35, 42))
    balls = [(-14, 9), (-11, 12.5), (-14, 13)] if level >= 2 else [(-14, 10), (-11, 13)]
    for a, s_ in balls:
        circ(ball_col, P(a, s_), 3)
        circ((190, 190, 205) if level < 4 else (255, 235, 150), P(a - 1, s_ - 1), 1)

    # --- Räder (von oben gesehen als schmale Ellipsen)
    extra = {1: 0, 2: 0, 3: 2, 4: 4}[level]
    for side in (-1, 1):
        cx_s = side * (10.5 + extra)
        ring = [P(-2 + 7.5 * math.cos(k * math.pi / 6), cx_s + 2.8 * math.sin(k * math.pi / 6)) for k in range(12)]
        pygame.draw.polygon(screen, (48, 33, 20), ring)
        pygame.draw.polygon(screen, pal["wheel_rim"], ring, 2)
        circ(pal["wheel_rim"], P(-2, cx_s), 1.5)

    # --- Lafette (Holzrahmen / ab Level 3 Metall)
    hw = 8 + extra
    carriage = [P(-15, -hw + 1), P(-15, hw - 1), P(7, hw), P(7, -hw)]
    pygame.draw.polygon(screen, pal["wood"], carriage)
    pygame.draw.polygon(screen, pal["wood_edge"], carriage, 2)
    for sd in (-1, 1):                                       # Längsbalken
        pygame.draw.line(screen, pal["wood_edge"], P(-14, sd * (hw - 3)), P(6, sd * (hw - 3)), 1)
    if level >= 2:                                           # Nieten an den Ecken
        for p in (P(-13, -hw + 2), P(-13, hw - 2), P(5, -hw + 1.5), P(5, hw - 1.5)):
            circ((200, 200, 212) if level < 4 else GOLD, p, 1.5)

    # --- Drehscheibe (Achteck), auf der die Rohre sitzen
    plate = [P(9 * math.cos(k * math.pi / 4 + math.pi / 8), 9 * math.sin(k * math.pi / 4 + math.pi / 8))
             for k in range(8)]
    pygame.draw.polygon(screen, pal["shade"], plate)
    pygame.draw.polygon(screen, pal["band"], plate, 2)
    circ(pal["lip"], (x, y), 2)

    # --- Rohre mit Licht und Schatten
    off = -recoil * 5                                        # Rückstoß schiebt Rohr nach hinten
    for side, w0, w1, ln in cannon_barrels(level):
        if "heavy" in sk:                                        # dickere Rohre
            w0, w1 = w0 + 1.3, w1 + 1.1
        if "tnt" in sk:                                          # weite Mündung
            w1 += 0.8
        if "range" in sk:                                        # längeres Rohr
            ln += 5
        a0, a1 = -9 + off, ln + off
        pygame.draw.polygon(screen, pal["metal"], [P(a0, side - w0), P(a1, side - w1), P(a1, side + w1), P(a0, side + w0)])
        pygame.draw.polygon(screen, pal["shade"], [P(a0, side + w0 * 0.3), P(a1, side + w1 * 0.3),
                                                   P(a1, side + w1), P(a0, side + w0)])
        pygame.draw.polygon(screen, pal["hi"], [P(a0 + 1, side - w0 * 0.85), P(a1 - 1, side - w1 * 0.85),
                                                P(a1 - 1, side - w1 * 0.35), P(a0 + 1, side - w0 * 0.35)])
        pygame.draw.line(screen, (250, 250, 255), P(a0 + 5, side - w0 * 0.55), P(a1 - 5, side - w1 * 0.55), 1)
        pygame.draw.polygon(screen, (25, 25, 32), [P(a0, side - w0), P(a1, side - w1), P(a1, side + w1),
                                                   P(a0, side + w0)], 1)
        if level >= 4:                                       # glühende Runen im Rohr
            pygame.draw.line(screen, (255, int(120 + 80 * pulse), 40), P(a0 + 8, side), P(a1 - 6, side), 1)
        # Verstärkungsringe
        for frac in (0.18, 0.5, 0.78):
            a = a0 + (a1 - a0) * frac
            wd = w0 + (w1 - w0) * frac + 0.8
            pygame.draw.line(screen, pal["band"], P(a, side - wd), P(a, side + wd), 2)
            if level >= 2:
                circ(pal["lip"], P(a, side - wd), 1)
        # Mündungswulst mit dunkler Öffnung
        pygame.draw.line(screen, pal["lip"], P(a1, side - w1 - 1.5), P(a1, side + w1 + 1.5), 3)
        bore = (255, int(120 + 90 * pulse), 40) if level >= 4 else (15, 15, 20)
        circ(bore, P(a1 + 0.5, side), max(1.5, w1 * 0.5))
        if "fire" in sk:                                         # glühende Mündung mit aufsteigenden Funken
            circ((255, int(100 + 80 * pulse), 30), P(a1 + 0.5, side), max(1.5, w1 * 0.6))
            for _ in range(3):
                circ((255, 190, 70), P(a1 + 2 + random.uniform(0, 8), side + random.uniform(-3, 3)), 1)
        if "pierce1" in sk or "pierce2" in sk:                   # silberne Spitze (II = länger mit zweitem Ring)
            tip = 11 if "pierce2" in sk else 7
            pygame.draw.polygon(screen, (225, 232, 245), [P(a1 + tip, side), P(a1 + 1, side + w1), P(a1 + 1, side - w1)])
            if "pierce2" in sk:
                pygame.draw.line(screen, (150, 160, 180), P(a1 + 4, side - w1 * 0.8), P(a1 + 4, side + w1 * 0.8), 2)
        # Hinterlader-Knauf
        circ(pal["shade"], P(a0 - 1, side), w0 * 0.6)
        circ(pal["band"], P(a0 - 1, side), w0 * 0.6, 1)
        circ(pal["lip"], P(a0 - 3.5, side), 1.3)
        # Mündungsfeuer und Rauch direkt nach dem Schuss
        if recoil > 0.55:
            f = (recoil - 0.55) / 0.45
            circ((255, 225, 130), P(a1 + 4, side), 2 + 5 * f)
            circ((255, 140, 40), P(a1 + 9 * f + 3, side), 1 + 4 * f)
            circ((255, 250, 220), P(a1 + 2, side), 1 + 2 * f)
        if 0.1 < recoil < 0.85:
            f = 1 - recoil
            for j in range(3):
                p = P(a1 + 6 + 9 * f + j * 4, side + (j - 1) * 4 * f)
                circ((120, 120, 128), p, 3 + 4 * f + j)
                circ((205, 205, 212), p, 2 + 3 * f + j * 0.5)

    # --- Fähigkeiten: sichtbare Extras je nach Kombination
    if "rapid" in sk:                                            # Trommelmagazin mit Patronen
        cx_d, cy_d = P(-7, 0)
        circ((70, 74, 88), (cx_d, cy_d), 6)
        for k in range(6):
            a = tick * 4 + k * math.tau / 6
            circ((235, 200, 90), (cx_d + math.cos(a) * 4, cy_d + math.sin(a) * 4), 1.5)
        circ(pal["lip"], (cx_d, cy_d), 2)
    if "range" in sk:                                            # blaue Zielhilfe auf dem Rohr
        circ((90, 190, 255), P(10, 0), 2.5)
        circ((220, 245, 255), P(10, 0), 1)
    if "bossshock" in sk:                                        # Tesla-Spule mit Funken
        sx, sy = P(-12, 0)
        circ((60, 50, 90), (sx, sy), 5)
        circ((170, 120, 255), (sx, sy), 3)
        circ((240, 235, 255), (sx, sy), 1)
        if random.random() < 0.6:
            zap(screen, (sx, sy), P(random.uniform(8, 20), random.uniform(-6, 6)), (200, 170, 255), 1, 3, 3)


def draw_frost(screen, x, y, angle, level, recoil, tick):
    """Frostturm von oben: Steinsockel mit Eisrunen, großer Eiskristall, der auf das Ziel zeigt,
    dazu kreisende Eissplitter. Level 1 schlichter Kristall, 2 Splitter und Runen,
    3 Silberring und Seitenkristalle, 4 leuchtende Eis-Aura und Eiskrone."""
    cs, sn = math.cos(angle), math.sin(angle)

    def P(a, s=0.0):
        """Punkt im Turm-Koordinatensystem: a = nach vorn, s = zur Seite."""
        return (x + cs * a - sn * s, y + sn * a + cs * s)

    def circ(col, p, r, w=0):
        pygame.draw.circle(screen, col, (int(p[0]), int(p[1])), max(1, int(r)), w)

    def crystal(fill, edge, cx, cy, ang, length, width):
        """Ein Eiskristall (Raute), Spitze zeigt in Richtung ang."""
        c, s = math.cos(ang), math.sin(ang)
        pts = [(cx + c * length, cy + s * length), (cx - s * width, cy + c * width),
               (cx - c * length * 0.55, cy - s * length * 0.55), (cx + s * width, cy - c * width)]
        pygame.draw.polygon(screen, fill, pts)
        pygame.draw.polygon(screen, edge, pts, 1)

    pulse = 0.5 + 0.5 * math.sin(tick * 5)

    if level >= 4:
        draw_aura(screen, x, y, (110, 215, 255), tick, radius=28)

    # --- Sockel: Stein -> Stein mit Eisring -> Silber mit Eis -> dunkler Stein mit leuchtendem Rand
    if level == 1:
        circ((128, 138, 155), (x, y), 16); circ((160, 174, 196), (x, y), 12); circ((70, 78, 95), (x, y), 16, 2)
    elif level == 2:
        circ((128, 138, 155), (x, y), 16); circ((160, 174, 196), (x, y), 12)
        circ((120, 195, 240), (x, y), 16, 2); circ((70, 78, 95), (x, y), 17, 1)
    elif level == 3:
        circ((112, 122, 142), (x, y), 17); circ((170, 185, 205), (x, y), 13)
        circ((205, 212, 228), (x, y), 17, 2); circ((90, 170, 235), (x, y), 14, 1)
    else:
        circ((58, 68, 100), (x, y), 17); circ((92, 108, 150), (x, y), 13); circ((170, 235, 255), (x, y), 17, 3)

    # --- Eisrunen auf dem Sockel (drehen sich langsam)
    if level >= 2:
        for k in range(6):
            a = k * math.pi / 3 + tick * 0.3
            pygame.draw.line(screen, (200, 235, 255), (x + math.cos(a) * 5, y + math.sin(a) * 5),
                             (x + math.cos(a) * 11, y + math.sin(a) * 11), 1)

    # --- kreisende Eissplitter
    n = {1: 0, 2: 2, 3: 3, 4: 5}[level]
    for i in range(n):
        a = tick * 1.5 + i * math.tau / n
        crystal((170, 225, 255), ICE_DARK, x + math.cos(a) * 21, y + math.sin(a) * 21, a + math.pi / 2, 5, 2.2)

    # --- Kristalle: kleine Seitenkristalle, Gegenkristall hinten, Hauptkristall
    length = 14 + 2 * (level - 1) + 3 * recoil
    width = 6 + 0.9 * (level - 1)
    fills = {1: (120, 200, 245), 2: (110, 195, 250), 3: (150, 220, 255), 4: (190, 240, 255)}
    if level >= 3:
        for sd in (-1, 1):
            cx_, cy_ = P(-2, sd * 8)
            crystal((140, 210, 250), ICE_DARK, cx_, cy_, angle + sd * 0.55, 8 + (level - 3) * 2, 3.2)
    if level >= 4:                                           # Eiskrone vorn
        for sd in (-1, 1):
            cx_, cy_ = P(6, sd * 10)
            crystal((205, 245, 255), ICE_DARK, cx_, cy_, angle + sd * 0.3, 7, 2.5)
    bx, by = P(-3)
    crystal((90, 165, 225), ICE_DARK, bx, by, angle + math.pi, length * 0.5, width * 0.7)
    crystal(fills[level], ICE_DARK, x, y, angle, length, width)
    pygame.draw.line(screen, (240, 252, 255), P(length * 0.15, -width * 0.35), P(length * 0.8, 0), 1)
    circ((235, 250, 255), (x, y), 2 + (1 if level >= 4 else 0) + pulse * 0.6)

    # --- Frostblitz direkt nach dem Schuss
    if recoil > 0.55:
        t = (recoil - 0.55) / 0.45
        circ((200, 245, 255), P(length + 4), 2 + 5 * t)
        circ((255, 255, 255), P(length + 3), 1 + 2 * t)


def zap(screen, a, b, col, width=1, jitter=3.0, n=4):
    """Gezackte Blitzlinie von a nach b."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    length = math.hypot(dx, dy) or 1.0
    nx, ny = -dy / length, dx / length
    pts = [a]
    for k in range(1, n):
        t_ = k / n
        j = random.uniform(-jitter, jitter)
        pts.append((a[0] + dx * t_ + nx * j, a[1] + dy * t_ + ny * j))
    pts.append(b)
    pygame.draw.lines(screen, col, False, pts, width)


def draw_tesla(screen, x, y, angle, level, recoil, tick, pull=0.0):
    """Blitzturm von oben: Sechseck-Platte mit kreisenden Runen, Pfosten mit Funkenbögen, Spule und
    eine Elektroden-Gabel, zwischen deren Spitzen sich beim Aufladen ein Lichtbogen aufbaut.
    Level 1 Kupfer, 2 mehr Pfosten, 3 Silber mit Stromring, 4 Gold mit violetter Aura."""
    cs, sn = math.cos(angle), math.sin(angle)

    def P(a, s=0.0):
        """Punkt im Turm-Koordinatensystem: a = nach vorn, s = zur Seite."""
        return (x + cs * a - sn * s, y + sn * a + cs * s)

    def circ(col, p, r, w=0):
        pygame.draw.circle(screen, col, (int(p[0]), int(p[1])), max(1, int(r)), w)

    def hexagon(r):
        return [(x + math.cos(k * math.pi / 3 + math.pi / 6) * r, y + math.sin(k * math.pi / 3 + math.pi / 6) * r)
                for k in range(6)]

    pulse = 0.5 + 0.5 * math.sin(tick * 7)
    glow = {1: (150, 120, 255), 2: (130, 150, 255), 3: (110, 205, 255), 4: (225, 170, 255)}[level]
    glow_d = tuple(int(c * 0.45) for c in glow)
    copper = {1: (196, 120, 66), 2: (210, 132, 72), 3: (190, 202, 220), 4: (245, 205, 100)}[level]
    copper_d = tuple(int(c * 0.55) for c in copper)
    plate_d, plate_l = {1: ((84, 88, 106), (120, 124, 142)), 2: ((78, 84, 108), (116, 122, 148)),
                        3: ((64, 68, 96), (100, 106, 140)), 4: ((42, 36, 70), (76, 68, 112))}[level]

    if level >= 4:
        draw_aura(screen, x, y, (170, 120, 255), tick, radius=28)

    # --- Sechseckige Platte
    pygame.draw.polygon(screen, plate_d, hexagon(19))
    pygame.draw.polygon(screen, plate_l, hexagon(15))
    pygame.draw.polygon(screen, GOLD if level >= 4 else (46, 50, 68), hexagon(19), 3 if level >= 4 else 2)

    # --- kreisender Runenring
    for k in range(8):
        a = k * math.tau / 8 + tick * 0.9
        lit = (k + int(tick * 4)) % 3 == 0
        circ(glow if lit else glow_d, (x + math.cos(a) * 12, y + math.sin(a) * 12), 1.6)

    # --- Pfosten rund um die Spule, dazwischen springen Funken
    n = {1: 3, 2: 4, 3: 5, 4: 6}[level]
    posts = [(x + math.cos(i * math.tau / n + tick * 0.25) * 15, y + math.sin(i * math.tau / n + tick * 0.25) * 15)
             for i in range(n)]
    if level >= 2:
        for i in range(n):
            if random.random() < 0.35 + 0.1 * level:
                zap(screen, posts[i], posts[(i + 1) % n], glow, 1, 3, 3)
    for p in posts:
        circ((70, 74, 96), p, 3.8)
        circ(copper, p, 2.6)
        circ(glow, p, 1.2 + pulse * 0.7)

    # --- Elektroden-Gabel zum Ziel
    tips = []
    for sd in (-1, 1):
        base, tip = P(6, sd * 3), P(19 + level * 0.5, sd * 6.5)
        pygame.draw.line(screen, (70, 74, 96), base, tip, 5)
        pygame.draw.line(screen, copper, base, tip, 3)
        circ(copper_d, tip, 3)
        circ(glow, tip, 2 + recoil * 2)
        tips.append(tip)
    if pull > 0.25 or recoil > 0.2:                           # Lichtbogen zwischen den Spitzen
        zap(screen, tips[0], tips[1], (238, 234, 255), 2 if recoil > 0.2 else 1, 3.5, 4)
        if random.random() < 0.6:
            zap(screen, tips[0], tips[1], glow, 1, 5, 4)

    # --- Spule aus Ringen
    circ(copper_d, (x, y), 10)
    circ(copper, (x, y), 10, 2)
    circ(copper, (x, y), 7, 2)
    circ((50, 40, 56), (x, y), 5)

    # --- Stromring um die Spule (ab Level 3)
    if level >= 3:
        for k in range(7):
            a = -tick * 3 + k * 0.32
            circ((235, 240, 255) if k > 4 else glow, (x + math.cos(a) * 9, y + math.sin(a) * 9), 1 + k * 0.15)

    # --- leuchtender Kern
    orb = 3 + level * 0.4 + pulse * 1.0 + pull * 1.5 + recoil * 3
    circ(glow_d, (x, y), orb + 3)
    circ(glow, (x, y), orb)
    circ((245, 240, 255), (x, y), max(1, orb * 0.5))

    # --- zuckende Funken aus dem Kern
    for i in range(1 + level // 2):
        a = angle + random.uniform(-1.2, 1.2) + i * 2.1
        l1, l2 = random.uniform(7, 11), random.uniform(12, 18)
        mid = (x + math.cos(a + 0.4) * l1, y + math.sin(a + 0.4) * l1)
        end = (x + math.cos(a) * l2, y + math.sin(a) * l2)
        pygame.draw.lines(screen, (235, 230, 255), False, [(x, y), mid, end], 1)

    # --- Entladung direkt nach dem Schuss
    if recoil > 0.55:
        f = (recoil - 0.55) / 0.45
        circ((230, 220, 255), P(21), 2 + 5 * f)
        circ((255, 255, 255), P(20), 1 + 2 * f)


TOWER_AA = 2        # Glättung der Türme (Supersampling): 1 = aus, 2 = glatt, 3 = noch glatter (aber langsamer)


class _SS:
    """Zeichenfläche mit höherer Auflösung: Türme werden groß gezeichnet und danach glatt verkleinert."""
    HALF = 50

    def __init__(self, cx, cy):
        self.S = TOWER_AA
        self.ox, self.oy = cx - self.HALF, cy - self.HALF
        n = self.HALF * 2 * self.S
        self.surf = pygame.Surface((n, n), pygame.SRCALPHA)

    def pt(self, p):
        return (round((p[0] - self.ox) * self.S), round((p[1] - self.oy) * self.S))

    def blit(self, src, dest):
        w, h = src.get_size()
        big = pygame.transform.smoothscale(src, (w * self.S, h * self.S))
        self.surf.blit(big, ((dest[0] - self.ox) * self.S, (dest[1] - self.oy) * self.S))


class _AADraw:
    """Ersatz für pygame.draw, solange ein Turm gezeichnet wird: rechnet alle Maße auf die hohe Auflösung um.
    Normale Flächen (z. B. die kleine Aura-Fläche) werden unverändert weitergereicht."""

    def __init__(self, real):
        self.real = real

    @staticmethod
    def _w(ss, w):
        return 0 if w <= 0 else max(1, round(w * ss.S))

    def circle(self, ss, col, center, radius, width=0, *a, **k):
        if not isinstance(ss, _SS):
            return self.real.circle(ss, col, center, radius, width, *a, **k)
        return self.real.circle(ss.surf, col, ss.pt(center), max(1, round(radius * ss.S)), self._w(ss, width))

    def line(self, ss, col, a, b, width=1):
        if not isinstance(ss, _SS):
            return self.real.line(ss, col, a, b, width)
        return self.real.line(ss.surf, col, ss.pt(a), ss.pt(b), self._w(ss, width) or 1)

    def lines(self, ss, col, closed, pts, width=1):
        if not isinstance(ss, _SS):
            return self.real.lines(ss, col, closed, pts, width)
        return self.real.lines(ss.surf, col, closed, [ss.pt(p) for p in pts], self._w(ss, width) or 1)

    def polygon(self, ss, col, pts, width=0):
        if not isinstance(ss, _SS):
            return self.real.polygon(ss, col, pts, width)
        return self.real.polygon(ss.surf, col, [ss.pt(p) for p in pts], self._w(ss, width))

    def __getattr__(self, name):
        return getattr(self.real, name)


def draw_tower(screen, ttype, pos, angle=0.0, pull=0.0, level=1, recoil=0.0, skills=()):
    """Zeichnet einen Turm (auch für Menü-Icons, Tooltips und Vorschau genutzt)."""
    x, y = int(pos[0]), int(pos[1])
    tick = pygame.time.get_ticks() / 1000
    style = ttype["style"]

    def paint(target):
        if style == "cannon":
            draw_cannon(target, x, y, angle, level, recoil, tick, skills)
        elif style == "frost":
            draw_frost(target, x, y, angle, level, recoil, tick)
        elif style == "tesla":
            draw_tesla(target, x, y, angle, level, recoil, tick, pull)
        else:
            draw_archer(target, x, y, angle, pull, level, tick, skills)

    if TOWER_AA <= 1:
        paint(screen)
        return
    ss = _SS(x, y)
    real = pygame.draw
    pygame.draw = _AADraw(real)               # alle Zeichenaufrufe des Turms laufen jetzt in hoher Auflösung
    try:
        paint(ss)
    finally:
        pygame.draw = real
    screen.blit(pygame.transform.smoothscale(ss.surf, (_SS.HALF * 2, _SS.HALF * 2)), (x - _SS.HALF, y - _SS.HALF))


# ---------------------------------------------------------------- Spielobjekte
_SHADOWS = {}
_FIELDS = {}


def get_shadow(r):
    """Weicher Schatten unter einem Gegner (wird pro Radius zwischengespeichert)."""
    if r not in _SHADOWS:
        s = pygame.Surface((r * 2 + 6, r + 6), pygame.SRCALPHA)
        pygame.draw.ellipse(s, (0, 0, 0, 70), s.get_rect())
        _SHADOWS[r] = s
    return _SHADOWS[r]


def draw_eyes(screen, x, y, angle, r):
    """Zwei Augen, die in Laufrichtung schauen."""
    c, s = math.cos(angle), math.sin(angle)
    for side in (-1, 1):
        ex = x + c * r * 0.35 - s * r * 0.38 * side
        ey = y + s * r * 0.35 + c * r * 0.38 * side
        pygame.draw.circle(screen, WHITE, (int(ex), int(ey)), max(2, int(r * 0.28)))
        pygame.draw.circle(screen, BLACK, (int(ex + c * r * 0.1), int(ey + s * r * 0.1)), max(1, int(r * 0.14)))


def draw_heal_field(screen, e, tick):
    """Grünes Heilfeld um einen Heiler (liegt unter den Gegnern)."""
    R = int(e.heal_radius)
    if R not in _FIELDS:
        s = pygame.Surface((R * 2 + 4, R * 2 + 4), pygame.SRCALPHA)
        pygame.draw.circle(s, (90, 220, 130, 28), (R + 2, R + 2), R)
        pygame.draw.circle(s, (130, 240, 160, 110), (R + 2, R + 2), R, 2)
        _FIELDS[R] = s
    screen.blit(_FIELDS[R], (int(e.x) - R - 2, int(e.y) - R - 2))
    t = (tick * 0.7 + e.x * 0.002) % 1.0                  # sich ausbreitende Heilwelle
    pygame.draw.circle(screen, (150, 245, 175), (int(e.x), int(e.y)), int(R * t) + 4, 1)


class Enemy:
    def __init__(self, kind, wave, pos=None, target=1, path=None):
        t = ENEMY_TYPES[kind]
        self.kind = kind
        self.path = path if path is not None else PATHS[0]       # Der Weg (Eingang), dem dieser Gegner folgt
        self.x, self.y = pos if pos else self.path[0]
        self.target = target
        self.max_hp = float(t["hp"]) * (MAP_BOSS_F if kind in BOSS_KINDS else 1.0)
        self.hp = self.max_hp
        self.speed = min(68 + wave * 2.0, 120) * t["speed_mult"] * MAP_SPEED_F
        self.color = t["color"]
        self.radius = t["radius"]
        self.reward = int(t["reward"] * (1 + wave * 0.01))
        self.leak = t["leak"]
        self.armor = t["armor"] + wave * t["armor_wave"]
        self.angle = 0.0
        self.enraged = False            # Boss: unter 50 % Leben schneller
        self.summon_timer = 6.0         # Boss: ruft regelmäßig Helfer
        self.summons = 0                # Boss: wie oft er schon Helfer gerufen hat
        self.reached_end = False
        self.slow_timer = 0.0           # Frost: so lange noch verlangsamt
        self.slow_amount = 0.0          # Frost: um wie viel (0.4 = 40 % langsamer)
        self.heal_radius = 85           # Heiler: Reichweite der Heilung
        self.max_shield = self.max_hp * 0.6 if kind == "shield" else 0.0   # Schildträger: Energieschild
        self.shield = self.max_shield
        self.shield_delay = 0.0         # Schild lädt erst nach dieser Pause wieder auf
        self.blink_timer = random.uniform(2.5, 3.5)    # Phasenläufer: Zeit bis zum nächsten Sprung
        self.afterimage = None          # Phasenläufer: [x, y, Restzeit] der Stelle, von der er gesprungen ist
        self.stun_timer = 0.0           # Schockpfeil: so lange noch gelähmt
        self.burn_timer = 0.0           # Feuerkugel: so lange brennt der Gegner noch
        self.burn_dps = 0.0
        self.burn_src = None            # Turm, dem der Brandschaden angerechnet wird
        self.risen = False              # vom Totenbeschwörer erweckt (kann nicht noch einmal erweckt werden)
        self.revives = 0                # Totenbeschwörer: so viele hat er schon erweckt
        self.revive_cd = 0.0
        self.jam_radius = 130           # Störsender: Reichweite der Störwellen

    @property
    def pos(self):
        return (self.x, self.y)

    @property
    def progress(self):
        """Je größer, desto näher am Ziel (negative Restlänge des Wegs) - gilt für alle Eingänge gleich."""
        i = min(self.target, len(self.path) - 1)
        return -(dist(self.pos, self.path[i]) + path_remaining(self.path)[i])

    def take_damage(self, dmg):
        """Zieht Schaden ab (zuerst vom Schild). Gibt den wirklich angerichteten Schaden zurück."""
        dealt = min(dmg, max(self.hp, 0) + self.shield)
        if self.max_shield > 0:
            self.shield_delay = 3.0
            if self.shield > 0:
                absorbed = min(self.shield, dmg)
                self.shield -= absorbed
                dmg -= absorbed
        self.hp -= dmg
        return dealt

    def stun(self, seconds, force=False):
        """Gegner bleibt stehen. Bosse und Geister sind immun - außer beim Boss-Schocker (force).
        Gibt zurück, ob die Lähmung gewirkt hat."""
        if (self.kind in BOSS_KINDS or self.kind == "ghost") and not force:
            return False
        self.stun_timer = max(self.stun_timer, seconds)
        return True

    def ignite(self, total, src, seconds=5.0):
        """Feuerkugel: Gegner brennt und nimmt über 'seconds' insgesamt 'total' Schaden (ignoriert Rüstung)."""
        dps = total / seconds
        if self.burn_timer <= 0 or dps >= self.burn_dps:
            self.burn_dps = dps
            self.burn_src = src
        self.burn_timer = seconds

    def speed_now(self):
        """Aktuelle Laufgeschwindigkeit (für den Vorhalt der Pfeile)."""
        if self.stun_timer > 0:
            return 0.0
        rage = 1.0 + 0.9 * (1.0 - max(self.hp, 0) / self.max_hp) if self.kind == "berserker" else 1.0
        return self.speed * rage * (1.0 - self.slow_amount if self.slow_timer > 0 else 1.0)

    def apply_slow(self, amount, seconds):
        """Frost-Treffer: Gegner wird langsamer (Boss nur halb so stark, Geister gar nicht)."""
        if self.kind == "ghost":
            return
        if self.kind in BOSS_KINDS:
            amount *= 0.5
        if self.slow_timer > 0:
            amount = max(amount, self.slow_amount)
        self.slow_amount = amount
        self.slow_timer = max(self.slow_timer, seconds)

    def update(self, dt):
        if self.kind in BOSS_KINDS and not self.enraged and self.hp < self.max_hp * 0.5:
            self.enraged = True
            self.speed *= 1.4
        if self.slow_timer > 0:
            self.slow_timer -= dt
        if self.stun_timer > 0:
            self.stun_timer -= dt
        if self.revive_cd > 0:
            self.revive_cd -= dt
        if self.burn_timer > 0:
            self.burn_timer -= dt
            dealt = self.take_damage(self.burn_dps * dt)
            if self.burn_src is not None:
                self.burn_src.damage_dealt += dealt
        factor = 1.0 - self.slow_amount if self.slow_timer > 0 else 1.0
        if self.stun_timer > 0:
            factor = 0.0
        if self.kind == "berserker":                             # Berserker: Wut macht schneller
            factor *= 1.0 + 0.9 * (1.0 - max(self.hp, 0) / self.max_hp)
        if self.max_shield > 0:                                  # Schildträger: Schild lädt sich wieder auf
            if self.shield_delay > 0:
                self.shield_delay -= dt
            elif self.shield < self.max_shield:
                self.shield = min(self.max_shield, self.shield + self.max_shield * 0.2 * dt)
        if self.afterimage:
            self.afterimage[2] -= dt
        if self.kind == "phaser":                                # Phasenläufer: springt den Weg entlang
            self.blink_timer -= dt * factor
            if self.blink_timer <= 0:
                self.blink_timer = random.uniform(3.0, 4.0)
                self.afterimage = [self.x, self.y, 0.4]
                self.advance(110)
        self.advance(self.speed * factor * dt)

    def advance(self, move):
        """Läuft move Pixel den Weg entlang."""
        path = self.path
        while move > 0 and self.target < len(path):
            tx, ty = path[self.target]
            d = dist(self.pos, (tx, ty))
            if d > 0:
                self.angle = math.atan2(ty - self.y, tx - self.x)
            if d <= move:
                self.x, self.y = tx, ty
                self.target += 1
                move -= d
            else:
                self.x += (tx - self.x) / d * move
                self.y += (ty - self.y) / d * move
                move = 0
        if self.target >= len(path):
            self.reached_end = True

    def draw(self, screen, tick, bar=True):
        r = self.radius
        x, y = int(self.x), int(self.y)
        sh = get_shadow(r)
        screen.blit(sh, (x - sh.get_width() // 2, y + int(r * 0.55)))
        c, s = math.cos(self.angle), math.sin(self.angle)

        def P(a, sd=0.0):
            return (self.x + c * a - s * sd, self.y + s * a + c * sd)

        if self.kind == "normal":
            pygame.draw.circle(screen, self.color, (x, y), r)
            pygame.draw.circle(screen, (235, 115, 115), (int(x - r * 0.35), int(y - r * 0.4)), int(r * 0.3))
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)
            draw_eyes(screen, self.x, self.y, self.angle, r)

        elif self.kind == "fast":
            for off in (-4, 0, 4):                                   # Tempo-Streifen
                pygame.draw.line(screen, (255, 205, 130), P(-r - 1, off), P(-r - 9 - abs(off), off), 2)
            pygame.draw.circle(screen, self.color, (x, y), r)
            pygame.draw.circle(screen, (255, 200, 110), (int(x - r * 0.3), int(y - r * 0.4)), int(r * 0.3))
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)
            draw_eyes(screen, self.x, self.y, self.angle, r)

        elif self.kind == "tank":                                    # gepanzerter Panzer
            pygame.draw.circle(screen, (70, 76, 92), (x, y), r)
            pygame.draw.circle(screen, (126, 134, 152), (x, y), r - 3)
            pygame.draw.circle(screen, (150, 158, 176), (int(x - 3), int(y - 4)), r - 8)
            for k in range(8):                                       # Nieten
                a = self.angle + k * math.pi / 4
                pygame.draw.circle(screen, (60, 64, 78), (int(x + math.cos(a) * (r - 3)), int(y + math.sin(a) * (r - 3))), 2)
            visor = [P(r * 0.15, -6), P(r * 0.78, -5), P(r * 0.78, 5), P(r * 0.15, 6)]
            pygame.draw.polygon(screen, (28, 28, 38), visor)
            pygame.draw.line(screen, (255, 80, 55), P(r * 0.3, 0), P(r * 0.68, 0), 3)
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)

        elif self.kind == "healer":                                  # Heiler mit weißem Kreuz
            pulse = 0.5 + 0.5 * math.sin(tick * 4 + self.x * 0.05)
            pygame.draw.circle(screen, (150, 245, 175), (x, y), r + 2 + int(2 * pulse), 1)
            pygame.draw.circle(screen, (60, 150, 90), (x, y), r)
            pygame.draw.circle(screen, (88, 196, 120), (x, y), r - 2)
            pygame.draw.circle(screen, (150, 235, 170), (int(x - r * 0.35), int(y - r * 0.4)), int(r * 0.3))
            pygame.draw.rect(screen, WHITE, (x - 2, y - 7, 4, 14), border_radius=1)     # Kreuz
            pygame.draw.rect(screen, WHITE, (x - 7, y - 2, 14, 4), border_radius=1)
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)

        elif self.kind == "splitter":                                # Teiler: Kugel mit Riss und Mini-Kugeln
            for sd in (-1, 1):
                p = P(-r * 0.15, sd * r * 0.9)
                pygame.draw.circle(screen, (170, 130, 40), (int(p[0]), int(p[1])), int(r * 0.5))
                pygame.draw.circle(screen, BLACK, (int(p[0]), int(p[1])), int(r * 0.5), 1)
            pygame.draw.circle(screen, self.color, (x, y), r)
            pygame.draw.circle(screen, (250, 222, 130), (int(x - r * 0.35), int(y - r * 0.4)), int(r * 0.3))
            crack = [P(r * 0.25, -r * 0.9), P(-r * 0.15, -r * 0.3), P(r * 0.15, r * 0.2), P(-r * 0.1, r * 0.9)]
            pygame.draw.lines(screen, (120, 80, 20), False, crack, 2)
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)
            draw_eyes(screen, self.x, self.y, self.angle, r * 0.9)

        elif self.kind == "ghost":                                   # Geist: durchscheinend mit Schweif
            size = r * 2 + 28
            half = size // 2
            g = pygame.Surface((size, size), pygame.SRCALPHA)
            wob = math.sin(tick * 6 + self.x * 0.05) * 1.5
            for i, alpha in enumerate((110, 80, 50), start=1):
                tx = half - c * r * 0.75 * i - s * wob * i * 0.3
                ty = half - s * r * 0.75 * i + c * wob * i * 0.3
                pygame.draw.circle(g, (180, 205, 240, alpha), (int(tx), int(ty)), max(2, int(r * (1 - 0.2 * i))))
            pygame.draw.circle(g, (175, 200, 240, 175), (half, half), r)
            pygame.draw.circle(g, (235, 245, 255, 210), (int(half - r * 0.3), int(half - r * 0.35)), int(r * 0.3))
            pygame.draw.circle(g, (240, 248, 255, 230), (half, half), r, 2)
            for side in (-1, 1):
                ex = half + c * r * 0.35 - s * r * 0.38 * side
                ey = half + s * r * 0.35 + c * r * 0.38 * side
                pygame.draw.circle(g, (25, 30, 55, 240), (int(ex), int(ey)), max(2, int(r * 0.26)))
            screen.blit(g, (x - half, y - half))

        elif self.kind == "phaser":                                  # Phasenläufer: Raute mit Funkenkranz
            if self.afterimage and self.afterimage[2] > 0:           # Nachbild der Sprungstelle
                ax, ay, life = self.afterimage
                a = int(170 * life / 0.4)
                g = pygame.Surface((r * 2 + 20, r * 2 + 20), pygame.SRCALPHA)
                pygame.draw.circle(g, (235, 130, 255, a), (r + 10, r + 10), r + int(8 * (1 - life / 0.4)), 2)
                pygame.draw.circle(g, (255, 220, 255, a // 2), (r + 10, r + 10), max(2, int(r * 0.5)))
                screen.blit(g, (int(ax) - r - 10, int(ay) - r - 10))
            flick = self.blink_timer < 0.6 and int(tick * 22) % 2 == 0
            body = (255, 170, 240) if flick else self.color
            pts = [P(r * 1.15, 0), P(0, r * 0.95), P(-r * 1.0, 0), P(0, -r * 0.95)]
            pygame.draw.polygon(screen, body, pts)
            inner = [P(r * 0.7, 0), P(0, r * 0.55), P(-r * 0.55, 0), P(0, -r * 0.55)]
            pygame.draw.polygon(screen, (255, 175, 245) if not flick else WHITE, inner)
            pygame.draw.polygon(screen, BLACK, pts, 2)
            pulse = 0.5 + 0.5 * math.sin(tick * 8 + self.x * 0.1)
            pygame.draw.circle(screen, (255, 245, 255), (x, y), int(2 + 2 * pulse))
            for k in range(3):                                       # kreisende Funken
                a = tick * 5 + k * math.tau / 3
                pygame.draw.circle(screen, (245, 190, 255), (int(x + math.cos(a) * (r + 5)), int(y + math.sin(a) * (r + 5))), 2)

        elif self.kind == "berserker":                               # Berserker: wird mit sinkendem Leben wütender
            rage = 1.0 - max(self.hp, 0) / self.max_hp
            for k in range(8):                                       # Stacheln
                a = self.angle + k * math.tau / 8
                tip = (self.x + math.cos(a) * (r + 5 + 3 * rage), self.y + math.sin(a) * (r + 5 + 3 * rage))
                b1 = (self.x + math.cos(a - 0.3) * (r - 1), self.y + math.sin(a - 0.3) * (r - 1))
                b2 = (self.x + math.cos(a + 0.3) * (r - 1), self.y + math.sin(a + 0.3) * (r - 1))
                pygame.draw.polygon(screen, (90, 40, 40), [tip, b1, b2])
            pygame.draw.circle(screen, (int(150 + 90 * rage), int(55 - 20 * rage), 45), (x, y), r)
            pygame.draw.circle(screen, (235, 130, 100), (int(x - r * 0.35), int(y - r * 0.4)), int(r * 0.28))
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)
            if rage > 0.3:                                           # Wutaura
                pygame.draw.circle(screen, (255, 90, 40), (x, y), r + 3 + int(2 * math.sin(tick * 12)), 2)
            for side in (-1, 1):                                     # böse gelbe Augen
                eye = P(r * 0.45, 4.5 * side)
                pygame.draw.circle(screen, (255, 225, 80), (int(eye[0]), int(eye[1])), 3)
                pygame.draw.circle(screen, BLACK, (int(eye[0] + c), int(eye[1] + s)), 1)

        elif self.kind == "shield":                                  # Schildträger mit Energieblase
            pygame.draw.circle(screen, (46, 70, 150), (x, y), r)
            pygame.draw.circle(screen, (84, 120, 215), (x, y), r - 3)
            pygame.draw.circle(screen, (130, 165, 240), (int(x - r * 0.35), int(y - r * 0.4)), int(r * 0.28))
            em = P(r * 0.5, 0)                                       # Wappen vorn
            pygame.draw.circle(screen, (190, 195, 215), (int(em[0]), int(em[1])), int(r * 0.42))
            pygame.draw.circle(screen, (60, 66, 90), (int(em[0]), int(em[1])), int(r * 0.42), 2)
            pygame.draw.line(screen, (60, 66, 90), P(r * 0.5, -r * 0.3), P(r * 0.5, r * 0.3), 2)
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)
            R = r + 9
            if self.max_shield > 0 and self.shield > 0:
                frac = self.shield / self.max_shield
                g = pygame.Surface((R * 2 + 6, R * 2 + 6), pygame.SRCALPHA)
                cc = R + 3
                pygame.draw.circle(g, (110, 200, 255, int(30 + 40 * frac)), (cc, cc), R)
                pygame.draw.circle(g, (175, 235, 255, int(110 + 110 * frac)), (cc, cc), R, 2)
                hexa = [(cc + math.cos(k * math.pi / 3 + tick * 0.6) * R * 0.78,
                         cc + math.sin(k * math.pi / 3 + tick * 0.6) * R * 0.78) for k in range(6)]
                pygame.draw.polygon(g, (200, 240, 255, int(60 + 60 * frac)), hexa, 1)
                screen.blit(g, (x - cc, y - cc))
            elif int(tick * 6) % 2 == 0:                             # Schild unten: gestrichelter Rest
                for k in range(6):
                    a = k * math.tau / 6 + tick
                    pygame.draw.circle(screen, (110, 150, 190), (int(x + math.cos(a) * R), int(y + math.sin(a) * R)), 1)

        elif self.kind == "necro":                                   # Totenbeschwörer: Kapuze, Totenkopf, kreisende Seelen
            pulse = 0.5 + 0.5 * math.sin(tick * 3 + self.x * 0.04)
            pygame.draw.circle(screen, (90, 230, 140), (x, y), r + 6 + int(2 * pulse), 1)
            pygame.draw.circle(screen, (44, 28, 66), (x, y), r)
            pygame.draw.circle(screen, (92, 58, 136), (x, y), r - 3)
            pygame.draw.polygon(screen, (30, 18, 48), [P(r * 1.1, 0), P(0, r * 0.85), P(-r * 0.8, 0), P(0, -r * 0.85)])
            skull = P(r * 0.35, 0)
            pygame.draw.circle(screen, (226, 232, 214), (int(skull[0]), int(skull[1])), int(r * 0.42))
            for sd in (-1, 1):
                eye = P(r * 0.45, 3.5 * sd)
                pygame.draw.circle(screen, (90, 255, 150), (int(eye[0]), int(eye[1])), 2)
            for k in range(3):
                a = tick * 3 + k * math.tau / 3
                pygame.draw.circle(screen, (150, 255, 180), (int(x + math.cos(a) * (r + 9)), int(y + math.sin(a) * (r + 9))), 2)
            pygame.draw.circle(screen, BLACK, (x, y), r, 2)

        elif self.kind == "jammer":                                  # Störsender: Antenne mit Funkringen
            ph = (tick * 1.1 + self.x * 0.003) % 1.0
            pygame.draw.circle(screen, (46, 120, 140), (x, y), (self.jam_radius if bar else 0), 1)
            pygame.draw.circle(screen, (100, 220, 240), (x, y), (max(2, int(self.jam_radius * ph)) if bar else 0), 1)
            pygame.draw.polygon(screen, (40, 90, 110), [(self.x + math.cos(k * math.pi / 3) * r, self.y + math.sin(k * math.pi / 3) * r) for k in range(6)])
            pygame.draw.polygon(screen, (80, 190, 215), [(self.x + math.cos(k * math.pi / 3) * (r - 4), self.y + math.sin(k * math.pi / 3) * (r - 4)) for k in range(6)])
            pygame.draw.line(screen, (200, 240, 250), (x, y), (x, y - r - 7), 2)
            pygame.draw.circle(screen, (255, 120, 120) if int(tick * 4) % 2 == 0 else (120, 40, 40), (x, y - r - 8), 3)
            pygame.draw.circle(screen, (230, 250, 255), (x, y), 3)

        elif self.kind == "overlord":                                # Endboss: Klingenkranz, Goldkrone, glühendes Auge
            aura_col = (255, 60, 60) if self.enraged else (255, 200, 60)
            draw_aura(screen, self.x, self.y, aura_col, tick * (2 if self.enraged else 1), radius=r + 8)
            for k in range(12):
                a = k * math.tau / 12 - tick * 0.8
                tip = (self.x + math.cos(a) * (r + 14), self.y + math.sin(a) * (r + 14))
                b1 = (self.x + math.cos(a - 0.14) * (r - 2), self.y + math.sin(a - 0.14) * (r - 2))
                b2 = (self.x + math.cos(a + 0.14) * (r - 2), self.y + math.sin(a + 0.14) * (r - 2))
                pygame.draw.polygon(screen, (190, 192, 208), [tip, b1, b2])
                pygame.draw.polygon(screen, (80, 84, 100), [tip, b1, b2], 1)
            pygame.draw.circle(screen, (28, 22, 38), (x, y), r)
            pygame.draw.circle(screen, (200, 46, 60) if self.enraged else (140, 40, 150), (x, y), r - 6)
            pygame.draw.circle(screen, (20, 14, 28), (x, y), r - 14)
            pygame.draw.circle(screen, GOLD, (x, y), r, 3)
            crown = []
            for k in range(16):
                a = k * math.tau / 16 + tick * 0.5
                rr = 17 if k % 2 == 0 else 9
                crown.append((self.x + math.cos(a) * rr, self.y + math.sin(a) * rr))
            pygame.draw.polygon(screen, GOLD, crown)
            pygame.draw.polygon(screen, (140, 100, 20), crown, 1)
            pygame.draw.circle(screen, (255, 235, 130), (x, y), 7)
            pygame.draw.circle(screen, (200, 30, 40) if self.enraged else (90, 30, 140), (int(x + c * 2), int(y + s * 2)), 3)

        else:                                                        # Endboss
            aura_col = (255, 90, 40) if self.enraged else (200, 50, 200)
            draw_aura(screen, self.x, self.y, aura_col, tick * (2 if self.enraged else 1), radius=r + 10)
            for k in range(10):                                      # rotierende Stacheln
                a = k * math.tau / 10 + tick * 0.6
                tip = (self.x + math.cos(a) * (r + 10), self.y + math.sin(a) * (r + 10))
                b1 = (self.x + math.cos(a - 0.17) * (r - 3), self.y + math.sin(a - 0.17) * (r - 3))
                b2 = (self.x + math.cos(a + 0.17) * (r - 3), self.y + math.sin(a + 0.17) * (r - 3))
                pygame.draw.polygon(screen, (210, 200, 175), [tip, b1, b2])
                pygame.draw.polygon(screen, (110, 100, 85), [tip, b1, b2], 1)
            body = (170, 45, 70) if self.enraged else self.color
            pygame.draw.circle(screen, body, (x, y), r)
            pygame.draw.circle(screen, (60, 18, 80), (x, y), r, 3)
            pygame.draw.circle(screen, (150, 62, 180) if not self.enraged else (205, 80, 90), (x, y), r - 8)
            pygame.draw.circle(screen, (76, 24, 100), (x, y), 11)
            crown = []
            for k in range(10):                                      # goldene Krone
                a = k * math.tau / 10 + self.angle
                rr = 13 if k % 2 == 0 else 7
                crown.append((self.x + math.cos(a) * rr, self.y + math.sin(a) * rr))
            pygame.draw.polygon(screen, GOLD, crown)
            pygame.draw.polygon(screen, (140, 100, 20), crown, 1)
            for side in (-1, 1):                                     # glühende Augen
                e = P(r * 0.62, 9 * side)
                pygame.draw.circle(screen, (255, 235, 90), (int(e[0]), int(e[1])), 5)
                pygame.draw.circle(screen, (255, 50, 40) if self.enraged else (200, 40, 60), (int(e[0]), int(e[1])), 2)

        if self.risen:                                               # wiedererweckt: grüner Totenschimmer
            pygame.draw.circle(screen, (110, 240, 150), (x, y), r + 2, 1)
        if self.burn_timer > 0:                                      # Brennen: Flammen über dem Gegner
            for k in range(4):
                fx = x + math.sin(tick * 9 + k * 1.7) * r * 0.7
                fy = y - r * 0.3 - ((tick * 40 + k * 9) % 14)
                pygame.draw.circle(screen, (255, 150 - k * 20, 40), (int(fx), int(fy)), max(2, 4 - k // 2))
        if self.stun_timer > 0:                                      # Schock: gelbe Funken über dem Kopf
            for k in range(3):
                a = tick * 7 + k * math.tau / 3
                pygame.draw.circle(screen, (255, 235, 90), (int(x + math.cos(a) * (r + 2)), int(y - r - 4 + math.sin(a) * 4)), 3)
            pygame.draw.lines(screen, (255, 245, 150), False,
                              [(x - 5, y - r - 13), (x - 1, y - r - 9), (x - 3, y - r - 6), (x + 3, y - r - 2)], 2)

        # Frost: eisiger Ring mit kreisenden Kristallen, solange der Gegner verlangsamt ist
        if self.slow_timer > 0:
            pygame.draw.circle(screen, (170, 230, 255), (x, y), r + 3, 2)
            for k in range(3):
                a = tick * 2 + k * math.tau / 3
                pygame.draw.circle(screen, (235, 250, 255),
                                   (int(x + math.cos(a) * (r + 3)), int(y + math.sin(a) * (r + 3))), 2)

        if not bar:
            return
        # Lebensbalken (nur sichtbar, wenn der Gegner Schaden genommen hat - und beim Boss immer)
        frac = max(self.hp, 0) / self.max_hp
        sfrac = self.shield / self.max_shield if self.max_shield > 0 else 1.0
        if frac >= 1 and sfrac >= 1 and self.kind not in BOSS_KINDS:
            return
        w = {"boss": 56, "overlord": 76, "tank": 34}.get(self.kind, 28)
        top = self.y - r - (18 if self.kind in BOSS_KINDS else 11) - (6 if self.max_shield > 0 else 0)
        pygame.draw.rect(screen, (12, 14, 20), (self.x - w / 2 - 1, top - 1, w + 2, 7), border_radius=3)
        col = (90, 220, 90) if frac > 0.55 else ((235, 200, 60) if frac > 0.25 else (230, 70, 60))
        if frac > 0:
            pygame.draw.rect(screen, col, (self.x - w / 2, top, max(2, w * frac), 5), border_radius=2)
        if self.max_shield > 0:                                      # Schildleiste über der Lebensleiste
            pygame.draw.rect(screen, (12, 14, 20), (self.x - w / 2 - 1, top - 6, w + 2, 5), border_radius=2)
            if sfrac > 0:
                pygame.draw.rect(screen, (120, 205, 255), (self.x - w / 2, top - 5, max(2, w * sfrac), 3), border_radius=1)


class Bullet:
    def __init__(self, pos, target, tower, aim=None):
        self.x, self.y = pos
        self.target = target
        self.tower = tower                       # für die Schadensstatistik
        self.level = tower.level                 # bestimmt das Aussehen des Geschosses
        self.damage = tower.damage
        self.splash = tower.splash
        self.slow = tower.slow                   # Frost: Verlangsamung
        self.slow_time = tower.slow_time
        self.speed = tower.type["bullet_speed"]
        self.style = tower.type["bullet_style"]
        self.color = tower.type["bullet_color"]
        self.size = tower.type["bullet_size"]
        self.angle = aim if aim is not None else math.atan2(target.y - self.y, target.x - self.x)
        self.alive = True
        # Schütze und Kanone: Geschosse fliegen gerade (nur der Lenkpfeil steuert) und tragen die Fähigkeiten
        style = tower.type["style"]
        self.arrow = style == "archer"
        self.cball = style == "cannon"
        self.sk = frozenset(tower.skills) if (self.arrow or self.cball) else frozenset()
        self.armed = tower.shock_cd <= 0                         # Schock bereit? (nur dann funkelt der Pfeil)
        if self.arrow:
            self.max_hits = 2 if "pierce" in self.sk else 1
        else:
            self.max_hits = 4 if "pierce2" in self.sk else (2 if "pierce1" in self.sk else 1)
        self.hit_ids = set()
        self.age = 0.0

    def hit(self, enemy, mult=1.0):
        # Rüstung zieht Schaden ab, aber mindestens 30 % des Schadens kommen immer durch
        base = self.damage * mult
        if self.cball and enemy.armor >= 1:                      # Kanone: Rüstungsbrecher (+25 % gegen Gepanzerte)
            base *= 1.25
        dmg = max(base - enemy.armor, base * 0.2)
        self.tower.damage_dealt += enemy.take_damage(dmg)
        if self.slow > 0:
            enemy.apply_slow(self.slow, self.slow_time)

    def arrow_hit(self, e, enemies, effects):
        """Treffer eines Pfeils bzw. einer Kanonenkugel (Schock, Explosion, Feuer)."""
        if self.cball:                                           # Kugel explodiert beim Aufprall
            fire = "fire" in self.sk
            for o in enemies:
                if o.hp > 0 and dist(o.pos, e.pos) <= self.splash:
                    self.hit(o)
                    if fire:
                        o.ignite(self.damage * 1.2, self.tower)
            effects.append([e.pos, self.splash, 0.25, (255, 120, 40) if fire else ORANGE])
            return
        self.hit(e)
        if "shock" in self.sk and self.tower.shock_cd <= 0 and e.stun(1.0):      # Schock mit Abklingzeit
            self.tower.shock_cd = 2.5
        if "explode" in self.sk:
            for o in enemies:
                if o is not e and o.hp > 0 and dist(o.pos, e.pos) <= 48:
                    self.hit(o, 0.6)
            effects.append([e.pos, 48, 0.25, ORANGE])

    def update_arrow(self, dt, enemies, effects):
        """Gerader Flug bis zum Treffer (oder bis zum Kartenrand). Lenkpfeile steuern auf ein Ziel zu,
        Durchschlag lässt das Geschoss mehrere Gegner treffen."""
        pos = (self.x, self.y)
        self.age += dt
        if "homing" in self.sk:
            t = self.target
            if t is None or t.hp <= 0 or id(t) in self.hit_ids:
                cands = [e for e in enemies if e.hp > 0 and id(e) not in self.hit_ids and dist(e.pos, pos) <= 190]
                t = min(cands, key=lambda e: dist(e.pos, pos)) if cands else None
                self.target = t
            if t is not None:
                want = math.atan2(t.y - self.y, t.x - self.x)
                diff = (want - self.angle + math.pi) % math.tau - math.pi
                lim = 14.0 * dt                                   # enge Kurven, damit der Pfeil nicht um das Ziel kreist
                self.angle += max(-lim, min(lim, diff))
        step = self.speed * dt
        n = int(step // 8) + 1                                    # kleine Teilschritte: kein Durchtunneln
        reach = 6 if self.cball else 3
        for _ in range(n):
            self.x += math.cos(self.angle) * step / n
            self.y += math.sin(self.angle) * step / n
            for e in enemies:
                if e.hp > 0 and id(e) not in self.hit_ids and dist((self.x, self.y), e.pos) <= e.radius + reach:
                    self.hit_ids.add(id(e))
                    self.arrow_hit(e, enemies, effects)
                    if len(self.hit_ids) >= self.max_hits:
                        self.alive = False
                        return
                    break
        if not (-80 < self.x < WIDTH + 80 and -80 < self.y < HEIGHT + 80) or self.age > 8.0:
            self.alive = False       # nur am Kartenrand (8 s sind nur eine Sicherung gegen endloses Kreisen)

    def update(self, dt, enemies, effects):
        if self.arrow or self.cball:
            return self.update_arrow(dt, enemies, effects)
        if self.target.hp <= 0:
            self.alive = False
            return
        dx, dy = self.target.x - self.x, self.target.y - self.y
        d = math.hypot(dx, dy)
        step = self.speed * dt
        if d <= step:
            if self.splash:
                impact = self.target.pos
                for e in enemies:
                    if dist(e.pos, impact) <= self.splash:
                        self.hit(e)
                effects.append([impact, self.splash, 0.25, ICE if self.style == "orb" else ORANGE])
            else:
                self.hit(self.target)
            self.alive = False
        else:
            self.angle = math.atan2(dy, dx)
            self.x += dx / d * step
            self.y += dy / d * step

    def draw_ball_fx(self, screen, c, s, size):
        """Zusätzliche Optik der Kanonenkugeln je nach Fähigkeit."""
        sk = self.sk
        x, y = int(self.x), int(self.y)
        if "heavy" in sk:                                        # dunkle, größere Eisenkugel
            pygame.draw.circle(screen, (58, 62, 76), (x, y), size + 2)
            pygame.draw.circle(screen, (150, 156, 172), (x - 2, y - 2), 2)
            pygame.draw.circle(screen, BLACK, (x, y), size + 2, 1)
        if "tnt" in sk:                                          # rotes TNT mit brennender Lunte
            pygame.draw.circle(screen, (205, 50, 45), (x, y), size + 1)
            pygame.draw.line(screen, (240, 220, 140), (x - c * (size + 1), y - s * (size + 1)),
                             (x - c * (size + 5), y - s * (size + 5)), 2)
            pygame.draw.circle(screen, (255, 230, 90), (int(x - c * (size + 6)), int(y - s * (size + 6))), 2)
        if "fire" in sk:                                         # Flammenschweif
            for i in range(1, 6):
                pygame.draw.circle(screen, (255, 210 - i * 28, 40),
                                   (int(x - c * i * 5 + random.uniform(-1.5, 1.5)), int(y - s * i * 5 + random.uniform(-1.5, 1.5))),
                                   max(2, size - i + 1))
        if "pierce1" in sk or "pierce2" in sk:                   # Metallspitze (II = länger)
            ext = size + (9 if "pierce2" in sk else 6)
            pygame.draw.polygon(screen, (225, 232, 245), [(x + c * ext, y + s * ext),
                                                          (x + c * size * 0.5 - s * 3, y + s * size * 0.5 + c * 3),
                                                          (x + c * size * 0.5 + s * 3, y + s * size * 0.5 - c * 3)])

    def draw_arrow_fx(self, screen, c, s):
        """Zusätzliche Optik der Pfeile je nach Fähigkeit."""
        sk = self.sk
        x, y = self.x, self.y
        hx, hy = x + c * 14, y + s * 14
        if "pierce" in sk:                                    # lange Nadelspitze
            pygame.draw.polygon(screen, (230, 238, 252), [(hx + c * 9, hy + s * 9), (hx - s * 2, hy + c * 2), (hx + s * 2, hy - c * 2)])
        if "homing" in sk:                                    # grüner Leuchtschweif
            for i in range(1, 5):
                pygame.draw.circle(screen, (90, 235, 170), (int(x - c * i * 5), int(y - s * i * 5)), max(1, 4 - i))
            pygame.draw.circle(screen, (170, 255, 215), (int(hx), int(hy)), 3, 1)
        if "explode" in sk:                                   # glühender Sprengkopf mit Funkenschweif
            pygame.draw.circle(screen, (255, 110, 40), (int(hx), int(hy)), 5)
            pygame.draw.circle(screen, (255, 225, 130), (int(hx), int(hy)), 2)
            for i in range(1, 4):
                pygame.draw.circle(screen, (255, 160 - i * 25, 40), (int(x - c * i * 4), int(y - s * i * 4)), 3)
        if "shock" in sk and self.armed:  # elektrische Funken
            for _ in range(2):
                a = random.uniform(0, math.tau)
                pygame.draw.line(screen, (255, 240, 120), (hx, hy), (hx + math.cos(a) * 7, hy + math.sin(a) * 7), 1)

    def draw(self, screen):
        c, s = math.cos(self.angle), math.sin(self.angle)
        lvl = self.level
        if self.style == "arrow":
            nx, ny = -s, c
            tail = (self.x - c * 12, self.y - s * 12)
            # Schweif: ab Level 3 magisch blau, Level 4 Feuer
            if lvl >= 3:
                cols = [(90, 170, 240), (70, 130, 210), (50, 100, 170)] if lvl == 3 else \
                       [(255, 200, 80), (255, 150, 50), (230, 100, 40), (190, 60, 30), (140, 40, 30)]
                for i, col in enumerate(cols, start=1):
                    pygame.draw.circle(screen, col, (int(tail[0] - c * i * 4), int(tail[1] - s * i * 4)),
                                       max(1, 3 - i // 2))
            shaft = (150, 110, 70) if lvl < 3 else ((205, 215, 235) if lvl == 3 else (255, 215, 130))
            head_col = {1: (205, 205, 215), 2: (235, 235, 245), 3: (120, 205, 255), 4: (255, 150, 50)}[lvl]
            fletch = RED if lvl < 3 else ((120, 205, 255) if lvl == 3 else (255, 200, 60))
            pygame.draw.line(screen, shaft, tail, (self.x + c * 8, self.y + s * 8), 2)
            hl = 14 + (2 if lvl >= 3 else 0)
            head = [(self.x + c * hl, self.y + s * hl),
                    (self.x + c * 7 + nx * 3, self.y + s * 7 + ny * 3),
                    (self.x + c * 7 - nx * 3, self.y + s * 7 - ny * 3)]
            pygame.draw.polygon(screen, head_col, head)
            for side in (-1, 1):
                end = (tail[0] - c * 2 + nx * 3 * side, tail[1] - s * 2 + ny * 3 * side)
                pygame.draw.line(screen, fletch, (tail[0] + c * 3, tail[1] + s * 3), end, 1)
            if self.sk:
                self.draw_arrow_fx(screen, c, s)
        elif self.style == "orb":                          # Frostkugel mit eisigem Schweif
            size = int(self.size + (lvl - 1) * 0.6)
            for i, col in enumerate([(150, 210, 245), (115, 185, 232), (85, 155, 215)], start=1):
                pygame.draw.circle(screen, col, (int(self.x - c * i * 5), int(self.y - s * i * 5)), max(1, size - i))
            pygame.draw.circle(screen, (120, 200, 250), (int(self.x), int(self.y)), size)
            pygame.draw.circle(screen, (205, 240, 255), (int(self.x), int(self.y)), max(2, size - 2))
            pygame.draw.circle(screen, WHITE, (int(self.x - 1), int(self.y - 1)), 1)
            if lvl >= 3:
                pygame.draw.circle(screen, (225, 246, 255), (int(self.x), int(self.y)), size + 2, 1)
            if lvl >= 4:                                   # funkelnde Eiskristall-Spitzen
                for a in (0, math.pi / 2):
                    pygame.draw.line(screen, WHITE, (self.x + math.cos(a) * (size + 5), self.y + math.sin(a) * (size + 5)),
                                     (self.x - math.cos(a) * (size + 5), self.y - math.sin(a) * (size + 5)), 1)
        else:
            size = int(self.size + (lvl - 1) * 0.7)
            if lvl >= 4:                                   # Feuerball mit Schweif
                for i, col in enumerate([(255, 200, 80), (240, 140, 50), (200, 80, 35), (150, 50, 30)], start=1):
                    pygame.draw.circle(screen, col, (int(self.x - c * i * 5), int(self.y - s * i * 5)),
                                       max(2, size - i))
                pygame.draw.circle(screen, (255, 140, 40), (int(self.x), int(self.y)), size)
                pygame.draw.circle(screen, (255, 235, 150), (int(self.x), int(self.y)), max(2, size - 4))
            else:
                col = {1: BLACK, 2: (40, 40, 55), 3: (70, 30, 30)}[lvl]
                pygame.draw.circle(screen, col, (int(self.x), int(self.y)), size)
                pygame.draw.circle(screen, (150, 150, 165), (int(self.x - 2), int(self.y - 2)), 2)
                if lvl == 3:
                    pygame.draw.circle(screen, (230, 90, 60), (int(self.x), int(self.y)), size, 1)
            if self.sk:
                self.draw_ball_fx(screen, c, s, size)


class Tower:
    def __init__(self, ttype, pos):
        self.type = ttype
        self.pos = pos
        self.level = 1
        self.invested = ttype["cost"]
        self.damage_dealt = 0
        self.charge = 0.0               # 0..1: wie weit der Bogen gespannt ist / Nachladefortschritt
        self.recoil = 0.0               # Rückstoß der Kanone nach dem Schuss
        self.mode = "first"             # Zielart: first / last / strong / weak
        self.skills = set()             # gekaufte Fähigkeiten (Schütze / Kanone)
        self.burst_left = 0             # Kanone: so viele Kugeln der Salve kommen noch
        self.burst_timer = 0.0
        self.burst_idx = 0
        self.boss_cd = 0.0              # Boss-Schocker: Abklingzeit
        self.shock_cd = 0.0             # Schockpfeil: Abklingzeit (2,5 s)
        self.jammed = False             # vom Störsender gebremst?
        self.angle = -math.pi / 2

    # aktuelle Werte (hängen vom Level ab)
    @property
    def stats(self):
        return self.with_skills(level_stats(self.type, self.level))

    @property
    def damage(self):
        return self.stats["damage"]

    @property
    def range(self):
        return self.stats["range"]

    @property
    def cooldown(self):
        return self.stats["cooldown"]

    @property
    def splash(self):
        return self.stats["splash"]

    @property
    def slow(self):
        return self.stats["slow"]

    @property
    def slow_time(self):
        return self.stats["slow_time"]

    def next_stats(self):
        return self.with_skills(level_stats(self.type, self.level + 1)) if self.level < MAX_LEVEL else None

    @property
    def upgrade_cost(self):
        return upgrade_cost(self.type["cost"], self.level)

    @property
    def sell_value(self):
        return int(self.invested * SELL_RATIO)

    def deal(self, enemy, dmg, pierce=0.0):
        """Direkter Schaden (Blitz). pierce = Anteil der Rüstung, der ignoriert wird."""
        dmg = max(dmg - enemy.armor * (1 - pierce), dmg * 0.3)
        self.damage_dealt += enemy.take_damage(dmg)

    def fire_chain(self, origin, first, enemies, bolts):
        """Kettenblitz: springt von Gegner zu Gegner, jedes Ziel bekommt 20 % weniger Schaden."""
        stats = self.stats
        dmg = stats["damage"]
        pts = [origin, first.pos]
        hit = [first]
        self.deal(first, dmg, 0.6)
        cur = first
        for _ in range(int(stats["chain"]) - 1):
            dmg *= 0.8
            cands = [e for e in enemies if e not in hit and e.hp > 0
                     and dist(e.pos, cur.pos) <= self.type["chain_range"]]
            if not cands:
                break
            nxt = min(cands, key=lambda e: dist(e.pos, cur.pos))
            self.deal(nxt, dmg, 0.6)
            pts.append(nxt.pos)
            hit.append(nxt)
            cur = nxt
        bolts.append([pts, 0.28, self.level])

    def with_skills(self, st):
        """Rechnet die gekauften Fähigkeiten (Schütze / Kanone) in die Werte ein."""
        style = self.type["style"]
        if style not in SKILL_LISTS:
            return st
        st = dict(st)
        sk = self.skills
        if style == "archer":
            if "range" in sk:
                st["range"] *= 1.3
            if "rapid" in sk:
                st["cooldown"] /= 1.5
            st["shots"] = 3 if "triple" in sk else (2 if "double" in sk else 1)
            st["multi"] = True
        else:
            if "range" in sk:
                st["range"] *= 1.2
            if "rapid" in sk:
                st["cooldown"] /= 1.5
            if "heavy" in sk:
                st["damage"] *= 1.1
            if "tnt" in sk:
                st["splash"] *= 1.4
        return st

    @staticmethod
    def lead_angle(o, e, speed):
        """Zielwinkel mit Vorhalt, damit gerade Pfeile bewegte Gegner treffen."""
        v = e.speed_now()
        vx, vy = math.cos(e.angle) * v, math.sin(e.angle) * v
        dx, dy = e.x - o[0], e.y - o[1]
        a = vx * vx + vy * vy - speed * speed
        b = 2 * (dx * vx + dy * vy)
        c = dx * dx + dy * dy
        t = None
        if abs(a) < 1e-6:
            if abs(b) > 1e-6:
                t = -c / b
        else:
            disc = b * b - 4 * a * c
            if disc >= 0:
                sq = math.sqrt(disc)
                ts = [q for q in ((-b - sq) / (2 * a), (-b + sq) / (2 * a)) if q > 0]
                t = min(ts) if ts else None
        if t is None or t <= 0 or t > 2.5:
            t = 0
        return math.atan2(dy + vy * t, dx + vx * t)

    def fire_arrows(self, origin, ranked, bullets):
        """Schießt 1-3 Pfeile in einen natürlichen Winkel vor dem Schützen: Zusatzpfeile gehen nur auf Gegner
        innerhalb von ca. 20 Grad um die Hauptrichtung, sonst auf das Hauptziel (leicht gefächert)."""
        n = self.stats["shots"]
        speed = self.type["bullet_speed"]
        main = ranked[0]
        base = self.lead_angle(origin, main, speed)
        aims = [(main, base)]
        for e in ranked[1:]:
            if len(aims) >= n:
                break
            a = self.lead_angle(origin, e, speed)
            if abs((a - base + math.pi) % math.tau - math.pi) <= 0.35:
                aims.append((e, a))
        while len(aims) < n:
            aims.append((main, base))
        for i, (tgt, ang) in enumerate(aims):
            same = [j for j, (t2, _) in enumerate(aims) if t2 is tgt]
            off = (same.index(i) - (len(same) - 1) / 2) * 0.16 if len(same) > 1 else 0.0
            bullets.append(Bullet(origin, tgt, self, aim=ang + off))

    def cannon_fire(self, target, bullets, idx):
        """Feuert eine Kugel aus dem Rohr Nummer idx (die Rohre wechseln sich ab) - gerade und mit Vorhalt."""
        self.angle = math.atan2(target.y - self.pos[1], target.x - self.pos[0])
        cs, sn = math.cos(self.angle), math.sin(self.angle)
        barrels = cannon_barrels(self.level)
        side, _, _, ln = barrels[idx % len(barrels)]
        a = ln + 2
        o = (self.pos[0] + cs * a - sn * side, self.pos[1] + sn * a + cs * side)
        self.recoil = 1.0
        bullets.append(Bullet(o, target, self, aim=self.lead_angle(o, target, self.type["bullet_speed"])))

    def rank_targets(self, cands):
        """Sortiert die Gegner in Reichweite nach der Zielart des Turms (bestes Ziel zuerst)."""
        if self.mode == "last":
            return sorted(cands, key=lambda e: e.progress)
        if self.mode == "strong":
            return sorted(cands, key=lambda e: e.hp + e.shield, reverse=True)
        if self.mode == "weak":
            return sorted(cands, key=lambda e: e.hp + e.shield)
        return sorted(cands, key=lambda e: e.progress, reverse=True)

    def update(self, dt, enemies, bullets, bolts):
        self.recoil = max(0.0, self.recoil - dt * 6)
        if self.burst_left > 0:                                  # Kanone: weitere Kugeln der Salve nacheinander
            self.burst_timer -= dt
            if self.burst_timer <= 0:
                cands = [e for e in enemies if e.hp > 0 and dist(self.pos, e.pos) <= self.range]
                if cands:
                    self.cannon_fire(self.rank_targets(cands)[0], bullets, self.burst_idx)
                    self.burst_idx += 1
                    self.burst_left -= 1
                    self.burst_timer = 0.16 / (1.5 if "rapid" in self.skills else 1.0)
                else:
                    self.burst_left = 0
        self.shock_cd = max(0.0, self.shock_cd - dt)
        if "bossshock" in self.skills:                           # Boss-Schocker: alle 15 s, betäubt einen Boss 5 s
            self.boss_cd = max(0.0, self.boss_cd - dt)
            if self.boss_cd <= 0:
                for e in enemies:
                    if e.kind in BOSS_KINDS and e.hp > 0 and dist(self.pos, e.pos) <= self.range:
                        e.stun(5.0, True)
                        bolts.append([[self.pos, e.pos], 0.5, self.level])
                        self.boss_cd = 15.0
                        break
        rng = self.range
        in_range = [e for e in enemies if dist(self.pos, e.pos) <= rng]
        if not in_range:
            self.charge = max(0.0, self.charge - dt * 3)     # Bogen entspannt sich
            return
        ranked = self.rank_targets(in_range)
        target = ranked[0]
        self.angle = math.atan2(target.y - self.pos[1], target.x - self.pos[0])
        self.charge += dt / self.cooldown * (0.5 if self.jammed else 1.0)
        if self.charge >= 1:
            self.charge -= 1
            self.recoil = 1.0
            m = self.type["muzzle"] + 2 * (self.level - 1)
            origin = (self.pos[0] + math.cos(self.angle) * m, self.pos[1] + math.sin(self.angle) * m)
            if self.type["style"] == "tesla":
                self.fire_chain(origin, target, enemies, bolts)
            elif self.type["style"] == "cannon":
                # Salve: erste Kugel sofort, die weiteren kurz nacheinander (siehe Anfang von update)
                self.cannon_fire(target, bullets, 0)
                self.burst_left = self.stats["shots"] - 1
                self.burst_idx = 1
                self.burst_timer = 0.16 / (1.5 if "rapid" in self.skills else 1.0)
            elif self.type["style"] == "archer":
                self.fire_arrows(origin, ranked, bullets)
            else:
                bullets.append(Bullet(origin, target, self))

    def draw(self, screen):
        draw_tower(screen, self.type, self.pos, self.angle, min(self.charge, 1.0), self.level, self.recoil,
                   self.skills if self.shock_cd <= 0 else self.skills - {"shock"})
        if self.jammed:                                          # Störsender: kreisende blaue Funken um den Turm
            for k in range(6):
                a = pygame.time.get_ticks() / 300 + k * math.tau / 6
                pygame.draw.circle(screen, (90, 210, 230),
                                   (int(self.pos[0] + math.cos(a) * 25), int(self.pos[1] + math.sin(a) * 25)), 2)
        # Level-Punkte unter dem Turm
        for i in range(self.level):
            px = self.pos[0] + (i - (self.level - 1) / 2) * 8
            pygame.draw.circle(screen, YELLOW, (int(px), int(self.pos[1] + 23)), 3)
            pygame.draw.circle(screen, BLACK, (int(px), int(self.pos[1] + 23)), 3, 1)


# ---------------------------------------------------------------- Oberfläche: Knopf-Stile
# Art: (Farbe oben, Farbe unten, Rahmenfarbe)
BTN_STYLES = {
    "normal": ((66, 74, 104), (44, 50, 74), PANEL_BORDER),
    "select": ((82, 92, 130), (56, 64, 94), YELLOW),
    "primary": ((64, 156, 88), (40, 112, 62), LIGHT_GREEN),
    "active": ((64, 156, 88), (40, 112, 62), LIGHT_GREEN),
    "danger": ((148, 68, 68), (100, 46, 46), LIGHT_RED),
    "warn": ((122, 58, 58), (86, 40, 40), PANEL_BORDER),
    "sell": ((100, 78, 62), (72, 54, 44), PANEL_BORDER),
    "disabled": ((52, 55, 68), (40, 42, 52), (70, 74, 90)),
    "locked": ((36, 38, 50), (26, 28, 38), (58, 62, 80)),
}


# ---------------------------------------------------------------- Spiel
LEVEL_UNLOCK = {2: (600, 6), 3: (1800, 14), 4: (5000, 30)}     # Stufe -> (XP, Tokens) zum Freischalten im Codex
ENDLESS_XP_FACTOR = 0.1                                       # im Endlos-Modus gibt es nur noch 10 % der XP


def skill_unlock_cost(sk):
    """(XP, Tokens) zum Freischalten einer Fähigkeit im Codex - deutlich teurer als zuvor (XP ca. 3,5-fach)."""
    return int(round((300 + sk["cost"] * 4.2) / 50.0)) * 50, max(4, int(round(sk["cost"] ** 0.6)))


# ---- Preise: XP und Tokens stehen im festen Verhältnis 60 : 1
LEVEL_UNLOCK = {2: (1800, 30), 3: (5400, 90), 4: (15000, 250)}     # Stufe -> (XP, Tokens) im Codex
TOWER_UNLOCK_TOKENS.update(cannon=60, frost=150, tesla=300)         # Tokens für neue Türme
TOWER_UNLOCK_XP = {"cannon": 3000, "frost": 9000, "tesla": 20000}   # nötige GESAMT-XP (werden nicht ausgegeben)
ENEMY_TOKEN_REWARD = dict(normal=5, fast=8, tank=12, healer=15, berserker=20, ghost=25, splitter=30, phaser=35,
                          shield=40, boss=100, necro=60, jammer=70, overlord=250)    # einmalige Belohnung pro Gegner


def skill_unlock_cost(sk):
    """(XP, Tokens) zum Freischalten einer Fähigkeit: XP ca. 9-mal der Goldpreis, Tokens = XP / 60."""
    xp = int(round((600 + sk["cost"] * 9) / 100.0)) * 100
    return xp, max(6, int(round(xp / 60.0)))


def level_need(n):
    """Gesamt-XP, die von Spieler-Level n zu Level n+1 nötig sind (wird mit jedem Level mehr)."""
    return int(500 * n ** 1.35)


def player_level(total):
    """(Level, XP im aktuellen Level, XP bis zum nächsten Level) für eine Gesamt-XP-Zahl."""
    n, rest = 1, float(total)
    while rest >= level_need(n):
        rest -= level_need(n)
        n += 1
    return n, rest, level_need(n)


# ---- Strategie-Balance (alle Zahlen hier einstellbar)
EXPO_K = 2.6                       # Grundstärke der Wellen (grösser = mehr Gegner pro Welle)
MAP_DIFFICULTY = {                 # Feinabstimmung pro Karte (Kartenname -> Faktor, 1.0 = normal)
    "Oase": 1.0, "Waldweg": 0.85, "Zwei Passstrassen": 0.85, "Vier Tore": 1.0, "Alpen": 1.0,
}
MAP_PM = 3.0                       # wird beim Laden einer Karte berechnet
for _k, _v in dict(normal=.12, fast=.06, tank=.30, healer=.15, berserker=.18, ghost=.10, splitter=.15, phaser=.12,
                   shield=.12, boss=.25, necro=.2, jammer=.15, overlord=.2).items():
    ENEMY_TYPES[_k]["armor_wave"] = _v          # Rüstung wächst mit den Wellen (Level-1-Spam wirkt später kaum noch)


def map_exposure(towers=3, reach=140):
    """Wie viel Weg (Pixel, alle Eingänge zusammen) decken die besten Turmplätze ab? Ein Mass für 'Kartenstärke'."""
    pts = []
    for path in PATHS:
        for i in range(len(path) - 1):
            a, b = path[i], path[i + 1]
            n = max(1, int(dist(a, b) / 20))
            pts += [(a[0] + (b[0] - a[0]) * k / n, a[1] + (b[1] - a[1]) * k / n) for k in range(n)]
    cands = [(x, y) for x in range(30, WIDTH - 20, 30) for y in range(50, HEIGHT - 20, 30)
             if not on_path((x, y)) and not in_obstacle((x, y))]
    covered, total = [False] * len(pts), 0
    for _ in range(towers):
        best, score = None, -1
        for c in cands:
            sc = sum(1 for i, q in enumerate(pts) if not covered[i] and dist(c, q) <= reach)
            if sc > score:
                best, score = c, sc
        if best is None:
            break
        for i, q in enumerate(pts):
            if dist(best, q) <= reach:
                covered[i] = True
        total += score
    return total * 20


_apply_map_orig = apply_map


def apply_map(m):
    """Wie bisher, zusätzlich: Wellenstärke der Karte berechnen (einmal pro Karte, dann gemerkt)."""
    global MAP_PM, MAP_BOSS_F
    _apply_map_orig(m)
    if "_pm" not in m:
        m["_pm"] = EXPO_K * (max(300, map_exposure()) / 1000.0) ** 0.9 * MAP_DIFFICULTY.get(m["name"], 1.0)
    MAP_PM = m["_pm"]
    MAP_BOSS_F = max(0.4, min(1.6, MAP_PM / 3.0))          # Bosse: Leben je nach Kartenstärke


def wave_plan(wave):
    """Liste der Gegnertypen einer Welle (Lebens-Budget je nach Thema und Karte; sanfter Anstieg in den ersten Wellen)."""
    th = wave_theme(wave)
    fw = FIRST_WAVE
    pm = MAP_PM * min(1.0, 0.25 + wave / 20)
    boss = BOSS_WAVES.get(wave)
    premiere = bool(th["lead"]) and fw.get(th["lead"]) == wave
    budget = wave_budget(wave) * th["count"] * pm * (0.5 if premiere else 1.0) * (0.45 if boss else 1.0)
    if th["pool"] is None:
        mixw = dict(normal=max(1.5, 8 - wave * 0.2), fast=3, tank=1.0, healer=1.0, berserker=1.5, ghost=1.5,
                    splitter=1.5, phaser=1.5, shield=1.2, necro=1.0, jammer=1.0)
        pool = {k: v for k, v in mixw.items() if fw.get(k, 1) <= wave}
    else:
        pool = {k: v for k, v in th["pool"].items() if fw.get(k, 1) <= wave}
    kinds, weights = list(pool), list(pool.values())
    rng = random.Random(wave * 131 + 5)
    plan, total, cap = [], 0.0, int(60 * max(1.0, pm / 2))
    while (total < budget or len(plan) < 5) and len(plan) < cap:
        k = rng.choices(kinds, weights)[0]
        plan.append(k)
        total += eff_hp(k)
    if boss:
        plan.insert(min(22, len(plan)), boss)
    return plan


# ---- Gegner-Upgrades (mit Tokens im Codex): etwas stärkere Gegner, dafür mehr Gold und XP
ENEMY_UPG_MAX = 8
ENEMY_LEVELS = {}                                  # Gegnertyp -> Stufe (wird aus dem Fortschritt geladen)


def enemy_upgrade_cost(kind, lvl):
    """Tokens für die Stufe lvl+1 - teurere (stärkere) Gegner kosten mehr."""
    return int(round(6 * (lvl + 1) ** 1.6 * (1 + ENEMY_TOKEN_REWARD.get(kind, 5) / 40.0)))


_enemy_init_orig = Enemy.__init__


def _enemy_init(self, kind, wave, *a, **k):
    _enemy_init_orig(self, kind, wave, *a, **k)
    lv = ENEMY_LEVELS.get(kind, 0)
    self.xp_mult = 1 + 0.10 * lv
    self.gold_mult = 1 + 0.06 * lv
    if lv:
        self.max_hp *= 1 + 0.05 * lv
        self.hp = self.max_hp
        self.armor += 0.25 * lv
        self.speed *= 1 + 0.01 * lv
        if self.max_shield > 0:
            self.max_shield = self.shield = self.max_hp * 0.6


Enemy.__init__ = _enemy_init

_bullet_hit_orig = Bullet.hit
_tower_deal_orig = Tower.deal
_enemy_update_orig = Enemy.update


def _bullet_hit(self, enemy, mult=1.0):
    before = self.tower.damage_dealt
    _bullet_hit_orig(self, enemy, mult)
    extra = (self.tower.damage_dealt - before) * (getattr(enemy, "xp_mult", 1.0) - 1.0)
    if extra > 0:
        self.tower.xp_extra = getattr(self.tower, "xp_extra", 0.0) + extra


def _tower_deal(self, enemy, dmg, pierce=0.0):
    before = self.damage_dealt
    _tower_deal_orig(self, enemy, dmg, pierce)
    extra = (self.damage_dealt - before) * (getattr(enemy, "xp_mult", 1.0) - 1.0)
    if extra > 0:
        self.xp_extra = getattr(self, "xp_extra", 0.0) + extra


def _enemy_update(self, dt):
    src_t = self.burn_src if self.burn_timer > 0 else None
    before = src_t.damage_dealt if src_t is not None else 0.0
    _enemy_update_orig(self, dt)
    if src_t is not None:
        extra = (src_t.damage_dealt - before) * (getattr(self, "xp_mult", 1.0) - 1.0)
        if extra > 0:
            src_t.xp_extra = getattr(src_t, "xp_extra", 0.0) + extra


Bullet.hit = _bullet_hit
Tower.deal = _tower_deal
Enemy.update = _enemy_update


# ---- Kanone: Richtung während einer Salve gesperrt
_tower_update_orig = Tower.update


def _cannon_fire(self, target, bullets, idx):
    """Kugel Nummer idx der Salve. Die erste Kugel zielt (mit Vorhalt) und sperrt die Richtung, alle weiteren
    Kugeln der Salve fliegen genau in diese Richtung - das Rohr dreht sich erst nach der Salve."""
    if idx == 0:
        self.angle = math.atan2(target.y - self.pos[1], target.x - self.pos[0])
    barrels = cannon_barrels(self.level)
    side, _, _, ln = barrels[idx % len(barrels)]
    cs, sn = math.cos(self.angle), math.sin(self.angle)
    o = (self.pos[0] + cs * (ln + 2) - sn * side, self.pos[1] + sn * (ln + 2) + cs * side)
    if idx == 0:
        self.salvo_aim = self.lead_angle(o, target, self.type["bullet_speed"])
        self.angle = self.salvo_aim
    aim = getattr(self, "salvo_aim", self.angle)
    self.recoil = 1.0
    bullets.append(Bullet(o, target, self, aim=aim))


def _tower_update(self, dt, enemies, bullets, bolts):
    if self.type["style"] == "cannon" and self.burst_left > 0:
        locked = self.angle
        _tower_update_orig(self, dt, enemies, bullets, bolts)
        if self.burst_left > 0:                    # Salve läuft noch: nicht zum nächsten Ziel drehen
            self.angle = locked
    else:
        _tower_update_orig(self, dt, enemies, bullets, bolts)


Tower.cannon_fire = _cannon_fire
Tower.update = _tower_update


# ---- Standard-Karten (fest eingebaut) und Schwierigkeitsgrade
_STD_MAPS = [{'format': 'towerdefence-map', 'version': 1, 'name': 'Oase', 'width': 900, 'height': 600, 'path_width': 40, 'paths': [[[0, 250], [300, 250], [300, 350], [550, 350], [550, 250], [900, 250]]], 'colors': {'grass': '#a29642', 'path': '#b18d56', 'water': '#537397'}, 'decor': {'trees': 20, 'rocks': 0, 'bushes': 0, 'flowers': 0, 'tufts': 900}, 'seed': 50206, 'gold': 250, 'lives': 15, 'ponds': [{'x': 425, 'y': 240, 'r': 50}, {'x': 703, 'y': 440, 'r': 40}], 'objects': [{'type': 'tree', 'x': 355, 'y': 295, 'r': 18, 'block': True}, {'type': 'tree', 'x': 611, 'y': 316, 'r': 18, 'block': True}, {'type': 'tree', 'x': 237, 'y': 311, 'r': 18, 'block': True}, {'type': 'tree', 'x': 492, 'y': 298, 'r': 18, 'block': True}, {'type': 'rock', 'x': 500, 'y': 262, 'r': 10, 'block': True}, {'type': 'rock', 'x': 354, 'y': 257, 'r': 10, 'block': True}, {'type': 'rock', 'x': 395, 'y': 308, 'r': 14, 'block': True}, {'type': 'rock', 'x': 829, 'y': 421, 'r': 15, 'block': True}, {'type': 'rock', 'x': 360, 'y': 169, 'r': 15, 'block': True}, {'type': 'rock', 'x': 851, 'y': 373, 'r': 22, 'block': True}, {'type': 'rock', 'x': 158, 'y': 563, 'r': 22, 'block': True}, {'type': 'rock', 'x': 369, 'y': 272, 'r': 5, 'block': True}, {'type': 'rock', 'x': 459, 'y': 308, 'r': 5, 'block': True}, {'type': 'rock', 'x': 461, 'y': 295, 'r': 5, 'block': True}, {'type': 'rock', 'x': 367, 'y': 194, 'r': 5, 'block': True}, {'type': 'tree', 'x': 331, 'y': 199, 'r': 18, 'block': True}], 'images': {}, 'id': 'file:Oaes.json'}, {'format': 'towerdefence-map', 'version': 1, 'name': 'Waldweg II', 'width': 900, 'height': 600, 'path_width': 40, 'paths': [[[0, 175], [900, 175]], [[0, 400], [250, 400], [250, 300], [700, 300], [700, 400], [900, 400]]], 'colors': {'grass': '#428846', 'path': '#bea072', 'water': '#3770b2'}, 'decor': {'trees': 0, 'rocks': 0, 'bushes': 0, 'flowers': 400, 'tufts': 900}, 'seed': 11, 'gold': 250, 'lives': 15, 'ponds': [{'x': 459, 'y': 457, 'r': 40}, {'x': 100, 'y': 299, 'r': 40}, {'x': 791, 'y': 88, 'r': 40}], 'objects': [{'type': 'tree', 'x': 311, 'y': 362, 'r': 18, 'block': True}, {'type': 'tree', 'x': 315, 'y': 418, 'r': 20, 'block': True}, {'type': 'tree', 'x': 637, 'y': 363, 'r': 18, 'block': True}, {'type': 'tree', 'x': 452, 'y': 237, 'r': 18, 'block': True}, {'type': 'rock', 'x': 497, 'y': 240, 'r': 10, 'block': True}, {'type': 'rock', 'x': 403, 'y': 251, 'r': 20, 'block': True}, {'type': 'tree', 'x': 101, 'y': 80, 'r': 18, 'block': True}, {'type': 'tree', 'x': 177, 'y': 116, 'r': 18, 'block': True}, {'type': 'rock', 'x': 143, 'y': 76, 'r': 10, 'block': True}, {'type': 'rock', 'x': 117, 'y': 128, 'r': 10, 'block': True}, {'type': 'tree', 'x': 479, 'y': 64, 'r': 18, 'block': True}, {'type': 'tree', 'x': 536, 'y': 91, 'r': 18, 'block': True}, {'type': 'tree', 'x': 489, 'y': 116, 'r': 22, 'block': True}, {'type': 'tree', 'x': 867, 'y': 277, 'r': 18, 'block': True}, {'type': 'bush', 'x': 832, 'y': 312, 'r': 10, 'block': True}, {'type': 'bush', 'x': 876, 'y': 320, 'r': 10, 'block': True}, {'type': 'bush', 'x': 855, 'y': 479, 'r': 10, 'block': True}, {'type': 'bush', 'x': 863, 'y': 74, 'r': 10, 'block': True}, {'type': 'bush', 'x': 134, 'y': 111, 'r': 10, 'block': True}, {'type': 'bush', 'x': 64, 'y': 116, 'r': 10, 'block': True}, {'type': 'bush', 'x': 441, 'y': 95, 'r': 10, 'block': True}, {'type': 'bush', 'x': 538, 'y': 129, 'r': 10, 'block': True}, {'type': 'bush', 'x': 532, 'y': 61, 'r': 10, 'block': True}, {'type': 'bush', 'x': 364, 'y': 390, 'r': 10, 'block': True}, {'type': 'bush', 'x': 634, 'y': 410, 'r': 10, 'block': True}], 'images': {}, 'id': 'file:Waldwege.json'}, {'format': 'towerdefence-map', 'version': 1, 'name': 'Zwei Passstrassen', 'width': 900, 'height': 600, 'path_width': 40, 'paths': [[[900, 100], [650, 100], [650, 250], [650, 450], [350, 450]], [[0, 450], [250, 450], [250, 300], [250, 100], [550, 100]]], 'colors': {'grass': '#d9d9d9', 'path': '#424040', 'water': '#3770b2'}, 'decor': {'trees': 7, 'rocks': 0, 'bushes': 0, 'flowers': 0, 'tufts': 900}, 'seed': 38453, 'gold': 400, 'lives': 20, 'ponds': [{'x': 459, 'y': 278, 'r': 100}], 'objects': [{'type': 'rock', 'x': 365, 'y': 471, 'r': 60, 'block': True}, {'type': 'rock', 'x': 530, 'y': 73, 'r': 60, 'block': True}, {'type': 'rock', 'x': 555, 'y': 120, 'r': 60, 'block': True}, {'type': 'rock', 'x': 340, 'y': 424, 'r': 60, 'block': True}, {'type': 'rock', 'x': 392, 'y': 423, 'r': 34, 'block': True}, {'type': 'rock', 'x': 500, 'y': 122, 'r': 34, 'block': True}, {'type': 'rock', 'x': 587, 'y': 82, 'r': 24, 'block': True}, {'type': 'rock', 'x': 377, 'y': 392, 'r': 24, 'block': True}, {'type': 'rock', 'x': 307, 'y': 465, 'r': 24, 'block': True}, {'type': 'tree', 'x': 576, 'y': 385, 'r': 18, 'block': True}, {'type': 'tree', 'x': 330, 'y': 175, 'r': 18, 'block': True}, {'type': 'tree', 'x': 320, 'y': 325, 'r': 18, 'block': True}, {'type': 'tree', 'x': 583, 'y': 211, 'r': 18, 'block': True}], 'images': {}, 'id': 'file:Zwei Passstrassen.json'}, {'format': 'towerdefence-map', 'version': 1, 'name': 'Vier Tore', 'width': 900, 'height': 600, 'path_width': 40, 'paths': [[[0, 325], [575, 325], [575, 275], [900, 275]], [[0, 425], [575, 425], [575, 275], [900, 275]], [[0, 225], [575, 225], [575, 275], [900, 275]], [[0, 125], [575, 125], [575, 275], [900, 275]]], 'colors': {'grass': '#096a4d', 'path': '#7a7232', 'water': '#3770b2'}, 'decor': {'trees': 40, 'rocks': 0, 'bushes': 0, 'flowers': 0, 'tufts': 0}, 'seed': 11, 'gold': 500, 'lives': 20, 'ponds': [{'x': 649, 'y': 352, 'r': 40}, {'x': 650, 'y': 199, 'r': 40}], 'objects': [{'type': 'tree', 'x': 815, 'y': 462, 'r': 15, 'block': False}, {'type': 'tree', 'x': 834, 'y': 431, 'r': 15, 'block': False}, {'type': 'tree', 'x': 799, 'y': 408, 'r': 18, 'block': False}, {'type': 'tree', 'x': 752, 'y': 440, 'r': 18, 'block': False}, {'type': 'tree', 'x': 715, 'y': 487, 'r': 18, 'block': False}, {'type': 'tree', 'x': 757, 'y': 534, 'r': 18, 'block': False}, {'type': 'tree', 'x': 380, 'y': 518, 'r': 18, 'block': False}, {'type': 'tree', 'x': 264, 'y': 538, 'r': 18, 'block': False}, {'type': 'tree', 'x': 80, 'y': 570, 'r': 18, 'block': False}, {'type': 'tree', 'x': 59, 'y': 475, 'r': 18, 'block': False}, {'type': 'tree', 'x': 453, 'y': 590, 'r': 18, 'block': False}, {'type': 'tree', 'x': 295, 'y': 575, 'r': 18, 'block': False}, {'type': 'tree', 'x': 678, 'y': 454, 'r': 18, 'block': False}, {'type': 'tree', 'x': 741, 'y': 389, 'r': 18, 'block': False}, {'type': 'tree', 'x': 843, 'y': 364, 'r': 18, 'block': False}, {'type': 'tree', 'x': 728, 'y': 342, 'r': 18, 'block': False}, {'type': 'tree', 'x': 703, 'y': 406, 'r': 18, 'block': False}, {'type': 'tree', 'x': 634, 'y': 428, 'r': 18, 'block': False}, {'type': 'tree', 'x': 779, 'y': 227, 'r': 18, 'block': False}, {'type': 'tree', 'x': 745, 'y': 181, 'r': 18, 'block': False}, {'type': 'tree', 'x': 703, 'y': 139, 'r': 18, 'block': False}, {'type': 'tree', 'x': 637, 'y': 131, 'r': 18, 'block': False}, {'type': 'tree', 'x': 560, 'y': 72, 'r': 18, 'block': False}, {'type': 'tree', 'x': 475, 'y': 67, 'r': 18, 'block': False}, {'type': 'tree', 'x': 296, 'y': 74, 'r': 18, 'block': False}, {'type': 'tree', 'x': 183, 'y': 63, 'r': 18, 'block': False}, {'type': 'tree', 'x': 54, 'y': 64, 'r': 16, 'block': False}, {'type': 'tree', 'x': 124, 'y': 76, 'r': 13, 'block': False}, {'type': 'tree', 'x': 238, 'y': 61, 'r': 12, 'block': False}, {'type': 'tree', 'x': 354, 'y': 70, 'r': 11, 'block': False}, {'type': 'tree', 'x': 403, 'y': 58, 'r': 23, 'block': False}, {'type': 'tree', 'x': 794, 'y': 70, 'r': 18, 'block': False}, {'type': 'tree', 'x': 863, 'y': 76, 'r': 18, 'block': False}, {'type': 'tree', 'x': 802, 'y': 161, 'r': 18, 'block': False}, {'type': 'rock', 'x': 685, 'y': 105, 'r': 10, 'block': False}, {'type': 'rock', 'x': 804, 'y': 106, 'r': 10, 'block': False}, {'type': 'rock', 'x': 412, 'y': 495, 'r': 10, 'block': False}, {'type': 'rock', 'x': 249, 'y': 494, 'r': 10, 'block': False}, {'type': 'rock', 'x': 111, 'y': 555, 'r': 10, 'block': False}, {'type': 'rock', 'x': 602, 'y': 561, 'r': 10, 'block': False}, {'type': 'rock', 'x': 741, 'y': 468, 'r': 10, 'block': False}, {'type': 'rock', 'x': 443, 'y': 72, 'r': 10, 'block': False}, {'type': 'rock', 'x': 124, 'y': 43, 'r': 10, 'block': False}, {'type': 'rock', 'x': 814, 'y': 385, 'r': 10, 'block': False}, {'type': 'rock', 'x': 878, 'y': 522, 'r': 10, 'block': False}], 'images': {}, 'id': 'file:Vier Tore.json'}, {'format': 'towerdefence-map', 'version': 1, 'name': 'Alpen', 'width': 900, 'height': 600, 'path_width': 40, 'paths': [[[-25, 475], [650, 475], [850, 475], [850, 300], [800, 300], [750, 250], [750, 150], [700, 100], [550, 100], [300, 100], [225, 175], [225, 300], [375, 300], [450, 225], [550, 225], [625, 275], [625, 400], [750, 400]], [[-40, 375], [150, 375], [200, 425], [250, 475], [625, 475], [850, 475], [850, 300], [800, 300], [750, 250], [750, 150], [700, 100], [300, 100], [225, 175], [225, 300], [375, 300], [450, 225], [550, 225], [625, 275], [625, 400], [750, 400]]], 'colors': {'grass': '#d6d6d6', 'path': '#4d4d4d', 'water': '#3770b2'}, 'decor': {'trees': 18, 'rocks': 35, 'bushes': 0, 'flowers': 0, 'tufts': 0}, 'seed': 11, 'gold': 175, 'lives': 15, 'ponds': [{'x': 499, 'y': 353, 'r': 84}, {'x': 658, 'y': 190, 'r': 62}], 'objects': [{'type': 'rock', 'x': 728, 'y': 386, 'r': 45, 'block': True}, {'type': 'rock', 'x': 779, 'y': 382, 'r': 10, 'block': False}, {'type': 'rock', 'x': 762, 'y': 435, 'r': 10, 'block': False}, {'type': 'rock', 'x': 712, 'y': 331, 'r': 55, 'block': True}, {'type': 'rock', 'x': 765, 'y': 403, 'r': 10, 'block': False}, {'type': 'rock', 'x': 728, 'y': 432, 'r': 10, 'block': False}, {'type': 'rock', 'x': 711, 'y': 427, 'r': 23, 'block': True}, {'type': 'rock', 'x': 749, 'y': 429, 'r': 27, 'block': True}, {'type': 'rock', 'x': 737, 'y': 415, 'r': 10, 'block': False}, {'type': 'rock', 'x': 785, 'y': 363, 'r': 31, 'block': True}, {'type': 'rock', 'x': 727, 'y': 299, 'r': 26, 'block': True}, {'type': 'bush', 'x': 309, 'y': 416, 'r': 31, 'block': True}, {'type': 'bush', 'x': 379, 'y': 410, 'r': 31, 'block': True}, {'type': 'bush', 'x': 329, 'y': 360, 'r': 31, 'block': True}], 'images': {}, 'id': 'file:bergwelt.json'}]
BUILTIN_MAPS.extend(_STD_MAPS)
MAP_DIFFICULTY["Waldweg"] = 1.0
MAP_DIFFICULTY["Waldweg II"] = 0.85            # die frühere Datei Waldwege.json

DIFFICULTIES = {
    "easy": dict(name="Leicht", wave=0.65, boss=0.8, gold=1.25, lives=1.3, bonus=60,
                 desc="Weniger Gegner, schwächere Bosse, mehr Startgold und Leben"),
    "medium": dict(name="Mittel", wave=1.0, boss=1.0, gold=1.0, lives=1.0, bonus=100,
                   desc="Die normale Schwierigkeit"),
    "hard": dict(name="Schwer", wave=1.35, boss=1.25, gold=0.9, lives=0.85, bonus=200,
                 desc="Mehr Gegner, stärkere Bosse, weniger Startgold und Leben"),
}
DIFF_ORDER = ("easy", "medium", "hard")
DIFF_KEY = ["medium"]                             # aktuelle Schwierigkeit (wird vom Spiel gesetzt)

_wave_plan_prev = wave_plan


def wave_plan(wave):
    """Wellenplan mit Schwierigkeit: die Wellenstärke der Karte wird mit dem Faktor der Schwierigkeit multipliziert."""
    global MAP_PM
    saved = MAP_PM
    MAP_PM = saved * DIFFICULTIES[DIFF_KEY[0]]["wave"]
    try:
        return _wave_plan_prev(wave)
    finally:
        MAP_PM = saved


_enemy_init_prev = Enemy.__init__


def _enemy_init_diff(self, kind, wave, *a, **k):
    _enemy_init_prev(self, kind, wave, *a, **k)
    f = DIFFICULTIES[DIFF_KEY[0]]["boss"]
    if kind in BOSS_KINDS and f != 1.0:
        self.max_hp *= f
        self.hp = self.max_hp


Enemy.__init__ = _enemy_init_diff


# ---- Web-Version (pygbag): Speicher im Browser, schnellere Türme
IS_WEB = sys.platform == "emscripten"
if IS_WEB:
    TOWER_AA = 1                                   # ohne Supersampling zeichnen (deutlich schneller im Browser)
_load_data_desktop = load_data
_write_data_desktop = write_data
WEB_KEY = "td_save"


def load_data():
    """Spielstände/Fortschritt: im Browser aus dem localStorage, sonst aus der Datei."""
    if not IS_WEB:
        return _load_data_desktop()
    try:
        import platform
        raw = platform.window.localStorage.getItem(WEB_KEY)
        if raw is None or str(raw) in ("", "null", "None", "undefined"):
            return {}
        data = json.loads(str(raw))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def write_data(data):
    if not IS_WEB:
        return _write_data_desktop(data)
    try:
        import platform
        platform.window.localStorage.setItem(WEB_KEY, json.dumps(data))
        return True
    except Exception:
        return False


class Game:
    CODEX_TABS = [("towers", "Türme"), ("enemies", "Gegner")]
    MAPS_PER_PAGE = 6

    def __init__(self):
        pygame.init()
        pygame.display.set_caption("Tower Defence")
        self.fullscreen = True          # Start im Vollbild (F11 schaltet um)
        self.apply_display()
        self.clock = pygame.time.Clock()
        self.font = pygame.font.SysFont(None, 28)
        self.small_font = pygame.font.SysFont(None, 22)
        self.row_font = pygame.font.SysFont(None, 20)
        self.tiny_font = pygame.font.SysFont(None, 18)
        self.big_font = pygame.font.SysFont(None, 72)
        self.banner_font = pygame.font.SysFont(None, 54)
        self.title_font = pygame.font.SysFont(None, 72)
        self.head_font = pygame.font.SysFont(None, 36)
        # Karten: eingebaute + Dateien aus dem Ordner "maps"
        try:
            os.makedirs(MAPS_DIR, exist_ok=True)
        except OSError:
            pass
        self.thumbs = {}                # Vorschaubilder der Karten
        self.map_errors = 0             # Anzahl unbrauchbarer Kartendateien
        self.map_page = 0
        self.maps = self.scan_maps()
        self.cur_map = self.maps[0]
        apply_map(self.cur_map)
        self.background = build_background()
        self.menu_bg = self.background  # Hauptmenü zeigt immer die Standardkarte
        self.menu_path = PATHS[0]
        self.vignette = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)       # dunkle Ränder
        for i in range(70):
            pygame.draw.rect(self.vignette, (0, 0, 0, int(95 * (1 - i / 70) ** 2)),
                             (i, i, WIDTH - 2 * i, HEIGHT - 2 * i), 1)
        rng = random.Random(5)                                                 # Glühwürmchen im Hauptmenü
        self.fireflies = [[rng.uniform(0, WIDTH), rng.uniform(0, HEIGHT), rng.uniform(0, 6.28), rng.uniform(8, 22)]
                          for _ in range(36)]
        self.cloud = pygame.Surface((260, 120), pygame.SRCALPHA)               # ziehende Wolkenschatten
        for box in ((0, 36, 170, 64), (60, 10, 190, 84), (30, 48, 200, 60)):
            pygame.draw.ellipse(self.cloud, (0, 0, 0, 22), box)
        self.speed = 1                  # 1 oder 2 (Tempo-Knopf)
        self.auto_start = False         # Autostart der Wellen
        # Hauptmenü
        self.state = "menu"             # "menu", "maps", "help", "codex", "slots" oder "playing"
        self.prev_state = "menu"        # von wo Codex bzw. Spielstand-Ansicht geöffnet wurden
        self.started = False            # läuft schon ein Spiel (dann gibt es "Weiterspielen")?
        self.menu_time = 0.0
        self.demo_enemies = []          # Gegner, die im Hauptmenü über die Karte laufen
        self.demo_timer = 0.0
        self.legend = {k: Enemy(k, 10) for k in ENEMY_TYPES}   # für den Codex
        # Speicherdatei: Spielstände + Codex-Fortschritt (besiegte Gegner)
        self.data = load_data()
        if "game" in self.data:                      # alter Einzel-Spielstand -> wird zum Autosave
            self.data.setdefault("autosave", self.data["game"])
            del self.data["game"]
        if not isinstance(self.data.get("saves"), list):
            self.data["saves"] = []
        self.slot_mode = "load"         # "save" oder "load"
        self.slot_name = ""             # Eingabefeld für den Namen
        self.slot_confirm = None        # Spielstand, der gerade zum Löschen vorgemerkt ist
        self.reset_ask = False          # Rückfrage "Zurücksetzen" offen?
        self.meta = self.read_meta()
        self.codex_btns = []
        self.last_xp_gain = 0
        kills = self.data.get("kills", {})
        self.kills = {k: int(v) for k, v in kills.items() if k in ENEMY_TYPES} if isinstance(kills, dict) else {}
        # Codex
        self.codex_tab = "towers"
        self.codex_sel = {"towers": 0, "enemies": 0}
        self.codex_level = MAX_LEVEL
        self.codex_scroll = 0           # Scroll-Position der Detailansicht
        self.codex_list_scroll = 0      # Scroll-Position der Kartenliste links
        self.codex_content_h = 0        # Höhe des Detail-Inhalts (aus dem letzten Bild)
        self.mouse_shift = (0, 0)       # Versatz beim Zeichnen auf eine Hilfsfläche (für Hover-Effekte)
        all_max = [level_stats(t, MAX_LEVEL) for t in TOWER_TYPES]
        self.tower_max = dict(damage=max(s["damage"] for s in all_max), range=max(s["range"] for s in all_max),
                              rate=max(1 / s["cooldown"] for s in all_max),
                              dps=max(s["damage"] * s["shots"] / s["cooldown"] for s in all_max))
        # kurze Meldungen
        self.toast, self.toast_timer, self.toast_color = "", 0.0, WHITE
        self.reset()

    def apply_display(self):
        """Fenster bzw. Vollbild einstellen. SCALED skaliert die 900x600-Spielfläche automatisch
        auf die Bildschirmgröße (mit schwarzen Rändern, Mauskoordinaten stimmen weiterhin)."""
        flags = pygame.SCALED | (pygame.FULLSCREEN if self.fullscreen else 0)
        try:
            self.screen = pygame.display.set_mode((WIDTH, HEIGHT), flags)
        except pygame.error:
            self.fullscreen = False
            self.screen = pygame.display.set_mode((WIDTH, HEIGHT))

    def toggle_fullscreen(self):
        self.fullscreen = not self.fullscreen
        self.apply_display()

    def reset(self):
        self.collect_xp()
        self.gold = START_GOLD
        self.lives = START_LIVES
        self.wave = 0
        self.towers, self.enemies, self.bullets, self.effects, self.bolts = [], [], [], [], []
        self.floats = []                # aufsteigende Gold-Anzeigen
        self.wave_total = 1
        self.spawn_queue = []           # Gegnertypen, die in dieser Welle noch kommen
        self.spawn_timer = 0
        self.corpses = []               # Leichen (für den Totenbeschwörer)
        self.spawn_count = 0            # verteilt die Gegner reihum auf die Eingänge
        self.wave_gap = 1.0             # Abstandsfaktor des aktuellen Wellen-Themas
        self.wave_rewards = {}          # Gold pro Gegnertyp in der aktuellen Welle
        self.auto_timer = AUTO_DELAY
        self.game_over = False
        self.victory = False
        self.endless = False            # nach dem Sieg weiterspielen
        self.was_busy = False           # lief im letzten Schritt eine Welle? (für den Autosave)
        self.banner_text, self.banner_timer, self.banner_color = "", 0.0, WHITE
        self.menu_open = False
        self.menu_x = -PANEL_W          # aktuelle (animierte) Position des Menüs
        self.selected = None            # Turmtyp zum Bauen (Index in TOWER_TYPES) oder None
        self.selected_tower = None      # bereits platzierter Turm, dessen Infos gezeigt werden
        self.target_open = False        # Auswahlmenü "Ziel" im Info-Panel offen?

    @property
    def locked(self):
        """Spiel ist beendet (verloren oder gewonnen)."""
        return self.game_over or self.victory

    def flash(self, text, color=WHITE, seconds=2.4):
        """Kurze Meldung am unteren Bildrand."""
        self.toast, self.toast_color, self.toast_timer = text, color, seconds

    # ---- Karten
    def scan_maps(self):
        """Eingebaute Karten + alle gültigen .json-Dateien im Ordner 'maps'."""
        maps = []
        for d in BUILTIN_MAPS:
            m = parse_map(d, d["id"], d["name"])
            if m:
                maps.append(m)
        errors = 0
        try:
            names = sorted(f for f in os.listdir(MAPS_DIR) if f.lower().endswith(".json"))
        except OSError:
            names = []
        for fn in names:
            full = os.path.join(MAPS_DIR, fn)
            try:
                with open(full, encoding="utf-8") as f:
                    d = json.load(f)
                m = parse_map(d, "file:" + fn, fn[:-5])
            except (OSError, ValueError):
                m = None
            if m is None:
                errors += 1
                continue
            m["file"] = fn
            try:
                m["mtime"] = os.path.getmtime(full)
            except OSError:
                pass
            maps.append(m)
        self.map_errors = errors
        return maps

    def set_map(self, m):
        """Wechselt zur Karte m (baut den Hintergrund neu)."""
        self.cur_map = m
        apply_map(m)
        self.background = build_background()

    def get_thumb(self, m):
        key = (m["id"], m["mtime"])
        if key not in self.thumbs:
            saved = self.cur_map
            apply_map(m)
            try:
                bg = build_background()
            finally:
                apply_map(saved)
            small = pygame.transform.smoothscale(bg, (230, 153))
            thumb = pygame.Surface((230, 153), pygame.SRCALPHA)
            thumb.blit(small, (0, 0))
            mask = pygame.Surface((230, 153), pygame.SRCALPHA)
            pygame.draw.rect(mask, (255, 255, 255, 255), mask.get_rect(), border_radius=10)
            thumb.blit(mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
            self.thumbs[key] = thumb
        return self.thumbs[key]

    def open_maps(self):
        self.maps = self.scan_maps()
        self.map_page = 0
        self.state = "maps"

    def start_game_on(self, m):
        self.set_map(m)
        self.reset()
        self.started = True
        self.state = "playing"

    def map_pages(self):
        return max(1, math.ceil(len(self.maps) / self.MAPS_PER_PAGE))

    def map_card_rect(self, i):
        return pygame.Rect(52 + (i % 3) * 272, 88 + (i // 3) * 216, 262, 208)

    def map_prev_rect(self):
        return pygame.Rect(WIDTH // 2 - 130, 540, 50, 38)

    def map_next_rect(self):
        return pygame.Rect(WIDTH // 2 + 80, 540, 50, 38)

    def maps_event(self, event):
        if event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_ESCAPE, pygame.K_BACKSPACE):
                self.state = "menu"
            elif event.key == pygame.K_LEFT:
                self.map_page = max(0, self.map_page - 1)
            elif event.key == pygame.K_RIGHT:
                self.map_page = min(self.map_pages() - 1, self.map_page + 1)
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            pos = event.pos
            if self.slot_back_rect().collidepoint(pos):
                self.state = "menu"
            elif self.map_prev_rect().collidepoint(pos):
                self.map_page = max(0, self.map_page - 1)
            elif self.map_next_rect().collidepoint(pos):
                self.map_page = min(self.map_pages() - 1, self.map_page + 1)
            else:
                for i in range(self.MAPS_PER_PAGE):
                    idx = self.map_page * self.MAPS_PER_PAGE + i
                    if idx < len(self.maps) and self.map_card_rect(i).collidepoint(pos):
                        self.start_game_on(self.maps[idx])
                        return

    # ---- Geometrie von Menü, Info-Panel und Knöpfen
    def panel_rect(self):
        return pygame.Rect(int(self.menu_x), 0, PANEL_W, HEIGHT)

    def arrow_rect(self):
        return pygame.Rect(int(self.menu_x) + PANEL_W, HEIGHT // 2 - ARROW_H // 2, ARROW_W, ARROW_H)

    def button_rect(self, i):
        return pygame.Rect(int(self.menu_x) + 15, 90 + i * 125, PANEL_W - 30, 110)

    def close_rect(self):
        return pygame.Rect(INFO_RECT.right - 26, INFO_RECT.y + 8, 18, 18)

    def info_layout(self):
        """Senkrechte Positionen im Info-Panel (Schütze und Kanone haben zusätzlich das Fähigkeiten-Raster)."""
        t = self.selected_tower
        skilled = t is not None and t.type["style"] in SKILL_LISTS
        n = len(stat_rows(t.stats)) if t is not None else 5
        L = dict(target=86 + 24 * n + 26 + (38 if skilled else 0))
        y = L["target"] + 36
        if skilled:
            L["skill_label"] = y
            L["skills"] = y + 14
            y += 14 + 2 * 33 + 4
        L["upgrade"] = y
        L["sell"] = y + 34 + 6
        L["height"] = L["sell"] + 30 + 12
        return L

    def info_rect(self):
        return pygame.Rect(INFO_RECT.x, INFO_RECT.y, INFO_RECT.w, self.info_layout()["height"])

    def upgrade_rect(self):
        return pygame.Rect(INFO_RECT.x + 10, INFO_RECT.y + self.info_layout()["upgrade"], INFO_RECT.w - 20, 34)

    def sell_rect(self):
        return pygame.Rect(INFO_RECT.x + 10, INFO_RECT.y + self.info_layout()["sell"], INFO_RECT.w - 20, 30)

    def target_rect(self):
        return pygame.Rect(INFO_RECT.x + 10, INFO_RECT.y + self.info_layout()["target"], INFO_RECT.w - 20, 30)

    def target_popup_rect(self):
        return pygame.Rect(INFO_RECT.x + 4, INFO_RECT.y + self.info_layout()["target"] + 34, INFO_RECT.w - 8, 4 * 36 + 12)

    def skill_cell_rect(self, i):
        L = self.info_layout()
        return pygame.Rect(INFO_RECT.x + 16 + (i % 4) * 34, INFO_RECT.y + L["skills"] + (i // 4) * 33, 30, 30)

    def skill_hit(self, pos):
        """Schlüssel der Fähigkeit unter der Maus (Schütze / Kanone), sonst None."""
        t = self.selected_tower
        if t is None or t.type["style"] not in SKILL_LISTS:
            return None
        for i, sk in enumerate(SKILL_LISTS[t.type["style"]]):
            if self.skill_cell_rect(i).collidepoint(pos):
                return sk["key"]
        return None

    def target_opt_rect(self, i):
        pr = self.target_popup_rect()
        return pygame.Rect(pr.x + 6, pr.y + 6 + i * 36, pr.w - 12, 34)

    def speed_rect(self):
        return pygame.Rect(WIDTH - 110, 8, 100, 28)

    def auto_rect(self):
        return pygame.Rect(WIDTH - 224, 8, 104, 28)

    def codex_rect(self):
        return pygame.Rect(WIDTH - 334, 8, 100, 28)

    def save_rect(self):
        return pygame.Rect(WIDTH - 442, 8, 100, 28)

    def hotbar_rect(self, i):
        return pygame.Rect(WIDTH // 2 - 188 + i * 96, HEIGHT - 76, 88, 68)

    def hotbar_area(self):
        return pygame.Rect(WIDTH // 2 - 198, HEIGHT - 86, 396, 82)

    def wave_btn_rect(self):
        return pygame.Rect(WIDTH - 208, HEIGHT - 62, 196, 52)

    def hud_panel_rect(self):
        return pygame.Rect(WIDTH - 452, 4, 448, 36)

    def hud_rects(self):
        return (self.speed_rect(), self.auto_rect(), self.codex_rect(), self.save_rect())

    def over_ui(self, pos):
        if any(r.collidepoint(pos) for r in self.hud_rects()) or self.wave_btn_rect().collidepoint(pos):
            return True
        if self.hotbar_area().collidepoint(pos):
            return True
        return self.selected_tower is not None and self.info_rect().collidepoint(pos)

    # ---- Zeichenhilfen für die Oberfläche
    def draw_panel(self, rect, top=(46, 52, 74), bottom=(30, 34, 50), radius=12, border=PANEL_BORDER, shadow=True):
        """Panel mit Schatten, Farbverlauf, Rahmen und Lichtkante."""
        if shadow:
            self.screen.blit(soft_shadow(rect.size, radius), (rect.x + 3, rect.y + 5))
        self.screen.blit(rounded_gradient(rect.size, top, bottom, radius), rect.topleft)
        pygame.draw.rect(self.screen, border, rect, 2, border_radius=radius)
        pygame.draw.line(self.screen, (125, 138, 178), (rect.x + radius, rect.y + 2), (rect.right - radius, rect.y + 2), 1)

    def draw_button(self, rect, label="", kind="normal", font=None, hover=None):
        if hover is None:
            mx, my = pygame.mouse.get_pos()
            hover = rect.collidepoint((mx - self.mouse_shift[0], my - self.mouse_shift[1]))
        top, bottom, border = BTN_STYLES[kind]
        if hover and kind != "disabled":
            top = tuple(min(255, c + 16) for c in top)
            bottom = tuple(min(255, c + 16) for c in bottom)
        radius = 12 if rect.h >= 44 else (10 if rect.h > 30 else 8)
        if rect.h >= 24 and kind != "locked":                       # weicher Schatten unter dem Knopf
            self.screen.blit(soft_shadow(rect.size, radius), (rect.x, rect.y + 2))
        self.screen.blit(rounded_gradient(rect.size, top, bottom, radius), rect.topleft)
        pygame.draw.rect(self.screen, border, rect, 2, border_radius=radius)
        pygame.draw.line(self.screen, tuple(min(255, c + 40) for c in top),
                         (rect.x + radius, rect.y + 2), (rect.right - radius, rect.y + 2), 1)
        if label:
            s = (font or self.font).render(label, True, (140, 144, 160) if kind == "disabled" else WHITE)
            self.screen.blit(s, (rect.centerx - s.get_width() // 2, rect.centery - s.get_height() // 2))

    def stat_row(self, x, y, w, label, text, frac, color=LIGHT_GREEN):
        """Zeile mit Name, Balken und Wert (Codex)."""
        self.screen.blit(self.row_font.render(label, True, DIM), (x, y))
        bx, bw = x + 100, w - 210
        pygame.draw.rect(self.screen, (22, 25, 38), (bx, y + 3, bw, 10), border_radius=5)
        fw = int(bw * max(0.0, min(1.0, frac)))
        if fw > 0:
            pygame.draw.rect(self.screen, color, (bx, y + 3, fw, 10), border_radius=5)
        s = self.row_font.render(text, True, WHITE)
        self.screen.blit(s, (x + w - s.get_width(), y))

    def sprite(self, draw_fn, scale):
        """Zeichnet etwas auf eine 100x100-Fläche und vergrößert es (für die Codex-Vorschau)."""
        surf = pygame.Surface((100, 100), pygame.SRCALPHA)
        draw_fn(surf)
        size = int(100 * scale)
        return pygame.transform.smoothscale(surf, (size, size))

    # ---- Wellen
    @property
    def idle(self):
        """Keine Welle aktiv?"""
        return not self.spawn_queue and not self.enemies

    @property
    def boss_next(self):
        """Kommt als Nächstes die Endboss-Welle?"""
        return not self.endless and (self.wave + 1) in BOSS_WAVES

    def show_banner(self, text, color=WHITE, seconds=3.0):
        self.banner_text, self.banner_color, self.banner_timer = text, color, seconds

    def start_wave(self):
        if self.idle and not self.locked:
            self.wave += 1
            self.spawn_queue = wave_plan(self.wave)
            th = wave_theme(self.wave)
            self.wave_gap = th["gap"]
            # Einnahmen der Welle: festes Gold-Budget, nach Leben auf die Gegner verteilt (mehr Eingänge = etwas mehr)
            boss_wave = self.wave in BOSS_WAVES
            total = sum(eff_hp(k) for k in self.spawn_queue if k not in BOSS_KINDS) or 1.0
            income = wave_income(self.wave) * (0.6 if boss_wave else 1.0) * max(0.8, min(2.0, (MAP_PM / 3.0) ** 0.5))
            self.wave_rewards = {k: max(1, round(income * eff_hp(k) / total)) for k in set(self.spawn_queue) if k not in BOSS_KINDS}
            self.wave_total = len(self.spawn_queue)
            self.spawn_timer = 0
            if boss_wave and not self.endless:
                self.show_banner("ENDBOSS-WELLE!" if self.wave == BOSS_WAVE else "BOSS-WELLE!", (255, 120, 60), 3.5)

    def spawn_enemy(self):
        kind = self.spawn_queue.pop(0)
        path = PATHS[0] if kind in BOSS_KINDS else PATHS[self.spawn_count % len(PATHS)]    # Eingänge reihum
        self.spawn_count += 1
        enemy = Enemy(kind, self.wave, path=path)
        if kind in self.wave_rewards:                           # Gold-Anteil dieser Welle (Endgegner behält seine Belohnung)
            enemy.reward = self.wave_rewards[kind]
        self.enemies.append(enemy)
        if kind in BOSS_KINDS:
            self.show_banner(f"{ENEMY_INFO[kind]['name'].upper()} ERSCHEINT!", (255, 70, 90), 3.5)
            self.spawn_timer = 2.5      # etwas Luft nach dem Boss
        else:
            self.spawn_timer = max(0.22, max(0.4, 0.8 - self.wave * 0.012) * self.wave_gap)    # Abstand je nach Wellen-Thema

    def toggle_auto(self):
        self.auto_start = not self.auto_start
        self.auto_timer = AUTO_DELAY

    def toggle_speed(self):
        self.speed = 3 - self.speed     # 1 <-> 2

    # ---- Türme platzieren / upgraden / verkaufen
    def can_place(self, pos, ttype):
        if self.gold < self.build_cost(ttype):
            return False
        if not (20 <= pos[0] <= WIDTH - 20 and 45 <= pos[1] <= HEIGHT - 20):
            return False
        if self.over_ui(pos) or on_path(pos) or in_obstacle(pos):
            return False
        return all(dist(t.pos, pos) >= TOWER_SPACING for t in self.towers)

    def place_tower(self, pos):
        if self.selected is None:
            return
        ttype = TOWER_TYPES[self.selected]
        if self.can_place(pos, ttype):
            price = self.build_cost(ttype)
            new_tower = Tower(ttype, pos)
            new_tower.invested = price                     # Verkauf zahlt 70 % des wirklich bezahlten Preises
            self.towers.append(new_tower)
            self.gold -= price

    def tower_at(self, pos):
        for t in reversed(self.towers):
            if dist(t.pos, pos) <= 20:
                return t
        return None

    def upgrade_tower(self, tower):
        if tower is None or tower.level >= MAX_LEVEL or self.gold < tower.upgrade_cost:
            return
        self.gold -= tower.upgrade_cost
        tower.invested += tower.upgrade_cost
        tower.level += 1

    def sell_tower(self, tower):
        self.collect_xp()
        self.gold += tower.sell_value
        self.towers.remove(tower)
        self.selected_tower = None

    def select(self, i):
        if not self.tower_unlocked(i):
            self.flash("Gesperrt - im Codex mit Tokens freischalten", LIGHT_RED)
            return
        self.selected_tower = None
        self.selected = None if self.selected == i else i

    # ---- Speichern / Laden / Zurücksetzen / Codex-Fortschritt
    def snapshot(self):
        return dict(gold=self.gold, lives=self.lives, wave=self.wave, endless=self.endless,
                    auto=self.auto_start, speed=self.speed, map=self.cur_map["id"],
                    towers=[dict(t=TOWER_TYPES.index(tw.type), x=tw.pos[0], y=tw.pos[1], level=tw.level,
                                 invested=tw.invested, dmg=round(tw.damage_dealt), mode=tw.mode, skills=sorted(tw.skills))
                              for tw in self.towers])

    def persist(self, auto=False):
        """Schreibt Codex-Fortschritt und Spielstände (optional auch den Autosave) in die Datei."""
        self.collect_xp()
        self.data["meta"] = self.meta
        self.data["kills"] = self.kills
        if auto:
            self.data["autosave"] = self.snapshot()
        return write_data(self.data)

    def can_save(self):
        return self.started and self.idle and not self.locked

    def has_save(self):
        return bool(self.data["saves"]) or isinstance(self.data.get("autosave"), dict)

    def open_slots(self, mode, came_from):
        """Öffnet die Spielstand-Ansicht zum Speichern ("save") oder Laden ("load")."""
        if mode == "save" and not self.can_save():
            self.flash("Speichern ist nur zwischen den Wellen möglich", LIGHT_RED)
            return
        if mode == "load" and not self.has_save():
            self.flash("Kein Spielstand vorhanden", LIGHT_RED)
            return
        self.slot_mode, self.slot_name = mode, ""
        self.slot_confirm, self.reset_ask = None, False
        self.prev_state, self.state = came_from, "slots"

    def save_game(self):
        self.open_slots("save", self.state)

    def slot_entries(self):
        """Einträge der Liste: ("auto", None, daten) und ("save", index, daten)."""
        out = []
        if self.slot_mode == "load" and isinstance(self.data.get("autosave"), dict):
            out.append(("auto", None, dict(name="Autosave", game=self.data["autosave"])))
        out += [("save", i, s) for i, s in enumerate(self.data["saves"])]
        return out

    def store_slot(self, index=None):
        """Speichert unter dem eingegebenen Namen: neuer Platz (index None) oder überschreiben."""
        name = self.slot_name.strip()
        if index is None:
            if len(self.data["saves"]) >= MAX_SAVES:
                self.flash(f"Alle {MAX_SAVES} Plätze belegt - wähle einen zum Überschreiben", LIGHT_RED)
                return
            name = name or f"Spielstand {len(self.data['saves']) + 1}"
        else:
            name = name or self.data["saves"][index]["name"]
        entry = dict(name=name, ts=time.strftime("%d.%m. %H:%M"), game=self.snapshot())
        if index is None:
            self.data["saves"].append(entry)
        else:
            self.data["saves"][index] = entry
        if self.persist():
            self.flash(f"Gespeichert: {name}", LIGHT_GREEN)
        else:
            self.flash("Speichern fehlgeschlagen (Datei nicht beschreibbar)", LIGHT_RED)
        self.state = self.prev_state

    def load_game(self, g):
        """Lädt einen Spielstand (g = gespeicherter Schnappschuss) - auch die zugehörige Karte."""
        mid = g.get("map", "forest") if isinstance(g, dict) else "forest"
        self.maps = self.scan_maps()
        m = next((x for x in self.maps if x["id"] == mid), None)
        if m is None:
            self.flash("Karte dieses Spielstands fehlt (maps-Ordner prüfen)", LIGHT_RED)
            return
        try:
            self.set_map(m)
            self.reset()
            self.gold, self.lives, self.wave = int(g["gold"]), int(g["lives"]), int(g["wave"])
            self.endless = bool(g.get("endless", False))
            self.auto_start = bool(g.get("auto", False))
            self.speed = 2 if g.get("speed") == 2 else 1
            for d in g["towers"]:
                tw = Tower(TOWER_TYPES[int(d["t"])], (int(d["x"]), int(d["y"])))
                tw.level = max(1, min(MAX_LEVEL, int(d["level"])))
                tw.invested = int(d["invested"])
                tw.damage_dealt = tw.xp_mark = float(d.get("dmg", 0))
                tw.mode = d.get("mode", "first") if d.get("mode") in dict(TARGET_MODES) else "first"
                if tw.type["style"] in SKILL_LISTS:
                    keys = {s["key"] for s in SKILL_LISTS[tw.type["style"]]}
                    tw.skills = set(sorted(k for k in d.get("skills", []) if k in keys)[:MAX_SKILLS])
                self.towers.append(tw)
        except (KeyError, IndexError, ValueError, TypeError):
            self.reset()
            self.flash("Spielstand ist beschädigt", LIGHT_RED)
            return
        self.started = True
        self.state = "playing"
        self.flash(f"Spielstand geladen (Welle {self.wave}, {m['name']})", LIGHT_GREEN)

    def do_reset(self, choice):
        """0 = Codex zurücksetzen, 1 = alle Spielstände löschen, 2 = abbrechen."""
        self.reset_ask = False
        if choice == 0:
            self.kills = {}
            self.collect_xp()
            self.meta = dict(tokens=0, towers=[], skills={}, xp={})
            self.flash("Codex und Freischaltungen zurückgesetzt", GOLD)
        elif choice == 1:
            self.data["saves"] = []
            self.data.pop("autosave", None)
            self.flash("Alle Spielstände gelöscht", GOLD)
        else:
            return
        self.persist()
        if choice == 1 and self.slot_mode == "load":
            self.state = self.prev_state

    # ---- Freischalten: Türme (Tokens) und Fähigkeiten (XP + Tokens). Der Fortschritt bleibt in der Speicherdatei.
    def read_meta(self):
        raw = self.data.get("meta") if isinstance(self.data.get("meta"), dict) else {}

        def num(v):
            try:
                return max(0.0, float(v))
            except (TypeError, ValueError):
                return 0.0

        styles = {t["style"] for t in TOWER_TYPES}
        towers = [s for s in raw["towers"] if s in styles] if isinstance(raw.get("towers"), list) else []
        skills = {}
        if isinstance(raw.get("skills"), dict):
            for st, keys in raw["skills"].items():
                if st in SKILL_LISTS and isinstance(keys, list):
                    valid = {s["key"] for s in SKILL_LISTS[st]}
                    skills[st] = [k for k in keys if k in valid]
        xp = {st: num(v) for st, v in raw["xp"].items() if st in styles} if isinstance(raw.get("xp"), dict) else {}
        return dict(tokens=int(num(raw.get("tokens"))), towers=towers, skills=skills, xp=xp)

    def tower_unlocked(self, i):
        style = TOWER_TYPES[i]["style"]
        return style == "archer" or style in self.meta["towers"]

    def skill_unlocked(self, style, key):
        return key in self.meta["skills"].get(style, ())

    def xp_of(self, style):
        return int(self.meta["xp"].get(style, 0))

    def collect_xp(self):
        """Schreibt den seit dem letzten Mal verursachten Schaden jedes Turms als XP seines Turmtyps gut."""
        for t in getattr(self, "towers", []):
            delta = t.damage_dealt - getattr(t, "xp_mark", 0.0)
            if delta > 0:
                st = t.type["style"]
                self.meta["xp"][st] = self.meta["xp"].get(st, 0.0) + delta * XP_PER_DAMAGE
            t.xp_mark = t.damage_dealt

    def award_wave(self):
        """Tokens für eine geschaffte Welle: je weiter man kommt, desto mehr. Gibt die Tokens zurück."""
        before = sum(self.meta["xp"].values())
        self.collect_xp()
        self.last_xp_gain = int(sum(self.meta["xp"].values()) - before)
        gain = 1 + min(self.wave, BOSS_WAVE) // 5
        self.meta["tokens"] += gain
        return gain

    def unlock_tower(self, i):
        tt = TOWER_TYPES[i]
        cost = TOWER_UNLOCK_TOKENS.get(tt["style"], 100)
        if self.tower_unlocked(i):
            return
        if self.meta["tokens"] < cost:
            self.flash(f"Zu wenig Tokens - es fehlen {cost - self.meta['tokens']}", LIGHT_RED)
            return
        self.meta["tokens"] -= cost
        self.meta["towers"].append(tt["style"])
        self.persist()
        self.flash(f"{tt['name']} freigeschaltet!", GOLD, 3.2)

    def unlock_skill(self, style, key):
        sk = skill_def(style, key)
        if sk is None or self.skill_unlocked(style, key):
            return
        if sk.get("needs") and not self.skill_unlocked(style, sk["needs"]):
            self.flash(f"Schalte zuerst frei: {skill_def(style, sk['needs'])['name']}", LIGHT_RED)
            return
        self.collect_xp()
        xp_need, tok_need = skill_unlock_cost(sk)
        if self.xp_of(style) < xp_need:
            self.flash(f"Zu wenig XP - es fehlen {xp_need - self.xp_of(style)} (Türme sammeln XP beim Spielen)", LIGHT_RED)
        elif self.meta["tokens"] < tok_need:
            self.flash(f"Zu wenig Tokens - es fehlen {tok_need - self.meta['tokens']}", LIGHT_RED)
        else:
            self.meta["xp"][style] = self.meta["xp"].get(style, 0.0) - xp_need     # die XP werden abgezogen
            self.meta["tokens"] -= tok_need
            self.meta["skills"].setdefault(style, []).append(key)
            self.persist()
            self.flash(f"{sk['name']} freigeschaltet!", GOLD, 3.2)

    def codex_act(self, act):
        if act[0] == "tower":
            self.unlock_tower(act[1])
        elif act[0] == "skill":
            self.unlock_skill(act[1], act[2])

    def draw_lock(self, x, y, s=1.0):
        """Kleines Vorhängeschloss."""
        col = (215, 218, 232)
        w = max(1, int(2.2 * s))
        pygame.draw.lines(self.screen, col, False, [(x - 5 * s, y - 2 * s), (x - 5 * s, y - 8 * s), (x - 3 * s, y - 11 * s),
                                                    (x + 3 * s, y - 11 * s), (x + 5 * s, y - 8 * s), (x + 5 * s, y - 2 * s)], w)
        pygame.draw.rect(self.screen, col, (x - 8 * s, y - 3 * s, 16 * s, 12 * s), border_radius=max(1, int(3 * s)))
        pygame.draw.circle(self.screen, (60, 64, 82), (int(x), int(y + 2 * s)), max(1, int(2 * s)))

    def draw_locked_tooltip(self, i):
        tt = TOWER_TYPES[i]
        cost = TOWER_UNLOCK_TOKENS.get(tt["style"], 100)
        slot = self.hotbar_rect(i)
        w, h = 262, 78
        box = pygame.Rect(max(10, min(slot.centerx - w // 2, WIDTH - w - 10)), slot.y - h - 14, w, h)
        self.draw_panel(box)
        self.screen.blit(self.font.render(tt["name"], True, WHITE), (box.x + 12, box.y + 8))
        self.draw_lock(box.right - 22, box.y + 24, 0.9)
        self.screen.blit(self.small_font.render("Gesperrt - im Codex freischalten", True, LIGHT_RED), (box.x + 12, box.y + 38))
        self.screen.blit(self.row_font.render(f"Preis: {cost} Tokens (du hast {self.meta['tokens']})", True, GOLD),
                         (box.x + 12, box.y + 57))

    # ---- Codex überarbeitet: Reiter "Werte" / "Fähigkeiten"; XP jedes Turms im Info-Fenster
    def xp_live(self, style):
        """XP-Topf eines Turmtyps inklusive des noch nicht gutgeschriebenen Schadens der laufenden Runde."""
        pool = self.meta["xp"].get(style, 0.0)
        pool += sum(max(0.0, t.damage_dealt - getattr(t, "xp_mark", 0.0))
                    for t in self.towers if t.type["style"] == style) * XP_PER_DAMAGE
        return int(pool)

    def draw_gem(self, x, y, s=1.0):
        """Token-Symbol (kleiner Edelstein)."""
        gem = [(x, y - 9 * s), (x + 8 * s, y), (x, y + 9 * s), (x - 8 * s, y)]
        pygame.draw.polygon(self.screen, (110, 220, 255), gem)
        pygame.draw.polygon(self.screen, (220, 248, 255), [(x, y - 9 * s), (x + 8 * s, y), (x, y)])
        pygame.draw.polygon(self.screen, (40, 110, 150), gem, max(1, int(1.6 * s)))

    def draw_tower_xp(self, t, r, y, right):
        """Info-Fenster im Spiel: XP dieses einzelnen Turms und XP-Topf seines Turmtyps."""
        self.screen.blit(self.row_font.render("XP dieser Turm", True, DIM), (r.x + 10, y))
        s = self.row_font.render(str(int(t.damage_dealt * XP_PER_DAMAGE)), True, GOLD)
        self.screen.blit(s, (right - s.get_width(), y))
        self.screen.blit(self.tiny_font.render(f"Gesamt (alle Türme dieser Art): {self.xp_live(t.type['style'])}",
                                               True, DIM), (r.x + 10, y + 17))

    def codex_view(self, style):
        return "skills" if style in SKILL_LISTS and getattr(self, "codex_sub", "skills") == "skills" else "stats"

    def codex_act(self, act):
        if act[0] == "tower":
            self.unlock_tower(act[1])
        elif act[0] == "skill":
            self.unlock_skill(act[1], act[2])
        elif act[0] == "sub":
            self.codex_sub = act[1]
            self.codex_scroll = 0
        elif act[0] == "level":
            self.codex_level = act[1]

    def draw_token_badge(self):
        """Codex, oben: Tokens."""
        r = pygame.Rect(520, 28, 190, 34)
        self.draw_panel(r, (38, 43, 62), (24, 28, 42), radius=17, shadow=False)
        self.draw_gem(r.x + 20, r.centery, 1.0)
        s = self.small_font.render(f"{self.meta['tokens']} Tokens", True, WHITE)
        self.screen.blit(s, (r.x + 38, r.centery - s.get_height() // 2))

    def draw_codex_tower_header(self, d, sel, locked):
        """Kopfbereich eines Turms im Codex: Bild links, Name rechts (alles in eigenen Spalten, ohne Überlappung)."""
        tt = TOWER_TYPES[sel]
        cx, cy = d.x + 66, d.y + 62
        pygame.draw.circle(self.screen, (22, 25, 38), (cx, cy), 52)
        pygame.draw.circle(self.screen, PANEL_BORDER, (cx, cy), 52, 2)
        lvl = 1 if locked else self.codex_level
        spr = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.8, lvl), 1.0)
        if locked:
            spr.set_alpha(55)
        self.screen.blit(spr, spr.get_rect(center=(cx, cy)))
        if locked:
            self.draw_lock(cx, cy + 4, 1.9)
        self.screen.blit(self.head_font.render(tt["name"], True, (150, 156, 176) if locked else WHITE), (d.x + 132, d.y + 10))
        return tt

    def draw_codex_locked_tower(self, d, tick, sel):
        tt = self.draw_codex_tower_header(d, sel, True)
        cost = TOWER_UNLOCK_TOKENS.get(tt["style"], 100)
        have = self.meta["tokens"]
        self.screen.blit(self.small_font.render("Gesperrt", True, LIGHT_RED), (d.x + 132, d.y + 44))
        t1 = self.small_font.render(f"Preis: {cost}", True, GOLD)
        self.screen.blit(t1, (d.x + 132, d.y + 66))
        self.draw_gem(d.x + 132 + t1.get_width() + 14, d.y + 74, 0.9)
        t2 = self.small_font.render(f"Du hast: {have}", True, WHITE if have >= cost else LIGHT_RED)
        self.screen.blit(t2, (d.x + 132 + t1.get_width() + 32, d.y + 66))
        btn = pygame.Rect(d.x + 132, d.y + 96, 250, 44)
        self.draw_button(btn, f"Freischalten  -  {cost} Tokens", "primary" if have >= cost else "disabled", font=self.small_font)
        self.codex_btns.append((btn, ("tower", sel)))
        y = d.y + 158
        if have < cost:
            self.screen.blit(self.row_font.render(f"Dir fehlen noch {cost - have} Tokens.", True, LIGHT_RED), (d.x + 18, y))
            y += 24
        for line in wrap_text(TOWER_INFO[sel], self.small_font, d.w - 36):
            self.screen.blit(self.small_font.render(line, True, WHITE), (d.x + 18, y))
            y += 22
        y += 10
        for line in wrap_text("Tokens bekommst du für jede geschaffte Welle - je weiter du in einer Karte kommst, "
                              "desto mehr.", self.row_font, d.w - 36):
            self.screen.blit(self.row_font.render(line, True, DIM), (d.x + 18, y))
            y += 18
        self.codex_content_h = y + 24

    def draw_codex_stats(self, d, y, sel):
        """Reiter 'Werte': Beschreibung, Werte-Balken der gewählten Stufe, Upgrade-Preis."""
        tt, x, w = TOWER_TYPES[sel], d.x + 18, d.w - 36
        for line in wrap_text(TOWER_INFO[sel], self.small_font, w):
            self.screen.blit(self.small_font.render(line, True, WHITE), (x, y))
            y += 22
        y += 12
        lvl = self.codex_level
        cur = level_stats(tt, lvl)
        fr = dict(Schaden=cur["damage"] / self.tower_max["damage"], Reichweite=cur["range"] / self.tower_max["range"],
                  Feuerrate=(1 / cur["cooldown"]) / self.tower_max["rate"],
                  DPS=(cur["damage"] * cur["shots"] / cur["cooldown"]) / self.tower_max["dps"])
        fr["Fläche"] = cur["splash"] / 90
        fr["Verlangs."] = cur["slow"] / 0.75
        fr["Ziele"] = cur["chain"] / 6
        fr["Schaden/Kugel"] = fr["Schaden"]
        fr["Kugeln"] = cur["shots"] / 3
        for label, value, _ in stat_rows(cur):
            self.screen.blit(self.row_font.render(label, True, DIM), (x, y))
            bx, bw = x + 118, w - 118 - 80
            pygame.draw.rect(self.screen, (22, 25, 38), (bx, y + 3, bw, 10), border_radius=5)
            fw = int(bw * max(0.0, min(1.0, fr.get(label, 0.5))))
            if fw > 0:
                pygame.draw.rect(self.screen, LIGHT_GREEN, (bx, y + 3, fw, 10), border_radius=5)
            v = self.row_font.render(value, True, WHITE)
            self.screen.blit(v, (x + w - v.get_width(), y))
            y += 26
        info = f"Upgrade auf Lv {lvl + 1}: {upgrade_cost(tt['cost'], lvl)} Gold" if lvl < MAX_LEVEL else "Maximales Level erreicht"
        self.screen.blit(self.small_font.render(info, True, YELLOW), (x, y + 8))
        return y + 34

    def draw_codex_skills(self, d, y):
        """Reiter 'Fähigkeiten': jede Fähigkeit des Turms mit Beschreibung, Preis (XP + Tokens) und Knopf."""
        sel = self.codex_sel["towers"]
        tt = TOWER_TYPES[sel]
        style = tt["style"]
        x, w = d.x + 18, d.w - 36
        a = self.small_font.render(f"XP {tt['name']}: {self.xp_of(style)}", True, GOLD)
        self.screen.blit(a, (x, y))
        tok = self.small_font.render(f"{self.meta['tokens']} Tokens", True, WHITE)
        self.screen.blit(tok, (x + w - tok.get_width(), y))
        self.draw_gem(x + w - tok.get_width() - 14, y + 8, 0.9)
        y += 26
        for line in wrap_text("Freigeschaltete Fähigkeiten kaufst du im Spiel mit Gold am Turm. Der Turm sammelt XP, "
                              "während du spielst - beim Freischalten werden XP und Tokens abgezogen.", self.tiny_font, w):
            self.screen.blit(self.tiny_font.render(line, True, DIM), (x, y))
            y += 15
        y += 10
        for sk in SKILL_LISTS[style]:
            row = pygame.Rect(x, y, w, 70)
            owned = self.skill_unlocked(style, sk["key"])
            need = sk.get("needs")
            blocked = bool(need) and not self.skill_unlocked(style, need)
            xp_need, tok_need = skill_unlock_cost(sk)
            ok_xp, ok_tok = self.xp_of(style) >= xp_need, self.meta["tokens"] >= tok_need
            self.draw_button(row, "", "active" if owned else ("locked" if blocked else "normal"), hover=False)
            self.draw_skill_icon(sk["key"], (row.x + 22, row.centery), (104, 110, 132) if blocked else WHITE)
            self.screen.blit(self.small_font.render(sk["name"], True, (130, 136, 156) if blocked else WHITE), (row.x + 42, row.y + 5))
            for j, line in enumerate(wrap_text(sk["desc"], self.tiny_font, row.w - 42 - 134)[:3]):
                self.screen.blit(self.tiny_font.render(line, True, (110, 116, 136) if blocked else (190, 194, 210)),
                                 (row.x + 42, row.y + 25 + j * 14))
            btn = pygame.Rect(row.right - 126, row.centery - 22, 118, 44)
            if owned:
                s = self.small_font.render("Freigeschaltet", True, WHITE)
                self.screen.blit(s, (btn.centerx - s.get_width() // 2, btn.centery - s.get_height() // 2))
            elif blocked:
                self.draw_button(btn, "", "disabled")
                p = self.tiny_font.render("Erst freischalten:", True, DIM)
                q = self.tiny_font.render(skill_def(style, need)["name"], True, WHITE)
                self.screen.blit(p, (btn.centerx - p.get_width() // 2, btn.y + 7))
                self.screen.blit(q, (btn.centerx - q.get_width() // 2, btn.y + 23))
                self.codex_btns.append((btn, ("skill", style, sk["key"])))
            else:
                can = ok_xp and ok_tok
                self.draw_button(btn, "", "primary" if can else "disabled")
                t = self.row_font.render("Freischalten", True, WHITE if can else (150, 154, 170))
                self.screen.blit(t, (btn.centerx - t.get_width() // 2, btn.y + 5))
                px = self.tiny_font.render(f"{xp_need} XP", True, LIGHT_GREEN if ok_xp else LIGHT_RED)
                pt = self.tiny_font.render(str(tok_need), True, LIGHT_GREEN if ok_tok else LIGHT_RED)
                self.screen.blit(px, (btn.x + 8, btn.y + 26))
                self.screen.blit(pt, (btn.right - 8 - pt.get_width(), btn.y + 26))
                self.draw_gem(btn.right - 8 - pt.get_width() - 9, btn.y + 33, 0.6)
                self.codex_btns.append((btn, ("skill", style, sk["key"])))
            y += 74
        return y

    def draw_codex_detail(self, d, tick):
        if self.codex_tab != "towers":
            return self._draw_codex_detail_base(d, tick)
        sel = self.codex_sel["towers"]
        if not self.tower_unlocked(sel):
            return self.draw_codex_locked_tower(d, tick, sel)
        tt = self.draw_codex_tower_header(d, sel, False)
        style = tt["style"]
        self.screen.blit(self.small_font.render(f"Bau: {tt['cost']} Gold", True, GOLD), (d.x + 132, d.y + 44))
        self.screen.blit(self.tiny_font.render("Stufe ansehen (Tasten 1-4):", True, DIM), (d.x + 132, d.y + 66))
        for lv in range(1, MAX_LEVEL + 1):
            b = pygame.Rect(d.x + 132 + (lv - 1) * 56, d.y + 84, 50, 28)
            self.draw_button(b, f"Lv {lv}", "select" if lv == self.codex_level else "normal", font=self.small_font)
            self.codex_btns.append((b, ("level", lv)))
        y = d.y + 126
        view = self.codex_view(style)
        if style in SKILL_LISTS:
            owned = len(self.meta["skills"].get(style, []))
            for k, (key, label) in enumerate((("stats", "Werte"),
                                              ("skills", f"Fähigkeiten  {owned}/{len(SKILL_LISTS[style])}"))):
                b = pygame.Rect(d.x + 18 + k * 218, y, 210, 32)
                self.draw_button(b, label, "select" if view == key else "normal", font=self.small_font)
                self.codex_btns.append((b, ("sub", key)))
            y += 44
        if view == "skills":
            self.codex_content_h = self.draw_codex_skills(d, y) + 16
        else:
            self.codex_content_h = self.draw_codex_stats(d, y, sel) + 16

    def draw_codex_card(self, i, item, tick):
        if self.codex_tab != "towers":
            return self._draw_codex_card_base(i, item, tick)
        tt = TOWER_TYPES[item]
        rect = self.codex_card_rect(i)
        unlocked = self.tower_unlocked(item)
        self.draw_button(rect, "", "select" if self.codex_sel["towers"] == i else ("normal" if unlocked else "locked"))
        icon = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.6, self.codex_level if unlocked else 1), 0.72)
        if not unlocked:
            icon.set_alpha(55)
        self.screen.blit(icon, icon.get_rect(center=(rect.centerx, rect.y + 38)))
        if not unlocked:
            self.draw_lock(rect.centerx, rect.y + 42, 1.1)
        txt = self.tiny_font.render(tt["name"] if unlocked else "Gesperrt", True, WHITE if unlocked else (130, 136, 156))
        self.screen.blit(txt, (rect.centerx - txt.get_width() // 2, rect.bottom - 18))

    def register_kill(self, kind):
        """Zählt einen besiegten Gegner; der erste Sieg schaltet ihn im Codex frei."""
        first = self.kills.get(kind, 0) == 0
        self.kills[kind] = self.kills.get(kind, 0) + 1
        if first:
            self.flash(f"Codex: {ENEMY_INFO[kind]['name']} freigeschaltet!", GOLD, 3.2)
            self.persist()

    # ---- Hauptmenü
    def open_codex(self, came_from):
        self.collect_xp()
        self.prev_state = came_from
        self.state = "codex"

    def menu_buttons(self):
        """Liste aus (Aktion, Beschriftung, Stil, aktiv?, Rechteck) der Hauptmenü-Knöpfe."""
        out = []
        if self.started and not self.locked:
            primary = [("continue", "Weiterspielen", "primary"), ("new", "Neues Spiel", "normal")]
        else:
            primary = [("new", "Spiel starten", "primary")]
        top = 244
        for key, label, kind in primary:
            out.append((key, label, kind, True, pygame.Rect(WIDTH // 2 - 150, top, 300, 46)))
            top += 54
        top += 6
        small = [("save", "Speichern", self.can_save()), ("load", "Laden", self.has_save()),
                 ("codex", "Codex", True), ("help", "Anleitung", True),
                 ("fullscreen", f"Vollbild: {'AN' if self.fullscreen else 'AUS'}", True),
                 ("quit", "Beenden", True)]
        for i, (key, label, enabled) in enumerate(small):
            rect = pygame.Rect(WIDTH // 2 - 205 + (i % 2) * 210, top + (i // 2) * 50, 200, 42)
            out.append((key, label, "danger" if key == "quit" else "normal", enabled, rect))
        return out

    def menu_action(self, key):
        """Führt einen Menü-Knopf aus. Gibt False zurück, wenn das Spiel beendet werden soll."""
        if key == "continue":
            self.state = "playing"
        elif key == "new":
            self.open_maps()                 # erst eine Karte wählen
        elif key == "save":
            self.save_game()
        elif key == "load":
            self.open_slots("load", "menu")
        elif key == "codex":
            self.open_codex("menu")
        elif key == "help":
            self.state = "help"
        elif key == "fullscreen":
            self.toggle_fullscreen()
        elif key == "quit":
            return False
        return True

    def menu_event(self, event):
        buttons = self.menu_buttons()
        if event.type == pygame.KEYDOWN:
            if event.key == pygame.K_ESCAPE:
                if self.started and not self.locked:
                    self.state = "playing"
                    return True
                return False
            if event.key in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
                return self.menu_action(buttons[0][0])
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            for key, _, _, enabled, rect in buttons:
                if rect.collidepoint(event.pos):
                    if not enabled:
                        if key == "save":
                            self.flash("Speichern ist nur zwischen den Wellen möglich", LIGHT_RED)
                        return True
                    return self.menu_action(key)
        return True

    def back_rect(self):
        return pygame.Rect(WIDTH // 2 - 100, 532, 200, 42)

    def help_event(self, event):
        if event.type == pygame.KEYDOWN and event.key in (pygame.K_ESCAPE, pygame.K_RETURN, pygame.K_BACKSPACE):
            self.state = "menu"
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1 and self.back_rect().collidepoint(event.pos):
            self.state = "menu"

    def update_menu(self, dt):
        """Im Hauptmenü laufen ein paar Gegner über die Karte, die Türme schauen ihnen nach."""
        self.menu_time += dt
        for f in self.fireflies:
            f[2] += dt
            f[0] = (f[0] + math.cos(f[2] * 0.7) * f[3] * dt) % WIDTH
            f[1] = (f[1] + math.sin(f[2] * 0.9) * f[3] * 0.5 * dt - 3 * dt) % HEIGHT
        self.demo_timer -= dt
        if self.demo_timer <= 0:
            kind = "boss" if random.random() < 0.05 else random.choice(
                ["normal", "normal", "fast", "tank", "healer", "berserker", "ghost", "splitter", "phaser", "shield"])
            self.demo_enemies.append(Enemy(kind, 6 + random.randint(0, 4), path=self.menu_path))
            self.demo_timer = random.uniform(0.9, 1.8)
        for e in self.demo_enemies:
            e.update(dt)
        self.demo_enemies = [e for e in self.demo_enemies if not e.reached_end]

    # ---- Codex (Eingaben)
    def codex_items(self):
        return list(ENEMY_TYPES) if self.codex_tab == "enemies" else list(range(len(TOWER_TYPES)))

    def codex_cols(self):
        return 3 if self.codex_tab == "enemies" else 2

    def codex_tab_rect(self, i):
        return pygame.Rect(230 + i * 134, 28, 126, 36)

    def codex_list_view(self):
        return pygame.Rect(44, 88, 332, 360)

    def codex_card_rect(self, i):
        cols = self.codex_cols()
        return pygame.Rect(52 + (i % cols) * 106, 96 + (i // cols) * 106 - self.codex_list_scroll, 98, 98)

    def codex_list_max_scroll(self):
        rows = (len(self.codex_items()) + self.codex_cols() - 1) // self.codex_cols()
        return max(0, rows * 106 - self.codex_list_view().h)

    def codex_detail_max_scroll(self):
        return max(0, self.codex_content_h - (self.codex_detail_rect().h - 8))

    def codex_fix_list(self):
        """Hält die gewählte Karte im sichtbaren Bereich der Liste."""
        i = self.codex_sel[self.codex_tab]
        top = (i // self.codex_cols()) * 106
        view_h = self.codex_list_view().h
        if top < self.codex_list_scroll:
            self.codex_list_scroll = top
        elif top + 106 > self.codex_list_scroll + view_h:
            self.codex_list_scroll = top + 106 - view_h
        self.codex_list_scroll = max(0, min(self.codex_list_scroll, self.codex_list_max_scroll()))

    def codex_detail_rect(self):
        return pygame.Rect(384, 80, 466, 490)

    def codex_level_rect(self, d, level):
        return pygame.Rect(-2000, -2000, 1, 1)

    def codex_back_rect(self):
        return pygame.Rect(52, 524, 312, 42)

    def codex_event(self, event):
        if event.type == pygame.MOUSEWHEEL:                      # Mausrad: Detailansicht oder Liste scrollen
            if self.codex_detail_rect().collidepoint(pygame.mouse.get_pos()):
                self.codex_scroll = max(0, min(self.codex_scroll - event.y * 45, self.codex_detail_max_scroll()))
            else:
                self.codex_list_scroll = max(0, min(self.codex_list_scroll - event.y * 45, self.codex_list_max_scroll()))
            return
        if event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_ESCAPE, pygame.K_BACKSPACE, pygame.K_i):
                self.state = self.prev_state
            elif event.key == pygame.K_TAB:
                self.codex_tab = "enemies" if self.codex_tab == "towers" else "towers"
                self.codex_scroll = self.codex_list_scroll = 0
            elif event.key in (pygame.K_LEFT, pygame.K_RIGHT, pygame.K_UP, pygame.K_DOWN):
                cols = self.codex_cols()
                step = {pygame.K_LEFT: -1, pygame.K_RIGHT: 1, pygame.K_UP: -cols, pygame.K_DOWN: cols}[event.key]
                n = len(self.codex_items())
                self.codex_sel[self.codex_tab] = max(0, min(n - 1, self.codex_sel[self.codex_tab] + step))
                self.codex_scroll = 0
                self.codex_fix_list()
            elif event.key in (pygame.K_1, pygame.K_2, pygame.K_3, pygame.K_4) and self.codex_tab == "towers":
                self.codex_level = event.key - pygame.K_0
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            pos = event.pos
            for i, (key, _) in enumerate(self.CODEX_TABS):
                if self.codex_tab_rect(i).collidepoint(pos):
                    self.codex_tab = key
                    self.codex_scroll = self.codex_list_scroll = 0
                    return
            dd = self.codex_detail_rect()
            if dd.collidepoint(pos):
                for brect, act in self.codex_btns:
                    if brect.move(dd.x, dd.y + 4 - self.codex_scroll).collidepoint(pos):
                        self.codex_act(act)
                        return
            if self.codex_back_rect().collidepoint(pos):
                self.state = self.prev_state
                return
            for i in range(len(self.codex_items())):
                if self.codex_list_view().collidepoint(pos) and self.codex_card_rect(i).collidepoint(pos):
                    self.codex_sel[self.codex_tab] = i
                    self.codex_scroll = 0
                    return
            if self.codex_tab == "towers":
                d = self.codex_detail_rect()
                for lvl in range(1, MAX_LEVEL + 1):
                    if d.collidepoint(pos) and self.codex_level_rect(d, lvl).move(0, 4 - self.codex_scroll).collidepoint(pos):
                        self.codex_level = lvl
                        return

    # ---- Eingaben im Spiel
    def handle_events(self):
        for event in pygame.event.get():
            if event.type == pygame.QUIT:
                return False
            if event.type == pygame.KEYDOWN and event.key == pygame.K_F11:
                self.toggle_fullscreen()
                continue
            if self.state == "menu":
                if not self.menu_event(event):
                    return False
            elif self.state == "maps":
                self.maps_event(event)
            elif self.state == "help":
                self.help_event(event)
            elif self.state == "codex":
                self.codex_event(event)
            elif self.state == "slots":
                self.slots_event(event)
            else:
                self.game_event(event)
        return True

    def game_event(self, event):
        if event.type == pygame.KEYDOWN:
            if event.key == pygame.K_ESCAPE:
                self.state = "menu"                 # zurück ins Hauptmenü (Spiel bleibt pausiert)
                return
            if event.key == pygame.K_SPACE:
                self.start_wave()
            if event.key == pygame.K_a:
                self.toggle_auto()
            if event.key == pygame.K_f:
                self.toggle_speed()
            if event.key == pygame.K_s:
                self.save_game()
                return
            if event.key == pygame.K_i:
                self.open_codex("playing")
                return
            if event.key == pygame.K_1:
                self.select(0)
            if event.key == pygame.K_2:
                self.select(1)
            if event.key == pygame.K_3:
                self.select(2)
            if event.key == pygame.K_4:
                self.select(3)
            if event.key == pygame.K_u and not self.locked:
                self.upgrade_tower(self.selected_tower)
            if event.key == pygame.K_t and self.selected_tower is not None:      # Zielart wechseln
                keys = [k for k, _ in TARGET_MODES]
                self.selected_tower.mode = keys[(keys.index(self.selected_tower.mode) + 1) % len(keys)]
            if event.key == pygame.K_r and self.locked:
                self.reset()
            if event.key == pygame.K_c and self.victory:
                self.end_action("endless")
        if event.type == pygame.MOUSEBUTTONDOWN:
            if event.button == 1:
                self.left_click(event.pos)
            elif event.button == 3:
                self.selected = None
                self.selected_tower = None

    def end_buttons(self):
        """Knöpfe unter der Sieg- bzw. Game-Over-Anzeige: (Aktion, Text, Stil, Rechteck)."""
        x, y = WIDTH // 2 - 150, HEIGHT // 2 + 66
        if self.victory:
            items = [("endless", "Endlos weiterspielen", "primary"), ("menu", "Gewonnen - Hauptmenü", "normal")]
        else:
            items = [("restart", "Neustart", "primary")]
            if self.has_save():
                items.append(("load", "Spielstand laden", "normal"))
            items.append(("menu", "Hauptmenü", "normal"))
        return [(key, label, kind, pygame.Rect(x, y + i * 54, 300, 46)) for i, (key, label, kind) in enumerate(items)]

    def end_action(self, key):
        if key == "endless":
            self.victory = False
            self.endless = True
            self.show_banner("Endlos-Modus!", GOLD, 2.5)
        elif key == "restart":
            self.reset()
        elif key == "load":
            self.open_slots("load", "playing")
        elif key == "menu":
            self.state = "menu"

    def left_click(self, pos):
        # -1. Auswahlmenü "Ziel" ist offen: Eintrag wählen oder (Klick daneben) schließen
        if self.target_open and self.selected_tower is not None:
            for i, (key, _) in enumerate(TARGET_MODES):
                if self.target_opt_rect(i).collidepoint(pos):
                    self.selected_tower.mode = key
                    self.target_open = False
                    return
            self.target_open = False
            if self.target_rect().collidepoint(pos) or self.target_popup_rect().collidepoint(pos):
                return
        # 0. Siegesanzeige / Game Over
        if self.locked:
            for key, _, _, rect in self.end_buttons():
                if rect.collidepoint(pos):
                    self.end_action(key)
                    return
        # 1. Knöpfe oben rechts
        if self.save_rect().collidepoint(pos):
            self.save_game()
            return
        if self.codex_rect().collidepoint(pos):
            self.open_codex("playing")
            return
        if self.auto_rect().collidepoint(pos):
            self.toggle_auto()
            return
        if self.speed_rect().collidepoint(pos):
            self.toggle_speed()
            return
        # 2. Wellen-Knopf und Turmleiste
        if self.wave_btn_rect().collidepoint(pos):
            self.start_wave()
            return
        if self.hotbar_area().collidepoint(pos):
            for i in range(len(TOWER_TYPES)):
                if self.hotbar_rect(i).collidepoint(pos) and not self.locked:
                    self.select(i)
            return
        # 3. Info-Panel des ausgewählten Turms
        if self.selected_tower is not None and self.info_rect().collidepoint(pos):
            if self.close_rect().collidepoint(pos):
                self.selected_tower = None
            elif not self.locked and self.target_rect().collidepoint(pos):
                self.target_open = True
            elif not self.locked and self.skill_hit(pos) is not None:
                self.buy_skill(self.selected_tower, self.skill_hit(pos))
            elif not self.locked and self.upgrade_rect().collidepoint(pos):
                self.upgrade_tower(self.selected_tower)
            elif not self.locked and self.sell_rect().collidepoint(pos):
                self.sell_tower(self.selected_tower)
            return
        if self.locked:
            return
        # 4. Klick auf einen vorhandenen Turm -> Infos anzeigen
        tower = self.tower_at(pos)
        if tower is not None:
            self.selected_tower = tower
            self.selected = None
            self.target_open = False
            return
        # 5. Sonst: Turm bauen oder Auswahl aufheben
        if self.selected is not None:
            self.place_tower(pos)
        else:
            self.selected_tower = None

    # ---- Update
    def update(self, dt):
        # Menü gleitet sanft auf/zu
        target = 0 if self.menu_open else -PANEL_W
        self.menu_x += (target - self.menu_x) * min(1, dt * 14)
        if abs(target - self.menu_x) < 0.5:
            self.menu_x = target

        self.banner_timer = max(0.0, self.banner_timer - dt)
        if self.locked:
            return

        # Autostart: kurze Pause nach jeder Welle, dann geht es automatisch weiter
        if self.auto_start and self.idle:
            self.auto_timer -= dt
            if self.auto_timer <= 0:
                self.start_wave()
        else:
            self.auto_timer = AUTO_DELAY

        if self.spawn_queue:
            self.spawn_timer -= dt
            if self.spawn_timer <= 0:
                self.spawn_enemy()

        helpers = []
        for e in self.enemies:
            e.update(dt)
            if e.kind in BOSS_KINDS:                   # Bosse rufen Helfer
                e.summon_timer -= dt
                if e.summon_timer <= 0:
                    e.summons += 1
                    if e.kind == "boss":
                        e.summon_timer = 5.0 if e.enraged else 7.0
                        kinds = ["fast"] * (3 if e.enraged else 2)
                        if e.summons % 3 == 0:
                            kinds.append("healer")
                    else:                                  # Endboss: stärkere Verstärkung
                        e.summon_timer = 4.0 if e.enraged else 6.0
                        kinds = ["berserker", "ghost"] + (["healer"] if e.summons % 2 == 0 else []) \
                            + (["shield"] if e.summons % 3 == 0 else [])
                    for kind in kinds:
                        h = Enemy(kind, self.wave, pos=(e.x, e.y), target=e.target, path=e.path)
                        h.reward = 3                       # Helfer geben kaum Gold
                        helpers.append(h)
        self.enemies.extend(helpers)

        # Heiler heilen alle Gegner in ihrer Nähe (Boss nur schwach)
        for h in self.enemies:
            if h.kind != "healer" or h.hp <= 0:
                continue
            for o in self.enemies:
                if o is not h and o.hp > 0 and dist(h.pos, o.pos) <= h.heal_radius:
                    rate = 0.01 if o.kind in BOSS_KINDS else 0.03
                    o.hp = min(o.max_hp, o.hp + o.max_hp * rate * dt)

        jammers = [e for e in self.enemies if e.kind == "jammer" and e.hp > 0]      # Störsender bremsen Türme in der Nähe
        for t in self.towers:
            t.jammed = any(dist(t.pos, j.pos) <= j.jam_radius for j in jammers)
        for t in self.towers:
            t.update(dt, self.enemies, self.bullets, self.bolts)
        for b in self.bullets:
            b.update(dt, self.enemies, self.effects)
        for fx in self.effects:
            fx[2] -= dt
        for bolt in self.bolts:
            bolt[1] -= dt
        for f in self.floats:
            f[1] -= 28 * dt
            f[3] -= dt

        spawned = []
        for e in self.enemies:
            if e.reached_end:
                self.lives -= e.leak
            elif e.hp <= 0:
                self.gold += e.reward
                self.floats.append([e.x, e.y - 12, f"+{e.reward}", 1.0])
                self.register_kill(e.kind)
                if e.kind == "splitter" and not e.risen:               # Teiler zerfällt in zwei Läufer
                    for _ in range(2):
                        child = Enemy("fast", self.wave, pos=(e.x, e.y), target=e.target, path=e.path)
                        child.max_hp = child.hp = e.max_hp * 0.35
                        child.reward = 3
                        child.speed *= 0.85
                        spawned.append(child)
                    self.effects.append([e.pos, 22, 0.3, (250, 220, 120)])
                if e.kind not in BOSS_KINDS and e.kind != "necro" and not e.risen and any(
                        n.kind == "necro" and n.hp > 0 for n in self.enemies):
                    self.corpses.append(dict(x=e.x, y=e.y, kind=e.kind, hp=e.max_hp * 0.4, target=e.target,
                                             path=e.path, age=0.0))
                if False:                                    # (alte Sofort-Wiedererweckung - ersetzt durch das Leichen-System)      # Totenbeschwörer erweckt Gefallene
                    for n in self.enemies:
                        if (n.kind == "necro" and n.hp > 0 and n.revive_cd <= 0 and n.revives < 6
                                and dist(n.pos, e.pos) <= 130):
                            skel = Enemy(e.kind, self.wave, pos=(e.x, e.y), target=e.target, path=e.path)
                            skel.max_hp = skel.hp = e.max_hp * 0.4
                            skel.max_shield = skel.shield = 0.0
                            skel.reward = 0
                            skel.risen = True
                            spawned.append(skel)
                            n.revives += 1
                            n.revive_cd = 3.0
                            self.effects.append([e.pos, 26, 0.4, (110, 240, 150)])
                            break
                if e.kind in BOSS_KINDS:
                    for rr, tt in ((80, 0.6), (55, 0.45), (30, 0.3)):
                        self.effects.append([e.pos, rr, tt, ORANGE])
                    if e.kind == "overlord":               # Endboss besiegt -> Sieg!
                        self.victory = True
                        bonus = self.victory_bonus()
                        gain = self.award_wave() + bonus
                        self.meta["tokens"] += bonus
                        self.run_tokens_gain += bonus
                        self.victory_bonus_tokens = bonus
                        self.flash(f"Sieg! +{gain} Tokens", GOLD, 4.0)
                        self.persist()
                    else:
                        self.show_banner(f"{ENEMY_INFO[e.kind]['name']} besiegt!", GOLD, 3.0)
        # Totenbeschwörer: erweckt alle 3,5 s die nächste Leiche in seiner Nähe als Skelett (bis zu 8-mal)
        for c in self.corpses:
            c["age"] += dt
        self.corpses = [c for c in self.corpses if c["age"] < 10.0][-24:]
        for n in self.enemies:
            if n.kind != "necro" or n.hp <= 0 or n.revives >= 8 or n.revive_cd > 0 or n.stun_timer > 0:
                continue
            near = [c for c in self.corpses if dist((c["x"], c["y"]), n.pos) <= 170]
            if not near:
                continue
            c = min(near, key=lambda c: dist((c["x"], c["y"]), n.pos))
            self.corpses.remove(c)
            skel = Enemy(c["kind"], self.wave, pos=(c["x"], c["y"]), target=c["target"], path=c["path"])
            skel.max_hp = skel.hp = c["hp"]
            skel.max_shield = skel.shield = 0.0
            skel.reward = 0
            skel.risen = True
            spawned.append(skel)
            n.revives += 1
            n.revive_cd = 3.5
            self.effects.append([(c["x"], c["y"]), 28, 0.45, (110, 240, 150)])
            self.bolts.append([[n.pos, (c["x"], c["y"])], 0.35, 1])
        self.enemies = [e for e in self.enemies if e.hp > 0 and not e.reached_end] + spawned
        self.bullets = [b for b in self.bullets if b.alive]
        self.effects = [fx for fx in self.effects if fx[2] > 0]
        self.bolts = [b for b in self.bolts if b[1] > 0]
        self.floats = [f for f in self.floats if f[3] > 0][-60:]

        if self.lives <= 0:
            self.lives = 0
            self.persist()
            self.game_over = True
            self.victory = False

        # Welle geschafft -> automatisch speichern
        busy = bool(self.spawn_queue or self.enemies)
        if self.was_busy and not busy and not self.locked and self.wave > 0:
            gain = self.award_wave()
            if self.persist(True):
                self.flash(f"Welle {self.wave} geschafft: +{gain} Tokens, +{self.last_xp_gain} XP - gespeichert", LIGHT_GREEN)
        self.was_busy = busy

    # ---- Zeichnen
    def hovered_menu_tower(self):
        """Index des Turms in der Turmleiste, über dem die Maus gerade ist (oder None)."""
        mouse = pygame.mouse.get_pos()
        for i in range(len(TOWER_TYPES)):
            if self.hotbar_rect(i).collidepoint(mouse):
                return i
        return None

    def draw_hotbar(self):
        """Turmleiste unten in der Mitte: immer sichtbar, Tasten 1-4."""
        self.draw_panel(self.hotbar_area(), (38, 43, 62, 218), (22, 26, 40, 218), radius=14)
        hover = self.hovered_menu_tower()
        for i, tt in enumerate(TOWER_TYPES):
            r = self.hotbar_rect(i)
            affordable = self.gold >= self.build_cost(tt) and self.tower_unlocked(i)
            kind = "select" if self.selected == i else ("normal" if affordable else "locked")
            self.draw_button(r, "", kind, hover=(hover == i))
            icon = self.sprite(lambda s, tt=tt: draw_tower(s, tt, (50, 50), -1.1, 0.7, 1), 0.72)
            if not affordable:
                icon.set_alpha(100)
            self.screen.blit(icon, icon.get_rect(center=(r.centerx, r.y + 28)))
            if not self.tower_unlocked(i):
                self.draw_lock(r.centerx, r.y + 30, 0.9)
            badge = pygame.Rect(r.x + 5, r.y + 5, 16, 16)
            pygame.draw.rect(self.screen, (20, 24, 36), badge, border_radius=5)
            n = self.tiny_font.render(str(i + 1), True, YELLOW if self.selected == i else DIM)
            self.screen.blit(n, (badge.centerx - n.get_width() // 2, badge.centery - n.get_height() // 2))
            col = LIGHT_GREEN if affordable else LIGHT_RED
            pygame.draw.circle(self.screen, GOLD, (r.x + 24, r.bottom - 12), 5)
            pygame.draw.circle(self.screen, (170, 130, 30), (r.x + 24, r.bottom - 12), 5, 1)
            self.screen.blit(self.small_font.render(str(self.build_cost(tt)), True, col), (r.x + 34, r.bottom - 20))

    def draw_wave_panel(self):
        """Unten rechts: Knopf zum Starten der nächsten Welle bzw. Fortschritt der laufenden Welle."""
        if self.locked:
            return
        r = self.wave_btn_rect()
        if self.idle:
            if self.auto_start:
                label = (f"BOSS in {max(self.auto_timer, 0):.1f} s" if self.boss_next
                         else f"Welle {self.wave + 1} in {max(self.auto_timer, 0):.1f} s")
                kind = "danger" if self.boss_next else "active"
            else:
                label = "BOSS starten" if self.boss_next else f"Welle {self.wave + 1} starten"
                kind = "danger" if self.boss_next else "primary"
            self.draw_button(r, "", kind)
            tx, cy = r.x + 24, r.centery
            pygame.draw.polygon(self.screen, WHITE, [(tx - 7, cy - 10), (tx - 7, cy + 10), (tx + 10, cy)])
            s = self.small_font.render(label, True, WHITE)
            self.screen.blit(s, (r.x + 42 + (r.w - 52 - s.get_width()) // 2, cy - s.get_height() // 2))
        else:
            self.draw_panel(r, (38, 43, 62, 225), (24, 28, 42, 225), radius=12, shadow=False)
            remaining = len(self.spawn_queue) + len(self.enemies)
            self.screen.blit(self.small_font.render(f"Welle {self.wave}", True, WHITE), (r.x + 14, r.y + 8))
            s = self.small_font.render(f"Gegner: {remaining}", True, GOLD)
            self.screen.blit(s, (r.right - 14 - s.get_width(), r.y + 8))
            bar = pygame.Rect(r.x + 14, r.bottom - 18, r.w - 28, 8)
            pygame.draw.rect(self.screen, (20, 23, 34), bar, border_radius=4)
            frac = 1 - min(1.0, remaining / max(1, self.wave_total))
            if frac > 0:
                pygame.draw.rect(self.screen, (90, 190, 120), (bar.x, bar.y, max(6, int(bar.w * frac)), bar.h), border_radius=4)

    def draw_floats(self):
        for x, y, text, life in self.floats:
            a = int(255 * min(1.0, life / 0.4))
            shadow = self.small_font.render(text, True, (0, 0, 0))
            s = self.small_font.render(text, True, GOLD)
            shadow.set_alpha(a)
            s.set_alpha(a)
            self.screen.blit(shadow, (x - s.get_width() // 2 + 1, y + 1))
            self.screen.blit(s, (x - s.get_width() // 2, y))

    def draw_menu_tooltip(self):
        """Infokarte neben dem Menü: Werte auf Level 1 und auf dem Max-Level im Vergleich."""
        i = self.hovered_menu_tower()
        if i is None:
            return
        tt = TOWER_TYPES[i]
        if not self.tower_unlocked(i):
            self.draw_locked_tooltip(i)
            return
        s1, s4 = level_stats(tt, 1), level_stats(tt, MAX_LEVEL)
        rows = [(a[0], a[1], b[1]) for a, b in zip(stat_rows(s1), stat_rows(s4))]

        w = 234
        h = 164 + 22 * len(rows) + 40
        slot = self.hotbar_rect(i)
        x = max(10, min(slot.centerx - w // 2, WIDTH - w - 10))
        y = max(10, slot.y - h - 14)
        box = pygame.Rect(x, y, w, h)
        self.draw_panel(box)

        # Titel, Preis, Kurzbeschreibung
        self.screen.blit(self.font.render(tt["name"], True, WHITE), (x + 12, y + 10))
        afford = self.gold >= self.build_cost(tt)
        s = self.small_font.render(f"{self.build_cost(tt)} Gold", True, LIGHT_GREEN if afford else LIGHT_RED)
        self.screen.blit(s, (box.right - 12 - s.get_width(), y + 13))
        self.screen.blit(self.row_font.render(", ".join(tt["desc"]), True, DIM), (x + 12, y + 38))

        # Aussehen: Level 1 und Max-Level nebeneinander
        for cx, lvl in ((x + 62, 1), (box.right - 62, MAX_LEVEL)):
            pygame.draw.circle(self.screen, (24, 28, 42), (cx, y + 96), 34)
            draw_tower(self.screen, tt, (cx, y + 96), -0.5, 0.8, lvl)
            lab = self.tiny_font.render(f"Level {lvl}" + (" (max)" if lvl == MAX_LEVEL else ""), True, DIM)
            self.screen.blit(lab, (cx - lab.get_width() // 2, y + 134))

        # Werte-Tabelle
        col1, col2 = box.right - 92, box.right - 14
        for text, cr in (("Lv 1", col1), (f"Lv {MAX_LEVEL}", col2)):
            lab = self.tiny_font.render(text, True, DIM)
            self.screen.blit(lab, (cr - lab.get_width(), y + 154))
        ry = y + 172
        for label, v1, v4 in rows:
            self.screen.blit(self.row_font.render(label, True, DIM), (x + 12, ry))
            s = self.row_font.render(v1, True, WHITE)
            self.screen.blit(s, (col1 - s.get_width(), ry))
            s = self.row_font.render(v4, True, LIGHT_GREEN)
            self.screen.blit(s, (col2 - s.get_width(), ry))
            ry += 22
        costs = " / ".join(str(upgrade_cost(tt["cost"], lv)) for lv in range(1, MAX_LEVEL))
        self.screen.blit(self.row_font.render(f"Upgrades: {costs} Gold", True, YELLOW), (x + 12, ry + 8))

    def draw_hud(self):
        """Oben links: Gold, Leben und Wellenfortschritt."""
        r = pygame.Rect(8, 6, 430, 34)
        self.draw_panel(r, (38, 43, 62, 220), (24, 28, 42, 220), radius=17, shadow=False)
        # Gold (Münze)
        pygame.draw.circle(self.screen, GOLD, (30, 23), 9)
        pygame.draw.circle(self.screen, (170, 130, 30), (30, 23), 9, 2)
        pygame.draw.circle(self.screen, (255, 238, 160), (30, 23), 4, 1)
        self.screen.blit(self.font.render(str(self.gold), True, WHITE), (46, 13))
        # Leben (Herz)
        hx, hy = 150, 21
        heart = (225, 65, 85)
        pygame.draw.circle(self.screen, heart, (hx - 4, hy - 2), 5)
        pygame.draw.circle(self.screen, heart, (hx + 4, hy - 2), 5)
        pygame.draw.polygon(self.screen, heart, [(hx - 8, hy), (hx + 8, hy), (hx, hy + 9)])
        self.screen.blit(self.font.render(str(self.lives), True, WHITE), (hx + 16, 13))
        # Welle + Fortschrittsbalken
        endless_now = self.endless or self.wave > BOSS_WAVE
        wave_txt = f"Welle {self.wave}" if endless_now else f"Welle {self.wave}/{BOSS_WAVE}"
        self.screen.blit(self.font.render(wave_txt, True, WHITE), (236, 13))
        bar = pygame.Rect(352, 17, 76, 12)
        pygame.draw.rect(self.screen, (20, 23, 34), bar, border_radius=6)
        frac = 1.0 if endless_now else min(1.0, self.wave / BOSS_WAVE)
        if frac > 0:
            pygame.draw.rect(self.screen, GOLD if frac >= 1 else (90, 190, 120),
                             (bar.x, bar.y, max(6, int(bar.w * frac)), bar.h), border_radius=6)
        pygame.draw.rect(self.screen, PANEL_BORDER, bar, 1, border_radius=6)

    def draw_hud_buttons(self):
        self.draw_panel(self.hud_panel_rect(), (38, 43, 62, 215), (24, 28, 42, 215), radius=18, shadow=False)
        self.draw_button(self.save_rect(), "Speichern", "normal" if self.can_save() else "disabled", font=self.small_font)
        self.draw_button(self.codex_rect(), "Codex", "normal", font=self.small_font)
        self.draw_button(self.auto_rect(), f"Auto: {'AN' if self.auto_start else 'AUS'}",
                         "active" if self.auto_start else "normal", font=self.small_font)
        self.draw_button(self.speed_rect(), f"Tempo x{self.speed}",
                         "active" if self.speed > 1 else "normal", font=self.small_font)

    def skill_state(self, t, sk):
        """owned / full (alle Plätze belegt) / needs (Voraussetzung fehlt) / poor (zu wenig Gold) / ok"""
        if sk["key"] in t.skills:
            return "owned"
        if not self.skill_unlocked(t.type["style"], sk["key"]):
            return "locked"
        if len(t.skills) >= MAX_SKILLS:
            return "full"
        if sk.get("needs") and sk["needs"] not in t.skills:
            return "needs"
        if self.gold < sk["cost"]:
            return "poor"
        return "ok"

    def buy_skill(self, t, key):
        style = t.type["style"]
        sk = skill_def(style, key)
        if sk is None:
            return
        state = self.skill_state(t, sk)
        if state == "ok":
            self.gold -= sk["cost"]
            t.invested += sk["cost"]
            t.skills.add(key)
            self.flash(f"{sk['name']} gekauft", LIGHT_GREEN)
        elif state == "locked":
            self.flash("Fähigkeit gesperrt - im Codex mit XP und Tokens freischalten", LIGHT_RED)
        elif state == "full":
            self.flash(f"Maximal {MAX_SKILLS} Fähigkeiten pro Turm", LIGHT_RED)
        elif state == "needs":
            self.flash(f"Benötigt zuerst: {skill_def(style, sk['needs'])['name']}", LIGHT_RED)
        elif state == "poor":
            self.flash(f"Zu wenig Gold - es fehlen {sk['cost'] - self.gold}", LIGHT_RED)

    def draw_skill_icon(self, key, c, col):
        """Kleine Symbole (ca. 12 px) für die Fähigkeiten von Schütze und Kanone."""
        x, y = c
        d = pygame.draw
        hot = col == WHITE                                           # farbige Symbole nur bei aktiven Feldern
        if key in ("double", "triple"):
            offs = (-3, 3) if key == "double" else (-4, 0, 4)
            for dy in offs:
                d.line(self.screen, col, (x - 6, y + dy), (x + 3, y + dy), 2)
                d.polygon(self.screen, col, [(x + 6, y + dy), (x + 2, y + dy - 2), (x + 2, y + dy + 2)])
        elif key == "range":
            d.circle(self.screen, col, (x, y), 6, 1)
            d.circle(self.screen, col, (x, y), 2)
            for dx, dy in ((-8, 0), (8, 0), (0, -8), (0, 8)):
                d.line(self.screen, col, (x + dx // 2, y + dy // 2), (x + dx, y + dy), 1)
        elif key == "rapid":
            for k in (-4, 1):
                d.lines(self.screen, col, False, [(x + k - 2, y - 5), (x + k + 2, y), (x + k - 2, y + 5)], 2)
        elif key == "explode":
            pts = []
            for k in range(12):
                rr = 7 if k % 2 == 0 else 3
                a = k * math.pi / 6
                pts.append((x + math.cos(a) * rr, y + math.sin(a) * rr))
            d.polygon(self.screen, (255, 150, 60) if hot else col, pts)
        elif key == "pierce":
            d.line(self.screen, col, (x - 7, y), (x + 4, y), 2)
            d.polygon(self.screen, col, [(x + 7, y), (x + 3, y - 3), (x + 3, y + 3)])
            d.circle(self.screen, col, (x - 3, y), 3, 1)
            d.circle(self.screen, col, (x + 1, y), 3, 1)
        elif key == "homing":
            d.lines(self.screen, (110, 240, 180) if hot else col, False,
                    [(x - 7, y + 5), (x - 4, y - 2), (x + 1, y - 5), (x + 5, y - 3)], 2)
            d.polygon(self.screen, (110, 240, 180) if hot else col, [(x + 7, y - 1), (x + 3, y - 6), (x + 2, y)])
        elif key == "shock":
            d.polygon(self.screen, (255, 235, 90) if hot else col,
                      [(x + 2, y - 7), (x - 4, y + 1), (x, y + 1), (x - 2, y + 7), (x + 4, y - 2), (x, y - 2)])
        elif key == "heavy":                                         # Gewicht
            d.polygon(self.screen, col, [(x - 6, y + 6), (x + 6, y + 6), (x + 4, y - 3), (x - 4, y - 3)])
            d.circle(self.screen, col, (x, y - 5), 3, 1)
        elif key == "tnt":                                           # Dynamit mit Lunte
            d.rect(self.screen, (220, 70, 60) if hot else col, (x - 3, y - 4, 6, 11), border_radius=2)
            d.lines(self.screen, (240, 220, 140) if hot else col, False, [(x, y - 4), (x + 1, y - 7), (x + 4, y - 8)], 1)
            d.circle(self.screen, (255, 230, 90) if hot else col, (x + 4, y - 8), 2)
        elif key == "fire":                                          # Flamme
            d.polygon(self.screen, (255, 150, 50) if hot else col,
                      [(x, y - 8), (x + 5, y), (x + 3, y + 6), (x - 3, y + 6), (x - 5, y), (x - 2, y - 3)])
            d.polygon(self.screen, (255, 225, 120) if hot else col, [(x, y), (x + 2, y + 4), (x - 2, y + 4)])
        elif key in ("pierce1", "pierce2"):                          # Kugel mit Pfeil(en) hindurch
            offs = (0,) if key == "pierce1" else (-3, 3)
            for dy in offs:
                d.line(self.screen, col, (x - 7, y + dy), (x + 3, y + dy), 2)
                d.polygon(self.screen, col, [(x + 7, y + dy), (x + 3, y + dy - 3), (x + 3, y + dy + 3)])
            d.circle(self.screen, col, (x - 2, y), 4, 1)
        elif key == "bossshock":                                     # Blitz mit Krone
            d.polygon(self.screen, (190, 150, 255) if hot else col,
                      [(x + 2, y - 6), (x - 4, y + 2), (x, y + 2), (x - 2, y + 8), (x + 4, y - 1), (x, y - 1)])
            d.lines(self.screen, (255, 215, 90) if hot else col, False, [(x - 6, y - 4), (x - 4, y - 8), (x - 1, y - 5)], 1)

    def draw_skill_grid(self, t):
        """Kompaktes 4x2-Raster der Fähigkeiten (Preis im Feld, Beschreibung beim Darüberfahren)."""
        r, L = self.info_rect(), self.info_layout()
        self.screen.blit(self.tiny_font.render(f"Fähigkeiten  {len(t.skills)}/{MAX_SKILLS}", True, DIM),
                         (r.x + 14, r.y + L["skill_label"]))
        for i, sk in enumerate(SKILL_LISTS[t.type["style"]]):
            cell = self.skill_cell_rect(i)
            state = self.skill_state(t, sk)
            self.draw_button(cell, "", {"owned": "primary", "ok": "normal"}.get(state, "locked"))
            col = WHITE if state in ("owned", "ok") else (104, 110, 132)
            self.draw_skill_icon(sk["key"], (cell.centerx, cell.y + 10), col)
            if state == "owned" and sk["key"] in ("bossshock", "shock"):        # Ladebalken
                cd, full = (t.boss_cd, 15.0) if sk["key"] == "bossshock" else (t.shock_cd, 2.5)
                frac = 1.0 - min(1.0, cd / full)
                pygame.draw.rect(self.screen, (30, 34, 46), (cell.x + 4, cell.y + 22, cell.w - 8, 5), border_radius=2)
                pygame.draw.rect(self.screen, (190, 150, 255) if frac < 1 else LIGHT_GREEN,
                                 (cell.x + 4, cell.y + 22, max(2, int((cell.w - 8) * frac)), 5), border_radius=2)
            elif state == "owned":
                pygame.draw.lines(self.screen, WHITE, False, [(cell.centerx - 4, cell.y + 22), (cell.centerx - 1, cell.y + 25),
                                                              (cell.centerx + 5, cell.y + 19)], 2)
            else:
                pc = LIGHT_GREEN if state == "ok" else (LIGHT_RED if state == "poor" else (110, 116, 136))
                p = self.tiny_font.render(str(sk["cost"]), True, pc)
                if state == "locked":
                    self.draw_lock(cell.centerx, cell.y + 22, 0.5)
                else:
                    self.screen.blit(p, (cell.centerx - p.get_width() // 2, cell.y + 17))

    def draw_skill_tooltip(self):
        """Infokarte links neben dem Panel: Name, Preis (eigene Zeile), Beschreibung und Status der Fähigkeit."""
        t = self.selected_tower
        if t is None or t.type["style"] not in SKILL_LISTS or self.target_open or self.locked:
            return
        style = t.type["style"]
        mouse = pygame.mouse.get_pos()
        for i, sk in enumerate(SKILL_LISTS[style]):
            cell = self.skill_cell_rect(i)
            if not cell.collidepoint(mouse):
                continue
            state = self.skill_state(t, sk)
            lines = wrap_text(sk["desc"], self.row_font, 190)
            w, h = 218, 60 + len(lines) * 18 + 8 + 18 + 10
            box = pygame.Rect(self.info_rect().x - w - 8, max(10, min(cell.y - 8, HEIGHT - h - 10)), w, h)
            self.draw_panel(box)
            self.screen.blit(self.font.render(sk["name"], True, WHITE), (box.x + 12, box.y + 10))
            self.screen.blit(self.small_font.render(f"{sk['cost']} Gold", True, GOLD), (box.x + 12, box.y + 36))
            y = box.y + 60
            for ln in lines:
                self.screen.blit(self.row_font.render(ln, True, (215, 218, 230)), (box.x + 12, y))
                y += 18
            owned_text = "Aktiv"
            if sk["key"] in ("bossshock", "shock"):
                cd = t.boss_cd if sk["key"] == "bossshock" else t.shock_cd
                owned_text = "Aktiv - bereit" if cd <= 0 else f"Aktiv - lädt: {cd:.1f} s"
            need = skill_def(style, sk.get("needs"))
            text, col = {"owned": (owned_text, LIGHT_GREEN), "ok": ("Klick zum Kaufen", LIGHT_GREEN),
                         "locked": ("Gesperrt - im Codex freischalten", LIGHT_RED),
                         "full": (f"Alle {MAX_SKILLS} Plätze belegt", LIGHT_RED),
                         "needs": (f"Benötigt: {need['name'] if need else ''}", LIGHT_RED),
                         "poor": (f"Es fehlen {sk['cost'] - self.gold} Gold", LIGHT_RED)}[state]
            self.screen.blit(self.row_font.render(text, True, col), (box.x + 12, y + 8))
            return

    def draw_target_icon(self, key, c):
        """Kleine Symbole für die Zielarten: Pfeil zum Ziel, Pfeil weg vom Ziel, volle bzw. fast leere Lebensleiste."""
        x, y = c
        if key == "first":
            pygame.draw.line(self.screen, WHITE, (x - 8, y), (x + 1, y), 2)
            pygame.draw.polygon(self.screen, WHITE, [(x - 1, y - 5), (x + 5, y), (x - 1, y + 5)])
            pygame.draw.line(self.screen, GOLD, (x + 8, y - 6), (x + 8, y + 6), 2)
        elif key == "last":
            pygame.draw.line(self.screen, GOLD, (x - 8, y - 6), (x - 8, y + 6), 2)
            pygame.draw.polygon(self.screen, WHITE, [(x + 1, y - 5), (x - 5, y), (x + 1, y + 5)])
            pygame.draw.line(self.screen, WHITE, (x - 3, y), (x + 8, y), 2)
        else:
            full = key == "strong"
            pygame.draw.rect(self.screen, (20, 24, 36), (x - 9, y - 5, 18, 10), border_radius=3)
            w = 14 if full else 4
            pygame.draw.rect(self.screen, (90, 220, 110) if full else (230, 90, 80), (x - 7, y - 3, w, 6), border_radius=2)
            pygame.draw.rect(self.screen, DIM, (x - 9, y - 5, 18, 10), 1, border_radius=3)

    def draw_info_panel(self):
        t = self.selected_tower
        if t is None:
            self.target_open = False
            return
        r = self.info_rect()
        self.draw_panel(r)

        # Titel + Schließen-Kreuz
        self.screen.blit(self.font.render(t.type["name"], True, WHITE), (r.x + 12, r.y + 10))
        c = self.close_rect()
        pygame.draw.line(self.screen, DIM, (c.x + 3, c.y + 3), (c.right - 3, c.bottom - 3), 2)
        pygame.draw.line(self.screen, DIM, (c.x + 3, c.bottom - 3), (c.right - 3, c.y + 3), 2)

        # Level-Punkte
        for i in range(MAX_LEVEL):
            col = YELLOW if i < t.level else (70, 75, 95)
            pygame.draw.circle(self.screen, col, (r.x + 18 + i * 18, r.y + 48), 6)
        self.screen.blit(self.row_font.render(f"Level {t.level}/{MAX_LEVEL}", True, DIM),
                         (r.x + 18 + MAX_LEVEL * 18 + 2, r.y + 42))

        pygame.draw.line(self.screen, (72, 80, 108), (r.x + 12, r.y + 60), (r.right - 12, r.y + 60), 1)

        # Werte: aktuell und (grün) nach dem nächsten Upgrade
        cur, nxt = t.stats, t.next_stats()
        rows = stat_rows(cur, nxt)

        right_cur, right_next = r.x + 118, r.right - 8
        self.screen.blit(self.tiny_font.render("jetzt", True, DIM),
                         (right_cur - self.tiny_font.size("jetzt")[0], r.y + 66))
        if nxt:
            self.screen.blit(self.tiny_font.render("nächst.", True, LIGHT_GREEN),
                             (right_next - self.tiny_font.size("nächst.")[0], r.y + 66))
        y = r.y + 86
        for n_row, (label, v_cur, v_next) in enumerate(rows):
            if n_row % 2 == 0:
                self.screen.blit(tint_rect((r.w - 16, 22), (255, 255, 255, 12), 6), (r.x + 8, y - 3))
            self.screen.blit(self.row_font.render(label, True, DIM), (r.x + 10, y))
            s = self.row_font.render(v_cur, True, WHITE)
            self.screen.blit(s, (right_cur - s.get_width(), y))
            if v_next:
                s = self.row_font.render(v_next, True, LIGHT_GREEN)
                self.screen.blit(s, (right_next - s.get_width(), y))
            y += 24
        self.screen.blit(self.row_font.render("Gesamtschaden", True, DIM), (r.x + 10, y + 4))
        s = self.row_font.render(f"{t.damage_dealt:.0f}", True, WHITE)
        self.screen.blit(s, (right_next - s.get_width(), y + 4))
        if t.type["style"] in SKILL_LISTS:
            self.draw_tower_xp(t, r, y + 24, right_next)

        # Zielart (Auswahlmenü)
        tr = self.target_rect()
        self.draw_button(tr, "", "select" if self.target_open else "normal")
        self.draw_target_icon(t.mode, (tr.x + 20, tr.centery))
        self.screen.blit(self.row_font.render(dict(TARGET_MODES)[t.mode], True, WHITE),
                         (tr.x + 38, tr.centery - self.row_font.get_height() // 2))
        ax, ay = tr.right - 15, tr.centery
        if self.target_open:
            pygame.draw.lines(self.screen, WHITE, False, [(ax - 5, ay + 2), (ax, ay - 3), (ax + 5, ay + 2)], 2)
        else:
            pygame.draw.lines(self.screen, WHITE, False, [(ax - 5, ay - 2), (ax, ay + 3), (ax + 5, ay - 2)], 2)

        if t.type["style"] in SKILL_LISTS:
            self.draw_skill_grid(t)

        # Upgrade- und Verkaufen-Button
        if t.level >= MAX_LEVEL:
            kind, text = "disabled", "Max. Level"
        elif t.level + 1 > self.unlocked_level(t.type["style"]):
            kind, text = "disabled", "Stufe gesperrt"
        elif self.gold >= t.upgrade_cost:
            kind, text = "primary", f"Upgrade [U]  {t.upgrade_cost}"
        else:
            kind, text = "warn", f"Upgrade [U]  {t.upgrade_cost}"
        self.draw_button(self.upgrade_rect(), text, kind, font=self.small_font)
        self.draw_button(self.sell_rect(), f"Verkaufen  +{t.sell_value}", "sell", font=self.small_font)
        if self.target_open:                                     # aufgeklapptes Menü schwebt über den Knöpfen
            pr = self.target_popup_rect()
            self.draw_panel(pr, (54, 61, 88), (34, 38, 58), radius=12, border=(150, 128, 70))
            desc = {"first": "Nah am Ziel", "last": "Weit vom Ziel", "strong": "Meiste Leben", "weak": "Wenigste Leben"}
            mouse = pygame.mouse.get_pos()
            for i, (key, name) in enumerate(TARGET_MODES):
                o = self.target_opt_rect(i)
                chosen = key == t.mode
                if chosen:
                    self.screen.blit(tint_rect(o.size, (90, 190, 120, 70), 9), o.topleft)
                    pygame.draw.rect(self.screen, LIGHT_GREEN, o, 1, border_radius=9)
                elif o.collidepoint(mouse):
                    self.screen.blit(tint_rect(o.size, (255, 255, 255, 30), 9), o.topleft)
                self.draw_target_icon(key, (o.x + 18, o.centery))
                self.screen.blit(self.row_font.render(name, True, WHITE), (o.x + 38, o.y + 4))
                self.screen.blit(self.tiny_font.render(desc[key], True, DIM), (o.x + 38, o.y + 19))
                if chosen:
                    cx, cy = o.right - 14, o.centery
                    pygame.draw.lines(self.screen, LIGHT_GREEN, False, [(cx - 5, cy), (cx - 1, cy + 4), (cx + 6, cy - 5)], 2)

    def draw_pill(self, text_surface, x, y, color=(0, 0, 0, 120)):
        """Halbtransparente Hinterlegung, damit Text auf dem Gras gut lesbar bleibt."""
        w, h = text_surface.get_width() + 20, text_surface.get_height() + 10
        pill = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.rect(pill, color, pill.get_rect(), border_radius=h // 2)
        self.screen.blit(pill, (x - 10, y - 5))
        self.screen.blit(text_surface, (x, y))

    def draw_toast(self):
        if self.toast_timer <= 0 or not self.toast:
            return
        s = self.small_font.render(self.toast, True, self.toast_color)
        self.draw_pill(s, WIDTH // 2 - s.get_width() // 2, HEIGHT - 142, (14, 18, 30, 225))

    def draw_boss_bar(self):
        boss = next((e for e in self.enemies if e.kind in BOSS_KINDS), None)
        if boss is None:
            return
        w, x, y = 360, WIDTH // 2 - 180, 46
        pygame.draw.rect(self.screen, (20, 10, 25), (x - 3, y - 3, w + 6, 24), border_radius=8)
        fill = (230, 90, 40) if boss.enraged else (190, 40, 90)
        pygame.draw.rect(self.screen, fill, (x, y, w * max(boss.hp, 0) / boss.max_hp, 18), border_radius=6)
        pygame.draw.rect(self.screen, GOLD, (x - 3, y - 3, w + 6, 24), 2, border_radius=8)
        label = ENEMY_INFO[boss.kind]["name"].upper() + ("  –  WÜTEND!" if boss.enraged else "")
        s = self.small_font.render(label, True, WHITE)
        self.screen.blit(s, (WIDTH // 2 - s.get_width() // 2, y + 1))

    def draw_banner(self):
        if self.banner_timer <= 0 or not self.banner_text:
            return
        alpha = int(255 * min(1.0, self.banner_timer / 0.8))
        shadow = self.banner_font.render(self.banner_text, True, (0, 0, 0))
        text = self.banner_font.render(self.banner_text, True, self.banner_color)
        for surf in (shadow, text):
            surf.set_alpha(alpha)
        x, y = WIDTH // 2 - text.get_width() // 2, 150
        self.screen.blit(shadow, (x + 3, y + 3))
        self.screen.blit(text, (x, y))

    def draw_end_overlay(self):
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 170))
        self.screen.blit(dim, (0, 0))
        if self.victory:
            txt = self.big_font.render("SIEG!", True, GOLD)
            sub = self.font.render(f"Der Endgegner ist besiegt - alle {BOSS_WAVE} Wellen geschafft!", True, WHITE)
        else:
            txt = self.big_font.render("GAME OVER", True, WHITE)
            sub = self.font.render(f"Du hast Welle {self.wave} erreicht", True, WHITE)
        self.screen.blit(txt, (WIDTH // 2 - txt.get_width() // 2, HEIGHT // 2 - 100))
        self.screen.blit(sub, (WIDTH // 2 - sub.get_width() // 2, HEIGHT // 2 - 20))
        hint = "C: Endlos weiterspielen   R: Neustart   ESC: Hauptmenü" if self.victory \
            else "R: Neustart   ESC: Hauptmenü"
        h = self.small_font.render(hint, True, DIM)
        self.screen.blit(h, (WIDTH // 2 - h.get_width() // 2, HEIGHT // 2 + 28))
        for _, label, kind, rect in self.end_buttons():
            self.draw_button(rect, label, kind)

    def draw_bolts(self):
        """Zuckende Kettenblitze des Blitzturms."""
        for pts, timer, lvl in self.bolts:
            path = []
            for a, b in zip(pts, pts[1:]):
                length = dist(a, b)
                nx, ny = (-(b[1] - a[1]) / length, (b[0] - a[0]) / length) if length > 0 else (0, 0)
                n = max(2, int(length / 14))
                for k in range(n):
                    t = k / n
                    j = random.uniform(-6, 6) if k else 0
                    path.append((a[0] + (b[0] - a[0]) * t + nx * j, a[1] + (b[1] - a[1]) * t + ny * j))
            path.append(pts[-1])
            if len(path) > 1:
                pygame.draw.lines(self.screen, (120, 90, 255), False, path, 5)
                pygame.draw.lines(self.screen, (200, 190, 255), False, path, 3)
                pygame.draw.lines(self.screen, WHITE, False, path, 1)
            for p in pts[1:]:
                pygame.draw.circle(self.screen, (190, 170, 255), (int(p[0]), int(p[1])), 7, 2)

    def draw_corpses(self, tick):
        """Gefallene Gegner bleiben kurz als Knochenhaufen liegen, solange ein Totenbeschwörer lebt."""
        necros = [e for e in self.enemies if e.kind == "necro" and e.hp > 0]
        for c in self.corpses:
            x, y = int(c["x"]), int(c["y"])
            a = max(0.25, 1.0 - c["age"] / 10.0)
            if any(dist((c["x"], c["y"]), n.pos) <= 170 for n in necros):       # grünes Leuchten: gleich wird er erweckt
                pygame.draw.circle(self.screen, (110, 240, 150), (x, y), int(8 + 2 * math.sin(tick * 8)), 1)
            col = (int(150 + 70 * a), int(155 + 70 * a), int(140 + 60 * a))
            pygame.draw.circle(self.screen, col, (x, y), 4)                      # Schädel
            pygame.draw.circle(self.screen, (30, 34, 28), (x - 2, y - 1), 1)
            pygame.draw.circle(self.screen, (30, 34, 28), (x + 2, y - 1), 1)
            pygame.draw.line(self.screen, col, (x - 6, y + 5), (x + 6, y + 7), 2)    # Knochen
            pygame.draw.line(self.screen, col, (x - 6, y + 7), (x + 6, y + 5), 2)

    def draw(self):
        tick = pygame.time.get_ticks() / 1000
        self.screen.blit(self.background, (0, 0))

        overlay = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)

        # Reichweite des ausgewählten Turms (Kreis)
        st = self.selected_tower
        if st is not None:
            rng = int(st.range)
            pygame.draw.circle(overlay, (255, 255, 255, 45), st.pos, rng)
            pygame.draw.circle(overlay, (255, 255, 255, 190), st.pos, rng, 2)
        mouse = pygame.mouse.get_pos()
        if st is None and self.selected is None and not self.locked and not self.over_ui(mouse):
            hov = self.tower_at(mouse)
            if hov is not None:                                 # Reichweite beim Darüberfahren
                pygame.draw.circle(overlay, (255, 255, 255, 28), hov.pos, int(hov.range))
                pygame.draw.circle(overlay, (255, 255, 255, 120), hov.pos, int(hov.range), 1)
        self.screen.blit(overlay, (0, 0))

        for t in self.towers:
            t.draw(self.screen)
        if st is not None:
            pygame.draw.circle(self.screen, YELLOW, st.pos, int(22 + 1.5 * math.sin(tick * 5)), 2)
        for e in self.enemies:                                  # Heilfelder liegen unter den Gegnern
            if e.kind == "healer":
                draw_heal_field(self.screen, e, tick)
        self.draw_corpses(tick)
        for e in sorted(self.enemies, key=lambda en: en.y):
            e.draw(self.screen, tick)
        for b in self.bullets:
            b.draw(self.screen)
        self.draw_bolts()
        for pos, radius, timer, color in self.effects:
            pygame.draw.circle(self.screen, color, (int(pos[0]), int(pos[1])), int(radius), 3)
        self.draw_floats()
        self.screen.blit(self.vignette, (0, 0))

        # Vorschau beim Bauen (frei, ohne Raster)
        mouse = pygame.mouse.get_pos()
        if self.selected is not None and not self.over_ui(mouse) and not self.locked:
            tt = TOWER_TYPES[self.selected]
            ok = self.can_place(mouse, tt)
            ghost = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
            col = (255, 255, 255, 40) if ok else (230, 60, 60, 60)
            pygame.draw.circle(ghost, col, mouse, tt["range"])
            pygame.draw.circle(ghost, (255, 255, 255, 140) if ok else (230, 60, 60, 200), mouse, tt["range"], 2)
            self.screen.blit(ghost, (0, 0))
            draw_tower(self.screen, tt, mouse)
            if not ok:
                if self.gold < self.build_cost(tt):
                    why = "Zu wenig Gold"
                elif on_path(mouse) or in_obstacle(mouse):
                    why = "Hier kann nicht gebaut werden"
                elif any(dist(tw.pos, mouse) < TOWER_SPACING for tw in self.towers):
                    why = "Zu nah an einem anderen Turm"
                else:
                    why = None
                if why:
                    s = self.tiny_font.render(why, True, WHITE)
                    self.draw_pill(s, mouse[0] - s.get_width() // 2, mouse[1] + 28, (130, 34, 34, 210))

        self.draw_hotbar()
        self.draw_info_panel()

        # HUD
        self.draw_hud()
        self.draw_hud_buttons()
        self.draw_boss_bar()
        self.draw_wave_panel()
        if self.selected is not None and not self.locked:
            hint = self.small_font.render("Rechtsklick: Auswahl aufheben", True, WHITE)
            self.draw_pill(hint, WIDTH // 2 - hint.get_width() // 2, HEIGHT - 112)

        self.draw_banner()
        self.draw_menu_tooltip()
        self.draw_skill_tooltip()
        if self.locked:
            self.draw_end_overlay()
        self.draw_toast()

        pygame.display.flip()

    # ---- Hauptmenü, Kartenmenü, Anleitung und Codex zeichnen
    def draw_menu_backdrop(self):
        """Karte mit Dekorations-Türmen und laufenden Gegnern als Hintergrund des Hauptmenüs."""
        tick = pygame.time.get_ticks() / 1000
        self.screen.blit(self.menu_bg, (0, 0))
        for e in self.demo_enemies:
            if e.kind == "healer":
                draw_heal_field(self.screen, e, tick)
        for i, (ti, pos, lvl) in enumerate(DEMO_TOWERS):
            if not self.tower_unlocked(ti):
                continue
            near = min(self.demo_enemies, key=lambda e: dist(e.pos, pos), default=None)
            angle, pull = -1.0, 0.3
            if near is not None and dist(near.pos, pos) < 230:
                angle = math.atan2(near.y - pos[1], near.x - pos[0])
                pull = 0.5 + 0.5 * math.sin(self.menu_time * 3 + i)
            draw_tower(self.screen, TOWER_TYPES[ti], pos, angle, pull, lvl, 0.0)
        for e in sorted(self.demo_enemies, key=lambda en: en.y):
            e.draw(self.screen, tick)
        for i, (speed, yy) in enumerate(((14, 70), (9, 250), (19, 430))):
            cx = (self.menu_time * speed + i * 330) % (WIDTH + 300) - 280
            self.screen.blit(self.cloud, (cx, yy))
        self.screen.blit(rounded_gradient((WIDTH, HEIGHT), (24, 34, 84, 95), (10, 10, 30, 55), 0), (0, 0))
        for fx, fy, ph, _ in self.fireflies:
            a = 0.5 + 0.5 * math.sin(self.menu_time * 2 + ph * 3)
            spark = pygame.Surface((14, 14), pygame.SRCALPHA)
            pygame.draw.circle(spark, (255, 240, 150, int(40 + 50 * a)), (7, 7), 6)
            pygame.draw.circle(spark, (255, 250, 200, int(120 + 120 * a)), (7, 7), 2)
            self.screen.blit(spark, (fx - 7, fy - 7))
        self.screen.blit(self.vignette, (0, 0))

    def draw_menu_icon(self, key, c, enabled=True):
        """Kleine Symbole auf den Menü-Knöpfen."""
        col = WHITE if enabled else (120, 124, 140)
        x, y = c
        if key in ("continue", "new"):
            pygame.draw.polygon(self.screen, col, [(x - 6, y - 8), (x - 6, y + 8), (x + 8, y)])
        elif key == "save":
            pygame.draw.rect(self.screen, col, (x - 8, y - 8, 16, 16), 2, border_radius=2)
            pygame.draw.rect(self.screen, col, (x - 4, y - 8, 8, 6))
            pygame.draw.rect(self.screen, col, (x - 5, y + 1, 10, 6), 1)
        elif key == "load":
            pygame.draw.polygon(self.screen, col, [(x - 9, y - 6), (x - 2, y - 6), (x, y - 3), (x + 9, y - 3),
                                                   (x + 9, y + 7), (x - 9, y + 7)], 2)
        elif key == "codex":
            pygame.draw.rect(self.screen, col, (x - 9, y - 7, 18, 14), 2, border_radius=2)
            pygame.draw.line(self.screen, col, (x, y - 7), (x, y + 7), 2)
            for dy in (-3, 1):
                pygame.draw.line(self.screen, col, (x + 3, y + dy), (x + 6, y + dy), 1)
        elif key == "help":
            q = self.font.render("?", True, col)
            self.screen.blit(q, (x - q.get_width() // 2, y - q.get_height() // 2))
        elif key == "fullscreen":
            for sx, sy in ((-1, -1), (1, -1), (-1, 1), (1, 1)):
                cx, cy = x + sx * 8, y + sy * 8
                pygame.draw.line(self.screen, col, (cx, cy), (cx - sx * 5, cy), 2)
                pygame.draw.line(self.screen, col, (cx, cy), (cx, cy - sy * 5), 2)
        elif key == "quit":
            pts = [(x + 8 * math.sin(a), y - 8 * math.cos(a)) for a in [0.6 + i * (math.tau - 1.2) / 12 for i in range(13)]]
            pygame.draw.lines(self.screen, col, False, pts, 2)
            pygame.draw.line(self.screen, col, (x, y - 9), (x, y - 1), 2)

    def draw_menu_screen(self):
        self.draw_menu_backdrop()
        t = self.menu_time

        # Mittleres Panel mit goldenem Rand und Eckverzierungen
        panel = pygame.Rect(WIDTH // 2 - 260, 24, 520, 522)
        self.draw_panel(panel, (34, 40, 62, 235), (18, 22, 36, 235), radius=16, border=(150, 128, 70))
        for cx, cy in ((panel.x + 14, panel.y + 14), (panel.right - 14, panel.y + 14),
                       (panel.x + 14, panel.bottom - 14), (panel.right - 14, panel.bottom - 14)):
            dia = [(cx, cy - 6), (cx + 6, cy), (cx, cy + 6), (cx - 6, cy)]
            pygame.draw.polygon(self.screen, GOLD, dia)
            pygame.draw.polygon(self.screen, (120, 90, 20), dia, 1)

        # Titel: dunkler Umriss, Gold, hellerer Glanz oben, sanftes Schweben
        word = "TOWER DEFENCE"
        gold = self.title_font.render(word, True, GOLD)
        light = self.title_font.render(word, True, (255, 242, 175))
        outline = self.title_font.render(word, True, (20, 12, 4))
        tx, ty = WIDTH // 2 - gold.get_width() // 2, 46 + int(math.sin(t * 1.6) * 2)
        for dx, dy in ((-3, 0), (3, 0), (0, -3), (0, 3), (-2, -2), (2, -2), (-2, 2), (2, 2), (0, 5)):
            self.screen.blit(outline, (tx + dx, ty + dy))
        self.screen.blit(gold, (tx, ty))
        self.screen.blit(light.subsurface((0, 0, light.get_width(), int(light.get_height() * 0.42))), (tx, ty))

        sub = self.small_font.render(f"Überlebe {BOSS_WAVE} Wellen und besiege den Endgegner!", True, DIM)
        self.screen.blit(sub, (WIDTH // 2 - sub.get_width() // 2, 126))
        ly = 150
        pygame.draw.line(self.screen, (120, 105, 60), (panel.x + 50, ly), (WIDTH // 2 - 14, ly), 1)
        pygame.draw.line(self.screen, (120, 105, 60), (WIDTH // 2 + 14, ly), (panel.right - 50, ly), 1)
        pygame.draw.polygon(self.screen, GOLD, [(WIDTH // 2, ly - 5), (WIDTH // 2 + 5, ly), (WIDTH // 2, ly + 5),
                                                (WIDTH // 2 - 5, ly)])

        # Die Türme (Level 4) drehen sich auf kleinen Sockeln, mit Namen
        shown = [tt_ for j_, tt_ in enumerate(TOWER_TYPES) if self.tower_unlocked(j_)]
        for k, ttype in enumerate(shown):
            cx = WIDTH // 2 + (k - (len(shown) - 1) / 2) * 110
            pygame.draw.ellipse(self.screen, (10, 12, 22), (cx - 28, 203, 56, 16))
            draw_tower(self.screen, ttype, (cx, 188), t * 0.8 + k * 2,
                       0.5 + 0.5 * math.sin(t * 2 + k), MAX_LEVEL)
            lab = self.tiny_font.render(ttype["name"], True, (200, 200, 215))
            self.screen.blit(lab, (cx - lab.get_width() // 2, 224))

        # Knöpfe mit Symbolen
        for key, label, kind, enabled, rect in self.menu_buttons():
            self.draw_button(rect, label, kind if enabled else "disabled")
            self.draw_menu_icon(key, (rect.x + 24, rect.centery), enabled)

        # Infozeile unten im Panel
        found = sum(1 for k in ENEMY_TYPES if self.kills.get(k, 0) > 0)
        right = f"Tokens: {self.meta['tokens']}   Spielstände: {len(self.data['saves'])}/{MAX_SAVES}"
        pygame.draw.line(self.screen, (70, 76, 100), (panel.x + 30, panel.bottom - 40), (panel.right - 30, panel.bottom - 40), 1)
        self.screen.blit(self.tiny_font.render(f"Codex: {found}/{len(ENEMY_TYPES)} Gegner entdeckt", True, DIM),
                         (panel.x + 30, panel.bottom - 28))
        r = self.tiny_font.render(right, True, DIM)
        self.screen.blit(r, (panel.right - 30 - r.get_width(), panel.bottom - 28))

        footer = "ESC: Zurück zum Spiel     F11: Vollbild" if (self.started and not self.locked) \
            else "ESC: Beenden     F11: Vollbild"
        hint = self.small_font.render(footer, True, WHITE)
        self.draw_pill(hint, WIDTH // 2 - hint.get_width() // 2, HEIGHT - 36)
        self.draw_toast()
        pygame.display.flip()

    def draw_maps_screen(self):
        """Kartenmenü: Vorschaubilder aller Karten, Klick startet das Spiel auf dieser Karte."""
        self.screen.blit(self.menu_bg, (0, 0))
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 170))
        self.screen.blit(dim, (0, 0))
        self.draw_panel(pygame.Rect(30, 14, 840, 572))
        self.screen.blit(self.banner_font.render("Karte wählen", True, GOLD), (52, 22))
        count = self.tiny_font.render(f"{len(self.maps)} Karten", True, DIM)
        self.screen.blit(count, (WIDTH - 52 - count.get_width(), 40))

        for i in range(self.MAPS_PER_PAGE):
            idx = self.map_page * self.MAPS_PER_PAGE + i
            if idx >= len(self.maps):
                break
            m = self.maps[idx]
            rect = self.map_card_rect(i)
            hover = rect.collidepoint(pygame.mouse.get_pos())
            self.draw_button(rect, "", "select" if hover else "normal")
            thumb = self.get_thumb(m)
            self.screen.blit(thumb, (rect.x + 16, rect.y + 10))
            pygame.draw.rect(self.screen, YELLOW if hover else PANEL_BORDER, (rect.x + 16, rect.y + 10, 230, 153), 2, border_radius=10)
            name = self.font.render(m["name"], True, WHITE)
            self.screen.blit(name, (rect.centerx - name.get_width() // 2, rect.y + 168))
            n = len(m["paths"])
            info = (f"{n} Eingang" if n == 1 else f"{n} Eingänge") + ("  -  eigene Karte" if m["file"] else "  -  Standard")
            s = self.row_font.render(info, True, DIM)
            self.screen.blit(s, (rect.centerx - s.get_width() // 2, rect.y + 190))

        self.draw_button(self.slot_back_rect(), "Zurück", "normal", font=self.small_font)
        pages = self.map_pages()
        self.draw_button(self.map_prev_rect(), "<", "normal" if self.map_page > 0 else "disabled", font=self.small_font)
        self.draw_button(self.map_next_rect(), ">", "normal" if self.map_page < pages - 1 else "disabled",
                         font=self.small_font)
        lab = self.small_font.render(f"Seite {self.map_page + 1}/{pages}", True, WHITE)
        self.screen.blit(lab, (WIDTH // 2 - lab.get_width() // 2, 551))
        if self.map_errors:
            err = self.tiny_font.render(f"{self.map_errors} Kartendatei(en) unbrauchbar", True, LIGHT_RED)
            self.screen.blit(err, (WIDTH - 52 - err.get_width(), 553))
        self.draw_toast()
        pygame.display.flip()

    def draw_help_screen(self):
        self.screen.blit(self.background, (0, 0))
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 150))
        self.screen.blit(dim, (0, 0))

        panel = pygame.Rect(30, 20, WIDTH - 60, 566)
        self.draw_panel(panel)
        title = self.banner_font.render("Anleitung", True, GOLD)
        self.screen.blit(title, (WIDTH // 2 - title.get_width() // 2, 34))

        def column(x, y, sections, width):
            for head, lines in sections:
                self.screen.blit(self.font.render(head, True, YELLOW), (x, y))
                y += 26
                for line in lines:
                    for part in wrap_text(line, self.small_font, width):
                        self.screen.blit(self.small_font.render(part, True, WHITE), (x, y))
                        y += 21
                y += 12

        column(58, 100, [
            ("Ziel", [f"Überlebe {BOSS_WAVE} Wellen und besiege den Endgegner. "
                      "Jeder Gegner, der das Ziel erreicht, kostet dich Leben."]),
            ("Steuerung", ["Linksklick: Turm bauen / auswählen",
                           "Rechtsklick: Auswahl aufheben",
                           "1 / 2 / 3 / 4: Turm wählen (oder Turmleiste unten)",
                           "U: Upgrade     Leertaste: nächste Welle (oder Knopf unten rechts)",
                           "T: Zielart des gewählten Turms (Vorderster / Hinterster / Stärkster / Schwächster)",
                           "A: Auto-Wellen     F: Tempo x2",
                           "F11: Vollbild     ESC: Hauptmenü"]),
        ], 380)
        column(470, 100, [
            ("Türme", ["Schütze: schnell, ein Ziel",
                       "Kanone: langsam, Flächenschaden",
                       "Frostturm: verlangsamt Gegner im Umkreis",
                       "Blitzturm: Kettenblitz, durchschlägt Rüstung"]),
            ("Speichern", ["Nach jeder Welle wird automatisch gespeichert (Autosave). "
                           "Zwischen den Wellen kannst du mit S oder dem Knopf 'Speichern' "
                           "einen Spielstand mit eigenem Namen anlegen (bis zu 8). "
                           "Laden und Zurücksetzen findest du im Hauptmenü unter 'Laden'."]),
            ("Codex", ["Taste I oder Knopf 'Codex': Infos zu Türmen und Gegnern. "
                       "Gegner werden erst freigeschaltet, wenn du sie besiegt hast - "
                       "der Fortschritt bleibt gespeichert."]),
        ], 370)

        b = self.back_rect()
        self.draw_button(b, "Zurück", "normal")
        pygame.display.flip()

    # ---- Spielstände (Speichern / Laden / Zurücksetzen)
    def slot_row(self, i):
        return pygame.Rect(52, 136 + i * 43, 700, 38)

    def slot_del(self, i):
        return pygame.Rect(760, 136 + i * 43, 90, 38)

    def slot_input_rect(self):
        return pygame.Rect(52, 80, 470, 40)

    def slot_new_rect(self):
        return pygame.Rect(534, 80, 316, 40)

    def slot_back_rect(self):
        return pygame.Rect(52, 540, 200, 38)

    def slot_reset_rect(self):
        return pygame.Rect(650, 540, 200, 38)

    def reset_btn_rect(self, i):
        return pygame.Rect(WIDTH // 2 - 160, 246 + i * 54, 320, 44)

    def slots_event(self, event):
        if self.reset_ask:                                   # Rückfrage "Zurücksetzen"
            if event.type == pygame.KEYDOWN and event.key == pygame.K_ESCAPE:
                self.reset_ask = False
            if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
                for i in range(3):
                    if self.reset_btn_rect(i).collidepoint(event.pos):
                        self.do_reset(i)
            return
        if event.type == pygame.KEYDOWN:
            if event.key == pygame.K_ESCAPE:
                self.state = self.prev_state
            elif self.slot_mode == "save":                   # Namen eintippen
                if event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                    self.store_slot()
                elif event.key == pygame.K_BACKSPACE:
                    self.slot_name = self.slot_name[:-1]
                elif event.unicode and event.unicode.isprintable() and len(self.slot_name) < MAX_NAME:
                    self.slot_name += event.unicode
            return
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            pos = event.pos
            if self.slot_back_rect().collidepoint(pos):
                self.state = self.prev_state
                return
            if self.slot_reset_rect().collidepoint(pos):
                self.reset_ask = True
                return
            if self.slot_mode == "save" and self.slot_new_rect().collidepoint(pos):
                self.store_slot()
                return
            for i, (kind, idx, s) in enumerate(self.slot_entries()):
                if kind == "save" and self.slot_del(i).collidepoint(pos):
                    if self.slot_confirm == idx:             # zweiter Klick = wirklich löschen
                        del self.data["saves"][idx]
                        self.slot_confirm = None
                        self.persist()
                        if self.slot_mode == "load" and not self.slot_entries():
                            self.state = self.prev_state
                    else:
                        self.slot_confirm = idx
                    return
                if self.slot_row(i).collidepoint(pos):
                    self.slot_confirm = None
                    if self.slot_mode == "save":
                        self.store_slot(idx)                 # bestehenden Spielstand überschreiben
                    else:
                        self.load_game(s["game"])
                    return
            self.slot_confirm = None

    def draw_slots_screen(self):
        self.screen.blit(self.background, (0, 0))
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 165))
        self.screen.blit(dim, (0, 0))
        self.draw_panel(pygame.Rect(30, 14, 840, 572))
        saving = self.slot_mode == "save"
        title = "Spielstand speichern" if saving else "Spielstand laden"
        self.screen.blit(self.banner_font.render(title, True, GOLD), (52, 22))

        n_saves = len(self.data["saves"])
        if saving:                                           # Eingabefeld für den Namen
            r = self.slot_input_rect()
            pygame.draw.rect(self.screen, (20, 23, 34), r, border_radius=8)
            pygame.draw.rect(self.screen, YELLOW, r, 2, border_radius=8)
            cursor = "|" if (pygame.time.get_ticks() // 500) % 2 == 0 else ""
            s = self.font.render(self.slot_name + cursor, True, WHITE) if self.slot_name \
                else self.font.render("Name eingeben ...", True, DIM)
            self.screen.blit(s, (r.x + 12, r.centery - s.get_height() // 2))
            free = n_saves < MAX_SAVES
            self.draw_button(self.slot_new_rect(), "Als neuen speichern" if free else "Alle Plätze belegt",
                             "primary" if free else "disabled", font=self.small_font)
            self.screen.blit(self.tiny_font.render(
                "Enter oder Knopf: neuer Spielstand   |   Klick auf einen Eintrag: überschreiben", True, DIM), (54, 122))

        entries = self.slot_entries()
        if not entries:
            self.screen.blit(self.small_font.render("Noch keine Spielstände vorhanden.", True, DIM), (52, 150))
        for i, (kind, idx, s) in enumerate(entries):
            row = self.slot_row(i)
            self.draw_button(row, "", "select" if kind == "auto" else "normal")
            g = s["game"]
            self.screen.blit(self.font.render(s["name"], True, GOLD if kind == "auto" else WHITE), (row.x + 14, row.y + 9))
            info = f"Welle {g.get('wave', 0)}   Gold {g.get('gold', 0)}   Türme {len(g.get('towers', []))}"
            if s.get("ts"):
                info += f"   {s['ts']}"
            t = self.small_font.render(info, True, DIM)
            self.screen.blit(t, (row.right - 14 - t.get_width(), row.centery - t.get_height() // 2))
            if kind == "save":
                armed = self.slot_confirm == idx
                self.draw_button(self.slot_del(i), "Sicher?" if armed else "Löschen",
                                 "danger" if armed else "warn", font=self.small_font)

        self.draw_button(self.slot_back_rect(), "Zurück", "normal", font=self.small_font)
        self.draw_button(self.slot_reset_rect(), "Zurücksetzen ...", "warn", font=self.small_font)

        if self.reset_ask:                                   # Rückfrage mit drei Knöpfen
            dim2 = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
            dim2.fill((6, 6, 14, 180))
            self.screen.blit(dim2, (0, 0))
            box = pygame.Rect(WIDTH // 2 - 190, 190, 380, 236)
            self.draw_panel(box, border=(150, 128, 70))
            h = self.head_font.render("Was zurücksetzen?", True, GOLD)
            self.screen.blit(h, (box.centerx - h.get_width() // 2, box.y + 14))
            w = self.tiny_font.render("Das kann nicht rückgängig gemacht werden.", True, DIM)
            self.screen.blit(w, (box.centerx - w.get_width() // 2, box.y + 46))
            for i, (label, kind) in enumerate((("Codex + Freischaltungen zurücksetzen", "danger"),
                                               ("Alle Spielstände löschen", "danger"),
                                               ("Abbrechen", "normal"))):
                self.draw_button(self.reset_btn_rect(i), label, kind, font=self.small_font)
        self.draw_toast()
        pygame.display.flip()

    def draw_codex_card(self, i, item, tick):
        rect = self.codex_card_rect(i)
        selected = self.codex_sel[self.codex_tab] == i
        if self.codex_tab == "enemies":
            known = self.kills.get(item, 0) > 0
            self.draw_button(rect, "", "select" if selected else ("normal" if known else "locked"))
            if known:
                e = self.legend[item]
                e.x, e.y, e.angle = rect.centerx, rect.centery + 2, 0.0
                e.draw(self.screen, tick, bar=False)
            else:
                pygame.draw.circle(self.screen, (50, 54, 70), rect.center, 26)
                q = self.banner_font.render("?", True, (96, 102, 126))
                self.screen.blit(q, (rect.centerx - q.get_width() // 2, rect.centery - q.get_height() // 2))
        else:
            tt = TOWER_TYPES[item]
            self.draw_button(rect, "", "select" if selected else "normal")
            draw_tower(self.screen, tt, (rect.centerx, rect.y + 42), -0.6, 0.6, self.codex_level)
            name = self.tiny_font.render(tt["name"], True, WHITE)
            self.screen.blit(name, (rect.centerx - name.get_width() // 2, rect.bottom - 20))

    def draw_codex_detail(self, d, tick):
        sel = self.codex_sel[self.codex_tab]
        cx, cy = d.x + 92, d.y + 96
        pygame.draw.circle(self.screen, (22, 25, 38), (cx, cy), 80)
        pygame.draw.circle(self.screen, PANEL_BORDER, (cx, cy), 80, 2)
        text_x, text_w = d.x + 18, d.w - 36

        if self.codex_tab == "towers":
            tt = TOWER_TYPES[sel]
            lvl = self.codex_level
            spr = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.8, lvl), 1.5)
            self.screen.blit(spr, spr.get_rect(center=(cx, cy)))
            self.screen.blit(self.head_font.render(tt["name"], True, WHITE), (d.x + 190, d.y + 22))
            self.screen.blit(self.small_font.render(f"Bau: {tt['cost']} Gold", True, GOLD), (d.x + 190, d.y + 54))
            self.screen.blit(self.tiny_font.render("Stufe ansehen (Tasten 1-4):", True, DIM), (d.x + 190, d.y + 84))
            for lv in range(1, MAX_LEVEL + 1):
                self.draw_button(self.codex_level_rect(d, lv), f"Lv {lv}", "select" if lv == lvl else "normal",
                                 font=self.small_font)
            y = d.y + 196
            for line in wrap_text(TOWER_INFO[sel], self.small_font, text_w):
                self.screen.blit(self.small_font.render(line, True, WHITE), (text_x, y))
                y += 22
            y += 14
            cur = level_stats(tt, lvl)
            fr = dict(Schaden=cur["damage"] / self.tower_max["damage"],
                      Reichweite=cur["range"] / self.tower_max["range"],
                      Feuerrate=(1 / cur["cooldown"]) / self.tower_max["rate"],
                      DPS=(cur["damage"] * cur["shots"] / cur["cooldown"]) / self.tower_max["dps"])
            fr["Fläche"] = cur["splash"] / 90
            fr["Verlangs."] = cur["slow"] / 0.75
            fr["Ziele"] = cur["chain"] / 6
            fr["Schaden/Kugel"] = fr["Schaden"]
            fr["Kugeln"] = cur["shots"] / 3
            for label, value, _ in stat_rows(cur):
                self.stat_row(text_x, y, text_w, label, value, fr.get(label, 0.5))
                y += 28
            if lvl < MAX_LEVEL:
                info = f"Upgrade auf Lv {lvl + 1}: {upgrade_cost(tt['cost'], lvl)} Gold"
            else:
                info = "Maximales Level erreicht"
            self.screen.blit(self.small_font.render(info, True, YELLOW), (text_x, y + 10))
            self.codex_content_h = y + 44
            return

        kind = list(ENEMY_TYPES)[sel]
        known = self.kills.get(kind, 0) > 0
        if not known:
            q = self.big_font.render("?", True, (96, 102, 126))
            self.screen.blit(q, (cx - q.get_width() // 2, cy - q.get_height() // 2))
            self.screen.blit(self.head_font.render("Unbekannter Gegner", True, (130, 136, 156)), (d.x + 190, d.y + 40))
            self.screen.blit(self.small_font.render("Noch nicht besiegt", True, (110, 116, 138)), (d.x + 190, d.y + 72))
            y = d.y + 196
            msg = ("Besiege diesen Gegner einmal, um ihn im Codex freizuschalten. "
                   "Bis dahin bleibt er ein Geheimnis - was in den nächsten Wellen kommt, "
                   "musst du selbst herausfinden.")
            for line in wrap_text(msg, self.small_font, text_w):
                self.screen.blit(self.small_font.render(line, True, DIM), (text_x, y))
                y += 22
            self.codex_content_h = y + 20
            return

        info = ENEMY_INFO[kind]
        e = self.legend[kind]
        e.x, e.y, e.angle = 50, 50, 0.0
        spr = self.sprite(lambda s: e.draw(s, tick, bar=False), 1.6)
        self.screen.blit(spr, spr.get_rect(center=(cx, cy)))
        self.screen.blit(self.head_font.render(info["name"], True, WHITE), (d.x + 190, d.y + 28))
        self.screen.blit(self.small_font.render(f"Erscheint ab Welle {info['wave']}", True, GOLD), (d.x + 190, d.y + 62))
        self.screen.blit(self.small_font.render(f"Besiegt: {self.kills.get(kind, 0)}", True, LIGHT_GREEN),
                         (d.x + 190, d.y + 88))
        y = d.y + 196
        for line in wrap_text(info["text"], self.small_font, text_w):
            self.screen.blit(self.small_font.render(line, True, WHITE), (text_x, y))
            y += 22
        y += 14
        t = ENEMY_TYPES[kind]
        rows = [("Leben", f"{e.max_hp:.0f}", (t["hp"] ** (1 / 3)) / 28),
                ("Tempo", f"{e.speed:.0f}", t["speed_mult"] / 1.9),
                ("Rüstung", f"{e.armor:.1f}", e.armor / 9),
                ("Belohnung", f"{e.reward} Gold", (e.reward / 500) ** 0.5),
                ("Durchbruch", f"-{e.leak} Leben", e.leak / 10)]
        if e.max_shield > 0:
            rows.insert(1, ("Schild", f"{e.max_shield:.0f}", ((t["hp"] * 0.6) ** (1 / 3)) / 28))
        for label, value, frac in rows:
            self.stat_row(text_x, y, text_w, label, value, frac, (230, 130, 90) if label == "Durchbruch" else LIGHT_GREEN)
            y += 28
        self.screen.blit(self.tiny_font.render("Werte für Welle 10 - sie steigen mit jeder Welle.", True, DIM),
                         (text_x, y + 8))
        self.codex_content_h = y + 34

    def draw_codex_screen(self):
        tick = pygame.time.get_ticks() / 1000
        self.screen.blit(self.background, (0, 0))
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 165))
        self.screen.blit(dim, (0, 0))

        panel = pygame.Rect(30, 14, 840, 572)
        self.draw_panel(panel)
        self.screen.blit(self.banner_font.render("Codex", True, GOLD), (52, 26))
        self.draw_token_badge()
        for i, (key, label) in enumerate(self.CODEX_TABS):
            self.draw_button(self.codex_tab_rect(i), label, "select" if self.codex_tab == key else "normal",
                             font=self.small_font)

        view = self.codex_list_view()
        self.screen.set_clip(view)
        for i, item in enumerate(self.codex_items()):
            self.draw_codex_card(i, item, tick)
        self.screen.set_clip(None)
        lmax = self.codex_list_max_scroll()
        if lmax > 0:                                             # Scrollleiste der Liste
            track = pygame.Rect(view.right - 8, view.y + 6, 5, view.h - 12)
            pygame.draw.rect(self.screen, (22, 25, 38), track, border_radius=3)
            th = max(24, int(track.h * view.h / (view.h + lmax)))
            ty = track.y + int((track.h - th) * self.codex_list_scroll / lmax)
            pygame.draw.rect(self.screen, (130, 140, 180), (track.x, ty, track.w, th), border_radius=3)

        # Fortschritt unter den Karten
        if self.codex_tab == "enemies":
            found = sum(1 for k in ENEMY_TYPES if self.kills.get(k, 0) > 0)
            self.screen.blit(self.small_font.render(f"Freigeschaltet: {found}/{len(ENEMY_TYPES)}", True, GOLD), (52, 456))
            y = 478
            for line in wrap_text("Gegner werden freigeschaltet, sobald du sie besiegt hast.", self.row_font, 310):
                self.screen.blit(self.row_font.render(line, True, DIM), (52, y))
                y += 18
        else:
            self.screen.blit(self.small_font.render(f"Freigeschaltet: {sum(1 for j_ in range(len(TOWER_TYPES)) if self.tower_unlocked(j_))}/{len(TOWER_TYPES)}", True, GOLD), (52, 456))
            y = 478
            for line in wrap_text("Tab: Gegner ansehen. Tasten 1-4 wechseln die Stufe.", self.row_font, 310):
                self.screen.blit(self.row_font.render(line, True, DIM), (52, y))
                y += 18

        d = self.codex_detail_rect()
        self.draw_panel(d, (34, 38, 56), (24, 27, 40), radius=10, shadow=False)
        view_h = d.h - 8
        self.codex_scroll = max(0, min(self.codex_scroll, self.codex_detail_max_scroll()))
        real = self.screen
        content = pygame.Surface((d.w, 1600), pygame.SRCALPHA)
        self.screen = content                                    # Detailansicht auf eine hohe Hilfsfläche zeichnen ...
        self.mouse_shift = (d.x, d.y + 4 - self.codex_scroll)
        self.codex_content_h = 0
        self.codex_btns = []
        try:
            self.draw_codex_detail(pygame.Rect(0, 0, d.w, d.h), tick)
        finally:
            self.screen = real
            self.mouse_shift = (0, 0)
        real.blit(content, (d.x, d.y + 4), pygame.Rect(0, self.codex_scroll, d.w, view_h))   # ... und den Ausschnitt zeigen
        dmax = self.codex_detail_max_scroll()
        if dmax > 0:                                             # Scrollleiste der Detailansicht
            track = pygame.Rect(d.right - 9, d.y + 10, 5, d.h - 20)
            pygame.draw.rect(real, (22, 25, 38), track, border_radius=3)
            th = max(24, int(track.h * view_h / max(view_h, self.codex_content_h)))
            ty = track.y + int((track.h - th) * self.codex_scroll / dmax)
            pygame.draw.rect(real, (130, 140, 180), (track.x, ty, track.w, th), border_radius=3)
        if dmax > 0 or lmax > 0:
            hint = self.tiny_font.render("Mausrad: scrollen", True, DIM)
            real.blit(hint, (WIDTH - 52 - hint.get_width(), 66))
        self.draw_button(self.codex_back_rect(), "Zurück", "normal")
        self.draw_toast()
        pygame.display.flip()

    # ==================================================================================================
    # Codex: Turm-Fenster mit Freischalten (diese Definitionen stehen ABSICHTLICH ganz am Ende der Klasse:
    # die jeweils letzte Definition einer Funktion gilt und ersetzt die älteren Versionen weiter oben)
    # ==================================================================================================
    _codex_card_base = draw_codex_card
    _codex_detail_base = draw_codex_detail
    _codex_event_base = codex_event
    _codex_act_base = codex_act
    _codex_screen_base = draw_codex_screen
    _unlock_skill_base = unlock_skill

    tw_open = None          # Index des Turms, dessen Fenster offen ist (None = zu)
    tw_scroll = 0
    tw_h = 0
    tw_btns = []

    def draw_tower_xp(self, t, r, y, right):
        """Info-Fenster im Spiel: XP dieses Turms und aller Türme dieser Art (in zwei kurzen Zeilen, nichts ragt heraus)."""
        self.screen.blit(self.row_font.render("XP dieser Turm", True, DIM), (r.x + 10, y))
        s = self.row_font.render(str(int(t.damage_dealt * XP_PER_DAMAGE)), True, GOLD)
        self.screen.blit(s, (right - s.get_width(), y))
        self.screen.blit(self.row_font.render("XP alle Türme", True, DIM), (r.x + 10, y + 18))
        s2 = self.row_font.render(str(self.xp_live(t.type["style"])), True, GOLD)
        self.screen.blit(s2, (right - s2.get_width(), y + 18))

    def unlock_skill(self, style, key):
        i = next((n for n, t in enumerate(TOWER_TYPES) if t["style"] == style), None)
        if i is not None and not self.tower_unlocked(i):
            self.flash("Schalte zuerst den Turm frei", LIGHT_RED)
            return
        self._unlock_skill_base(style, key)

    def codex_act(self, act):
        if act[0] == "open":
            self.open_tower_window(act[1])
        else:
            self._codex_act_base(act)

    def open_tower_window(self, i):
        self.tw_open = i
        self.tw_scroll = 0
        self.codex_sel["towers"] = i
        self.codex_sub = "stats"

    def tw_rect(self):
        return pygame.Rect(60, 30, 780, 540)

    def tw_view_rect(self):
        w = self.tw_rect()
        return pygame.Rect(w.x + 14, w.y + 198, w.w - 28, w.bottom - 14 - (w.y + 198))

    def draw_codex_card(self, i, item, tick):
        if self.codex_tab != "towers":
            return self._codex_card_base(i, item, tick)
        tt = TOWER_TYPES[item]
        rect = self.codex_card_rect(i)
        unlocked = self.tower_unlocked(item)
        self.draw_button(rect, "", "select" if self.codex_sel["towers"] == i else ("normal" if unlocked else "locked"))
        icon = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.6, self.codex_level if unlocked else 1), 0.72)
        if not unlocked:
            icon.set_alpha(55)
        self.screen.blit(icon, icon.get_rect(center=(rect.centerx, rect.y + 38)))
        if not unlocked:
            self.draw_lock(rect.centerx, rect.y + 42, 1.1)
        txt = self.tiny_font.render(tt["name"] if unlocked else "Gesperrt", True, WHITE if unlocked else (130, 136, 156))
        self.screen.blit(txt, (rect.centerx - txt.get_width() // 2, rect.bottom - 18))

    def draw_codex_detail(self, d, tick):
        """Rechte Seite des Codex: bei Türmen eine Kurzfassung mit Knopf zum Turm-Fenster, bei Gegnern wie bisher."""
        if self.codex_tab != "towers":
            return self._codex_detail_base(d, tick)
        sel = self.codex_sel["towers"]
        tt = TOWER_TYPES[sel]
        style = tt["style"]
        unlocked = self.tower_unlocked(sel)
        cx, cy = d.x + 92, d.y + 96
        pygame.draw.circle(self.screen, (22, 25, 38), (cx, cy), 80)
        pygame.draw.circle(self.screen, PANEL_BORDER, (cx, cy), 80, 2)
        spr = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.8, self.codex_level if unlocked else 1), 1.5)
        if not unlocked:
            spr.set_alpha(55)
        self.screen.blit(spr, spr.get_rect(center=(cx, cy)))
        if not unlocked:
            self.draw_lock(cx, cy + 4, 2.4)
        self.screen.blit(self.head_font.render(tt["name"], True, WHITE), (d.x + 190, d.y + 22))
        self.screen.blit(self.small_font.render("Freigeschaltet" if unlocked else "Gesperrt", True,
                                                LIGHT_GREEN if unlocked else LIGHT_RED), (d.x + 190, d.y + 56))
        self.screen.blit(self.small_font.render(f"XP: {self.xp_live(style)}", True, GOLD), (d.x + 190, d.y + 82))
        if style in SKILL_LISTS:
            have = len(self.meta["skills"].get(style, []))
            self.screen.blit(self.small_font.render(f"Fähigkeiten: {have}/{len(SKILL_LISTS[style])}", True, WHITE),
                             (d.x + 190, d.y + 106))
        y = d.y + 196
        for line in wrap_text(TOWER_INFO[sel], self.small_font, d.w - 36):
            self.screen.blit(self.small_font.render(line, True, WHITE), (d.x + 18, y))
            y += 22
        btn = pygame.Rect(d.x + 18, y + 14, d.w - 36, 46)
        self.draw_button(btn, "Turm-Fenster öffnen  (Klick auf den Turm)", "primary" if unlocked else "select", font=self.small_font)
        self.codex_btns.append((btn, ("open", sel)))
        self.codex_content_h = y + 80

    def codex_event(self, event):
        if self.tw_open is not None:
            return self.tower_window_event(event)
        if self.codex_tab == "towers":
            if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1 and self.codex_list_view().collidepoint(event.pos):
                for i in range(len(TOWER_TYPES)):
                    if self.codex_card_rect(i).collidepoint(event.pos):
                        self.open_tower_window(i)
                        return
            if event.type == pygame.KEYDOWN and event.key in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
                self.open_tower_window(self.codex_sel["towers"])
                return
        return self._codex_event_base(event)

    def tower_window_event(self, event):
        view = self.tw_view_rect()
        limit = max(0, self.tw_h - view.h)
        if event.type == pygame.MOUSEWHEEL:
            self.tw_scroll = max(0, min(self.tw_scroll - event.y * 45, limit))
            return
        if event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_ESCAPE, pygame.K_BACKSPACE):
                self.tw_open = None
            elif event.key in (pygame.K_1, pygame.K_2, pygame.K_3, pygame.K_4):
                self.codex_level = event.key - pygame.K_0
            elif event.key == pygame.K_DOWN:
                self.tw_scroll = min(self.tw_scroll + 45, limit)
            elif event.key == pygame.K_UP:
                self.tw_scroll = max(self.tw_scroll - 45, 0)
            return
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            pos = event.pos
            if not self.tw_rect().collidepoint(pos):                 # Klick neben das Fenster schließt es
                self.tw_open = None
                return
            for brect, act in self.tw_btns:
                if brect.collidepoint(pos):
                    if act[0] == "close":
                        self.tw_open = None
                    else:
                        if act[0] == "sub":
                            self.tw_scroll = 0
                        self.codex_act(act)
                    return
            if view.collidepoint(pos):
                for brect, act in self.codex_btns:
                    if brect.move(view.x, view.y - self.tw_scroll).collidepoint(pos):
                        self.codex_act(act)
                        return

    def draw_tower_window(self, tick):
        i = self.tw_open
        tt = TOWER_TYPES[i]
        style = tt["style"]
        unlocked = self.tower_unlocked(i)
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((6, 6, 14, 170))
        self.screen.blit(dim, (0, 0))
        W = self.tw_rect()
        self.draw_panel(W, (46, 52, 74), (30, 34, 50), radius=14, border=(150, 128, 70))
        self.tw_btns = []

        # Kopf: Turm-Bild links, Name / Status / XP / Tokens / Stufen rechts daneben
        cx, cy = W.x + 90, W.y + 90
        pygame.draw.circle(self.screen, (22, 25, 38), (cx, cy), 62)
        pygame.draw.circle(self.screen, PANEL_BORDER, (cx, cy), 62, 2)
        lvl = self.codex_level
        spr = self.sprite(lambda s: draw_tower(s, tt, (50, 50), -0.6, 0.8, lvl), 1.25)
        if not unlocked:
            spr.set_alpha(60)
        self.screen.blit(spr, spr.get_rect(center=(cx, cy)))
        if not unlocked:
            self.draw_lock(cx, cy + 4, 2.2)
        x0 = W.x + 180
        self.screen.blit(self.head_font.render(tt["name"], True, WHITE), (x0, W.y + 16))
        self.screen.blit(self.small_font.render("Freigeschaltet" if unlocked else "Gesperrt", True,
                                                LIGHT_GREEN if unlocked else LIGHT_RED), (x0, W.y + 52))
        self.screen.blit(self.small_font.render(f"Bau: {tt['cost']} Gold", True, GOLD), (x0 + 140, W.y + 52))
        self.screen.blit(self.small_font.render(f"XP: {self.xp_live(style)}", True, GOLD), (x0, W.y + 78))
        self.draw_gem(x0 + 176, W.y + 86, 0.9)
        self.screen.blit(self.small_font.render(f"{self.meta['tokens']} Tokens", True, WHITE), (x0 + 192, W.y + 78))
        self.screen.blit(self.tiny_font.render("Stufe ansehen (Tasten 1-4):", True, DIM), (x0, W.y + 106))
        for lv in range(1, MAX_LEVEL + 1):
            b = pygame.Rect(x0 + (lv - 1) * 58, W.y + 124, 52, 28)
            self.draw_button(b, f"Lv {lv}", "select" if lv == self.codex_level else "normal", font=self.small_font)
            self.tw_btns.append((b, ("level", lv)))
        close = pygame.Rect(W.right - 46, W.y + 10, 34, 34)
        self.draw_button(close, "", "danger")
        pygame.draw.line(self.screen, WHITE, (close.x + 10, close.y + 10), (close.right - 10, close.bottom - 10), 3)
        pygame.draw.line(self.screen, WHITE, (close.x + 10, close.bottom - 10), (close.right - 10, close.y + 10), 3)
        self.tw_btns.append((close, ("close",)))
        if not unlocked:                                          # Turm freischalten
            cost = TOWER_UNLOCK_TOKENS.get(style, 100)
            have = self.meta["tokens"]
            ub = pygame.Rect(W.right - 310, W.y + 62, 280, 48)
            self.draw_button(ub, f"Freischalten  -  {cost} Tokens", "primary" if have >= cost else "disabled", font=self.small_font)
            self.tw_btns.append((ub, ("tower", i)))
            if have < cost:
                self.screen.blit(self.tiny_font.render(f"Dir fehlen noch {cost - have} Tokens.", True, LIGHT_RED), (ub.x + 6, ub.bottom + 6))

        # Reiter
        view_kind = self.codex_view(style)
        tabs = [("stats", "Werte")]
        if style in SKILL_LISTS:
            tabs.append(("skills", f"Fähigkeiten  {len(self.meta['skills'].get(style, []))}/{len(SKILL_LISTS[style])}"))
        for k, (key, label) in enumerate(tabs):
            b = pygame.Rect(W.x + 24 + k * 228, W.y + 160, 220, 32)
            self.draw_button(b, label, "select" if view_kind == key else "normal", font=self.small_font)
            self.tw_btns.append((b, ("sub", key)))
        if not unlocked and style in SKILL_LISTS:
            self.screen.blit(self.tiny_font.render("Fähigkeiten gehen erst nach dem Freischalten des Turms.", True, LIGHT_RED),
                             (W.x + 24 + 2 * 228, W.y + 170))

        # Inhalt (scrollbar): auf eine hohe Hilfsfläche zeichnen und den Ausschnitt zeigen
        view = self.tw_view_rect()
        self.tw_scroll = max(0, min(self.tw_scroll, max(0, self.tw_h - view.h)))
        real = self.screen
        content = pygame.Surface((view.w, 1500), pygame.SRCALPHA)
        self.screen = content
        self.mouse_shift = (view.x, view.y - self.tw_scroll)
        self.codex_btns = []
        try:
            d0 = pygame.Rect(0, 0, view.w, view.h)
            end = self.draw_codex_skills(d0, 8) if view_kind == "skills" else self.draw_codex_stats(d0, 8, i)
        finally:
            self.screen = real
            self.mouse_shift = (0, 0)
        self.tw_h = end + 20
        real.blit(content, view.topleft, pygame.Rect(0, self.tw_scroll, view.w, view.h))
        mx = max(0, self.tw_h - view.h)
        if mx > 0:
            track = pygame.Rect(view.right - 8, view.y + 4, 5, view.h - 8)
            pygame.draw.rect(real, (22, 25, 38), track, border_radius=3)
            th = max(24, int(track.h * view.h / self.tw_h))
            ty = track.y + int((track.h - th) * self.tw_scroll / mx)
            pygame.draw.rect(real, (130, 140, 180), (track.x, ty, track.w, th), border_radius=3)
            hint = self.tiny_font.render("Mausrad: scrollen", True, DIM)
            real.blit(hint, (W.right - 24 - hint.get_width(), W.y + 148))

    def draw_codex_screen(self):
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None            # den normalen Codex zeichnen, aber noch nicht anzeigen ...
        try:
            self._codex_screen_base()
        finally:
            pygame.display.flip = real_flip
        if self.tw_open is not None:                  # ... damit das Turm-Fenster davor gezeichnet werden kann
            self.draw_tower_window(pygame.time.get_ticks() / 1000)
            self.draw_toast()
        pygame.display.flip()

    # ==================================================================================================
    # Fortschritt: Stufen-Freischaltung, echtes Game Over, Endlos-Modus, Highscores
    # ==================================================================================================
    _read_meta_base = read_meta
    _reset_base = reset
    _snapshot_base = snapshot
    _load_game_base = load_game
    _update_base = update
    _start_wave_base = start_wave
    _end_action_base = end_action
    _upgrade_tower_base = upgrade_tower
    _draw_hud_base = draw_hud
    _end_overlay_base = draw_end_overlay
    _maps_screen_base = draw_maps_screen
    _codex_stats_base = draw_codex_stats
    _codex_act_base2 = codex_act

    run_id = ""

    def read_meta(self):
        m = self._read_meta_base()
        raw = self.data.get("meta") if isinstance(self.data.get("meta"), dict) else {}
        lv = raw.get("levels") if isinstance(raw.get("levels"), dict) else {}
        styles = {t["style"] for t in TOWER_TYPES}
        m["levels"] = {st: max(1, min(MAX_LEVEL, int(v))) for st, v in lv.items()
                       if st in styles and isinstance(v, (int, float))}
        return m

    def unlocked_level(self, style):
        """Höchste Stufe eines Turmtyps, die schon freigeschaltet ist (Schütze: ab Start 3, sonst 1)."""
        base = 3 if style == "archer" else 1
        return min(MAX_LEVEL, max(base, self.meta.get("levels", {}).get(style, 1)))

    def unlock_level(self, style):
        i = next((n for n, t in enumerate(TOWER_TYPES) if t["style"] == style), None)
        if i is None or not self.tower_unlocked(i):
            self.flash("Schalte zuerst den Turm frei", LIGHT_RED)
            return
        nxt = self.unlocked_level(style) + 1
        if nxt > MAX_LEVEL:
            return
        self.collect_xp()
        xp_need, tok_need = LEVEL_UNLOCK[nxt]
        if self.xp_of(style) < xp_need:
            self.flash(f"Zu wenig XP - es fehlen {xp_need - self.xp_of(style)}", LIGHT_RED)
        elif self.meta["tokens"] < tok_need:
            self.flash(f"Zu wenig Tokens - es fehlen {tok_need - self.meta['tokens']}", LIGHT_RED)
        else:
            self.meta["xp"][style] = self.meta["xp"].get(style, 0.0) - xp_need
            self.meta["tokens"] -= tok_need
            self.meta.setdefault("levels", {})[style] = nxt
            self.persist()
            self.flash(f"Stufe {nxt} freigeschaltet!", GOLD, 3.2)

    def codex_act(self, act):
        if act[0] == "level_unlock":
            self.unlock_level(act[1])
        else:
            self._codex_act_base2(act)

    def upgrade_tower(self, tower):
        if tower is not None and tower.level < MAX_LEVEL and tower.level + 1 > self.unlocked_level(tower.type["style"]):
            self.flash(f"Stufe {tower.level + 1} ist gesperrt - im Codex mit XP und Tokens freischalten", LIGHT_RED)
            return
        self._upgrade_tower_base(tower)

    def draw_codex_stats(self, d, y, sel):
        """Reiter 'Werte': oben der Abschnitt 'Stufen' (Freischalten mit XP + Tokens), darunter wie bisher."""
        tt = TOWER_TYPES[sel]
        style = tt["style"]
        x, w = d.x + 18, d.w - 36
        self.screen.blit(self.small_font.render("Stufen", True, YELLOW), (x, y))
        y += 26
        ul = self.unlocked_level(style)
        tower_ok = self.tower_unlocked(sel)
        for lv in (2, 3, 4):
            row = pygame.Rect(x, y, w, 58)
            owned = ul >= lv
            nxt = lv == ul + 1
            self.draw_button(row, "", "active" if owned else ("normal" if nxt else "locked"), hover=False)
            self.screen.blit(self.small_font.render(f"Stufe {lv}", True, WHITE if (owned or nxt) else (130, 136, 156)),
                             (row.x + 14, row.y + 7))
            a, b = level_stats(tt, lv - 1), level_stats(tt, lv)
            self.screen.blit(self.tiny_font.render(f"Schaden {a['damage']:.0f} > {b['damage']:.0f}   Reichweite {a['range']:.0f} > {b['range']:.0f}",
                                                   True, (190, 194, 210) if (owned or nxt) else (110, 116, 136)),
                             (row.x + 14, row.y + 30))
            btn = pygame.Rect(row.right - 150, row.centery - 22, 142, 44)
            if owned:
                txt = "Von Anfang an" if (style == "archer" and lv <= 3) else "Freigeschaltet"
                s = self.small_font.render(txt, True, WHITE)
                self.screen.blit(s, (btn.centerx - s.get_width() // 2, btn.centery - s.get_height() // 2))
            elif nxt and tower_ok:
                xp_need, tok_need = LEVEL_UNLOCK[lv]
                ok_xp, ok_tok = self.xp_of(style) >= xp_need, self.meta["tokens"] >= tok_need
                can = ok_xp and ok_tok
                self.draw_button(btn, "", "primary" if can else "disabled")
                t = self.row_font.render("Freischalten", True, WHITE if can else (150, 154, 170))
                self.screen.blit(t, (btn.centerx - t.get_width() // 2, btn.y + 5))
                px = self.tiny_font.render(f"{xp_need} XP", True, LIGHT_GREEN if ok_xp else LIGHT_RED)
                pt = self.tiny_font.render(str(tok_need), True, LIGHT_GREEN if ok_tok else LIGHT_RED)
                self.screen.blit(px, (btn.x + 8, btn.y + 26))
                self.screen.blit(pt, (btn.right - 8 - pt.get_width(), btn.y + 26))
                self.draw_gem(btn.right - 8 - pt.get_width() - 9, btn.y + 33, 0.6)
                self.codex_btns.append((btn, ("level_unlock", style)))
            else:
                note = "Erst Turm freischalten" if (nxt and not tower_ok) else f"Erst Stufe {lv - 1}"
                s = self.tiny_font.render(note, True, (130, 136, 156))
                self.screen.blit(s, (btn.centerx - s.get_width() // 2, btn.centery - s.get_height() // 2))
            y += 64
        return self._codex_stats_base(d, y + 10, sel)

    # ---- XP: im Endlos-Modus nur noch 10 %, Tokens gibt es dort gar nicht
    def collect_xp(self):
        f = ENDLESS_XP_FACTOR if getattr(self, "endless", False) else 1.0
        for t in getattr(self, "towers", []):
            delta = t.damage_dealt - getattr(t, "xp_mark", 0.0)
            if delta > 0:
                st = t.type["style"]
                self.meta["xp"][st] = self.meta["xp"].get(st, 0.0) + delta * XP_PER_DAMAGE * f
            t.xp_mark = t.damage_dealt

    def xp_live(self, style):
        f = ENDLESS_XP_FACTOR if getattr(self, "endless", False) else 1.0
        pool = self.meta["xp"].get(style, 0.0)
        pool += sum(max(0.0, t.damage_dealt - getattr(t, "xp_mark", 0.0))
                    for t in self.towers if t.type["style"] == style) * XP_PER_DAMAGE * f
        return int(pool)

    def award_wave(self):
        before = sum(self.meta["xp"].values())
        self.collect_xp()
        self.last_xp_gain = int(sum(self.meta["xp"].values()) - before)
        gain = 0 if self.endless else 1 + min(self.wave, BOSS_WAVE) // 5
        self.meta["tokens"] += gain
        return gain

    def end_action(self, key):
        if key == "endless":
            self.collect_xp()                       # bisherige XP noch zum vollen Satz gutschreiben
        self._end_action_base(key)

    # ---- Runden-Kennung, Spielstände und echtes Game Over
    def reset(self):
        self._reset_base()
        self.run_id = f"{time.time():.4f}-{random.randint(0, 99999)}"

    def snapshot(self):
        d = self._snapshot_base()
        d["run"] = self.run_id
        return d

    def load_game(self, g):
        self._load_game_base(g)
        if self.state == "playing" and isinstance(g, dict):
            self.run_id = g.get("run") or f"alt-{time.time():.4f}-{random.randint(0, 99999)}"
            g["run"] = self.run_id                  # alte Spielstände bekommen jetzt eine Kennung

    def purge_run(self):
        """Löscht Autosave und alle benannten Spielstände der aktuellen Runde."""
        rid = self.run_id
        if isinstance(self.data.get("autosave"), dict) and self.data["autosave"].get("run") == rid:
            self.data.pop("autosave", None)
        self.data["saves"] = [s for s in self.data.get("saves", [])
                              if not (isinstance(s.get("game"), dict) and s["game"].get("run") == rid)]

    def on_game_over(self):
        self.purge_run()
        self.persist()

    def update(self, dt):
        was_over = self.game_over
        self._update_base(dt)
        if self.game_over and not was_over:
            self.on_game_over()

    # ---- Highscore pro Karte (höchste erreichte Welle)
    def best_wave(self, map_id):
        hs = self.data.get("highscores")
        return int(hs.get(map_id, 0)) if isinstance(hs, dict) else 0

    def start_wave(self):
        before = self.wave
        self._start_wave_base()
        if self.wave != before:
            self.note_wave_reached()

    def note_wave_reached(self):
        if not isinstance(self.data.get("highscores"), dict):
            self.data["highscores"] = {}
        mid = self.cur_map["id"]
        best = self.best_wave(mid)
        if getattr(self, "hs_run", None) != self.run_id:          # neue Runde: Rekord zu Beginn merken
            self.hs_run, self.hs_start, self.hs_told = self.run_id, best, False
        if self.wave > best:
            self.data["highscores"][mid] = self.wave
            if self.hs_start > 0 and not self.hs_told:
                self.hs_told = True
                self.show_banner(f"NEUER HIGHSCORE!  Welle {self.wave}", GOLD, 3.4)
                self.flash(f"Neuer Rekord auf dieser Karte (bisher Welle {self.hs_start})", GOLD, 3.4)

    def draw_hud(self):
        self._draw_hud_base()
        best = self.best_wave(self.cur_map["id"])
        if best:
            s = self.tiny_font.render(f"Rekord: Welle {best}", True, GOLD)
            self.draw_pill(s, 18, 47, (0, 0, 0, 110))

    def draw_end_overlay(self):
        self._end_overlay_base()
        best = self.best_wave(self.cur_map["id"])
        if self.game_over:
            s = self.tiny_font.render(f"Highscore dieser Karte: Welle {best}   -   der Spielstand dieser Runde wurde gelöscht",
                                      True, GOLD if best else DIM)
            self.screen.blit(s, (WIDTH // 2 - s.get_width() // 2, HEIGHT // 2 + 48))

    def draw_maps_screen(self):
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None
        try:
            self._maps_screen_base()
        finally:
            pygame.display.flip = real_flip
        for i in range(self.MAPS_PER_PAGE):
            idx = self.map_page * self.MAPS_PER_PAGE + i
            if idx >= len(self.maps):
                break
            best = self.best_wave(self.maps[idx]["id"])
            rect = self.map_card_rect(i)
            s = self.tiny_font.render(f"Rekord: Welle {best}" if best else "Noch kein Rekord", True, GOLD if best else DIM)
            self.draw_pill(s, rect.x + 30, rect.y + 141, (10, 12, 22, 190))
        pygame.display.flip()

    # ==================================================================================================
    # Gesamt-XP, Spieler-Level, Turm-Freischaltung per Gesamt-XP, Token-Belohnungen der Gegner
    # ==================================================================================================
    _read_meta_base3 = read_meta
    _unlock_tower_base = unlock_tower
    _codex_detail_base3 = draw_codex_detail
    _codex_card_base3 = draw_codex_card
    _codex_act_base3 = codex_act
    _codex_screen_base3 = draw_codex_screen
    _tower_window_base = draw_tower_window

    def read_meta(self):
        m = self._read_meta_base3()
        raw = self.data.get("meta") if isinstance(self.data.get("meta"), dict) else {}
        try:
            total = max(0.0, float(raw["total_xp"]))
        except (KeyError, TypeError, ValueError):
            total = float(sum(m["xp"].values()))                  # ältere Spielstände: vorhandene XP übernehmen
        m["total_xp"] = total
        try:
            m["level"] = max(1, int(raw["level"]))
        except (KeyError, TypeError, ValueError):
            m["level"] = player_level(total)[0]                   # keine nachträglichen Level-Belohnungen
        cl = raw.get("claimed") if isinstance(raw.get("claimed"), list) else []
        m["claimed"] = [k for k in cl if k in ENEMY_TYPES]
        return m

    def collect_xp(self):
        """Schreibt den Schaden der Türme als XP gut: auf den Turmtyp UND auf die Gesamt-XP (Endlos: nur 10 %)."""
        f = ENDLESS_XP_FACTOR if getattr(self, "endless", False) else 1.0
        gained = 0.0
        for t in getattr(self, "towers", []):
            delta = t.damage_dealt - getattr(t, "xp_mark", 0.0)
            if delta > 0:
                st = t.type["style"]
                g = delta * XP_PER_DAMAGE * f
                self.meta["xp"][st] = self.meta["xp"].get(st, 0.0) + g
                gained += g
            t.xp_mark = t.damage_dealt
        if gained > 0:
            self.meta["total_xp"] = self.meta.get("total_xp", 0.0) + gained
            self.check_levelup()

    def check_levelup(self):
        n = player_level(self.meta.get("total_xp", 0.0))[0]
        last = self.meta.get("level", 1)
        if n > last:
            bonus = sum(5 + 2 * k for k in range(last, n))        # Level k+1 gibt 5 + 2k Tokens
            self.meta["level"] = n
            self.meta["tokens"] += bonus
            self.flash(f"Level {n} erreicht!  +{bonus} Tokens", GOLD, 4.0)

    def unlock_tower(self, i):
        style = TOWER_TYPES[i]["style"]
        need = TOWER_UNLOCK_XP.get(style, 0)
        have = self.meta.get("total_xp", 0.0)
        if not self.tower_unlocked(i) and have < need:
            self.flash(f"Zu wenig Gesamt-XP - es fehlen {int(need - have)}", LIGHT_RED)
            return
        self._unlock_tower_base(i)

    def claim_enemy(self, kind):
        claimed = self.meta.setdefault("claimed", [])
        if self.kills.get(kind, 0) <= 0 or kind in claimed:
            return
        n = ENEMY_TOKEN_REWARD.get(kind, 5)
        claimed.append(kind)
        self.meta["tokens"] += n
        self.persist()
        self.flash(f"+{n} Tokens abgeholt ({ENEMY_INFO[kind]['name']})", GOLD, 3.0)

    def codex_act(self, act):
        if act[0] == "claim":
            self.claim_enemy(act[1])
        else:
            self._codex_act_base3(act)

    def draw_codex_detail(self, d, tick):
        self._codex_detail_base3(d, tick)
        if self.codex_tab != "enemies":
            return
        kind = list(ENEMY_TYPES)[self.codex_sel["enemies"]]
        if self.kills.get(kind, 0) <= 0:
            return
        y = self.codex_content_h
        reward = ENEMY_TOKEN_REWARD.get(kind, 5)
        btn = pygame.Rect(d.x + 18, y + 8, d.w - 36, 46)
        if kind in self.meta.get("claimed", []):
            self.draw_button(btn, "Belohnung abgeholt", "disabled", font=self.small_font)
        else:
            self.draw_button(btn, f"Belohnung abholen:  +{reward} Tokens", "primary", font=self.small_font)
            self.codex_btns.append((btn, ("claim", kind)))
        self.codex_content_h = y + 66

    def draw_codex_card(self, i, item, tick):
        self._codex_card_base3(i, item, tick)
        if self.codex_tab == "enemies" and self.kills.get(item, 0) > 0 and item not in self.meta.get("claimed", []):
            r = self.codex_card_rect(i)
            self.draw_gem(r.right - 14, r.y + 14, 0.7)             # Edelstein = Belohnung wartet

    def draw_level_strip(self):
        """Codex, oben: Spieler-Level mit Balken (füllt sich mit der Gesamt-XP)."""
        total = self.meta.get("total_xp", 0.0)
        lv, rest, need = player_level(total)
        self.screen.blit(self.small_font.render(f"Level {lv}", True, GOLD), (52, 66))
        bar = pygame.Rect(130, 69, 430, 12)
        pygame.draw.rect(self.screen, (20, 23, 34), bar, border_radius=6)
        if rest > 0:
            pygame.draw.rect(self.screen, (90, 190, 120), (bar.x, bar.y, max(6, int(bar.w * rest / need)), bar.h), border_radius=6)
        pygame.draw.rect(self.screen, PANEL_BORDER, bar, 1, border_radius=6)
        self.screen.blit(self.tiny_font.render(f"{int(rest)} / {need} XP", True, DIM), (bar.right + 10, 68))

    def draw_codex_screen(self):
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None
        try:
            self._codex_screen_base3()
        finally:
            pygame.display.flip = real_flip
        if self.tw_open is None:
            self.draw_level_strip()
        pygame.display.flip()

    def draw_tower_window(self, tick):
        self._tower_window_base(tick)
        i = self.tw_open
        if i is not None and not self.tower_unlocked(i):          # Gesamt-XP-Voraussetzung anzeigen
            need = TOWER_UNLOCK_XP.get(TOWER_TYPES[i]["style"], 0)
            have = int(self.meta.get("total_xp", 0.0))
            ok = have >= need
            W = self.tw_rect()
            s = self.tiny_font.render(f"Gesamt-XP: {have} / {need}" + ("" if ok else "  (zu wenig)"), True,
                                      LIGHT_GREEN if ok else LIGHT_RED)
            self.screen.blit(s, (W.right - 304, W.y + 134))

    def build_cost(self, ttype):
        """Preis des nächsten Turms dieser Art: ab dem 5. Turm +12 % pro vorhandenem Turm (gegen Turm-Spam)."""
        n = sum(1 for t in self.towers if t.type is ttype)
        return int(round(ttype["cost"] * (1 + 0.12 * max(0, n - 4))))

    # ==================================================================================================
    # Gegner-Upgrades, neue Anleitung, Menü- und Ende-Anzeige
    # ==================================================================================================
    _read_meta_base4 = read_meta
    _codex_act_base4 = codex_act
    _codex_detail_base4 = draw_codex_detail
    _spawn_enemy_base4 = spawn_enemy
    _award_wave_base4 = award_wave
    _reset_base4 = reset
    _do_reset_base4 = do_reset
    _menu_screen_base4 = draw_menu_screen

    help_scroll = 0
    help_h = 0
    run_xp_gain = 0
    run_tokens_gain = 0

    def read_meta(self):
        m = self._read_meta_base4()
        raw = self.data.get("meta") if isinstance(self.data.get("meta"), dict) else {}
        lv = raw.get("enemy_levels") if isinstance(raw.get("enemy_levels"), dict) else {}
        m["enemy_levels"] = {k: max(0, min(ENEMY_UPG_MAX, int(v))) for k, v in lv.items()
                             if k in ENEMY_TYPES and isinstance(v, (int, float))}
        ENEMY_LEVELS.clear()
        ENEMY_LEVELS.update(m["enemy_levels"])
        return m

    def sync_enemy_levels(self):
        ENEMY_LEVELS.clear()
        ENEMY_LEVELS.update(self.meta.get("enemy_levels", {}))
        self.legend = {k: Enemy(k, 10) for k in ENEMY_TYPES}       # Codex-Vorschau mit den neuen Werten

    def do_reset(self, choice):
        self._do_reset_base4(choice)
        if choice == 0:
            self.meta["enemy_levels"] = {}
        self.sync_enemy_levels()

    def upgrade_enemy(self, kind):
        lv = ENEMY_LEVELS.get(kind, 0)
        if self.kills.get(kind, 0) <= 0 or lv >= ENEMY_UPG_MAX:
            return
        cost = enemy_upgrade_cost(kind, lv)
        if self.meta["tokens"] < cost:
            self.flash(f"Zu wenig Tokens - es fehlen {cost - self.meta['tokens']}", LIGHT_RED)
            return
        self.meta["tokens"] -= cost
        self.meta.setdefault("enemy_levels", {})[kind] = lv + 1
        self.sync_enemy_levels()
        self.persist()
        self.flash(f"{ENEMY_INFO[kind]['name']}: Stufe {lv + 1}", GOLD, 3.0)

    def downgrade_enemy(self, kind):
        lv = ENEMY_LEVELS.get(kind, 0)
        if lv <= 0:
            return
        self.meta.setdefault("enemy_levels", {})[kind] = lv - 1
        self.sync_enemy_levels()
        self.persist()
        self.flash(f"{ENEMY_INFO[kind]['name']}: Stufe {lv - 1} (keine Rückerstattung)", DIM, 2.5)

    def codex_act(self, act):
        if act[0] == "enemy_up":
            self.upgrade_enemy(act[1])
        elif act[0] == "enemy_down":
            self.downgrade_enemy(act[1])
        else:
            self._codex_act_base4(act)

    def draw_codex_detail(self, d, tick):
        self._codex_detail_base4(d, tick)
        if self.codex_tab != "enemies":
            return
        kind = list(ENEMY_TYPES)[self.codex_sel["enemies"]]
        if self.kills.get(kind, 0) <= 0:
            return
        if getattr(self, "_legend_lv", None) != dict(ENEMY_LEVELS):    # Vorschau-Gegner aktualisieren
            self._legend_lv = dict(ENEMY_LEVELS)
            self.legend = {k: Enemy(k, 10) for k in ENEMY_TYPES}
        lv = ENEMY_LEVELS.get(kind, 0)
        x, w, y = d.x + 18, d.w - 36, self.codex_content_h + 4
        self.screen.blit(self.small_font.render(f"Gegner-Upgrade   Stufe {lv}/{ENEMY_UPG_MAX}", True, YELLOW), (x, y))
        self.screen.blit(self.tiny_font.render(
            f"Jetzt: Leben +{5 * lv} %, Tempo +{lv} %, Rüstung +{0.25 * lv:.1f}   |   dafür Gold +{6 * lv} %, XP +{10 * lv} %",
            True, DIM), (x, y + 24))
        self.screen.blit(self.tiny_font.render("Pro Stufe: +5 % Leben, +1 % Tempo, +0,25 Rüstung, +6 % Gold, +10 % XP", True, DIM),
                         (x, y + 40))
        up = pygame.Rect(x, y + 60, w - 58, 44)
        down = pygame.Rect(x + w - 50, y + 60, 50, 44)
        if lv >= ENEMY_UPG_MAX:
            self.draw_button(up, "Höchste Stufe erreicht", "disabled", font=self.small_font)
        else:
            cost = enemy_upgrade_cost(kind, lv)
            can = self.meta["tokens"] >= cost
            self.draw_button(up, f"Gegner verbessern:  {cost} Tokens", "primary" if can else "disabled", font=self.small_font)
            self.codex_btns.append((up, ("enemy_up", kind)))
        self.draw_button(down, "-", "warn" if lv > 0 else "disabled", font=self.font)
        if lv > 0:
            self.codex_btns.append((down, ("enemy_down", kind)))
        self.codex_content_h = y + 118

    def spawn_enemy(self):
        self._spawn_enemy_base4()
        e = self.enemies[-1] if self.enemies else None
        if e is not None and e.kind not in BOSS_KINDS:
            e.reward = max(1, int(round(e.reward * getattr(e, "gold_mult", 1.0))))
        elif e is not None:
            e.reward = int(round(e.reward * getattr(e, "gold_mult", 1.0)))

    # ---- XP inklusive Bonus von verbesserten Gegnern
    def collect_xp(self):
        f = ENDLESS_XP_FACTOR if getattr(self, "endless", False) else 1.0
        gained = 0.0
        for t in getattr(self, "towers", []):
            delta = max(0.0, t.damage_dealt - getattr(t, "xp_mark", 0.0))
            extra = max(0.0, getattr(t, "xp_extra", 0.0) - getattr(t, "xp_extra_mark", 0.0))
            if delta > 0 or extra > 0:
                st = t.type["style"]
                g = (delta + extra) * XP_PER_DAMAGE * f
                self.meta["xp"][st] = self.meta["xp"].get(st, 0.0) + g
                gained += g
            t.xp_mark = t.damage_dealt
            t.xp_extra_mark = getattr(t, "xp_extra", 0.0)
        if gained > 0:
            self.meta["total_xp"] = self.meta.get("total_xp", 0.0) + gained
            self.check_levelup()

    def xp_live(self, style):
        f = ENDLESS_XP_FACTOR if getattr(self, "endless", False) else 1.0
        pool = self.meta["xp"].get(style, 0.0)
        pool += sum(max(0.0, t.damage_dealt - getattr(t, "xp_mark", 0.0)) + max(0.0, getattr(t, "xp_extra", 0.0) - getattr(t, "xp_extra_mark", 0.0))
                    for t in self.towers if t.type["style"] == style) * XP_PER_DAMAGE * f
        return int(pool)

    # ---- Rundenstatistik für die Ende-Anzeige
    def reset(self):
        self._reset_base4()
        self.run_xp_gain = 0
        self.run_tokens_gain = 0

    def award_wave(self):
        gain = self._award_wave_base4()
        self.run_tokens_gain += gain
        self.run_xp_gain += getattr(self, "last_xp_gain", 0)
        return gain

    # ---- Anleitung (scrollbar)
    def help_sections(self):
        return [
            ("Ziel", [f"Überlebe {BOSS_WAVE} Wellen und besiege den Endboss. In Welle {MID_BOSS_WAVE} wartet schon der erste große Boss "
                      "(Kriegsfürst Morgrim). Jeder Gegner, der das Ziel erreicht, kostet dich Leben - bei 0 Leben ist das Spiel verloren. "
                      "Nach dem Sieg kannst du im Endlos-Modus weiterspielen."]),
            ("Steuerung", ["Linksklick: Turm bauen bzw. Turm auswählen   |   Rechtsklick: Auswahl aufheben",
                           "1 / 2 / 3 / 4: Turm zum Bauen wählen (oder Turmleiste unten)",
                           "U: Upgrade des gewählten Turms   |   T: Zielart wechseln (Vorderster, Hinterster, Stärkster, Schwächster)",
                           "Leertaste oder Knopf unten rechts: nächste Welle   |   A: Auto-Wellen   |   F: Tempo x2",
                           "S: speichern (nur zwischen den Wellen)   |   I: Codex   |   F11: Vollbild   |   ESC: Hauptmenü"]),
            ("Türme", ["Schütze: schnell, ein Ziel, Pfeile fliegen gerade (mit Vorhalt). Von Anfang an freigeschaltet.",
                       "Kanone: langsam, Flächenschaden, Kugeln explodieren beim Aufprall; macht 25 % Extra-Schaden gegen gepanzerte Gegner.",
                       "Frostturm: verlangsamt Gegner im Umkreis (Geister sind immun, Bosse nur halb so stark betroffen).",
                       "Blitzturm: Kettenblitz, der von Gegner zu Gegner springt und Rüstung großteils durchschlägt.",
                       "Weitere Türme schaltest du im Codex frei (Tokens + Gesamt-XP). Ab dem 5. Turm derselben Art wird jeder weitere "
                       "12 % teurer - setze lieber auf Upgrades und Fähigkeiten als auf Turm-Spam."]),
            ("Upgrades und Fähigkeiten", [f"Jeder Turm hat 4 Stufen. Das Upgrade kostet Gold, die Stufe muss aber vorher im Codex freigeschaltet sein "
                                          "(Schütze: Stufe 1 bis 3 von Anfang an, Stufe 4 und alle Stufen der anderen Türme kosten XP + Tokens).",
                                          f"Schütze und Kanone haben je 8 Fähigkeiten, davon kannst du bis zu {MAX_SKILLS} pro Turm kombinieren. "
                                          "Sie werden im Codex freigeschaltet (XP des Turmtyps + Tokens) und im Spiel mit Gold am Turm gekauft.",
                                          "Verkaufen bringt 70 % des bezahlten Preises zurück."]),
            ("Gegner und Wellen", ["Jede Welle hat ein Thema (Läufer-Schwarm, Panzer-Kolonne, Geister-Nacht ...). Neue Gegnertypen erscheinen "
                                   "in einer kleineren Premieren-Welle. Gegner werden mit den Wellen stärker gepanzert: Schwache Türme richten "
                                   "später kaum noch Schaden an.",
                                   "Neu ab Welle 45: Totenbeschwörer (erweckt Gefallene als Skelette). Ab Welle 52: Störsender (bremst Türme in seiner Nähe).",
                                   "Die Wellenstärke hängt von der Karte ab: lange Wege und viele Eingänge bringen mehr Gegner und mehr Gold.",
                                   "Der Codex füllt sich, sobald du einen Gegner besiegt hast."]),
            ("XP, Level und Tokens", ["XP: Deine Türme sammeln XP für ihren Turmtyp (Schaden = XP). Damit schaltest du Fähigkeiten und Stufen frei.",
                                      "Gesamt-XP: alles, was je verdient wurde. Sie wird nie ausgegeben, füllt deinen Level-Balken und ist die "
                                      "Voraussetzung, um neue Türme freizuschalten. Jedes neue Level gibt Tokens.",
                                      "Tokens: gibt es für jede geschaffte Welle (je weiter, desto mehr), für neue Level und einmalig als Belohnung "
                                      "für jeden entdeckten Gegner (im Codex abholen).",
                                      "Gegner-Upgrades: Im Codex kannst du Tokens ausgeben, um einen Gegnertyp bis Stufe "
                                      f"{ENEMY_UPG_MAX} zu verbessern. Er wird etwas stärker, gibt dafür aber mehr Gold und XP. Mit '-' senkst du die Stufe wieder.",
                                      "Endlos-Modus: keine Tokens mehr und nur 10 % der XP."]),
            ("Speichern, Game Over, Rekorde", [f"Nach jeder Welle wird automatisch gespeichert. Zwischen den Wellen kannst du bis zu {MAX_SAVES} Spielstände "
                                               "mit eigenem Namen anlegen.",
                                               "Game Over ist endgültig: Autosave und alle Spielstände dieser Runde werden gelöscht.",
                                               "Pro Karte wird die höchste erreichte Welle als Rekord gespeichert. Wenn du ihn brichst, wirst du benachrichtigt."]),
            ("Tipps", ["Baue früh dort, wo viel Weg in Reichweite liegt (Kurven, Zusammenläufe).",
                       "Mische Türme: Frost bremst, die Kanone räumt Gruppen auf, Schützen und Blitze erledigen Einzelziele.",
                       "Heiler, Totenbeschwörer und Störsender zuerst ausschalten (Zielart 'Stärkster' oder 'Vorderster' nutzen).",
                       "Bosse sind gegen Betäubung (Schock) immun - nur der Boss-Schocker der Kanone wirkt."]),
        ]

    def help_view(self):
        return pygame.Rect(48, 74, WIDTH - 96, 448)

    def draw_help_screen(self):
        self.screen.blit(self.background, (0, 0))
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((10, 10, 20, 150))
        self.screen.blit(dim, (0, 0))
        self.draw_panel(pygame.Rect(30, 20, WIDTH - 60, 566))
        title = self.banner_font.render("Anleitung", True, GOLD)
        self.screen.blit(title, (WIDTH // 2 - title.get_width() // 2, 30))
        view = self.help_view()
        content = pygame.Surface((view.w, 3200), pygame.SRCALPHA)
        y, width = 4, view.w - 30
        for head, paras in self.help_sections():
            content.blit(self.font.render(head, True, YELLOW), (0, y))
            y += 28
            for para in paras:
                for k, part in enumerate(wrap_text(para, self.small_font, width - 14)):
                    content.blit(self.small_font.render(part, True, WHITE), (14 if k == 0 else 14, y))
                    y += 20
                y += 5
            y += 12
        self.help_h = y
        limit = max(0, self.help_h - view.h)
        self.help_scroll = max(0, min(self.help_scroll, limit))
        self.screen.blit(content, view.topleft, pygame.Rect(0, self.help_scroll, view.w, view.h))
        if limit > 0:
            track = pygame.Rect(view.right - 8, view.y + 4, 5, view.h - 8)
            pygame.draw.rect(self.screen, (22, 25, 38), track, border_radius=3)
            th = max(24, int(track.h * view.h / self.help_h))
            ty = track.y + int((track.h - th) * self.help_scroll / limit)
            pygame.draw.rect(self.screen, (130, 140, 180), (track.x, ty, track.w, th), border_radius=3)
            hint = self.tiny_font.render("Mausrad / Pfeiltasten: scrollen", True, DIM)
            self.screen.blit(hint, (WIDTH - 54 - hint.get_width(), 44))
        self.draw_button(self.back_rect(), "Zurück", "normal")
        pygame.display.flip()

    def help_event(self, event):
        limit = max(0, self.help_h - self.help_view().h)
        if event.type == pygame.MOUSEWHEEL:
            self.help_scroll = max(0, min(self.help_scroll - event.y * 50, limit))
        elif event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_ESCAPE, pygame.K_RETURN, pygame.K_BACKSPACE):
                self.state = "menu"
            elif event.key in (pygame.K_DOWN, pygame.K_PAGEDOWN):
                self.help_scroll = min(self.help_scroll + (50 if event.key == pygame.K_DOWN else 300), limit)
            elif event.key in (pygame.K_UP, pygame.K_PAGEUP):
                self.help_scroll = max(self.help_scroll - (50 if event.key == pygame.K_UP else 300), 0)
        elif event.type == pygame.MOUSEBUTTONDOWN and event.button == 1 and self.back_rect().collidepoint(event.pos):
            self.state = "menu"

    # ---- Hauptmenü: Level/Tokens oben links, Rekorde aller Karten rechts
    def draw_menu_screen(self):
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None
        try:
            self._menu_screen_base4()
        finally:
            pygame.display.flip = real_flip
        lv, rest, need = player_level(self.meta.get("total_xp", 0.0))
        box = pygame.Rect(12, 12, 190, 62)
        self.draw_panel(box, (34, 40, 62, 225), (18, 22, 36, 225), radius=12, shadow=False)
        self.screen.blit(self.small_font.render(f"Level {lv}", True, GOLD), (box.x + 12, box.y + 8))
        self.draw_gem(box.right - 60, box.y + 17, 0.8)
        self.screen.blit(self.small_font.render(str(self.meta["tokens"]), True, WHITE), (box.right - 46, box.y + 9))
        bar = pygame.Rect(box.x + 12, box.y + 38, box.w - 24, 10)
        pygame.draw.rect(self.screen, (20, 23, 34), bar, border_radius=5)
        if rest > 0:
            pygame.draw.rect(self.screen, (90, 190, 120), (bar.x, bar.y, max(5, int(bar.w * rest / need)), bar.h), border_radius=5)
        pygame.draw.rect(self.screen, PANEL_BORDER, bar, 1, border_radius=5)
        rows = self.maps[:8]
        if rows:
            r = pygame.Rect(WIDTH - 202, 12, 190, 34 + 22 * len(rows))
            self.draw_panel(r, (34, 40, 62, 225), (18, 22, 36, 225), radius=12, shadow=False)
            self.screen.blit(self.small_font.render("Rekorde", True, GOLD), (r.x + 12, r.y + 8))
            for i, m in enumerate(rows):
                best = self.best_wave(m["id"])
                nm = self.tiny_font.render(m["name"][:16], True, DIM)
                self.screen.blit(nm, (r.x + 12, r.y + 36 + i * 22))
                sc = self.tiny_font.render(f"Welle {best}" if best else "-", True, WHITE if best else DIM)
                self.screen.blit(sc, (r.right - 12 - sc.get_width(), r.y + 36 + i * 22))
        pygame.display.flip()

    # ---- Sieg- bzw. Game-Over-Anzeige mit Zusammenfassung
    def draw_end_overlay(self):
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((8, 8, 18, 185))
        self.screen.blit(dim, (0, 0))
        p = pygame.Rect(WIDTH // 2 - 240, 70, 480, 480)
        self.draw_panel(p, (44, 50, 72), (26, 30, 46), radius=16, border=GOLD if self.victory else (170, 80, 80))
        title = self.big_font.render("SIEG!" if self.victory else "GAME OVER", True, GOLD if self.victory else (235, 120, 110))
        self.screen.blit(title, (WIDTH // 2 - title.get_width() // 2, p.y + 14))
        sub = "Der Endboss ist besiegt!" if self.victory else f"Du bist in Welle {self.wave} gescheitert."
        s = self.font.render(sub, True, WHITE)
        self.screen.blit(s, (WIDTH // 2 - s.get_width() // 2, p.y + 84))
        mid = self.cur_map["id"]
        best = self.best_wave(mid)
        new_rec = best == self.wave and getattr(self, "hs_start", 0) < self.wave and getattr(self, "hs_run", None) == self.run_id
        rows = [("Karte", self.cur_map["name"], WHITE), ("Erreichte Welle", str(self.wave), WHITE),
                ("Rekord dieser Karte", f"Welle {best}" + ("  (NEU!)" if new_rec else ""), GOLD),
                ("Verdiente XP", f"+{int(self.run_xp_gain)}", LIGHT_GREEN),
                ("Verdiente Tokens", f"+{int(self.run_tokens_gain)}", LIGHT_GREEN)]
        y = p.y + 124
        for k, (label, value, col) in enumerate(rows):
            if k % 2 == 0:
                self.screen.blit(tint_rect((p.w - 40, 24), (255, 255, 255, 12), 6), (p.x + 20, y - 3))
            self.screen.blit(self.small_font.render(label, True, DIM), (p.x + 30, y))
            v = self.small_font.render(value, True, col)
            self.screen.blit(v, (p.right - 30 - v.get_width(), y))
            y += 26
        note = "Der Spielstand dieser Runde wurde gelöscht." if self.game_over else "C: Endlos weiterspielen (keine Tokens, 10 % XP)"
        n = self.tiny_font.render(note, True, LIGHT_RED if self.game_over else DIM)
        self.screen.blit(n, (WIDTH // 2 - n.get_width() // 2, y + 6))
        for _, label, kind, rect in self.end_buttons():
            self.draw_button(rect, label, kind)

    def draw_menu_screen(self):
        """Hauptmenü wie bisher, zusätzlich oben links Level, Tokens und Level-Balken (ohne das Menü zu überlappen)."""
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None
        try:
            self._menu_screen_base4()
        finally:
            pygame.display.flip = real_flip
        lv, rest, need = player_level(self.meta.get("total_xp", 0.0))
        box = pygame.Rect(10, 10, 166, 62)
        self.draw_panel(box, (34, 40, 62, 225), (18, 22, 36, 225), radius=12, shadow=False)
        self.screen.blit(self.small_font.render(f"Level {lv}", True, GOLD), (box.x + 12, box.y + 8))
        tok = self.small_font.render(str(self.meta["tokens"]), True, WHITE)
        self.screen.blit(tok, (box.right - 12 - tok.get_width(), box.y + 9))
        self.draw_gem(box.right - 12 - tok.get_width() - 12, box.y + 17, 0.8)
        bar = pygame.Rect(box.x + 12, box.y + 38, box.w - 24, 10)
        pygame.draw.rect(self.screen, (20, 23, 34), bar, border_radius=5)
        if rest > 0:
            pygame.draw.rect(self.screen, (90, 190, 120), (bar.x, bar.y, max(5, int(bar.w * rest / need)), bar.h), border_radius=5)
        pygame.draw.rect(self.screen, PANEL_BORDER, bar, 1, border_radius=5)
        pygame.display.flip()

    # ==================================================================================================
    # Standard-Karten, Schwierigkeit, Map-Editor-Knopf, Siegbelohnung
    # ==================================================================================================
    _scan_maps_base5 = scan_maps
    _menu_action_base5 = menu_action
    _menu_icon_base5 = draw_menu_icon
    _maps_event_base5 = maps_event
    _maps_screen_base5 = draw_maps_screen
    _reset_base5 = reset
    _snapshot_base5 = snapshot
    _load_game_base5 = load_game
    _draw_hud_base5 = draw_hud
    _help_sections_base5 = help_sections

    difficulty = "medium"
    diff_pick = None                 # Index der Karte, für die gerade die Schwierigkeit gewählt wird
    victory_bonus_tokens = 0

    def scan_maps(self):
        """Wie bisher, aber Dateien im Ordner maps, die schon als Standard-Karte eingebaut sind, werden ausgelassen."""
        maps = self._scan_maps_base5()
        std_ids = {m["id"] for m in maps if m["file"] is None}
        std_paths = {repr(m["paths"]) for m in maps if m["file"] is None}
        return [m for m in maps if m["file"] is None or (m["id"] not in std_ids and repr(m["paths"]) not in std_paths)]

    # ---- Schwierigkeit
    def set_difficulty(self, key):
        self.difficulty = key if key in DIFFICULTIES else "medium"
        DIFF_KEY[0] = self.difficulty

    def victory_bonus(self):
        return DIFFICULTIES[self.difficulty]["bonus"]

    def reset(self):
        self._reset_base5()
        d = DIFFICULTIES[self.difficulty]
        self.gold = int(self.gold * d["gold"])
        self.lives = max(1, int(round(self.lives * d["lives"])))
        self.victory_bonus_tokens = 0

    def snapshot(self):
        s = self._snapshot_base5()
        s["diff"] = self.difficulty
        return s

    def load_game(self, g):
        self._load_game_base5(g)
        if self.state == "playing" and isinstance(g, dict):
            self.set_difficulty(g.get("diff", "medium"))

    def draw_hud(self):
        self._draw_hud_base5()
        s = self.tiny_font.render(f"Schwierigkeit: {DIFFICULTIES[self.difficulty]['name']}", True, WHITE)
        self.draw_pill(s, 140, 47, (0, 0, 0, 110))

    # ---- Kartenauswahl: bei Standard-Karten zuerst die Schwierigkeit wählen
    def diff_rect(self, i):
        return pygame.Rect(WIDTH // 2 - 210, 196 + i * 72, 420, 64)

    def diff_cancel_rect(self):
        return pygame.Rect(WIDTH // 2 - 100, 420, 200, 38)

    def start_with_difficulty(self, idx, key):
        self.diff_pick = None
        self.set_difficulty(key)
        self.start_game_on(self.maps[idx])

    def maps_event(self, event):
        if self.diff_pick is not None:
            if event.type == pygame.KEYDOWN:
                if event.key == pygame.K_ESCAPE:
                    self.diff_pick = None
                elif event.key in (pygame.K_1, pygame.K_2, pygame.K_3):
                    self.start_with_difficulty(self.diff_pick, DIFF_ORDER[event.key - pygame.K_1])
            elif event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
                for i, key in enumerate(DIFF_ORDER):
                    if self.diff_rect(i).collidepoint(event.pos):
                        self.start_with_difficulty(self.diff_pick, key)
                        return
                if self.diff_cancel_rect().collidepoint(event.pos):
                    self.diff_pick = None
            return
        if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
            for i in range(self.MAPS_PER_PAGE):
                idx = self.map_page * self.MAPS_PER_PAGE + i
                if idx < len(self.maps) and self.map_card_rect(i).collidepoint(event.pos):
                    if self.maps[idx]["file"] is None:          # Standard-Karte: Schwierigkeit wählen
                        self.diff_pick = idx
                    else:                                       # eigene Karte: immer "Mittel"
                        self.set_difficulty("medium")
                        self.start_game_on(self.maps[idx])
                    return
        self._maps_event_base5(event)

    def draw_maps_screen(self):
        real_flip = pygame.display.flip
        pygame.display.flip = lambda: None
        try:
            self._maps_screen_base5()
        finally:
            pygame.display.flip = real_flip
        if self.diff_pick is not None:
            dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
            dim.fill((6, 6, 14, 185))
            self.screen.blit(dim, (0, 0))
            box = pygame.Rect(WIDTH // 2 - 240, 110, 480, 360)
            self.draw_panel(box, (44, 50, 72), (26, 30, 46), radius=16, border=GOLD)
            m = self.maps[self.diff_pick]
            t = self.head_font.render(m["name"], True, WHITE)
            self.screen.blit(t, (box.centerx - t.get_width() // 2, box.y + 14))
            s = self.small_font.render("Schwierigkeit wählen (Tasten 1-3)", True, DIM)
            self.screen.blit(s, (box.centerx - s.get_width() // 2, box.y + 52))
            kinds = ("primary", "select", "danger")
            for i, key in enumerate(DIFF_ORDER):
                d = DIFFICULTIES[key]
                r = self.diff_rect(i)
                self.draw_button(r, "", kinds[i])
                self.screen.blit(self.font.render(f"{i + 1}.  {d['name']}", True, WHITE), (r.x + 16, r.y + 8))
                bonus = self.tiny_font.render(f"Siegbelohnung: {d['bonus']} Tokens", True, GOLD)
                self.screen.blit(bonus, (r.right - 16 - bonus.get_width(), r.y + 12))
                self.screen.blit(self.tiny_font.render(d["desc"], True, (225, 228, 240)), (r.x + 16, r.y + 38))
            self.draw_button(self.diff_cancel_rect(), "Abbrechen", "normal", font=self.small_font)
        pygame.display.flip()

    # ---- Hauptmenü mit Knopf "Map Editor"
    def menu_buttons(self):
        out = []
        if self.started and not self.locked:
            primary = [("continue", "Weiterspielen", "primary"), ("new", "Neues Spiel", "normal")]
        else:
            primary = [("new", "Spiel starten", "primary")]
        top = 240
        for key, label, kind in primary:
            out.append((key, label, kind, True, pygame.Rect(WIDTH // 2 - 150, top, 300, 40)))
            top += 46
        top += 4
        small = [("save", "Speichern", self.can_save()), ("load", "Laden", self.has_save()),
                 ("codex", "Codex", True), ("help", "Anleitung", True),
                 ("editor", "Map Editor", True), ("fullscreen", f"Vollbild: {'AN' if self.fullscreen else 'AUS'}", True)]
        for i, (key, label, enabled) in enumerate(small):
            out.append((key, label, "normal", enabled, pygame.Rect(WIDTH // 2 - 205 + (i % 2) * 210, top + (i // 2) * 42, 200, 36)))
        out.append(("quit", "Beenden", "danger", True, pygame.Rect(WIDTH // 2 - 205, top + 3 * 42, 410, 36)))
        return out

    def open_editor(self):
        import pathlib
        import webbrowser
        p = os.path.join(_HERE, "map_editor.html")
        if not os.path.exists(p):
            self.flash("map_editor.html fehlt - sie muss im selben Ordner wie das Spiel liegen", LIGHT_RED, 4.0)
            return
        try:
            webbrowser.open(pathlib.Path(p).as_uri())
            self.flash("Karten-Editor im Browser geöffnet - exportierte Karten kommen in den Ordner maps", GOLD, 4.5)
        except Exception:
            self.flash("Der Browser konnte nicht geöffnet werden - öffne map_editor.html selbst", LIGHT_RED, 4.0)

    def menu_action(self, key):
        if key == "editor":
            self.open_editor()
            return True
        return self._menu_action_base5(key)

    def draw_menu_icon(self, key, c, enabled=True):
        if key != "editor":
            return self._menu_icon_base5(key, c, enabled)
        col = WHITE if enabled else (120, 124, 140)
        x, y = c
        pygame.draw.rect(self.screen, col, (x - 9, y - 7, 14, 14), 2, border_radius=2)
        pygame.draw.line(self.screen, col, (x - 9, y), (x + 5, y), 1)
        pygame.draw.line(self.screen, col, (x - 2, y - 7), (x - 2, y + 7), 1)
        pygame.draw.line(self.screen, col, (x + 2, y + 8), (x + 10, y - 4), 3)          # Stift
        pygame.draw.polygon(self.screen, col, [(x + 1, y + 6), (x + 4, y + 9), (x, y + 10)])

    def help_sections(self):
        secs = self._help_sections_base5()
        extra = ("Schwierigkeit und eigene Karten",
                 ["Bei den Standard-Karten wählst du vor dem Start Leicht, Mittel oder Schwer. Leicht: weniger Gegner, schwächere Bosse, "
                  "mehr Startgold und Leben. Schwer: mehr Gegner, stärkere Bosse, weniger Startgold und Leben. Je schwerer, desto größer "
                  f"die Siegbelohnung: {DIFFICULTIES['easy']['bonus']} / {DIFFICULTIES['medium']['bonus']} / {DIFFICULTIES['hard']['bonus']} Tokens "
                  "für den Sieg über den Endboss.",
                  "Eigene Karten: Im Hauptmenü öffnet 'Map Editor' den Karten-Editor im Browser (map_editor.html muss neben TD.py liegen). "
                  "Baue dort deine Karte, klicke auf 'Karte exportieren' und lege die .json-Datei in den Ordner maps neben TD.py. "
                  "Beim nächsten Öffnen der Kartenauswahl ist sie dabei (eigene Karten haben immer die Schwierigkeit Mittel)."])
        return secs[:-1] + [extra] + secs[-1:]

    # ---- Sieg- bzw. Game-Over-Anzeige (mit Schwierigkeit und Siegbelohnung)
    def draw_end_overlay(self):
        dim = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
        dim.fill((8, 8, 18, 185))
        self.screen.blit(dim, (0, 0))
        p = pygame.Rect(WIDTH // 2 - 240, 50, 480, 500)
        self.draw_panel(p, (44, 50, 72), (26, 30, 46), radius=16, border=GOLD if self.victory else (170, 80, 80))
        title = self.big_font.render("SIEG!" if self.victory else "GAME OVER", True, GOLD if self.victory else (235, 120, 110))
        self.screen.blit(title, (WIDTH // 2 - title.get_width() // 2, p.y + 10))
        sub = "Du hast es geschafft - der Endboss ist besiegt!" if self.victory else f"Du bist in Welle {self.wave} gescheitert."
        s = self.font.render(sub, True, WHITE)
        self.screen.blit(s, (WIDTH // 2 - s.get_width() // 2, p.y + 76))
        best = self.best_wave(self.cur_map["id"])
        new_rec = best == self.wave and getattr(self, "hs_start", 0) < self.wave and getattr(self, "hs_run", None) == self.run_id
        d = DIFFICULTIES[self.difficulty]
        rows = [("Karte", self.cur_map["name"], WHITE), ("Schwierigkeit", d["name"], WHITE),
                ("Erreichte Welle", str(self.wave), WHITE),
                ("Rekord dieser Karte", f"Welle {best}" + ("  (NEU!)" if new_rec else ""), GOLD),
                ("Verdiente XP", f"+{int(self.run_xp_gain)}", LIGHT_GREEN),
                ("Verdiente Tokens", f"+{int(self.run_tokens_gain)}", LIGHT_GREEN)]
        if self.victory:
            rows.append(("Siegbelohnung", f"+{self.victory_bonus_tokens} Tokens ({d['name']})", GOLD))
        y = p.y + 114
        for k, (label, value, col) in enumerate(rows):
            if k % 2 == 0:
                self.screen.blit(tint_rect((p.w - 40, 24), (255, 255, 255, 12), 6), (p.x + 20, y - 3))
            self.screen.blit(self.small_font.render(label, True, DIM), (p.x + 30, y))
            v = self.small_font.render(value, True, col)
            self.screen.blit(v, (p.right - 30 - v.get_width(), y))
            y += 26
        note = "Der Spielstand dieser Runde wurde gelöscht." if self.game_over else "C: Endlos weiterspielen (keine Tokens, 10 % XP)"
        n = self.tiny_font.render(note, True, LIGHT_RED if self.game_over else DIM)
        self.screen.blit(n, (WIDTH // 2 - n.get_width() // 2, y + 4))
        for _, label, kind, rect in self.end_buttons():
            self.draw_button(rect, label, kind)

    _editor_port = None

    def open_editor(self):
        """Öffnet map_editor.html im Standard-BROWSER (über einen kleinen lokalen Server, nur für diese eine Datei)."""
        import http.server
        import pathlib
        import threading
        import webbrowser
        p = os.path.join(_HERE, "map_editor.html")
        if not os.path.exists(p):
            self.flash("map_editor.html fehlt - sie muss im selben Ordner wie das Spiel liegen", LIGHT_RED, 4.0)
            return

        if self._editor_port is None:
            class Handler(http.server.BaseHTTPRequestHandler):
                def do_GET(h):
                    if h.path.split("?")[0] not in ("/", "/map_editor.html"):
                        h.send_error(404)
                        return
                    try:
                        with open(p, "rb") as fh:
                            data = fh.read()
                    except OSError:
                        h.send_error(404)
                        return
                    h.send_response(200)
                    h.send_header("Content-Type", "text/html; charset=utf-8")
                    h.send_header("Content-Length", str(len(data)))
                    h.end_headers()
                    h.wfile.write(data)

                def log_message(h, *args):
                    pass

            server = None
            for port in (8765, 0):                         # feste Adresse, damit der Editor seine Karte wiederfindet
                try:
                    server = http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler)
                    break
                except OSError:
                    continue
            if server is not None:
                threading.Thread(target=server.serve_forever, daemon=True).start()
                self._editor_port = server.server_address[1]
            else:
                self._editor_port = 0
        url = f"http://127.0.0.1:{self._editor_port}/map_editor.html" if self._editor_port else pathlib.Path(p).as_uri()
        try:
            webbrowser.open(url)
            self.flash("Karten-Editor im Browser geöffnet - exportierte Karten kommen in den Ordner maps", GOLD, 4.5)
        except Exception:
            self.flash(f"Browser konnte nicht geöffnet werden - öffne selbst: {url}", LIGHT_RED, 6.0)

    _open_editor_desktop = open_editor

    # ---- Web-Anpassungen
    _apply_display_web = apply_display
    _toggle_fullscreen_web = toggle_fullscreen
    _menu_action_web = menu_action
    _menu_event_web = menu_event

    def apply_display(self):
        if IS_WEB:
            self.fullscreen = False
            self.screen = pygame.display.set_mode((WIDTH, HEIGHT))      # ohne SCALED: sonst stimmen im Browser die Mauspositionen nicht
        else:
            self._apply_display_web()

    def toggle_fullscreen(self):
        if IS_WEB:
            self.flash("Vollbild: im Browser mit F11", GOLD, 2.5)
        else:
            self._toggle_fullscreen_web()

    def menu_action(self, key):
        if IS_WEB and key == "quit":
            self.flash("Zum Beenden einfach den Browser-Tab schliessen", GOLD, 3.0)
            return True
        return self._menu_action_web(key)

    def menu_event(self, event):
        if IS_WEB and event.type == pygame.KEYDOWN and event.key == pygame.K_ESCAPE and not (self.started and not self.locked):
            return True                              # ESC im Startmenü beendet im Browser nichts
        return self._menu_event_web(event)

    def open_editor(self):
        if IS_WEB:
            try:
                import platform
                platform.window.open("map_editor.html", "_blank")
                self.flash("Karten-Editor in neuem Tab geöffnet", GOLD, 3.0)
            except Exception:
                self.flash("Editor konnte nicht geöffnet werden - Adresse: map_editor.html neben dem Spiel", LIGHT_RED, 4.0)
            return
        self._open_editor_desktop()

    async def run(self):
        running = True
        while running:
            dt = min(self.clock.tick(FPS) / 1000, 0.05)
            self.toast_timer = max(0.0, self.toast_timer - dt)
            running = self.handle_events()
            if self.state == "playing":
                for _ in range(self.speed):      # Tempo x2 = zwei Update-Schritte pro Frame
                    self.update(dt)
                self.draw()
            elif self.state == "menu":
                self.update_menu(dt)
                self.draw_menu_screen()
            elif self.state == "maps":
                self.draw_maps_screen()
            elif self.state == "codex":
                self.draw_codex_screen()
            elif self.state == "slots":
                self.draw_slots_screen()
            else:
                self.draw_help_screen()
            await asyncio.sleep(0)                 # Browser bekommt Zeit zum Zeichnen (Pflicht bei pygbag)
        self.persist()
        if not IS_WEB:
            pygame.quit()
            sys.exit()


if __name__ == "__main__":
    asyncio.run(Game().run())