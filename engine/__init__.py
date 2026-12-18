"""Project 2 engines: drawing generation and text generation.

``engine.drawing`` is Engine 1 (drawings from blocks, with the
task's ideal drawing and rules). ``engine.textgen`` is Engine 2
(texts describing those drawings and their general rules).
``engine.program`` is the shared task model both engines agree
on. ``engine.blocks`` is the block unit (colour + symbol, X/Y).
``engine.rules`` is the ONE rule system (checking, canonical
text, feasibility). ``engine.uniqueness`` is the engineered-rules
uniqueness check (GENERATE -> CHECK -> ADD RULE) and the measured
difficulty floor. ``engine.verify`` is verification inside the
engine (WRITE / READ / TEST A / TEST B). ``engine.inference``
is the reverse-inference test family.
"""

from . import blocks, drawing, inference, program, rules, textgen, uniqueness, verify

__all__ = ["blocks", "drawing", "inference", "program", "rules",
           "textgen", "uniqueness", "verify"]
