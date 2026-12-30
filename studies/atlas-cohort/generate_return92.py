"""Rebuild the local period-668 entrance and find the exterior extremal marks."""
from pathlib import Path
from generate_gap_types import extract
from generate_profiles import run

CASE = ("LLLRLLRLRRRLRRLL", 32941419, 668, -4, -2)


def generate(observed=None):
    tape = observed or run(*CASE[:3])
    field = tape[1]
    # X=-2y, Y=-x. Keep only undominated sites outside the read strip.
    exterior = []
    for (x, y), phase in field.items():
        if phase and x <= -288 and y <= 173:
            if x - 2*y > -608:
                exterior.append((-2*y, x, y))
            elif not (-304 <= x and 156 <= y):
                raise ValueError(('active mark outside entrance box', x, y))
    marks, west = [], -287
    for _, x, y in sorted(exterior):
        if x < west:
            marks.append((x, y))
            west = x
    if len(exterior) != 3446 or len(marks) != 9:
        raise ValueError('changed numerical exterior')
    return extract('Return92', tape, CASE).replace('generate_gap_types.py', 'generate_return92.py'), marks


if __name__ == '__main__':
    data, marks = generate()
    Path(__file__).with_name('Return92').joinpath('Data.lean').write_text(data)
    print(marks)
