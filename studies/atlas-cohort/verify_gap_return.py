"""Audit GapReturn and independently apply the rectangle clauses to finite tests."""
import argparse
from generate_gap_types import ALL_CASES, extract
from generate_profiles import run as simulate
from verify_frontier import HERE, check_axioms, run


def proof_audit(fresh):
    run(HERE, "lake", "build", "GapReturn")
    names = ["Test.readings", "unpaint"]
    names += ["GapReturn." + name for name in (
        "untouched", "state", "unchanged", "lags", "remove", "classification",
        "all_rectangles", "gap_starts", "interrupted_iff", "unbounded_return", "remote",
        "rays", "clear_iff", "uncovered", "direct", "hull_block", "covered", "exterior")]
    names += ["Four." + name for name in (
        "boxes", "exterior", "exterior40", "unread", "repeated", "necessary", "comparison", "direct",
        "obstruction40", "obstruction41first", "obstruction41second",
        "gap40", "gap41first", "gap41second", "mark40", "mark41first", "mark41second")]
    tests = """
open AtlasFrontier.LastFailure
namespace AtlasFrontier.LastFailure.GapReturn
example : ¬ Interrupted 40 39 := by rw [interrupted_iff (by decide) (by decide)]; decide
example : Interrupted 40 40 := by rw [interrupted_iff (by decide) (by decide)]; decide
example : ¬ Interrupted 40 41 := by rw [interrupted_iff (by decide) (by decide)]; decide
example : ¬ Pass 40 40 70 := by
  rw [classification (by decide) (by decide)]
  unfold Schedule
  omega
example : Pass 40 40 74 := by
  rw [classification (by decide) (by decide)]
  unfold Schedule
  omega
end AtlasFrontier.LastFailure.GapReturn

namespace AtlasFrontier.LastFailure.Four
-- No extra inventory and no other marked cells are required.
example (hit : Arrival 43314596) (mark : ¬ BlankAt 43314596 (81,-323)) :
    ¬ Works 43314596 40 4494 := obstruction40 hit mark _ (by decide) (by decide)
-- Falsify a proposed box missing its last column.
example : boxCheck 40 4494 ⟨-45,-453,126,131⟩ = false := by decide +kernel
end AtlasFrontier.LastFailure.Four
"""
    check_axioms(HERE, ["GapReturn"], ["AtlasFrontier.LastFailure." + s for s in names], tests)
    if fresh:
        run(HERE, "lake", "env", "leanchecker", "--fresh", "--verbose", "GapReturn")


def step(word, pose, board):
    x, y, h = pose
    c = board.get((x, y), 0)
    if c + 1 == len(word):
        board.pop((x, y))
    else:
        board[x, y] = c + 1
    h = (h + (1 if word[c] == "R" else -1)) % 4
    return x + (0, 1, 0, -1)[h], y + (1, 0, -1, 0)[h], h


def rectangle(word, pose, board, lag, dx, dy, projected=False):
    """Direct departure hull and sparse board clauses for two nonzero drift components."""
    after, end = board.copy(), pose
    west = east = pose[0]
    south = north = pose[1]
    for _ in range(lag):
        x, y, _ = end
        west, east = min(west, x), max(east, x)
        south, north = min(south, y), max(north, y)
        end = step(word, end, after)
    if projected and (west < -45 or north > -323 or dx <= 0 or dy >= 0):
        raise ValueError("Departure or forward sweep outside retained quadrant")
    if end != (pose[0]+dx, pose[1]+dy, pose[2]):
        return False

    def inside(x, y):
        return west <= x <= east and south <= y <= north

    for (x, y), c in board.items():
        if inside(x, y):
            if not inside(x+dx, y+dy) or after.get((x+dx, y+dy), 0) != c:
                return False
        else:
            # Last possible translate before crossing the back of either axis.
            i = (x-west)//dx if dx > 0 else (east-x)//-dx
            j = (y-south)//dy if dy > 0 else (north-y)//-dy
            k = min(i, j)
            if k > 0 and inside(x-k*dx, y-k*dy):
                return False
    # Include mismatches from blank to nonzero as well.
    return all(not (inside(x, y) and inside(x-dx, y-dy)) or board.get((x-dx, y-dy), 0) == c
               for (x, y), c in after.items())


def seeded_checks():
    checks = 0
    for n in (3, 4, 8, 40, 41, 257):
        pose, board = (0, 0, 0), {(-1-n, -2): 1}
        for t in range(89):
            for m in sorted({1, 2, n-1, n, n+1, 2*n}):
                if m == 1:
                    expected = 39 <= t <= 51 or t >= 56
                elif m < n:
                    expected = t >= 56
                elif m == n:
                    expected = 56 <= t <= 69 or t >= 74
                else:
                    expected = t >= 74
                if rectangle("LLR", pose, board, 18*m, -m, -m) != expected:
                    raise ValueError(f"Seeded LLR disagreement for n={n}, m={m}, t={t}")
                checks += 1
            pose = step("LLR", pose, board)
    print("Seeded LLR direct rectangle checks", checks, flush=True)


def altered_checks(word, pose, board, i, lag, dx, dy):
    """Synthetic edits of the board at a tested start, outside the read set."""
    variant = board.copy()

    def expect(success):
        if rectangle(word, pose, variant, lag, dx, dy, projected=True) != success:
            raise ValueError(f"Edited-board mismatch at offset {i}")

    if i in (4493, 4494, 4648, 16894):
        del variant[81, -323]
        expect(True)
        # Keep the immediate corner blank and mark just its next copy.
        variant[201, -443] = 1
        expect(i in (4493, 4648))
        return 2
    if i in (4803, 4804, 4958, 4960):
        del variant[87, -327]
        expect(i in (4803, 4960))
        del variant[87, -326]
        del variant[88, -327]
        expect(True)
        return 2
    if i in (5231, 5232, 5268):
        del variant[91, -329]
        expect(True)
        return 1
    return 0


def four_checks():
    """Numerical evidence only. Reconstruct the entrance and test the actual hypotheses."""
    word, t, p, dx, dy = ALL_CASES["Four"]
    observed = simulate(word, t, p)
    if extract("Four", observed) != (HERE/"GapTypes/FourData.lean").read_text():
        raise ValueError("Local Four entrance differs from the profile used in Lean")
    _, board, pose, _, _ = observed
    sites = [(81, -323), (87, -326), (87, -327), (88, -327), (91, -329)]
    marks = {z: board.get(z, 0) for z in sites}
    if set(marks.values()) != {2}:
        raise ValueError(f"Unexpected entrance phases {marks}")
    print("Four entrance phases", marks, flush=True)
    for _ in range(4493):
        pose = step(word, pose, board)
    # The subsequent checks assert that every simulated read and every tested
    # rectangle sweep lies in this forward-closed subset of the board.
    board = {(x, y): c for (x, y), c in board.items() if c and x >= -45 and y <= -323}
    targets = {}
    for m, a, b in ((40, 4494, 4648), (41, 4804, 4960), (41, 5232, 5268)):
        for i in range(a-1, b+1):
            targets[i] = (m, i < a or b <= i)
        targets[a+p*m] = (m, True)
    targets[4958+41*p] = (41, True)
    altered = 0
    for i in range(4493, max(targets)+1):
        if pose[0] < -45 or pose[1] > -323:
            raise ValueError("Walk left retained quadrant")
        if i in targets:
            m, expected = targets[i]
            if rectangle(word, pose, board, p*m, dx*m, dy*m, projected=True) != expected:
                raise ValueError(f"Four mismatch at multiplier {m}, offset {i}")
            altered += altered_checks(word, pose, board, i, p*m, dx*m, dy*m)
        pose = step(word, pose, board)
    print("Four edited-board checks", altered, "(synthetic tests)", flush=True)
    print("Four direct rectangle checks", len(targets), "(numerical evidence only)", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="recheck all Lean dependencies")
    parser.add_argument("--numerical", action="store_true", help="also replay Four from blank")
    args = parser.parse_args()
    proof_audit(args.fresh)
    seeded_checks()
    if args.numerical:
        four_checks()
