"""Exact boundary and consistency checks for rotation_pool, without a parameter search."""
from fractions import Fraction as F
if __package__:
    from .rotation_pool import solve
else:
    from rotation_pool import solve


def main():
    G = [["13/3", "-1/3", "1/3"], ["-1/3", "13/3", "-1/3"], ["1/3", "-1/3", "13/3"]]
    cert = solve({"gram": G})["axis_certificate"]
    assert cert["passed"] and cert["signs"] == [1, -1, 1] and cert["tau"] == ["2"]*3
    G[0][2] = G[2][0] = "-1/3"
    assert not solve({"gram": G})["axis_certificate"]["passed"]
    assert not solve({"gram": [[4, 1], [1, 4]]})["axis_certificate"]["passed"]
    weak = solve({"gram": [[4, 0], [0, 0]], "charges": [0, "6/5"], "h": 1, "J": 0})
    assert weak["axis_certificate"]["tau"] == ["3", "62"]
    assert weak["minimizers"]["lambda"][0]["exact"] == ["0", "0"]
    assert "lambda" not in solve({"A": [[1]], "charges": [0], "h": 1, "J": 1})["minimizers"]
    # No small-charge expansion. At h=1, Q=6/5, G=0 the exact static work is 8/5.
    lo, hi = map(F, weak["minimizers"]["sum_work"]["exact"])
    assert lo <= F(8, 5) <= hi
    sample = solve({"h": 200, "J": 1, "charges": [1, 2, 3, 4, 5], "step": "1/20",
                    "A": [[2,0,0,0,0], [0,2,0,0,0], [0,0,2,0,0], [0,0,0,2,0], [0,0,0,0,2]]})
    assert sample["axis_certificate"]["passed"]
    out = sample["minimizers"]
    assert F(out["joint_l1_error"]) == F(8541, 32000000000)
    assert F(out["lambda"][-1]["exact"][1]) == F(797017469, 1754276380) < F(5, 11)
    print("Exact orientation, weak-row, normalization and five-field checks passed.")


if __name__ == "__main__":
    main()
