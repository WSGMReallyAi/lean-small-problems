"""Reproduce the example, an exact static check and a denominator check."""
from fractions import Fraction as F
if __package__:
    from .rotation_envelope import solve, ratios
else:
    from rotation_envelope import solve, ratios


def main():
    result = solve(dict(h=10, J="1/100", charges=[1, 2], A=[[1], ["-1/2"]],
                        step="1/50", order=23))
    assert result["full_NPC_sufficient_condition"]
    assert result["excludes_bare_fractions"]
    assert result["lambda"][0]["outer"] == ["0.2020574196", "0.2022974469"]
    assert result["lambda"][1]["outer"] == ["0.7977025531", "0.7979425804"]
    assert F(result["lambda"][0]["exact"][0]) > F(1,5)
    print("Rotating comparison passed:", result["lambda"][0]["outer"])

    # h = 2, augmented rows orthogonal with squared lengths 2.
    # sqrt(1+2 Q_i^2) = 201/199 and 289/287 respectively.
    known = solve(dict(h=2, J=0, charges=["20/199", "-24/287", 0],
                       A=[[1], [-1], [4]], step="1/1000", order=12))
    assert not known["full_NPC_sufficient_condition"]
    a, b = F(1,199), F(1,287)
    def contains(entry, x):
        lo, hi = map(F, entry["exact"])
        return lo <= x <= hi
    assert contains(known["twice_QPhi_over_h"][0], a)
    assert contains(known["twice_QPhi_over_h"][1], b)
    assert contains(known["lambda"][0], a/(a+b))
    assert known["lambda"][2]["exact"] == ["0", "0"]
    print("Orthogonal exact static work and zero row passed.")
    assert ratios([(F(-1),F(1)),(F(0),F(1))]) is None
    assert ratios([(F(-2),F(-1)),(F(3),F(4))])[0] == (F(-2), F(-1,3))
    print("Signed ratio and possible zero denominator passed.")


if __name__ == "__main__":
    main()
