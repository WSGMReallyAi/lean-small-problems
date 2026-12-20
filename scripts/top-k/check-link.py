"""Verify the exact seven-candidate example in notes/top-k-link.md without SciPy."""

from fractions import Fraction as Q
import json
from pathlib import Path

from flow import attack, parent, require, verify
from winner import winner


def check():
    votes = json.loads(Path(__file__).with_name("flow-seven.json").read_text())["instance"]["ballots"]
    # Labels in order are w, c, a, d, e, f, g.
    require(winner(votes) == 1, "The reference rule did not select c")
    flow = [[Q(0)] * 7 for _ in votes]

    def send(row, u, v, amount):
        pred = parent(7, votes[row])
        while u != v:
            require(pred[v] != v, "Transfer not supported by the report")
            flow[row][v] += amount
            v = pred[v]

    send(0, 1, 2, Q(7, 4))
    send(2, 1, 2, Q(7, 4))
    send(1, 1, 0, Q(3, 2))
    send(3, 0, 2, Q(3, 4))
    send(4, 0, 2, Q(3, 4))
    verify(dict(instance=dict(n=7, winner=1, zero=2, ballots=votes),
                flow=flow, distortion="5/2", budget="3/4", radii=[1, 1, 0, 1, 1, 1, 1]))
    for b in (0, 3, 4, 5, 6):
        flow = [[Q(0)] * 7 for _ in votes]
        for i in (0, 1, 2):
            send(i, 1, b, Q(5, 3))
        verify(dict(instance=dict(n=7, winner=1, zero=b, ballots=votes),
                    flow=flow, distortion="7/3", budget="2/3",
                    radii=[0, 1, 0, 0, 0, 0, 0]))

    def lower(w, b, q):
        gain, drop = attack(7, votes, w, [Q(int(j != b)) for j in range(7)])
        require(drop > 0 and 1 + 2 * gain / drop == q, "Incorrect polar lower bound")

    lower(0, 1, 3)
    lower(2, 0, Q(11, 3))
    for w in (3, 4, 5, 6):
        lower(w, 0, Q(13, 3))
    print("Verified unique optimum c at 5/2.")


if __name__ == "__main__":
    check()
