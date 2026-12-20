"""Hand-selected regression cases. No numerical optimization."""
from arbitrary import choose
from fractions import Fraction as Q

assert choose(1, [[]]) == 0
assert choose(2, [[]]) == 0
assert choose(2, [[0], [1]]) == 0
assert choose(3, [[0, 1, 2], [1, 2, 0], [2, 1, 0]]) == 1
assert choose(10, [[3, 0], [1, 3], [1, 0]]) == 1
assert choose(6, [[0, 1, 2, 3], [2, 3, 4, 5], [4, 5, 0, 1]]) == 0

# The four groups in the ordered top-9 separation example.
votes = ([list(range(9))]*223 + [list(range(1, 10))]*157
         + [list(range(2, 11))]*75 + [list(range(3, 12))]*45)
assert choose(12, votes) == 1
# Bound the finite threshold by exact rational endpoints.
def room(x):
    return 1/(x-1) + 2/(x*x-2)

assert room(Q(1483697, 10**6)) > 12 > room(Q(1483698, 10**6))
# B is minimax on these ballots. Use AllSizes.weak_edge for the upper
# and the four radius witnesses from the separation for the lower.
L = Q(343, 277)
assert (1+L)*380 > 500
assert (1+L)*157 + L*120 == 500
assert min(Q(777, 223), Q(963, 277), Q(1193, 343), Q(1901, 545)) == 1+2*L
print("Passed. Top-9 among 12, winner B, profile value", 1+2*L)
