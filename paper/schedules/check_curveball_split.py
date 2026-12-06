"""Enumerate the labelled eight-vertex example and its exact ordinary Curveball kernel."""
from itertools import combinations
from math import comb
from sympy import Matrix, Rational


def realizations(degrees, vertex=0, edges=frozenset()):
    if vertex == len(degrees):
        yield edges
        return
    available = [v for v in range(vertex+1, len(degrees)) if degrees[v] > 0]
    for neighbours in combinations(available, degrees[vertex]):
        residual = degrees.copy()
        for v in neighbours:
            residual[v] -= 1
        yield from realizations(residual, vertex+1, edges.union((vertex,v) for v in neighbours))


def conditional_signature(graph, i, j):
    # Feasible redistributions preserve the mutual edge, the common neighbours,
    # all other edges and the two labelled degrees (fixed throughout this list).
    fixed = frozenset(edge for edge in graph if edge == (i,j) or not {i,j}.intersection(edge))
    neighbours = [{v for edge in graph if u in edge for v in edge if v != u} for u in (i,j)]
    return fixed, frozenset.intersection(*(frozenset(v) for v in neighbours))


degrees = [6,6,1,1,3,3,3,3]
states = list(realizations(degrees))
assert len(states) == 6
kernel = Matrix.zeros(6)
for i,j in combinations(range(len(degrees)), 2):
    groups = {}
    for k, graph in enumerate(states):
        groups.setdefault(conditional_signature(graph,i,j), []).append(k)
    for group in groups.values():
        for a in group:
            for b in group:
                kernel[a,b] += Rational(1, comb(len(degrees),2)*len(group))
expected = {1:1, Rational(13,14):1, Rational(25,28):2, Rational(23,28):2}
assert kernel.eigenvals() == expected
print("Enumerated six states. Exact eigenvalues and multiplicities:", expected)

def distance_from_first(transition, steps):
    row = (transition**steps).row(0)
    return sum(abs(probability - Rational(1, 6)) for probability in row) / 2


tolerance = Rational(1, 100)
for steps in (52, 53):
    assert distance_from_first(kernel, steps) == Rational(13, 14)**steps / 2
assert distance_from_first(kernel, 52) > tolerance > distance_from_first(kernel, 53)
assert Rational(161, 200)**18 / 2 > tolerance
assert Rational(2, 3) * Rational(317, 400)**18 > tolerance
a = Rational(4, 5)**19
c = Rational(3, 5)**19
deviations = [x*a + y*a + x*y*c for x in (1, -1) for y in (2, -1, -1)]
assert sum(map(abs, deviations)) / 12 == Rational(2, 3) * a < tolerance
print("One-percent mixing: 53 ordinary attempts; 19 is optimal for fixed block probabilities.")

# Enumerate the two conditional block kernels directly on the original states.
def block_kernel(vertices):
    result = Matrix.zeros(len(states))
    pairs = list(combinations(vertices, 2))
    for i, j in pairs:
        groups = {}
        for index, graph in enumerate(states):
            groups.setdefault(conditional_signature(graph, i, j), []).append(index)
        for group in groups.values():
            for row in group:
                for col in group:
                    result[row, col] += Rational(1, len(pairs)*len(group))
    return result


left = block_kernel(range(4))
right = block_kernel(range(4, 8))
assert left*right == right*left
for steps in (16, 17):
    passing = []
    for count in range(steps+1):
        transition = left**count * right**(steps-count)
        distances = [sum(abs(p-Rational(1, 6)) for p in transition.row(i))/2 for i in range(6)]
        assert len(set(distances)) == 1
        if max(distances) <= tolerance:
            passing.append(count)
            assert distances[0] == Rational(512,59049)
    assert passing == ([] if steps == 16 else [10])
print("Predetermined schedules: 16 never suffices; at 17 exactly the (10,7) split passes from every state.")
