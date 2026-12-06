"""Item 7: forced vertices as singleton items.  A generalised composition is an ordered list of items; item types:
  'J'  : single vertex joined to every later vertex (dominating at its turn),
  'I'  : single vertex joined to no later vertex (isolated at its turn),
  (t,p): two-hub block, both hubs joined to every later vertex, leaves joined to no later vertex.
Every item is joined to all earlier join-type vertices (hubs / 'J').
Claim (Corollary 6 of the revised paper): P_d = (1 - sum w_b) Id + sum_b w_b Q_b over blocks b only, with
w_b = C(t_b+2,2)/C(n,2); spectrum {1 - C(n,2)^-1 sum_b a(t_b, j_b)} with multiplicity prod[C(t,j)-C(t,j-1)];
gap = min_b (t_b+2) / (n(n-1)) over the (non-singleton) blocks; number of states prod_b C(t_b,p_b).
Exact check against the redistribution kernel on all lists with at most 3 blocks and n<=11 (state count <= 140).
"""
import sys, itertools
from fractions import Fraction
from math import comb
sys.path.insert(0, '.')
import independent_rebuild as ir

def degrees(items):
    # vertices in order; each vertex knows whether it is join-type
    sizes = [1 if it in ('J', 'I') else it[0] + 2 for it in items]
    joinsize = [1 if it == 'J' else (0 if it == 'I' else 2) for it in items]  # number of join-type vertices in item
    deg = []
    for b, it in enumerate(items):
        later = sum(sizes[b + 1:])
        earlier_join = sum(joinsize[:b])
        if it == 'J':
            deg.append(later + earlier_join)
        elif it == 'I':
            deg.append(earlier_join)
        else:
            t, p = it
            deg += [p + 1 + later + earlier_join, t - p + 1 + later + earlier_join] + [1 + earlier_join] * t
    return deg

def spectrum(items):
    n = sum(1 if it in ('J', 'I') else it[0] + 2 for it in items)
    C = comb(n, 2)
    per = []
    for it in items:
        if it in ('J', 'I'): continue
        t, p = it
        lst = [(Fraction(0), 1)]
        for j in range(1, min(p, t - p) + 1):
            lst.append((1 + Fraction(j * (t + 1 - j), 2), comb(t, j) - comb(t, j - 1)))
        per.append(lst)
    spec = {}
    for combo in itertools.product(*per):
        a = sum(x for x, _ in combo); mult = 1
        for _, mm in combo: mult *= mm
        ev = 1 - a / C
        spec[ev] = spec.get(ev, 0) + mult
    return spec, n

fails = 0
def check(c, m):
    global fails
    if not c:
        fails += 1; print("FAIL:", m)

BL = [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 2)]
singles = ['J', 'I']
count = 0; with_single = 0; seen = set()
for nb in (1, 2, 3):
    for blocks in itertools.product(BL, repeat=nb):
        nsingle_max = 3
        for ns in range(0, nsingle_max + 1):
            # positions: interleave ns singletons of type J/I among the blocks
            L = nb + ns
            for pos in itertools.combinations(range(L), ns):
                for types in itertools.product(singles, repeat=ns):
                    items = []; bi = 0; si = 0
                    for k in range(L):
                        if k in pos: items.append(types[si]); si += 1
                        else: items.append(blocks[bi]); bi += 1
                    key = tuple(items)
                    if key in seen: continue
                    seen.add(key)
                    sp, n = spectrum(items)
                    if n > 11: continue
                    states = 1
                    for t, p in blocks: states *= comb(t, p)
                    if states > 140: continue
                    deg = degrees(items)
                    check(ir.is_graphical(deg) if hasattr(ir, 'is_graphical') else True, f"{items} not graphical")
                    S = ir.realizations(deg)
                    check(len(S) == states, f"{items}: states {len(S)} != {states}")
                    P = ir.to_mat(ir.kernel_redistribution(S, n))
                    ev = ir.eig_rational(P)
                    check(ev == sp, f"{items}: spectrum differs")
                    l2, m1 = ir.second(ev)
                    if l2 is not None:
                        check(m1 == 1, f"{items}: 1 not simple")
                        gap = 1 - l2
                        check(gap == Fraction(min(t + 2 for t, p in blocks), n * (n - 1)), f"{items}: gap {gap}")
                    count += 1
                    if ns: with_single += 1
print(f"generalised compositions verified: {count} (of which {with_single} contain singleton items), spectrum + multiplicities + gap + state counts")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
