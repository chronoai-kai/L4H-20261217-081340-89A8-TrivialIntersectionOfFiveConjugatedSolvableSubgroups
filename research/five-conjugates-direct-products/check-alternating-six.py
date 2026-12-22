from collections import Counter
from itertools import permutations

identity = tuple(range(6))
blocks = frozenset({frozenset(range(3)), frozenset(range(3, 6))})

def compose(left, right):
    return tuple(left[i] for i in right)

def inverse(p):
    return tuple(p.index(i) for i in identity)

def even(p):
    return sum(p[i] > p[j] for i in identity for j in range(i + 1, 6)) % 2 == 0

def conjugate(x, h):
    return compose(compose(x, h), inverse(x))

group = tuple(p for p in permutations(identity) if even(p))
subgroup = {p for p in group if frozenset(frozenset(p[i] for i in b) for b in blocks) == blocks}
g = (1, 2, 0, 3, 4, 5)
power = compose(g, g)
assert len(group) == 360
assert len(subgroup) == 36
assert all(compose(a, b) in subgroup for a in subgroup for b in subgroup)
assert g in subgroup and power != identity
histogram = Counter()
escaping = []
for x in group:
    size = sum(conjugate(x, h) in subgroup for h in subgroup)
    histogram[size] += 1
    if conjugate(x, power) not in subgroup:
        assert 3 * size <= len(subgroup)
        escaping.append((x, size))
print("Group order:", len(group))
print("Subgroup order:", len(subgroup))
print("Intersection sizes and multiplicities:", sorted(histogram.items()))
print("Conjugators excluding the square:", len(escaping))
print("First such conjugator and intersection size:", escaping[0])
