# Tutorial

## 1. A matroid without the property

```python
from itertools import combinations
from trailcore import Matroid, covering_number, koenig_status

k4 = Matroid.graphic(combinations(range(4), 2))  # elements are the edges 01, 02, 03, 12, 13, 23
status = koenig_status(k4)
status.answer  # 'no'
status.pairing  # ((0, 5), (1, 4), (2, 3)): opposite edges
covering_number(k4, status.graph)  # 2, but there is no proper 2-colouring
```

The pairing is *universally invalid*: a set with one edge from each pair of opposite edges of K4 is a triangle or a star, and either it or its complement contains a triangle. The typed graph turns this into an instance in which every star splits into two independent sets.

## 2. A matroid with the property

```python
from trailcore import named, reducing_pairing, self_dual_below, valid_splits, verify_core

x10 = named("X10")
reducing_pairing(x10)  # None: not strongly base reorderable
inner = self_dual_below(x10)  # an identically self-dual matroid below X10
verify_core(valid_splits(x10), inner.bases, 5).is_core  # True
koenig_status(x10).answer  # 'yes'
```

## 3. The K5 matroid

`named("B11")` is a matroid on the ten edges of K5. A set of five edges is a valid split if no vertex sees only edges inside the set or only edges outside it, and the set is not a 5-cycle.

```python
from trailcore import largest_rerouting_system, trail_core

b11 = named("B11")
trail_core(b11)  # None after a complete search
len(largest_rerouting_system(valid_splits(b11), 10))  # 180: all valid splits
```

So neither a pairing nor a self-dual matroid explains the property here; the rerouting theorem does.

## 4. Colouring a graph

```python
import random
from trailcore import TypedGraph, colour

rng = random.Random(1)
g = TypedGraph.of((f"u{rng.randrange(3)}", f"v{rng.randrange(3)}", rng.randrange(10)) for _ in range(30))
n = covering_number(b11, g)
c = colour(g, b11, n)
g.is_proper(b11, c)  # True
```

`colour` starts from separate partitions of the left and right stars and makes them agree, two colours at a time. Each step colours a gluing of block minors along augmenting trails.

## 5. Weights and integer systems

```python
from fractions import Fraction
from trailcore.systems import colouring, covered, knapsack, transducer_graph, transducer_pair
from trailcore.weights import koenig_weights

koenig_weights([Fraction(35, 100), Fraction(3, 10)]).koenig  # True
koenig_weights([1, Fraction(1, 2)]).pair  # the violating pair

d = knapsack([((3, 1, 1), 3), ((1, 1, 2), 4)], types=3)  # two resources, three classes
p, q = transducer_pair(d)  # a forbidden step on the convex hull
g = transducer_graph(p, q, d)  # passes every local test for two colours
covered(g, d, 2), colouring(g, d, 2)  # (True, None)
```

## 6. Your own matroid

```python
m = Matroid.from_bases(5, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4)])
koenig_status(m)
```

Invalid input raises `NotAMatroid` with a witness: two bases and an element that cannot be exchanged. On the command line, `trailcore status FILE.json` reads a matroid from a file with the fields `ground_set`, `rank` and one of `bases`, `nonbases`, `circuit_hyperplanes`.
