# Sources

*Reading level.* **Text**: the statement used here was read in the source or in an extraction of its text. **Record**: bibliographic data and abstract, or the statement as quoted in another source, which is named. **Standard**: a textbook result.

## Results used in proofs

| Key | Reference | Used for | Level |
|---|---|---|---|
| BS23 | K. Bérczi, T. Schwarcz, Partitioning into common independent sets via relaxing strongly base orderability, J. Combin. Theory Ser. A 202 (2024) 105817, arXiv:2302.01445 | definition of SBRO; Theorem 7 (binary and ternary matroids); Remark 9 and Section 4 (X10); Question 2 | Text |
| Lov73, GJ79 | L. Lovász, Coverings and colorings of hypergraphs, Proc. 4th Southeastern Conf. (1973) 3–12; M. R. Garey, D. S. Johnson, Computers and Intractability (1979), problem SP4 | NP-completeness of 2-colourability of 3-uniform hypergraphs (Theorems 11, 12, 16) | Standard |
| Kőn16 | D. Kőnig, Math. Ann. 77 (1916) 453–465 | edge-colouring theorem; also proved in `lean/` | Standard |
| Tom83, Fuj05 | N. Tomizawa, Theory of hyperspace (XVI), 1983 (in Japanese); S. Fujishige, Submodular Functions and Optimization, 2nd ed., 2005, Theorem 17.1 | polytopes with edge directions e_s − e_t and e_t are generalised polymatroids (Theorem 15); the case needed is also proved in `lean/` | Record, as quoted in arXiv:2403.07751 and arXiv:2510.03177 |
| Oxl11, Sch03 | J. Oxley, Matroid Theory, 2nd ed., 2011; A. Schrijver, Combinatorial Optimization, 2003 | standard facts on matroids | Standard |

## Data

| Key | Reference | Use | Level |
|---|---|---|---|
| Mat12 | Y. Matsumoto, S. Moriyama, H. Imai, D. Bremner, Matroid enumeration for incidence geometry, Discrete Comput. Geom. 47 (2012) 17–43; data through the package `matroid-database` 0.3 (GPL-3.0-or-later) | list of matroids up to nine elements, read by one experiment and not redistributed | data read in full |
| GHSV24 | A. Geiger, S. Hashimoto, B. Sturmfels, R. Vlad, Self-dual matroids from canonical curves, Exp. Math. 33 (2024) 701–722, arXiv:2212.05910; data at https://github.com/sachihashimoto/self-dual | tables of simple identically self-dual matroids of rank four and five, read by one experiment and not redistributed | Text and data |
| MR08 | D. Mayhew, G. F. Royle, Matroids with nine elements, J. Combin. Theory Ser. B 98 (2008) 415–431 | published counts | Text |
| Mou26 | G. Mousa, Generation of matroids with ten elements, arXiv:2612.14521 | number of matroids of rank five on ten elements (3 222 227 959 444), context for Computation 12.1; no orderability properties are reported there | Record |

## Closely related work

| Key | Reference | Relation |
|---|---|---|
| BS23 | as above | Theorem 3: SBRO matroids form a complete class. Theorem 5: covering equality for SBRO matroids, contained in Corollary 4.2(b). Remark 2: J with a partition matroid violates the covering equality, so the failure of J in Computation 5.2 is not new. Section 4: X10 is an excluded minor for SBRO; the authors expect infinitely many. Question 2: characterise the excluded minors; whether the class of base-orderable matroids satisfies the covering equality is left open |
| DM76 | J. Davies, C. McDiarmid, J. London Math. Soc. (2) 14 (1976) 55–62 | theorem extended here; origin of Problem B, as recorded in BS23 |
| Fed01 | T. Feder, Fanout limitations on constraint systems, Theoret. Comput. Sci. 255 (2001) 281–293 | if both constants are available and some relation is not a delta-matroid, Boolean constraint satisfaction with at most two occurrences of every variable is as hard as without this restriction; the statement was read as quoted in KKR18. Lemma 11.1 is an analogue without constants |
| FF06, DF03, Ist97 | T. Feder, D. Ford, SIAM J. Discrete Math. 20 (2006) 372–394; V. Dalmau, D. Ford, MFCS 2003; G. Istrate, 1997 | constraint satisfaction with two occurrences and delta-matroid intersection |
| KKR18 | A. Kazda, V. Kolmogorov, M. Rolínek, Even delta-matroids and the complexity of planar Boolean CSPs, ACM Trans. Algorithms 15 (2018), art. 22, arXiv:1602.03124 | augmenting walks for edge constraint satisfaction |
| BCK23, HKK24 | K. Bérczi, G. Csáji, T. Király, Discrete Math. 346 (2023) 113297; F. Hörsch, T. Kaiser, M. Kriesell, SIAM J. Discrete Math. 38 (2024) 1472–1491 | partition into two rainbow spanning trees is NP-complete: a graphic matroid and a partition matroid with classes of size two |
| BSc21 | K. Bérczi, T. Schwarcz, Math. Program. 188 (2021) 1–18 | hardness of the partition problem for two matroids |
| AB06, ABZ12 | R. Aharoni, E. Berger, Trans. Amer. Math. Soc. 358 (2006) 4895–4917; R. Aharoni, E. Berger, R. Ziv, Discrete Math. 312 (2012) 81–85 | bounds for the intersection of two matroids; three sets suffice if two suffice for each matroid |
| KZ05, TY19 | D. Kotlar, R. Ziv, Discrete Math. 300 (2005) 239–244; K. Takazawa, Y. Yokoi, Discrete Math. 342 (2019) 2002–2011, arXiv:1805.05528 | sufficient conditions of a different kind for a partition into common independent sets: no element is spanned by more than k disjoint sets |
| MSK25 | K. Knauer, L. Martínez-Sandoval, Hamiltonian connectivity of some base-cobase graphs, Electron. J. Combin. 33 (3) (2026) P3.30, arXiv:2506.15049 | block matroids, base-cobases, weak maps to identically self-dual matroids |
| BS16 | J. E. Bonin, T. J. Savitsky, Linear Algebra Appl. 488 (2016) 396–429 | infinitely many excluded minors for strong base-orderability |
| FKPP14 | A. Frank, T. Király, J. Pap, D. Pritchard, Characterizing and recognizing generalized polymatroids, Math. Program. 146 (2014) 245–273 | generalised polymatroids characterised by tangent cones and by integrality of intersections |
| McD83 | C. McDiarmid, Integral decomposition in polyhedra, Math. Program. 25 (1983) 183–198 | common integral decompositions for pairs of polyhedra |
| BCCKS26 | K. Bérczi, K. Chandrasekaran, T. Király, D. Szabó, Coherent colorings, arXiv:2612.26857 | related colouring problems for two matroids |
| BCCLR26 | K. Bérczi, K. Chandrasekaran, C. Chekuri, S. Liu, R. Ravi, arXiv:2612.37601 | approximate covering in polymatroids; read for overlap with Theorem 15, none found |
| CR91, NV03, CG07, KS15, GK26 | Chung–Ross; Ngo–Vu; Correa–Goemans; Khan–Singh; Gajjala–Khan (arXiv:2611.03190, read in full) | bounds for weighted bipartite edge colouring and Clos networks |
| DGHK99, LDHX99 | D. Z. Du, B. Gao, F. K. Hwang, J. H. Kim, SIAM J. Comput. 28 (1999) 463–470; G. H. Lin, D. Z. Du, X. D. Hu, G. L. Xue, ibid. 1225–1231 | multirate Clos networks with few rates |
| Woo78 | D. R. Woodall, Menger and Kőnig systems, Lecture Notes in Math. 642 (1978) 620–635 | uses the term "Kőnig system" for a different property |

## Priority

Searches in databases and on the web, made twice and last in December 2026, covered: converse and necessity statements for strongly base orderable and reorderable matroids; characterisations of families with a Kőnig theorem; polymatroids and edge colouring; excluded minors for SBRO; complexity of partitions into two common independent sets for restricted classes and for a fixed matroid; Boolean constraint satisfaction with two occurrences; restricted weight sets and k-rate Clos networks; self-dual matroids and coverings. They returned no statement of Theorems 2, 4, 5, 6 (converse direction), 7 (Kőnig property), 8, 10, 11, 13, 14 or 15, or of Proposition 4.7.

A null search is weak evidence. The manuscripts credit the known results listed above and make no claim of priority.
