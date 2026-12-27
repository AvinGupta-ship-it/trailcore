# Theory: definitions, statements and proofs

This document contains the definitions, statements and proofs behind the package. Statements marked **Theorem**, **Proposition**, **Lemma** or **Corollary** carry a complete argument here. Statements marked **Computation** are finite and carry a machine check, named with its certificate. Statements marked **Conjecture** or **Problem** are open. The formal development in `lean/` verifies these statements; `docs/formalisation.md` maps each of them to its formal counterpart and lists what is not formalised. The text has not been refereed.

External results are cited as [Key]; the register is `sources.md`.

---

## 0. Conventions

All graphs, matroids and set systems are finite. Graphs may have parallel edges and have no loops. For a matroid $M$, $\mathcal B(M)$ and $\mathcal I(M)$ are its bases and independent sets, $r(M)$ its rank and $M^*$ its dual. Matroid loops are never used as edge types.

**Definition 0.1 (typed graphs).** Let $T$ be a finite set and $\mathcal I$ a nonempty down-closed family of subsets of $T$ containing every singleton. An *$\mathcal I$-typed graph* is a bipartite multigraph $G=(L,R;E)$ with a map $\tau:E\to T$. For a vertex $v$, a set $F\subseteq\delta(v)$ is *independent at $v$* if $\tau$ is injective on $F$ and $\tau(F)\in\mathcal I$. The *local covering number* $\mathrm{cov}(v)$ is the least number of independent sets partitioning $\delta(v)$, and $\mathrm{cov}(G)=\max_v\mathrm{cov}(v)$. The *chromatic index* $\chi_{\mathcal I}(G)$ is the least number of colours in an edge colouring whose colour classes are independent at every vertex.

Always $\chi_{\mathcal I}(G)\ge\mathrm{cov}(G)$.

**Definition 0.2 (Kőnig property).** $\mathcal I$ has property $K_n$ if $\chi_{\mathcal I}(G)\le n$ whenever $\mathrm{cov}(G)\le n$. It has the *Kőnig property* $K$ if it has $K_n$ for all $n$. A matroid has $K$ if $\mathcal I(M)$ has it after deletion of loops.

For $\mathcal I=\{\emptyset\}\cup\{\{t\}:t\in T\}$ this is Kőnig's edge-colouring theorem.

**Definition 0.3 (integer systems).** A finite down-closed $D\subset\mathbb N^T$ containing the unit vectors defines the analogous notions with "independent" replaced by "the type-count vector lies in $D$". Set systems are the case $D\subseteq\{0,1\}^T$. Bin packing with weights $w_t$ is the case $D=\{x:\sum x_tw_t\le1\}$.

**Definition 0.4 (blocks, splits, pairings).** A *block* is a matroid $N$ whose ground set is the disjoint union of two bases; then $|E(N)|=2r(N)$. Its *valid splits* are
$$\mathcal R_N=\{X\subseteq E(N): X\text{ and }E(N)\setminus X\text{ are both bases}\}.$$
For bases $B,B'$ of $M$ put $Z=B\cap B'$ and $S=B\triangle B'$. The *block minor* determined by $(B,B')$ is $(M/Z)|S$, and $\mathfrak B(M)$ is the set of all block minors of $M$. If $N=(M/Z)|S$, then $X\in\mathcal R_N$ if and only if $Z\cup X$ and $Z\cup(S\setminus X)$ are bases of $M$.

A *pairing* $\pi$ of a set of even size is a partition into two-element classes, and a *transversal* contains one element of each class. A pairing of $E(N)$ is *universally valid* if every transversal is in $\mathcal R_N$ and *universally invalid* if none is. A block is *reducible* if it has a universally valid pairing.

In the literature on base-cobase graphs blocks are called block matroids and valid splits base-cobases [MSK25].

**Lemma 0.5.** $M$ is strongly base reorderable (SBRO) in the sense of [BS23] if and only if every member of $\mathfrak B(M)$ is reducible.

*Proof.* SBRO asks, for all bases $A,B$, for bases $A',B'$ with $A'\cap B'=A\cap B$, $A'\cup B'=A\cup B$ and a bijection $\varphi:A'\setminus B'\to B'\setminus A'$ with $(A'\setminus X)\cup\varphi(X)$ a basis for every $X\subseteq A'\setminus B'$. The sets obtained are exactly $Z\cup Y$ for the transversals $Y$ of the pairing $\{x,\varphi(x)\}$, and transversals come in complementary pairs. $\square$

---

## 1. Reduction to two colours

**Theorem 1.** For every down-closed $D\subset\mathbb N^T$ containing the unit vectors, $K_2$ implies $K_n$ for all $n$.

*Proof.* Let $\mathrm{cov}(G)\le n$. Choose $\lambda,\rho:E\to[n]$ such that the classes of $\lambda$ are independent at every vertex of $L$, the classes of $\rho$ are independent at every vertex of $R$, and $|\{e:\lambda(e)=\rho(e)\}|$ is maximum. If $\lambda=\rho$ we are done. Otherwise pick $e_0$ with $\lambda(e_0)=i\ne j=\rho(e_0)$, and let $F_L=\lambda^{-1}\{i,j\}$, $F_R=\rho^{-1}\{i,j\}$.

Build $G'$ from $F_L\cup F_R$: an edge of $F_L\cap F_R$ keeps both ends; an edge of $F_L\setminus F_R$ keeps its left end and receives a new private right end; an edge of $F_R\setminus F_L$ keeps its right end and receives a new private left end. Each star of $G'$ is a single edge or is partitioned into two independent sets by $\lambda$ (on the left) or $\rho$ (on the right), so $\mathrm{cov}(G')\le2$. By $K_2$ there is a proper colouring $\sigma:F_L\cup F_R\to\{i,j\}$. Replace $\lambda$ by $\sigma$ on $F_L$ and $\rho$ by $\sigma$ on $F_R$. Both remain locally valid.

An edge on which $\lambda$ and $\rho$ agreed before the change lies either in $F_L\cap F_R$ or outside $F_L\cup F_R$. In the second case it is unchanged. On $F_L\cap F_R$, which contains $e_0$, the two maps now agree everywhere. The agreement strictly increased, a contradiction. $\square$

---

## 2. The constraint must be a matroid

**Lemma 2.1.** A nonempty down-closed family $\mathcal I$ that is not a matroid contains $Z\in\mathcal I$ and distinct $a,b,c\notin Z$ with $Z+a,\ Z+b+c\in\mathcal I$ and $Z+a+b,\ Z+a+c\notin\mathcal I$.

*Proof.* Choose $I,J\in\mathcal I$ with $|I|<|J|$, $I+j\notin\mathcal I$ for all $j\in J\setminus I$, and $|I\setminus J|$ minimum; delete elements of $J\setminus I$ so that $|J|=|I|+1$. Then $I\not\subseteq J$. If $I\setminus J=\{a\}$, take $Z=I\cap J$ and $\{b,c\}=J\setminus I$. If $|I\setminus J|\ge2$, pick $i\in I\setminus J$. By minimality $I-i$ can be augmented from $J$ to $I-i+j_1\in\mathcal I$, and again by minimality to $I'=I-i+j_1+j_2\in\mathcal I$ with $j_1,j_2\in J\setminus I$. Now $I\setminus I'=\{i\}$ and $I'\setminus I=\{j_1,j_2\}$, while $I+j_1,I+j_2\notin\mathcal I$; take $Z=I-i$, $a=i$, $b=j_1$, $c=j_2$. $\square$

**Theorem 2.** If a set system $\mathcal I$ has $K_2$, then $\mathcal I$ is the family of independent sets of a matroid.

*Proof.* Suppose not and take $Z,a,b,c$ from Lemma 2.1. Let $L_1,L_3\in L$ and $R_1\in R$ each have the star $\{a,b,c\}\uplus2Z$, that is, one edge of each type $a,b,c$ and two of each type in $Z$. Let $w\in R$ have the star $\{b,b\}$. Join $L_1R_1$ by an edge of type $c$, $L_3R_1$ by an edge of type $a$, and $L_1w$, $L_3w$ by edges of type $b$. All other edges go to private leaves. Every star splits into two independent sets: $Z+a\,|\,Z+b+c$, or $\{b\}\,|\,\{b\}$, or single edges.

In a proper 2-colouring, at a vertex with star $\{a,b,c\}\uplus2Z$ each $z\in Z$ occurs once in each class. The classes are therefore $Z\cup X$ and $Z\cup X'$ with $X\sqcup X'=\{a,b,c\}$, and since $Z+a+b,Z+a+c\notin\mathcal I$, the edge of type $a$ is alone: $b,c$ have one colour $\beta$ and $a$ the other. The edge of type $c$ gives $\beta(L_1)=\beta(R_1)$ and the edge of type $a$ gives $\beta(R_1)=\beta(L_3)$. At $w$ the two edges of type $b$ have different colours, so $\beta(L_1)\ne\beta(L_3)$, a contradiction. $\square$

**Computation 2.2.** The construction was built and refuted by SAT for all 171 non-matroidal complexes on at most five vertices, up to isomorphism (`experiments/checks_theory.py nonmatroids`).

---

## 3. Gluings and closure

**Definition 3.1.** A *gluing* is a finite family of nodes $w$, each with a port set $T_w$ of even size and a nonempty relation $\mathcal R_w$ of subsets of $T_w$ of size $|T_w|/2$, closed under complement, together with a partial matching (*links*) on the disjoint union of the port sets. A *proper colouring* colours ports red and blue so that the red set at $w$ is in $\mathcal R_w$ and linked ports have different colours.

**Lemma 3.2 (typed graphs to gluings).** Let $G$ be $M$-typed with $\mathrm{cov}(G)\le2$. There is a gluing with relations $\mathcal R_N$, $N\in\mathfrak B(M)$, and two-port nodes with relation $\{\{p\},\{q\}\}$, such that a proper colouring of the gluing yields a proper 2-colouring of $G$.

*Proof.* At $v$ write $\delta(v)=I\sqcup I'$ with $I,I'$ independent and extend to bases $B\supseteq I$, $B'\supseteq I'$. Use a node on $B\triangle B'$ with relation $\mathcal R_N$, $N=(M/(B\cap B'))|(B\triangle B')$, and a two-port node for each $z\in B\cap B'$. The star of $v$ embeds type by type in these ports. An edge $uv$ links its two ports. Given a proper colouring, colour each edge by its left port. At a left vertex, the classes are contained in $Z\cup X$ and $Z\cup X'$, both bases; at a right vertex the colours are exchanged and the same holds. $\square$

**Lemma 3.3 (gluings to typed graphs).** Let $M$ be connected with at least two elements. For every gluing with relations $\mathcal R_N$, $N\in\mathfrak B(M)$, one can construct in polynomial time an $M$-typed graph $G$ with $\mathrm{cov}(G)\le2$ that is properly 2-colourable if and only if the gluing is.

*Proof.* For a node $w$ with $N=(M/Z)|S$ take $v_w\in L$ with star $S\uplus2Z$. In a proper 2-colouring the classes are $Z\cup X$ and $Z\cup(S\setminus X)$; both are independent and their sizes sum to $2r(M)$, so both are bases and $X\in\mathcal R_N$. For a link between port $s$ of $w$ and port $t$ of $w'$: if $s=t$, add a vertex of $R$ with star $\{s,s\}$; if $s\neq t$, choose a circuit $C\ni s,t$ (it exists since $M$ is connected) and add a vertex of $R$ with star $\{s,t\}\uplus2(C\setminus\{s,t\})$. Its $s$-edge goes to $v_w$, its $t$-edge to $v_{w'}$ and all others to leaves. This star is covered by $C-s$ and $C-t$. In a proper 2-colouring each class contains $C\setminus\{s,t\}$, so $s$ and $t$ are in different classes because $C$ is dependent; conversely every colouring with $s,t$ different extends. $\square$

**Proposition 3.4.** The Kőnig property is closed under direct sums, minors and duality.

*Proof.* For a direct sum, a class is independent if and only if its part in each summand is, so $G$ decomposes by types. Deletion only removes types. For contraction of a non-loop $e$, given an $M/e$-typed $G$ with $\mathrm{cov}(G)\le2$ add two pendant edges of type $e$ at each vertex; independent sets $I$ of $M/e$ extend to $I+e\in\mathcal I(M)$, so the new graph has $\mathrm{cov}\le2$, and in a proper 2-colouring each class at an original vertex contains exactly one edge of type $e$ and hence restricts to an independent set of $M/e$. For duality it suffices, by direct sums, to treat connected $M$ with at least two elements, which has no loops or coloops. The block minors of $M^*$ are the duals of those of $M$, and $\mathcal R_{N^*}=\mathcal R_N$ because $\mathcal R_N$ is closed under complement. A two-port node acts as a link between the partners of its ports and can be removed from a gluing. So by Lemmas 3.2 and 3.3 both properties say that every gluing over the same set of relations has a proper colouring. Theorem 1 passes from $K_2$ to $K$. $\square$

---

## 4. Trail cores

**Definition 4.1.** Let $|T|=2r$ and let $\mathcal C$ be a nonempty complement-closed family of $r$-subsets of $T$. For $X\in\mathcal C$, $p\in X$, $q\in T\setminus X$ write $p\to_Xq$ if $X-p+q\in\mathcal C$. The family $\mathcal C$ is a *trail core* if for every $X\in\mathcal C$:

- **(H)** for every $I\subseteq X$, $|\{q: p\to_Xq\text{ for some }p\in I\}|\ge|I|$;
- **(S)** if $p_1,\dots,p_k\in X$ are distinct, $q_1,\dots,q_k\notin X$ are distinct, $p_i\to_Xq_i$ for all $i$ and $p_i\not\to_Xq_j$ for all $i<j$, then $(X\setminus\{p_1,\dots,p_k\})\cup\{q_1,\dots,q_k\}\in\mathcal C$.

**Theorem 3 (trail theorem).** A gluing in which every relation $\mathcal R_w$ contains a trail core $\mathcal C_w$ has a proper colouring, with the red set at each $w$ in $\mathcal C_w$.

*Proof.* Induct on the number of links; with no links choose any member of each core. Let $f=(a,b)$ be a link and let $c$ be a colouring as claimed for the gluing without $f$. If $a,b$ have different colours, $c$ works. Otherwise, exchanging all colours if necessary, assume $a$ and $b$ are red.

Consider walks that enter a node at a red port $p$, leave it at a blue port $q$ with $p\to_{X_w}q$, where $X_w$ is the red set at that node, and, if $q$ is linked, enter the next node at the partner of $q$, which is red. Let $I$ be the set of red ports entered by walks starting with $a$, let $I_w$ be its part at $w$, and let $N_w$ be the set of ports by which $w$ can be left after entering in $I_w$. Suppose no reachable exit is unlinked. Then linking maps $\bigcup_wN_w$ injectively into $I\setminus\{a\}$, since $a$ is unlinked. By (H), $|I|\ge1+\sum_w|N_w|\ge1+\sum_w|I_w|=1+|I|$, a contradiction. So some walk from $a$ ends at an unlinked blue port $g$, and $g\ne a,b$ because those are red.

Take a shortest such walk. It enters each port at most once and leaves by each port at most once. If it passes a node $w$ through $(p_1,q_1),\dots,(p_k,q_k)$ in this order and $p_i\to q_j$ for some $i<j$, it could be shortened; so $p_i\not\to q_j$ for $i<j$, and (S) applies. Exchange the colours of all ports on the walk. The red set at each visited node stays in its core, linked ports on the walk change together, $a$ becomes blue and $b$ stays red, since $b$ is unlinked and can only be entered from outside. This colouring is valid with $f$ present. $\square$

**Corollary 4.2.** (a) If every member of $\mathfrak B(M)$ contains a trail core in its set of valid splits, then $M$ has the Kőnig property. (b) If $M_1,M_2$ are loopless matroids on the same ground set $E$, both with this property, then the least number of common independent sets covering $E$ equals the larger of the two covering numbers.

*Proof.* (a) is Lemma 3.2, Theorem 3 and Theorem 1; the two-port relation is a trail core. (b) For two colours use one node for each matroid, as in Lemma 3.2, with the element $e$ linking its two ports. The general case follows by the exchange argument of Theorem 1 applied to partitions of $E$ into $n$ independent sets of $M_1$ and of $M_2$. $\square$

**Lemma 4.3.** Let $N'$ be an identically self-dual matroid, that is, $\mathcal B(N')$ is closed under complement. Then $\mathcal B(N')$ is a trail core.

*Proof.* Let $X$ be a basis and $Y$ its complement, also a basis. By self-duality $p\to_Xq$ if and only if $X-p+q$ is a basis.

(H) Let $I\subseteq X$ and let $Q$ be the set of $q\in Y$ with $p\to_Xq$ for some $p\in I$. If $q\in Y\setminus Q$, the fundamental circuit of $q$ with respect to $X$ avoids $I$, so $q\in\mathrm{cl}(X\setminus I)$. Since $Y$ is independent, $|Y|-|Q|\le|X|-|I|$, hence $|Q|\ge|I|$.

(S) Suppose the exchanged set contains a circuit $C$, and let $i$ be the least index with $q_i\in C$. For $j>i$ with $q_j\in C$, $p_i\not\to q_j$ gives $q_j\in\mathrm{cl}(X-p_i)$. All other elements of $C-q_i$ lie in $X-p_i$. So $q_i\in\mathrm{cl}(C-q_i)\subseteq\mathrm{cl}(X-p_i)$, contradicting $p_i\to q_i$. $\square$

**Theorem 4 (self-dual domination).** If for every $N\in\mathfrak B(M)$ there is an identically self-dual matroid $N'$ on $E(N)$ with $\mathcal B(N')\subseteq\mathcal B(N)$, then $M$ has the Kőnig property.

*Proof.* Closure under complement gives $\mathcal B(N')\subseteq\mathcal R_N$. Apply Lemma 4.3 and Corollary 4.2. $\square$

**Remark 4.4.** A universally valid pairing is the case in which $N'$ is a direct sum of copies of $U_{1,2}$. With Lemma 0.5, Corollary 4.2(b) contains Theorem 5 of [BS23], which contains the theorem of Davies and McDiarmid [DM76]. Section 7 shows the containment is strict.

**Computation 4.5.** For $r\le6$ the trail cores are exactly the basis families of identically self-dual matroids. For $r=2,3$ all complement-closed families were enumerated (4 and 41 labelled cores). For $r=3,\dots,6$ the definition of a trail core, with sequences of length at most two, was encoded together with one violated instance of basis exchange. Up to symmetry the instance depends only on $|A\setminus B|\in\{2,\dots,r-1\}$, and all these formulas are unsatisfiable (proofs `core_exchange_*` in `data/proofs`, checked by `check/verify_unsat.py`, and independently in Lean).

**Problem 4.6.** Is every trail core the basis family of an identically self-dual matroid for all $r$?

**Proposition 4.7 (identically self-dual matroids of rank at most five).** An identically self-dual matroid of rank at most five has a universally valid pairing, or it is isomorphic to one of the following four, which have none:

1. $AG(3,2)$, of rank four;
2. $AG(3,2)\oplus U_{1,2}$;
3. $D_{168}$, on the seven points of the Fano plane and three further elements $a,b,c$: a basis consists of a triple of points that is not a line and two of $a,b,c$, or of the complement of such a triple in the plane and one of $a,b,c$;
4. $D_{182}$, the spike of rank five with legs $\{x_i,y_i\}$, $i=1,\dots,5$, in which the dependent transversals are those that contain exactly one or exactly four of the elements $x_i$.

Each of the four has a minor isomorphic to $M(K_4)$, so none of them has the Kőnig property.

*Proof.* For each rank $r\le5$ the family of bases is described by variables for the $r$-subsets of $\{0,\dots,2r-1\}$, with basis exchange, closure under complement, the condition that no pairing is universally valid, the assumption that $\{0,\dots,r-1\}$ and its complement are bases, and the requirement that the family is lexicographically largest among its images under the permutations that preserve this assumption, compared on initial segments. For $r=1,2,3$ the formula is unsatisfiable. For $r=4,5$ all solutions are isomorphic to the matroids listed: this was found by enumeration (`experiments/e05_self_dual.py`), and the formula in which they are excluded is refuted in Lean. $\square$

The bases of $D_{168}$ are those of the self-dual matroid below $X_{10}$ in the proof of Theorem 7. By Theorem 4 every matroid all of whose block minors dominate identically self-dual matroids has the Kőnig property; the proposition says that in rank at most five only four self-dual matroids give more than strong base reorderability does. The tables of simple identically self-dual matroids of rank four and five in [GHSV24] give the same result: of the 12 and 1041 matroids that are not uniform, only $AG(3,2)$, $D_{168}$ and $D_{182}$ have no universally valid pairing. Two parallel elements of an identically self-dual matroid form a component, so the matroids that are not simple reduce to these.

---

## 5. Obstructions

**Theorem 5.** Let $M$ be connected, let $N\in\mathfrak B(M)$ and let $\Pi$ be a set of disjoint pairs in $E(N)$ such that no valid split of $N$ separates every pair in $\Pi$. Then $M$ does not have $K_2$. In particular this holds if $N$ has a universally invalid pairing.

*Proof.* Apply Lemma 3.3 to the gluing with one node $N$ and the pairs in $\Pi$ as links. $\square$

**Proposition 5.1.** $M(K_4)$ does not have the Kőnig property.

*Proof.* Let $a,b,c,d$ be a 4-cycle of $K_4$ in cyclic order and $x,y$ its chords. Take $\Pi=\{\{a,c\},\{b,d\}\}$. In a split separating both pairs, each class contains one of $a,c$ and one of $b,d$, so the two classes contain complementary two-edge paths of the 4-cycle with the same two ends. The chord joining these ends closes a triangle with whichever class contains it. $\square$

The resulting typed graph has three vertices that are not leaves: a centre with star $E(K_4)$ and two neighbours with stars $\{a,c,x,x,y,y\}$ and $\{b,d,x,x,y,y\}$.

**Computation 5.2.** The ternary matroid $J=[I_4\,|\,A]$, $A=\begin{pmatrix}0&1&1&1\\1&1&0&0\\1&0&1&0\\1&0&0&1\end{pmatrix}$, does not have the Kőnig property: it has two universally invalid pairings. It has rank 4 and eight elements, and by Computation 6.1 it is the only irreducible rank-4 block without an $M(K_4)$ minor, so it is the matroid called $J$ in [Oxl87] and [BS23], which is shown there to be an excluded minor for SBRO. Certificates `MK4_obstruction.json` and `J_obstruction.json` contain explicit typed graphs, checked by `check/verify_obstruction.py`.

---

## 6. Classification in small rank and for binary and ternary matroids

**Computation 6.1.** There are 1, 3, 17 and 730 blocks of rank 1, 2, 3 and 4 up to isomorphism. The irreducible ones are $M(K_4)$ in rank 3 and 57 in rank 4, of which 56 have an $M(K_4)$ minor and the remaining one is isomorphic to $J$. The enumeration was made twice: by the package, whose list of all matroids on at most eight elements agrees with the published database [Mat12] in every rank by canonical forms, and by a separate program that works from definitions on the published lists (`experiments/e01_e02_classification.py`).

**Theorem 6.** Let $M$ be a matroid satisfying at least one of: $r(M)\le4$; $r(M^*)\le4$; $|E(M)|\le9$; $M$ is binary; $M$ is ternary. The following are equivalent.

1. $M$ has the Kőnig property.
2. $M$ is strongly base reorderable.
3. $M$ has no minor isomorphic to $M(K_4)$ or $J$.

*Proof.* (2)⇒(1) is Remark 4.4 for all matroids. (1)⇒(3) is Proposition 3.4 with Proposition 5.1 and Computation 5.2, again for all matroids. For (3)⇒(2): a block minor of rank $\rho$ has corank $\rho$ and $2\rho$ elements, so under any of the first three hypotheses every member of $\mathfrak B(M)$ has rank at most 4 and Computation 6.1 applies. For binary and ternary matroids (3)⇒(2) is Theorem 7 of [BS23]. $\square$

**Computation 6.1a (nine elements).** For all 191585 matroids of rank at most 4 on nine elements in [Mat12], strong base reorderability computed from the definition coincides with the absence of $M(K_4)$ and $J$ minors. With duality this covers every matroid on nine elements. The computation is a test of Theorem 6 on data not used in its proof.

**Corollary 6.2.** The excluded minors of rank at most 4 for the class of strongly base reorderable matroids are exactly $M(K_4)$ and $J$.

This is a partial answer to Question 2 of [BS23], which asks for the excluded minors of the class.

**Computation 6.3.** Base-orderability is not equivalent to these conditions even in rank 4. Of the 482 reducible rank-4 blocks without an $M(K_4)$ minor, exactly two are not base-orderable. They have the Kőnig property (`experiments/checks_theory.py orderability`).

---

## 7. Separation from strong base reorderability

Let $X_{10}$ be the rank-5 sparse paving matroid of [BS23, Remark 9]: the ground set is the set of points of $AG(3,2)$ together with $a,b$, and the circuit-hyperplanes are $F+a$ for the six faces $F$ of the cube and $F+b$ for the other eight planes $F$.

**Theorem 7.** $X_{10}$ has the Kőnig property and is not strongly base reorderable. No matroid with fewer than ten elements has this combination.

*Proof.* The certificate `X10_core.json` lists an identically self-dual matroid with 168 bases, all of them valid splits of $X_{10}$. The standalone verifier `check/verify_core.py` checks matroid axioms, self-duality, containment, that each of the 945 pairings of the ground set has a dependent transversal, and that each of the proper block minors is reducible. Theorem 4 gives the Kőnig property and Lemma 0.5 gives the negative statement. The last sentence is Theorem 6. $\square$

**Computation 7.1.** $X_{10}$ is, up to isomorphism, the only rank-5 sparse paving matroid on ten elements that has no $M(K_4)$ minor and is not strongly base reorderable. This was obtained in two ways (`experiments/e04_x10_uniqueness.py`). (a) An exhaustive search over families $\mathcal H$ of circuit-hyperplanes: each of the 945 pairings must have a transversal in $\mathcal H$, and a 5-set is a transversal of 120 of them, so $|\mathcal H|\ge8$. If no two members of $\mathcal H$ have three common elements, the search from one member finds nothing. Otherwise $\mathcal H$ contains one of 13 triples up to symmetry, and the searches from these find exactly the copies of $X_{10}$. (b) The existence of a second matroid is a propositional formula. It was refuted by a SAT solver, and the refutation, which has several gigabytes, was verified by the external checker `lrat-check`. The result is not used elsewhere and is not part of the formal development.

By Corollary 4.2(b), the covering equality of [BS23, Theorem 5] therefore holds for a class of matroids strictly larger than the strongly base reorderable ones, and $X_{10}$ is a smallest matroid showing this.

---

## 8. Strongly base reorderable matroids have infinitely many excluded minors

**Theorem 8.** For every $d$ there is an excluded minor of rank at least $d$ for the class of strongly base reorderable matroids. Hence the class has infinitely many excluded minors.

*Proof.* Let $d\ge2$. *Claim: for all sufficiently large $r$ there is a family $\mathcal H$ of $r$-subsets of $[2r]$ with $|H\triangle H'|\ge2d$ for distinct members, such that every pairing of $[2r]$ has a transversal in $\mathcal H$.*

Choose each $r$-set independently with probability $p=2^{3-r}r^{2d-1}\ln(2r)$ and let $\mathcal H$ be the chosen sets with no other chosen set at symmetric difference less than $2d$. The number of $r$-sets within that distance of a given one is $\sum_{j=1}^{d-1}\binom rj^2\le\Delta:=2r^{2d-2}$ for $r$ large, and $p\Delta\to0$. Fix a pairing $\pi$. Its $2^r$ transversals form a cube in which Hamming distance $h$ corresponds to symmetric difference $2h$. Greedily choose $\mathcal T_\pi$ among them with pairwise Hamming distance at least $2d-1$; then $|\mathcal T_\pi|\ge2^r/\sum_{j\le2d-2}\binom rj\ge2^{r-1}/r^{2d-2}$. The events "$X\in\mathcal H$" for $X\in\mathcal T_\pi$ depend on disjoint sets of choices, because balls of radius $2d-2$ in symmetric difference around them are disjoint, and each has probability at least $p(1-p\Delta)\ge p/2$. So the probability that $\pi$ has no transversal in $\mathcal H$ is at most $\exp(-p\,2^{r-2}/r^{2d-2})=(2r)^{-2r}$. There are $(2r-1)!!<(2r)^r$ pairings, and the claim follows by the union bound.

Let $N$ be the sparse paving matroid of rank $r$ on $[2r]$ with circuit-hyperplanes $\mathcal H$; this is a matroid since $|H\cap H'|\le r-2$. Each $(r-1)$-set lies in at most one member of $\mathcal H$, so $|\mathcal H|\le\binom{2r}r/(r+1)$ and some $r$-set and its complement are both bases; thus $N$ is a block. It is irreducible by construction, so $N$ is not SBRO and has an excluded minor $Q$. An excluded minor is an irreducible block, $Q=(N/Z)|S$ with $|S|=2\rho$. The $\rho$-subsets $C$ of $S$ that are dependent in $Q$ are those with $Z\cup C\in\mathcal H$, and two of them differ in at most $2\rho$ elements. If $\rho<d$ there is at most one. If there is none, every pairing is universally valid, a contradiction. If there is one, $C$, and $\rho=1$, this contradicts that $Q$ is a block, and if $\rho\ge2$ a pairing with a class inside $C$ is universally valid, a contradiction. So $\rho\ge d$. $\square$

This answers the second part of Question 2 of [BS23] affirmatively, subject to the priority check in `sources.md`.

---

## 9. Separated sparse paving matroids

**Theorem 9.** Let $N$ be a sparse paving matroid of rank $r$ whose circuit-hyperplanes pairwise satisfy $|H\triangle H'|\ge10$. Then $N$ has the Kőnig property.

*Proof.* A set of size at most $r-1$ is independent and an $r$-set is independent unless it is in the family $\mathcal H$ of circuit-hyperplanes. Let $G$ be $N$-typed with $\mathrm{cov}(G)\le2$.

*Normalisation.* At $v$ let $Z_v$ be the set of types occurring twice and $S_v$ the set of types occurring once. Split off a two-port node for each $z\in Z_v$ and keep a node $w$ on $S_v$; if $|S_v|$ is odd add a dummy port, and join the dummy ports on each side to an unconstrained vertex on the other side, joining the two unconstrained vertices by an edge if needed for parity. Orient red edges from $L$ to $R$ and blue edges from $R$ to $L$. Balanced colourings are Eulerian orientations and exist. Write $r_w$ for half the number of ports at $w$ and $\mathrm{Out}_w$, $\mathrm{In}_w$ for its out- and in-ports. Since $G$ has a cover by two independent sets, $|Z_v|+r_w\le r$, and a balanced colouring is proper at $v$ unless $w$ is *bad*: $Z_v\cup\mathrm{Out}_w\in\mathcal H$ or $Z_v\cup\mathrm{In}_w\in\mathcal H$. A set containing a dummy port never contributes to $\mathcal H$.

*Two families.* Let $\mathcal X_w$ be the set of $X\subset$ ports with $|X|=r_w$, $Z_v\cup X\in\mathcal H$, and $\mathcal Y_w$ the set of complements of members of $\mathcal X_w$. Distinct members of the same family differ in at least 10 elements.

*Minimal counterexample.* Take a balanced colouring with the fewest bad nodes and suppose $v$ is bad; by symmetry $\mathrm{Out}_v\in\mathcal X_v$. We find an Eulerian orientation in which $v$ is good and every good node remains good.

*Transitions.* At each node choose a bijection $\pi_w:\mathrm{In}_w\to\mathrm{Out}_w$ as follows. If $w$ is good, at most one $X\in\mathcal X_w$ and at most one $Y\in\mathcal Y_w$ lie within distance 4 of $\mathrm{Out}_w$; require $\pi_w(\mathrm{In}_w\cap X)\ne\mathrm{Out}_w\setminus X$ and the same for $Y$. Neither $X$ nor $Y$ is the complement of $\mathrm{Out}_w$, since $w$ is good, so $1\le|\mathrm{In}_w\cap X|<r_w$, and at most a fraction $1/r_w$ of all bijections violates each requirement. For $r_w\ge3$ a suitable bijection exists. For $r_w=2$ the set $X$ and the complement of $Y$ are members of $\mathcal X_w$ inside a four-element set, hence equal, and both requirements exclude the same one of the two bijections. For $r_w=1$ there is nothing to require. If $w\ne v$ is bad, take any bijection. At $v$, require only that $\pi_v$ avoid the member of $\mathcal Y_v$ other than $\mathrm{Out}_v$ within distance 4, if there is one. A node with $r_v=1$ is never bad because its star is coverable, and if $r_v=2$ then $\mathcal X_v=\{\mathrm{Out}_v\}$ and every single exchange at $v$ gives a proper split.

*Shortening.* The bijections decompose the arcs into closed trails. Let $W$ be the trail through a transition at $v$. If $W$ passes a node $w$ at least three times, exchanging the images of two of its transitions at $w$ splits $W$ into two closed trails. For each forbidden set at most one unordered pair of transitions creates a violation, namely the pair whose out-ports form $\pi_w(\mathrm{In}_w\cap X)\triangle(\mathrm{Out}_w\setminus X)$. Among three transitions there are three pairs and at most two are excluded, so a permitted exchange exists. Continue with a part containing a transition at $v$; the length decreases. At the end $W$ passes every node at most twice. If $r_v=2$ and $W$ passes $v$ twice, split once more at $v$.

*Reversal.* Reverse $W$. At a good node the new out-set is at distance 2 or 4 from the old one; if it lay in $\mathcal X_w\cup\mathcal Y_w$ it would be $X$ or $Y$, reached by $\pi_w(\mathrm{In}_w\cap X)=\mathrm{Out}_w\setminus X$ or the same for $Y$, which was excluded. At $v$ the new out-set is at distance 2 or 4 from $\mathrm{Out}_v\in\mathcal X_v$, hence not in $\mathcal X_v$, and it is not in $\mathcal Y_v$ by the choice of $\pi_v$; for $r_v=2$ it was treated above. The number of bad nodes decreased, a contradiction. Theorem 1 passes to all $n$. $\square$

**Corollary 9.1.** For every sufficiently large $r$ there is a rank-$r$ matroid on $2r$ elements that has the Kőnig property and is not strongly base reorderable. (Take $d=5$ in the claim of Theorem 8.)

**Computation 9.2.** The proof was implemented as an algorithm with an assertion for each step and run from 4000 adversarial initial colourings, with 5030 trail reversals and no failed assertion (`experiments/checks_theory.py separated`).

---

## 10. Bin packing: the weight sets with a Kőnig theorem

For $W\subset(0,1]$ consider bipartite multigraphs with edge weights in $W$. Let $\mathrm{bp}(G)$ be the largest number of unit bins needed at a vertex and $\chi'_w(G)$ the least number of colours in a colouring in which every colour has total weight at most 1 at each vertex.

**Theorem 10.** For $W\subset(0,1]$ the following are equivalent.

1. $\chi'_w(G)=\mathrm{bp}(G)$ for every bipartite multigraph $G$ with weights in $W$.
2. For some $n\ge2$, $\chi'_w(G)\le n$ for every such $G$ with $\mathrm{bp}(G)\le n$.
3. There is an integer $k\ge1$ such that $W\subset(\frac1{k+1},\frac1k]$, or $k\geq 2$, $W\subset(\frac1{k+1},\frac1{k-1}]$ and
$$(k-1)\,\sup\bigl(W\cap(\tfrac1k,1]\bigr)+\sup\bigl(W\cap(\tfrac1{k+1},\tfrac1k]\bigr)\le1.$$

*Proof.* (3)⇒(1). Call weights above $1/k$ heavy. If (3) holds, a multiset of weights fits in a bin if and only if it has at most $k$ members and at most $k-1$ heavy ones: $k+1$ members weigh more than 1, $k$ heavy members weigh more than 1, and $k$ members of which at most $k-1$ are heavy weigh at most the left side of the inequality; in the first case of (3) nothing is heavy. Let $\mathrm{bp}(G)\le n$. Each vertex has at most $kn$ edges and at most $(k-1)n$ heavy ones. Partition its edges into $k$ groups of size at most $n$ with all heavy edges in the first $k-1$ groups and split the vertex accordingly. The new graph has maximum degree at most $n$, and by Kőnig's theorem it has a proper $n$-edge-colouring. Each colour has at most $k$ edges at an original vertex, at most $k-1$ of them heavy.

(1)⇒(2) is trivial.

(2)⇒(3). Suppose (3) fails. Then it fails for a two-element subset $\{a,b\}$, $a>b$: if $\lfloor1/w\rfloor$ takes values differing by at least 2 on $W$, or takes the values $k,k-1$ with the inequality violated, two elements witness it. Let $D=\{(x,y)\in\mathbb N^2:xa+yb\le1\}$, $k=\lfloor1/b\rfloor$, $p=\lfloor1/a\rfloor$, $g(x)=\lfloor(1-xa)/b\rfloor$ and $h(x)=x+g(x)=\lfloor(1-x(a-b))/b\rfloor$, which is non-increasing with $h(0)=k$.

*$h$ is not constant on $\{0,\dots,p\}$.* If it were, $pa+(k-p)b\le1<(k+1)b$, so $p(a-b)<b$. If $p\le k-2$, then $(p+1)a>1\ge pa+(k-p)b$ gives $a>(k-p)b\ge2b$ and $p(a-b)>b$, a contradiction. So $p\ge k-1$, and either $p=k$, or $p=k-1$ and $(k-1)a+b\le1$; in both cases (3) holds for $\{a,b\}$.

Let $Q=\mathrm{conv}(D)$; then $D=Q\cap\mathbb Z^2$. The part of the boundary of $Q$ from $(0,k)$ to $(p,g(p))$ has slopes at most $-1$, and since $h$ is not constant some edge has slope less than $-1$. Let $P=(x_0,y_0)$ be its left end and $(\beta,-\alpha)$ its primitive direction, so $\alpha>\beta\ge1$, $\alpha\ge2$, $P_1=P+(\beta,-\alpha)\in D$ and $P$ is a vertex of $Q$.

*Unique decompositions.* Fix $n\ge2$. If $n$ vectors of $D$ sum to $(n-1)P+P_1$, all lie on the supporting line of the edge, hence have the form $P+i_c(\beta,-\alpha)$ with integers $i_c\ge0$ and $\sum i_c=1$; so one is $P_1$ and the others are $P$. If $n$ vectors of $D$ sum to $nP$, all equal $P$, since $P$ is extreme.

*Transducer.* Take adjacent vertices $u,u'$ with stars of type $(nx_0+\beta,\,ny_0-\alpha)$ and $(nx_0,ny_0)$, joined by $nx_0$ edges of weight $a$ and $ny_0-\alpha$ of weight $b$. Then $u$ has $\beta$ further edges of weight $a$ and $u'$ has $\alpha$ further edges of weight $b$. In a proper $n$-colouring let $s$ be the colour with vector $P_1$ at $u$. At $u'$ every colour has vector $P$, so the bundle of $a$-edges has $x_0$ of each colour, and the $\beta$ further $a$-edges at $u$ all have colour $s$. The bundle of $b$-edges has $y_0-\alpha$ of colour $s$ and $y_0$ of every other colour, so the $\alpha$ further $b$-edges at $u'$ all have colour $s$. All $\alpha+\beta\ge3$ free edges have the same colour, the $a$-edges leaving on the side of $u$ and the $b$-edges on the other side.

*Contradiction.* Take $m=\lceil(p+1)/\beta\rceil$ transducers with $u\in L$ and $m-1$ with $u\in R$, and connect them in a path through free $b$-edges; interior transducers need two, and $\alpha\ge2$. All free edges have one colour. Send $p+1$ free $a$-edges of the first kind to one vertex $z\in R$, whose star has type $(p+1,0)$ and fits in two bins, and all remaining free edges to private leaves. Then $z$ has $p+1$ edges of weight $a$ in one colour, which exceeds the capacity. So $\mathrm{bp}(G)=n$ and $\chi'_w(G)>n$. $\square$

**Computation 10.1.** Criterion (3) agrees with a direct test for all pairs of rationals with denominators at most 40 and smaller weight above $1/9$, giving 145 profiles, 12 of them satisfying (3). For the other 133 the gadget has $\mathrm{bp}=n$, is not $n$-colourable and is $(n+1)$-colourable; this was checked for $n=2$ in all cases and for $n=3$ in the 121 cases with at most 150 edges (`experiments/checks_theory.py weights`).

**Example 10.2.** $W=\{\frac12,1\}$ violates (3). The gadget for $n=2$ has 10 vertices and 13 edges, fits in two bins everywhere and needs three colours.

### 10a. Integer systems

Theorem 15 below explains the criterion of Theorem 10 and contains Theorem 2 for every number of colours. (The numbering follows the order in which other documents cite the results.)

For a finite set $D\subset\mathbb N^T$ let $e_t$ be the unit vectors and $D$ *convex* if $D=\mathrm{conv}(D)\cap\mathbb Z^T$. Set systems are convex, because the points of $\{0,1\}^T$ are vertices of the cube. So is every system $\{x\in\mathbb N^T:Ax\le b\}$, in particular vector bin packing with any number of resources.

**Lemma 10.3.** Let $D$ be down-closed, let $F$ be an edge of $\mathrm{conv}(D)$ with end $P$, let $P_1\ne P$ be the point of $D\cap F$ nearest to $P$, and $\delta=P_1-P$. (a) For every $n\ge2$, the vectors $nP$ and $(n-1)P+P_1$ have only the decompositions $\{P,\dots,P\}$ and $\{P,\dots,P,P_1\}$ into $n$ members of $D$. (b) If $\delta\ge0$ or $\delta\le0$, then $\delta=\pm e_t$ for some $t$.

*Proof.* (a) Let $w$ be a linear functional whose maximum $\mu$ on $\mathrm{conv}(D)$ is attained exactly on $F$. If $n$ members of $D$ sum to one of the two vectors, their values sum to $n\mu$, so all lie on $F$ and have the form $P+\tau(P'-P)$, where $P'$ is the other end of $F$ and $\tau\in\{0\}\cup[\tau_1,1]$, with $\tau_1$ belonging to $P_1$. The parameters sum to $0$ or to $\tau_1$. (b) Let $\delta\ge0$ and $t$ in its support. For all $s$ in the support $P+e_s\le P_1$ lies in $D$, so $w(e_s)\le0$; since $w(\delta)=0$, $w(e_s)=0$ and $P+e_s\in F$. So $\delta$ is a multiple of $e_t$, and by the choice of $P_1$ it equals $e_t$. If $\delta\le0$, the same argument applies to $P-e_s\ge P_1$. $\square$

Call a pair $(P,P_1)$ of points of $D$ *rigid* for $n$ if $nP$ and $(n-1)P+P_1$ have only the decompositions in (a). For an integer vector write $\delta=\delta^+-\delta^-$ with $\delta^+,\delta^-\ge0$ of disjoint support, and $|\cdot|$ for the sum of the entries.

**Lemma 10.3a.** Let $(P,P_1)$ be rigid for $n\ge2$ and $\delta=P_1-P$ with $|\delta^+|+|\delta^-|\ge3$. Then $D$ does not have $K_n$.

*Proof.* *Transducer.* Take adjacent vertices $u,v$ with stars $nP+\delta$ and $nP$, joined by $nP_t-\delta^-_t$ edges of type $t$ for each $t$; these numbers are nonnegative since $P\ge\delta^-$. Then $u$ has $\delta^+_t$ and $v$ has $\delta^-_t$ further, *free* edges of type $t$. In a proper $n$-colouring every colour has vector $P$ at $v$, and at $u$ one colour $\sigma$ has vector $P_1$ and the others $P$. If $\delta_t\ge0$, all $nP_t$ edges of type $t$ at $v$ go to $u$, so the bundle has $P_t$ edges of each colour, and the $\delta_t$ free edges at $u$ have colour $\sigma$. If $\delta_t<0$, the bundle contains all edges of type $t$ at $u$, hence $P_t-|\delta_t|$ edges of colour $\sigma$ and $P_t$ of every other colour, and the $|\delta_t|$ free edges at $v$ have colour $\sigma$. So all free edges have the same colour. Conversely, every choice of $\sigma$ is possible.

*Chains.* A transducer is of the first kind if $u\in L$ and of the second kind if $u\in R$. Corresponding free edges of transducers of different kinds have the same type and ends on different sides, so they can be identified. Choose three free edges $\alpha,\beta,\gamma$ and form a path of transducers of alternating kinds, in which consecutive ones are joined alternately by identifying their edges $\alpha$ and their edges $\beta$. All free edges of the path have one colour, in particular the edges $\gamma$. Let $i$ be the type of $\gamma$ and $m$ maximal with $me_i\in D$. Let the edges $\gamma$ of $m+1$ transducers of the same kind end in one vertex $z$ and all other free edges in private vertices. The star of $z$ is $(m+1)e_i=me_i+e_i$, a sum of two members of $D$. All its edges have the same colour, which is impossible since $(m+1)e_i\notin D$. $\square$

**Lemma 10.3b.** Let $D$ have $K_n$ for some $n\ge2$, and let $F$ be an edge of $\mathrm{conv}(D)$ with end $P$ such that the point of $D\cap F$ nearest to $P$ is $P+e_s-e_t$, $s\ne t$. Then $D$ contains all integer points of $F$.

*Proof.* Let $P_\tau=P+\tau(e_s-e_t)$ and $S=\{\tau\ge0:P_\tau\in D\cap F\}$. Suppose that $0,\dots,a\in S$, $a+1\notin S$, and let $b\ge a+2$ be the next element of $S$; here $a\ge1$. As in Lemma 10.3(a), if $nP+j(e_s-e_t)$ is a sum of $n$ members of $D$, these are points $P_{\tau_i}$ with $\tau_i\in S$ and $\sum\tau_i=j$.

If $b>na$, the pair $(P,P_b)$ is rigid, because $n$ elements of $S$ have sum $b$ only if one of them is $b$ and the others are $0$. The step has $|\delta^+|+|\delta^-|=2b\ge3$, which contradicts Lemma 10.3a.

If $b\le na$, put $m=na+1$ and take a path $v_0,\dots,v_m$, where $v_j$ has the star $nP+j(e_s-e_t)$. For even $j$ all edges of type $s$ at $v_j$ go to $v_{j+1}$, which has one more edge of type $s$; for odd $j$ all edges of type $t$ at $v_{j+1}$ go to $v_j$, which has one more edge of type $t$. All other edges end in private vertices. For $j\le na$ the star is a sum of $n$ points among $P_0,\dots,P_a$, and for $j=m$ it is $P_b$ plus a sum of $n-1$ of them, since $0\le m-b\le(n-1)a$. In a proper colouring let $P_{r_i(j)}$ be the vector of colour $i$ at $v_j$. Then $r_i(j)\in S$ and $\sum_ir_i(j)=j$. The joining edges show $r_i(j)\le r_i(j+1)$ for all $i$, so exactly one $r_i$ increases, by one. All $r_i$ start at $0$ and never take the value $a+1$, so $m=\sum_ir_i(m)\le na$, a contradiction. $\square$

**Theorem 15.** Let $D\subset\mathbb N^T$ be finite, down-closed and contain the unit vectors, and suppose that $D$ has property $K_n$ for some $n\ge2$. Then consecutive points of $D$ on any edge of $\mathrm{conv}(D)$ differ by $\pm e_t$ or by $e_s-e_t$ with $s\ne t$. Hence $\mathrm{conv}(D)$ is an integral polymatroid. If $D$ is convex, $D$ is the set of integer points of an integral polymatroid.

*Proof.* Let $P$ be an end of an edge $F$, $P_1$ the nearest point of $D\cap F$, and $\delta=P_1-P$. By Lemmas 10.3(a) and 10.3a, $|\delta^+|+|\delta^-|\le2$. If $\delta^+$ or $\delta^-$ is zero, $\delta=\pm e_t$ by Lemma 10.3(b), and $D$ contains all integer points of $F$ because it is down-closed. Otherwise $\delta=e_s-e_t$, and Lemma 10.3b applies.

*Polymatroid.* A polytope all of whose edges are parallel to vectors $e_s-e_t$ or $e_t$ is a generalised polymatroid [Tom83; Fuj05, Theorem 17.1]. $\mathrm{conv}(D)$ has integral vertices, and it is down-closed in the nonnegative orthant because $D$ is, so it is an integral polymatroid. There is also a direct argument, which is the one used in the formal proof: let $f(A)=\max_{x\in D}x(A)$, and let $w\ge0$ be a linear functional. A vertex $x$ of $\mathrm{conv}(D)$ that maximises $w$ satisfies $x(A)=f(A)$ for every set $A=\{t:w_t\ge c\}$ with $c>0$, since otherwise some edge at $x$ in a direction $e_t$ or $e_s-e_t$ increases $x(A)$ without decreasing $w$. Writing $w$ as a nonnegative combination of incidence vectors of such sets gives $w\cdot x=\max\{w\cdot y:y\ge0,\ y(A)\le f(A)\text{ for all }A\}$, so the two polytopes coincide, and the same property gives the submodularity of $f$. $\square$

**Corollary 10.4.** (a) If a set system has $K_n$ for some $n\ge2$, it is the family of independent sets of a matroid. (b) If $D=\{x\in\mathbb N^T:Ax\le b\}$ and local packings suffice for one number $n\ge2$ of colours, then $D$ is the set of integer points of an integral polymatroid. (c) For $|T|=2$ and any finite down-closed $D$ containing the unit vectors, the following are equivalent: $K_n$ for some $n\ge2$; $K$; $D=\{(x,y)\in\mathbb N^2:x\le p,\ y\le q,\ x+y\le k\}$ for some $p,q,k$.

*Proof.* (a) and (b) are the theorem for convex systems; the integer points of an integral polymatroid with vertices in $\{0,1\}^T$ are the incidence vectors of the independent sets of a matroid. (c) If $K_n$ holds, $\mathrm{conv}(D)=\{x\le p,\ y\le q,\ x+y\le k\}$. By the theorem $D$ contains all integer points on the edges that do not lie on the axes, and every integer point of $\mathrm{conv}(D)$ is below one of them. The property $K$ of these systems is the grouping argument in the proof of Theorem 10: split every star into $k-q$ groups that contain no edge of the second type, $k-p$ groups without edges of the first type and $p+q-k$ groups without restriction, each with at most $n$ edges, and apply Kőnig's theorem. (Assume $p,q\le k\le p+q$, which is no restriction. At most $pn$ edges have the first type, at most $qn$ the second and there are at most $kn$ in all, so such a distribution exists.) $\square$

Part (a) strengthens Theorem 2, which assumed $K_2$. Part (c) contains the necessity half of Theorem 10: for weights $a>b$ with $k=\lfloor1/b\rfloor$ and $p=\lfloor1/a\rfloor$, the point $(p,k-p)$ must be in $D$, so $p(a-b)\le1-kb<b$, and the argument given there yields condition (3).

**Computation 10.5.** For two types with entries at most five (487 down-closed sets up to exchange of the types) and three types with entries at most two (212 sets up to permutation), every set that is not a polymatroid has a pair $P,P_1$ with unique decompositions as in Lemma 10.3(a) and a step that is not allowed. The graph of the proof was built and confirmed by SAT in all 437 and 182 cases (`experiments/e09_integer_systems.py`). In this range Lemma 10.3b is never needed. Its graph was tested for the sets $\{(x,y):x+y\le k\}$ with gaps on the line $x+y=k$, for $6\le k\le10$ and $n=2$ and for $6\le k\le8$ and $n=3$: all 491 and 109 sets fail.

**Example 10.6.** $D=\{x\in\mathbb N^3:x_1+x_2+x_3\le3\}\setminus\{(1,1,1)\}$ has a convex hull that is a polymatroid, and all steps along its edges are allowed. It does not have $K_2$: a graph with 18 edges is given in `tests/test_systems.py`. So for sets that are not convex Theorem 15 is not the full answer (Problem E).

**Proposition 10.7.** Let $D$ be the set of integer points of an integral polymatroid, and let $M_D$ be the matroid on $T\times\{1,\dots,2B\}$, $B=\max\{x_t:x\in D,t\in T\}$, in which a set is independent if and only if its vector of numbers of elements $(t,\cdot)$ is in $D$. If every block minor of $M_D$ contains a rerouting system (Section 13), then $D$ has the Kőnig property.

*Proof.* By Theorem 1 two colours suffice. Let a star be the sum of $x,x'\in D$. Label its edges of type $t$ by $(t,1),\dots,(t,x_t+x'_t)$, the first $x_t$ of them for $x$. The star becomes the disjoint union of two independent sets of $M_D$. Extend them to bases and proceed as in Lemma 3.2; the labels at the two ends of an edge may differ, which does not matter for the gluing. $\square$

---

## 11. Complexity

**Theorem 11 (dichotomy).** Let $M$ be a matroid. If $M$ has the Kőnig property, every $M$-typed graph with $\mathrm{cov}(G)\le2$ has $\chi_M(G)\le2$. Otherwise it is NP-complete to decide whether an $M$-typed graph with $\mathrm{cov}(G)\le2$ has $\chi_M(G)\le2$.

The first statement is the definition. For the second we need two lemmas. Two-port nodes with relation $\{\{p\},\{q\}\}$ can be eliminated from a gluing: links and such nodes form paths and cycles, a path between ports of other nodes contains an odd number of colour changes and acts as a link, and cycles can always be coloured.

**Lemma 11.1 (relays).** From the nodes of any gluing of relations $\mathcal R_N$ without a proper colouring one can form a gluing with exactly four unlinked ports $p,q,p',q'$ that has a proper colouring and in which every proper colouring satisfies $c(p)=c(q)\ne c(p')=c(q')$.

*Proof.* Delete links as long as there is no proper colouring. The result has a link $\{p,q\}$, because a gluing without links can be coloured. Without this link there is a proper colouring $c$, and in all proper colourings $p$ and $q$ have the same colour; let it be red under $c$. Every node has as many red as blue ports, and every link has one of each. So among the unlinked ports other than $p,q$ there are two more blue than red ones. Link each red one to a blue one, which leaves two blue ports $p',q'$. The colouring $c$ is still proper, and in every proper colouring two of the four unlinked ports are red and $c(p)=c(q)$. $\square$

In a chain of copies in which $q$ is linked to $p'$ of the next copy, all ports $p$ have one colour and all ports $q'$ the other one, and both possibilities occur. So a bit and its negation can be copied arbitrarily often.

**Lemma 11.2 (clauses).** Let $\mathcal R$ be a nonempty family of $r$-subsets of a set $T$ with $2r$ elements that is closed under complement, and suppose that for all $X\in\mathcal R$ and $p\in X$ there is $q\notin X$ with $p\to_Xq$. Then $\mathcal R$ contains all transversals of a pairing, or one can assign literals of four Boolean variables $z_1,\dots,z_4$ to some elements of $T$ such that for all values of $z_1,z_2,z_3$: there are a value of $z_4$ and $X\in\mathcal R$ that contains a labelled element if and only if its literal is true, exactly when $z_1,z_2,z_3$ are not all equal.

*Proof.* By complementation each $q\notin X$ also has some $p$ with $p\to_Xq$, and the condition on the literals is invariant under negation of all variables. *Case 1:* $p_1\to_Xq$ and $p_2\to_Xq$ with $p_1\ne p_2$. Label $p_1,p_2,q$ by $z_1,z_2,z_3$, $X\setminus\{p_1,p_2\}$ by $z_4$ and the rest by $\bar z_4$. With $z_4$ true, a member with the prescribed pattern contains $X\setminus\{p_1,p_2\}$ and exactly two of $p_1,p_2,q$, and all three possibilities $X$, $X-p_2+q$, $X-p_1+q$ are in $\mathcal R$. *Case 2:* otherwise $\to_X$ is a bijection $\pi_X:X\to T\setminus X$ for every $X\in\mathcal R$. Suppose that $q_i=\pi_X(p_i)$ for $i=1,2$, $Z=X-p_1+q_1$ and $\pi_Z(p_2)=q_3\ne q_2$. Then $q_3\ne p_1$, since $Z-p_2+p_1=X-p_2+q_1\notin\mathcal R$. Label $p_1$ by $z_1$, $q_3$ by $z_2$, $X\setminus\{p_1,p_2\}$ by $z_3$ and $T\setminus(X\cup\{q_1,q_2,q_3\})$ by $\bar z_3$. With $z_3$ true, $X$, $X-p_1+q_1$ and $X-p_1-p_2+q_1+q_3$ realise $(z_1,z_2)=(1,0),(0,0),(0,1)$, and $(1,1)$ is only possible with $X-p_2+q_3\notin\mathcal R$. *Case 3:* otherwise the bijections are transported by exchanges, and by induction all transversals of the pairing $\{p,\pi_X(p)\}$ are in $\mathcal R$. $\square$

*Proof of Theorem 11.* The problem is in NP. Let $M$ not have the Kőnig property. By Theorem 1 and Proposition 3.4 some connected component of $M$ does not have $K_2$; graphs typed by the component are $M$-typed, so let $M$ be connected. By Lemma 3.3 it suffices to consider gluings of relations $\mathcal R_N$, $N\in\mathfrak B(M)$. By Lemma 3.2 there is one without a proper colouring, and Lemma 11.1 gives chains of relays. By Corollary 13.3 some block minor $N$ has no universally valid pairing, and by the symmetric exchange property of bases $\mathcal R_N$ satisfies the assumption of Lemma 11.2. Now reduce from the 2-colourability of 3-uniform hypergraphs [Lov73; GJ79, SP4]: one chain for each point, and for each triple one more chain, for $z_4$, and a node with relation $\mathcal R_N$ whose labelled ports are linked to ports of the chains that carry the opposite of their literals. $\square$

The reduction produces graphs with at most $K(|V|+|C|)|C|$ edges for $|V|$ points and $|C|$ triples, where $K$ depends on $M$. In the terms of constraint satisfaction, Lemma 11.1 says that the restriction that every variable occurs at most twice is not an obstacle. For Boolean relations together with both constants, Feder [Fed01] proved this for every set of relations that are not all delta-matroids. Constants are not available here, because the problem is symmetric in the two colours.

**Corollary 11.3.** For a matroid in one of the classes of Theorem 6, the two-colour problem is trivial if the matroid is SBRO and NP-complete otherwise.

**Theorem 16.** Let $D$ be finite, down-closed and contain the unit vectors, and suppose that $\mathrm{conv}(D)$ is not an integral polymatroid. (a) For $n\ge3$ it is NP-complete to decide whether a graph with types in $T$, all of whose stars are sums of $n$ members of $D$, has a proper $n$-colouring. (b) This also holds for $n=2$ if $|T|\le2$ or $2e_t\in D$ for all $t$.

*Proof.* By the proof of Theorem 15 there is a rigid pair as in Lemma 10.3a. Its chains carry an arbitrary colour of $[n]$ to arbitrarily many free edges $\gamma$ of one type $i$ with ends on one side. Let $m$ be maximal with $me_i\in D$. (a) Reduce from $n$-colourability of a graph $\Gamma$: take one chain for each vertex, and for each edge $xy$ of $\Gamma$ a vertex with $m$ free edges from the chain of $x$ and one from the chain of $y$. Its star $(m+1)e_i$ is a sum of two members of $D$, and a colouring is proper there if and only if the two chains have different colours. (b) The edge $\gamma$ can be chosen with $2e_i\in D$: if $|T|\le2$, some $|\delta_i|$ is at least two. So $m\ge2$. Reduce from the 2-colourability of 3-uniform hypergraphs: for a triple $xyz$ take a vertex with one free edge from each of the chains of $x$ and $y$ and $m-1$ from that of $z$. It is coloured properly if and only if the three colours are not all equal. $\square$

**Theorem 12.** Fix weights $a>b$ violating condition (3) of Theorem 10 and $n\ge2$. It is NP-complete to decide whether $\chi'_w(G)\le n$ for bipartite multigraphs with weights in $\{a,b\}$ and $\mathrm{bp}(G)\le n$.

*Proof.* The constraint is convex and, by Theorem 10 and Corollary 10.4(c), not of the form $\{x\le p,y\le q,x+y\le k\}$, so its convex hull is not an integral polymatroid. This is a special case of Theorem 16. $\square$

---

## 12. Critical matroids of rank five

**Computation 12.1 (complete list of critical blocks in rank 5).** Consider the rank-5 blocks $N$ without $M(K_4)$ and $J$ minors for which there is no identically self-dual matroid $N'$ with $\mathcal B(N')\subseteq\mathcal B(N)$. Up to isomorphism there are exactly 41 of them. They have no universally valid pairing, and all are excluded minors for SBRO.

- Four of them, F1 to F4, have a universally invalid pairing and are therefore excluded minors for the Kőnig property (Computation 12.2).
- The other 37 have no universally invalid pairing. They realise twelve relations of valid splits, B1 to B12:

| Relation | B1 | B2 | B3 | B4 | B5 | B6 | B7 | B8 | B9 | B10 | B11 | B12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| matroids | 3 | 2 | 2 | 2 | 4 | 1 | 1 | 2 | 2 | 14 | 2 | 2 |
| pairs of valid splits | 56 | 58 | 59 | 63 | 63 | 64 | 64 | 64 | 81 | 88 | 90 | 90 |
| base-orderable | no | no | no | no | all | all | all | all | all | all | all | all |

None of the twelve relations contains a trail core (proofs `trail_core_B*` in `data/proofs`, and independently in Lean; $X_{10}$ is the positive control). One matroid for each relation is recorded in the package, and all 37 are in `data/critical_blocks.json`.

*Method* (`experiments/e10_critical_blocks.py`). By Proposition 4.7 the assumption on $N'$ says that $N$ has no universally valid pairing and that its bases contain no copy of the bases of $AG(3,2)\oplus U_{1,2}$, $D_{168}$ or $D_{182}$. By Computation 12.2 we may also assume that there is no universally invalid pairing. All assumptions are invariant under duality. For a valid split $X$ with complement $Y$ let $G(X)$ be the bipartite graph of the pairs $(p,q)\in X\times Y$ for which $X-p+q$ is a basis. Let $k$ be the least value of $\max(|G(X)|,|G(Y)|)$ over all valid splits, attained at $X$ with $|G(X)|\ge|G(Y)|$. Passing from $N$ to $N^*$ and exchanging $X$ and $Y$ transposes $G(X)$. So for every $k$ one case is needed for each bipartite graph on $5+5$ vertices with $k$ edges and a perfect matching, up to permutations of the two sides and transposition, with the additional condition that $\max(|G(X')|,|G(Y')|)\ge k$ for all valid splits $X'$ with complement $Y'$. The values $k\le16$ are treated by a single formula, and $k=17,\dots,25$ by 265 formulas. Solutions are collected and their labelled copies are excluded until the formula is unsatisfiable. The final proofs of unsatisfiability, 10 GB in total, were verified by `lrat-check` and are not stored. This computation is not part of the formal development; the stated properties of F1 to F4 and of the representatives of B1 to B12 are.

**Computation 12.2 (complete list of single-vertex failures in rank 5).** Up to isomorphism F1, F2, F3 and F4 are the only rank-5 blocks without $M(K_4)$ and $J$ minors that have a universally invalid pairing. The pairing may be fixed; the existence of a fifth matroid is a propositional formula, which is unsatisfiable (proof `fifth_failure` in `data/proofs`, checked by `check/verify_unsat.py`). Without the exclusion of F1 to F4 the formula has exactly these four solutions up to isomorphism (`experiments/e06_rank5_failures.py`). None of the four is base-orderable, and neither are $M(K_4)$ and $J$. So no base-orderable matroid of rank at most 5 has a block minor with a universally invalid pairing.

All stated properties of the 16 recorded representatives are verified by `check/verify_rank5.py`. The next section shows that B10, B11 and B12 have the Kőnig property. For B1 to B9 the question is open.

---

## 13. Rerouting

**Definition 13.1.** Let $|T|=2r$ and let $\mathcal C$ be a nonempty complement-closed family of $r$-subsets of $T$. A *word* at $X\in\mathcal C$ is a sequence $s=(p_1,q_1)\dots(p_m,q_m)$ with distinct $p_i\in X$ and distinct $q_i\in T\setminus X$. Its *exchange* is $X\cdot s=(X\setminus\{p_1,\dots,p_m\})\cup\{q_1,\dots,q_m\}$. For $0\le k\le m-2$ and $1\le i_1<\dots<i_k\le m-1$ the word
$$(p_1,q_{i_1})(p_{i_1+1},q_{i_2})\cdots(p_{i_k+1},q_m)$$
is a *shortcut* of $s$; it has $k+1<m$ pairs. By induction on the length, $s$ is *tame* if every word obtained from $s$ by deleting one pair is tame, and either $X\cdot s\in\mathcal C$ or some shortcut of $s$ is tame. By downward induction, $s$ is *extendable* if it is tame and for every $p\in X$ not in $s$ there is $q\in T\setminus X$ not in $s$ such that $s(p,q)$ is extendable. The family $\mathcal C$ is a *rerouting system* if the empty word is extendable at every $X\in\mathcal C$.

**Theorem 13 (rerouting theorem).** A gluing in which every relation $\mathcal R_w$ contains a rerouting system $\mathcal C_w$ has a proper colouring, with the red set at each $w$ in $\mathcal C_w$.

*Proof.* Induct on the number of links; with no links choose any members. Let $f=(a,b)$ be a link and take a colouring as claimed for the gluing without $f$, with red sets $X_w\in\mathcal C_w$. If $a$ and $b$ have different colours we are done. Otherwise exchange all colours if necessary, so that $a$ and $b$ are red. Both are unlinked at present.

*Building a trail.* Start at the port $a$. Whenever the trail enters a node $w$ at a red port $p$, let $s_w$ be the word of its earlier passes at $w$. It is extendable, and $p$ does not occur in it, as shown below. Leave $w$ by a blue port $q$ not in $s_w$ for which $s_w(p,q)$ is extendable. If $q$ is unlinked, stop. Otherwise enter the next node at the partner of $q$, which is red because the link is properly coloured. Every blue port is left at most once, so every partner is entered at most once, and $a$ is not entered again since it is unlinked. Hence the trail never enters a port twice and, the gluing being finite, it stops at an unlinked blue port $g$. The port $b$ is red and unlinked, so it is not on the trail.

*Shortening.* At each node the word $s_w$ of all passes is tame. As long as $X_w\cdot s_w\notin\mathcal C_w$ for some $w$, choose a tame shortcut $(p_1,q_{i_1})(p_{i_1+1},q_{i_2})\cdots(p_{i_k+1},q_m)$ of $s_w$ and change the trail accordingly: on its first arrival at $w$, by $p_1$, it leaves by $q_{i_1}$ and follows the old trail from there to its next arrival, by $p_{i_1+1}$; then it leaves by $q_{i_2}$, and so on; finally it leaves by $q_m$ and follows the old trail to $g$. This is again a trail from $a$ to $g$, it has fewer passes at $w$, and at every other node its word arises from the old one by deleting pairs, so it is tame. The total number of passes decreases, and the process ends with $X_w\cdot s_w\in\mathcal C_w$ for all $w$.

*Exchange.* Exchange the colours of all ports on the trail. The red set at $w$ becomes $X_w\cdot s_w\in\mathcal C_w$. Linked ports on the trail change together. Now $a$ is blue and $b$ is still red, so the link $f$ is properly coloured as well. $\square$

**Proposition 13.2.** (a) Every trail core is a rerouting system. (b) The union of two rerouting systems on $T$ is a rerouting system. So every relation that contains a rerouting system contains a largest one. It is found by starting with all members whose complement is a member and repeatedly deleting the members at which the empty word is not extendable, with their complements.

*Proof.* (a) Let $\mathcal C$ be a trail core. All words with $p_i\to_Xq_i$ for every $i$ are tame, by induction on the length: deletions are of the same kind, and if $X\cdot s\notin\mathcal C$, then by (S) $p_i\to_Xq_j$ for some $i<j$, and $(p_1,q_1)\cdots(p_{i-1},q_{i-1})(p_i,q_j)(p_{j+1},q_{j+1})\cdots(p_m,q_m)$ is a shortcut of the same kind. By (H) and Hall's theorem there is a bijection $\varphi:X\to T\setminus X$ with $p\to_X\varphi(p)$. By downward induction on the length every word with all pairs $(p,\varphi(p))$ is extendable, in particular the empty word. (b) Enlarging $\mathcal C$ keeps tame words tame and extendable words extendable. A member at which the empty word is not extendable with respect to the current family belongs to no rerouting system inside it. $\square$

**Corollary 13.3.** If the valid splits of every $N\in\mathfrak B(M)$ contain a rerouting system, then $M$ has the Kőnig property, and the covering equality of Corollary 4.2(b) holds for any two such matroids on the same ground set. $\square$

**Computation 13.4.** The largest rerouting systems were computed for all named blocks.

| Block | valid splits (pairs) | largest rerouting system (pairs) |
|---|---|---|
| $M(K_4)$, $J$, F1–F4 | 6, 18, 46, 47, 55, 55 | none (as Theorem 5 requires) |
| $X_{10}$ | 112 | 112 |
| B1–B9 | 56, 58, 59, 63, 63, 64, 64, 64, 81 | none |
| B10 | 88 | 88 |
| B11, B12 | 90, 90 | 90, 90 |

The certificates for B10, B11 and B12 are checked by `check/verify_rerouting.py`, which evaluates Definition 13.1 directly and also colours random gluings by the algorithm of the proof.

**Corollary 13.5 (matroids of rank five).** Let $M$ be a matroid of rank at most 5, or of corank at most 5, or with at most eleven elements. If $M$ has no minor isomorphic to $M(K_4)$, $J$, one of F1 to F4, or one of the 19 matroids with the relations B1 to B9, then $M$ has the Kőnig property. If $M$ is base-orderable, it suffices to exclude the ten matroids with the relations B5 to B9.

*Proof.* Every $N\in\mathfrak B(M)$ has rank at most 5. If its rank is at most 4, it has a universally valid pairing by Computation 6.1. If the rank is 5, then by Computation 12.1 its bases contain all bases of an identically self-dual matroid, or its relation is B10, B11 or B12. In all cases the valid splits contain a rerouting system, by Lemma 4.3, Proposition 13.2 and Computation 13.4, and Corollary 13.3 applies. Base-orderability is inherited by minors, and $M(K_4)$, $J$, F1 to F4 and the matroids with the relations B1 to B4 are not base-orderable. $\square$

So the rank-5 blocks that are excluded minors for the Kőnig property are F1 to F4 and those of the 19 matroids that do not have the property. Matroids with the same relation either all have the property or all lack it, because their proper block minors are reducible. An excluded minor of rank 5 that is not a block would have one of the 19 matroids as a proper minor, and its failure would need gluings that combine different relations. The corollary depends on Computation 12.1. In the formal development the completeness of the list is a hypothesis of the corollary.

**The matroid $N_{K_5}$ (B11).** Let $T=E(K_5)$. The 5-subsets of $T$ that contain no star $\delta(v)$ are the bases of the truncation to rank 5 of the bond matroid of $K_5$: the bonds are the five stars and the ten cuts with six edges. The complement of a 5-cycle in $K_5$ is a 5-cycle, and the twelve 5-cycles form two orbits under the alternating group $A_5$, each containing one cycle from every complementary pair. Let $\mathcal O$ be one of these orbits, and let $N_{K_5}$ be the matroid whose bases are the 5-subsets that contain no star and are not in $\mathcal O$. This is a matroid: if $C$ is a 5-cycle, $x\in C$ and $y\notin C$, then $C-x+y$ has a vertex of degree 3 or two vertices of degree 1, contains no star and is not a 5-cycle, so it stays a basis, and a basis all of whose neighbours $C-x+y$ are bases can be turned into a circuit-hyperplane. It is isomorphic to B11.

A set of five edges is a valid split of $N_{K_5}$ if and only if every vertex is incident with an edge in the set and with an edge outside it, and the set is not a 5-cycle. Indeed a 5-set contains a star if and only if its complement misses a vertex, and one of each two complementary 5-cycles is in $\mathcal O$. So a proper colouring of a gluing of copies of this relation is a red-blue colouring in which every $K_5$ has five red and five blue edges, no monochromatic vertex, and is not decomposed into a red and a blue 5-cycle.

**Theorem 14.** The matroid $N_{K_5}$ has the Kőnig property, is base-orderable and is not strongly base reorderable. Its valid splits contain no trail core, in particular it dominates no identically self-dual matroid. The matroids B10 and B12 have the same properties.

*Proof.* The Kőnig property is Corollary 13.3 with Computation 13.4 and the reducibility of all proper block minors. Base-orderability is checked for all pairs of bases, and the absence of a trail core by the proofs of Computation 12.1. For $N_{K_5}$ irreducibility has a short proof. Suppose a pairing of $E(K_5)$ is universally valid. For every vertex $v$ some pair consists of two edges at $v$, since otherwise a transversal contains all four edges at $v$. Two adjacent edges have only one common vertex, so there is exactly one pair for each of the five vertices. Direct both edges of the pair of $v$ away from $v$. This gives an orientation of $K_5$ in which every vertex has out-degree 2, that is, a regular tournament. It is strongly connected and therefore has a directed Hamilton cycle $C$. The cycle contains one edge directed away from each vertex, so it is a transversal, and it is a 5-cycle, a contradiction. $\square$

So trail cores and identically self-dual matroids are sufficient for the Kőnig property and not necessary, even for base-orderable matroids.

---

## 14. Reducible configurations

**Definition 14.1.** A *configuration* is a gluing with at least one node of more than two ports. Its *composite relation* consists of the colourings of its unlinked ports that extend to proper colourings. It is *reducible* if the composite relation contains all transversals of some pairing of the unlinked ports.

**Proposition 14.2.** Suppose that a gluing without a proper colouring contains a reducible configuration with node set $H$. Then the nodes outside $H$ have a gluing without a proper colouring. So a gluing without a proper colouring that has the fewest nodes contains no reducible configuration.

*Proof.* Let $\pi$ be the pairing of the reducible configuration. Replace the configuration by one two-port node for each class of $\pi$. The new gluing has no proper colouring, since the colourings that these nodes allow on the ports belong to the composite relation. Now eliminate the two-port nodes as in Section 11. $\square$

For a relation on ten ports let two nodes be joined by $t$ links; there are $\binom{10}t^2t!$ labelled configurations.

**Computation 14.3.** For each of B1 to B11, exhaustively (B12 has the property by Theorem 14 and was not included):

1. No pairing is universally invalid. Two links from a node to itself always leave a reducible configuration. One such link does so as well, except for one class of links for B1 and one for B10.
2. Two nodes joined by at least five links are always reducible. For B5 to B11 four links suffice, and for B9 and B11 three.
3. For B1 to B4, three nodes joined by $(4,4,2)$ or $(4,3,3)$ links are reducible. For B5 to B8 and B10, three nodes joined by $(3,3,2)$ links are reducible, and the exceptional self-links of B1 and B10 are covered in the same way.
4. Consequently every gluing with at most four copies of one of B1 to B4, and with at most five copies of one of B5 to B11, has a proper colouring.

Step 4 follows from 1 to 3 by listing the multiplicity patterns of closed gluings with $k$ nodes. The runs are in `experiments/e03_critical.py`; step 2 was repeated without use of symmetry by an independent program (`experiments/e03_explicit.py`).

So if one of B1 to B9 lacks the Kőnig property, a typed graph that shows it has at least five (for B5 to B9 at least six) vertices whose star involves the whole block.

---

## 15. What remains open

**Conjecture A (single-copy principle).** A connected matroid $M$ fails the Kőnig property if and only if some $N\in\mathfrak B(M)$ has a universally invalid pairing.

"If" is Theorem 5. "Only if" is a local-to-global statement: failure for gluings of arbitrarily many copies would already be visible in one copy glued to itself. It holds for the classes in Theorem 6 and, by Theorem 14, for B10, B11 and B12. By Corollary 13.5 it can only fail in rank at most 5 if one of the 19 matroids with the relations B1 to B9 is a minor. It would make the Kőnig property decidable, which is not known at present. Any of B1 to B9 without the Kőnig property would refute it.

**Computation 15.1 (matroid axioms are needed).** For abstract complement-closed relations the principle is false. On six ports there is, up to isomorphism, one relation with neither a universally valid nor a universally invalid pairing, and two copies of it have a gluing without a proper colouring (`experiments/checks_theory.py relations`).

**Problem B (Davies–McDiarmid question, one-matroid form).** Does every base-orderable matroid have the Kőnig property? For a block, base-orderability of complementary pairs of bases is condition (H) for $\mathcal R_N$ itself, so the reachability part of the proof of Theorem 3 always works; the obstacle is (S). A negative answer would answer the question recorded in [BS23], whether base-orderability suffices in the theorem of [DM76], because a gluing without a proper colouring is a pair consisting of a direct sum of block minors of $M$ and a partition matroid, both base-orderable, both covered by two independent sets, and with no cover by two common independent sets. The converse implication fails by Computation 6.3. In rank at most 5 the only open cases are the relations B5 to B9 (Corollary 13.5).

**Problem C.** Which of the relations B1 to B9 have the Kőnig property? By Corollary 13.5 this determines the rank-5 blocks that are excluded minors. Is the number of excluded minors finite?

**Problem D.** Is the Kőnig property closed under principal extension, so that the class is complete in the sense of [BS23]? All principal extensions by one element of $X_{10}$ (33 up to symmetry), B10 (94), B11 (15) and B12 (53) have the property by Corollary 13.3 (`experiments/e07_principal_extensions.py`).

**Problem E.** Is Theorem 15 true for all finite down-closed $D$ containing the unit vectors, without convexity: does $K_n$ for some $n\ge2$ imply that $D$ is the set of integer points of an integral polymatroid? The remaining case is a set $D$ with $|T|\ge3$ whose convex hull is a polymatroid, with all lattice points on the edges in $D$, and with a hole. The answer is positive for three types with entries at most two (Computation 10.5).

**Problem F.** Does the valid-split relation of every matroid with the Kőnig property contain a rerouting system? B1 to B9 contain none.
