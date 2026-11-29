---
title: "The gaps conjecture for integral trades"
subtitle: "A guide to the machine-checked proof"
author: "Jason Gray"
date: "29 November 2026"
geometry: margin=1in
fontsize: 11pt
---

# The theorem and its interpretation

Let $f$ assign an integer to every subset of a finite set. Positive entries give the multiplicities in one leg and negatives give the opposite leg. For every $S$ with $|S|\le t$, require $\sum_{X\supseteq S}f(X)=0$. The empty test implies that the two legs have equal total multiplicity. Their common size $m$ is the volume. Let $\mathcal V_t$ be the set of volumes obtained by ranging over all finite carriers. The theorem states
\[
  \mathcal V_t\cap (0,2^{t+1})=\{2^{t+1}-2^j:0\le j\le t,\ j\in\mathbb Z\}.
\]
Here the window is a condition on the attainable side of the equivalence. The endpoint with $j=t$ gives the minimum. For $t=0$ the sole volume in the window is one.

The formal target is `Trades.gaps_conjecture : Trades.GapsConjecture`. The Boolean coordinate cube is the power set. The theorem `inc_sum` identifies the recursive incidence calculation with summation over containing blocks. The parameter $h=t+1$ makes the formal condition $|S|<h$ exactly the required one. The signed absolute mass $L=\sum |f|$ equals $2m$ by `mass_twice_volume`.

In the classical uniform version all blocks have size $k\ge t$, and only the tests of size exactly $t$ are imposed. If $I(S)$ is the signed incidence sum, summing $I(S\cup\{x\})$ over $x\notin S$ gives $(k-|S|)I(S)$. Downward induction gives all the smaller tests. Conversely every unrestricted trade can be put on a doubled carrier with one point chosen from each coordinate pair in every block. The two choices encode absence and presence in the original block. The resulting blocks have common size, the volume is preserved, and tests involving both members of a pair vanish. The formal statements are `exact_uniform_trade_iff`, `classical_uniform_iff` and `classical_uniform_gaps`. The carrier and block size vary when forming the spectrum.

# From signed tables to binary geometry

Put $D=2^h$ and write $W$ for the unnormalized Walsh transform. Incidence cancellation implies $D\mid Wf(s)$ at every frequency. Walsh inversion and $|Wf(s)|\le L$ give $L\ge D$ for nonzero tables and $Wf(s)\in\{0,D,-D\}$ for $L<2D$. A trade in this range has an odd entry, since otherwise division by two would give a smaller nonzero integral trade of the same strength.

The odd table $u=f\bmod 2$ is a binary codeword whose incidence sums of orders below $h$ are even. Its weight is at most $L$. This statement also holds for general Walsh-divisible tables with an odd entry, a class preserved by the splitting operation below. The code is the binary Reed–Muller code of degree at most $n-h$ after complementing coordinates. The proof works directly with its parity equations.

The sufficient geometric assertion, `low_weight_geometry`, affords three possibilities for a nonzero word of weight below $2D$. Its support is an affine $h$-flat, is the symmetric difference of two affine $h$-flats, or lies in an $(h+2)$-flat and has weight at least $7D/4$. The third assertion has no polar-rank premise. The argument in the next two sections proves this assertion inside Lean.

# Descent by a minimum flat

The minimum word weight is $D$. At equality, the support is an affine $h$-flat. To see the rigidity, translate a word by the difference of two support points and take the binary derivative. A nonzero derivative has weight at least $2D$, while overlap makes its actual weight strictly less than $2D$. The support is therefore closed under ternary sums. A nonempty ternary-closed subset of a binary cube is an affine subspace. The code proves the parametrization by slicing the cube. The first binary gap, from $D$ to $3D/2$, follows by splitting into halves and applying the minimum-flat theorem to a small slice and its binary marginal. The needed intersection sizes are powers of two. See `binary_minimum_flat` and `binary_first_gap`.

The central descent lemma is `binary_heavy_flat`. A binary word $u$ of weight less than $2D$ has a nonzero parity incidence at order exactly $h$. Otherwise it would satisfy the next strength and have weight at least $2D$. Project onto those $h$ coordinates. The $D$ fibers all have odd weight, since the projected table has constant parity. More than half the fibers contain a single support point: a positive odd fiber which is not a singleton has weight at least three.

For each ambient coordinate $i$, on the projected cube record the parity of the number of points of the fiber with bit $i$ set. Multiplying by that coordinate loses at most one strength, so the recorded bit is an affine function of the base point. The set of ambient points matching all these affine functions is ternary-closed. It contains every singleton-fiber point, and has at most one point in each fiber. Its size is a power of two strictly greater than $D/2$ and at most $D$. It is thus an $h$-flat $A$ meeting the original support in more than $D/2$ points. Switching $A$ by symmetric difference strictly decreases the weight and preserves the parity code. Reversing this descent gives strong induction on weight.

# The two upward steps

Starting from zero, the first flat gives a minimum word. Switching a second flat gives the two-flat alternative. Two further facts make the induction close.

**The dense case.** Suppose $u$ is supported in an $(h+2)$-flat $F$, has weight at least $7D/4$, and toggling an $h$-flat $A$ increases its weight to a value below $2D$. Write $M=|A\cap\operatorname{supp}u|$. Then $3D/8<M<D/2$. If $A$ extends outside $F$, $H=A\cap F$ must have size $D/2$, since it has a power-of-two size greater than $3D/8$ and less than $D$. The restriction of $u$ to $H$ has degree at most two. Indeed three successive differences in directions parallel to $F$ remain supported in $F$, while a nonzero third difference has minimum weight $8D>|F|$. The complement of $u$ on $H$ has positive weight strictly below $D/8$, impossible for a degree-two function on $D/2$ points. Thus $A\subseteq F$ and the larger word remains dense there. See `degree_two_on_subflat`, `difference_minimum` and `dense_toggle_step`.

**Three flats.** Let $A,B,C$ have size $D$, let $S=A\triangle B\triangle C$, and suppose $3D/2<|S|<2D$. This is the only nonminimum upward case after the binary first gap. A pair meeting in $D/2$ switches to a single minimum flat. A larger intersection makes the two flats identical. Otherwise all pair intersections have size at most $D/4$. If their sizes are $x,y,z$ and the triple intersection has size $e$, then
\[
         |S|=3D-2(x+y+z)+4e .
\]
Since all nonempty intersection sizes are powers of two, at least two must equal $D/4$. Relabel so $|A\cap B|=|A\cap C|=D/4$, and put $z=|B\cap C|$. Then $|S|=2D-2z+4e$. For $z\le D/8$ this is at least $7D/4$. For $z=D/4$ the strict lower bound gives $e>0$. Two quarter subflats of $A$ meeting in a point have an intersection of size at least $D/16$, which again gives $|S|\ge7D/4$.

The span $F$ of $A$ and $B$ has size $4D$. If $C\subseteq F$, the dense alternative follows. Otherwise put $V=A\triangle B$ and $H=C\cap F$. The weight inequalities give
\[
      D/4< |V\cap C| <D/2,\qquad |H|=D/2.
\]
There is a period $s$ of $J=A\cap B$ which fails to preserve $C$. Indeed $z>2e$, so $B\cap C$ is nonempty. If every period of $J$ preserved $C$, a translate of $J$ in $B\cap C$ would force $z=D/4$. The lower bound on $|S|$ would then give $e>0$, and translating a common point would force $J\subseteq C$, contradicting $z>2e$.

This $s$ preserves both $A$ and $B$. The union $K=H\cup(H+s)$ consists of two disjoint parallel half-flats, hence is an $h$-flat. It meets $C$ in $D/2$ points and meets $V$ in $2|V\cap C|$ points. Consequently $C\triangle K$ has weight $D$, and $V\triangle K$ has positive weight strictly below $3D/2$. Both are minimum flats by the first gap. Their symmetric difference is $S$. This proves the second upward step, `FlatSet.pair_toggle_step`, and completes the geometric induction.

# Multiplicity splitting and the exceptional ratio

In the first two geometric alternatives, the indicator of the flat or the signed difference of the two indicators gives a table $b$ with entries $0,\pm1$, the same parity as $f$, and Walsh coefficients divisible by $D$. Replace $f$ by a table in one more coordinate with layers $(f+b)/2$ and $(f-b)/2$. Its Walsh coefficients are those of $f$ or $b$. Its mass is unchanged, it still has an odd entry, and the maximum absolute entry strictly decreases whenever it exceeds one. For a unit table the mass is its odd-support weight. A two-flat support has weight $2D-2|A\cap B|$, with nonzero intersection below threshold. See `ambient_bounded_of_inputs`, `twoflat_weight` and `gaps_conjecture_of_geometry`.

In the dense alternative, the entire table is supported in the same $(h+2)$-flat. An outside nonzero entry would give a disjoint affine-hyperplane slice of mass at least $D/2$ in addition to the odd mass at least $7D/4$. Restriction to the containing flat preserves the Walsh divisor, by character extension. On the compressed cube put $F=Wf/D$, $K=\sum |F|$, $U=|\operatorname{supp}(f\bmod2)|$, and $S_2=\sum f^2$. Inversion gives $WF=4f$, and Parseval gives $4S_2=DK$. Pointwise $4|f(x)|\le K$ and
\[
  4 f(x)^2\le (K+4)|f(x)|-K(f(x)\bmod2).
\]
Summing implies $K\le10$, so $|f|\le2$ and $S_2=2L-U$. These bounds then force $K=8$ and $S_2=2D$, using evenness of $K$. A cell of multiplicity two saturates the triangle inequality in $WF$. A character twist and a global sign turn $F$ into an eight-point indicator $b$. Its convolution $c=b*b$ has total 64, origin value eight, and every other positive value is at least two. Hence $\sum c^2\ge176$. Parseval for $c$ gives $256\sum f^4\ge 4D\cdot176$. Since $f^4=7f^2-6|f|$ at these multiplicities, this yields $8L\le15D$. The reverse bound follows from $U=2L-2D\ge7D/4$. The resulting mass $15D/8=2D-D/8$ is on the same staircase. See `dense_odd_rigidity_local` and `dense_flat_rigidity`.

Finally the formal existence proof `gap_attain` uses two signed parity cubes with a common origin and $j$ shared doubling steps. For $k=t+1-j$, the initial difference has mass $2\cdot2^k-2$. Doubling gives mass $2(2^{t+1}-2^j)$ and strength $t$. These witnesses prove the reverse implication for every permitted exponent.

# Sources and scope

Ghorbani, Kamali, Khosrovshahi and Krotov, *On the volumes and affine types of trades*, Electronic Journal of Combinatorics 27 (2020), P1.29, DOI 10.37236/8367. Page 2 identifies the repeated-block question, equation (2) gives the signed-table definition, and Lemma 13 and Proposition 19 describe the classical binary normal forms and their geometry.

Kasami and Tokura, *On the weight structure of Reed–Muller codes*, IEEE Transactions on Information Theory 16 (1970), 752–759, DOI 10.1109/TIT.1970.1054545. The archive's original manuscript uses this theorem. The formal proof establishes its sufficient geometric consequence independently. The published theorem statement and the 2020 application were accessible in this run; the full 1970 article was unavailable from the publisher endpoints tried.

The original manuscript and its computational certificates are preserved in the provenance directory. Its further classifications of affine ranks and multiplicities belong to that manuscript. The checked targets and their compiler outputs are listed in the project README.
