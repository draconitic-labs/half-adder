# Fourteen gates for Toffoli

On three wires with arbitrary single-qubit gates and controlled-NOTs, the Toffoli permutation has minimum **total cost 14**, allowing an overall phase. The calculation uses both the Bell support test from the [half-adder proof](paper.pdf) and a set of linear equations obtained by removing the first and last single-qubit gates.

[The seven-site construction](seven.pdf) gives the minimum number of one-qubit gates when controlled-NOTs are free. The exclusion here also proves that circuit cannot attain the minimum CNOT count at the same time.

## Reducing the search to one case

Write $T$ for the permutation swapping $3$ and $7$ in the numbering $a+2b+4c$. Append a second controlled-NOT from $a$ to $b$ to the end of the half-adder circuit in Section 1. It undoes the sum and leaves $T$ in fourteen gates.

[Shende and Markov](https://arxiv.org/abs/0803.2316) proved that Toffoli requires at least six controlled-NOTs. The first search in [verify.cpp](verify.cpp) excludes all circuits using at most six one-qubit gates and any number of controlled-NOTs. Indeed the target family in that search contains every $L T'$ with $L$ invertible binary linear and $T'$ a transposition of two nonzero points.

A circuit of size at most thirteen must therefore have exactly six controlled-NOTs and seven one-qubit gates. As in the half-adder proof, the six ordered wire pairs give $6^6$ possibilities. There are fifteen slots for the seven sites. Sites on the same wire between successive incident controlled-NOTs can be merged. Identities fill unused slots as needed.

Move the linear gates to the output end. If their accumulated map at a slot on wire $j$ is $A$, that slot has frame $(v,w)=(A^{-1}e_j,A^T e_j)$. With $L$ the final linear map, we seek a word of seven such sites realizing $Q=L^{-1}T$ up to phase.

Applying the Bell support condition (1) of the paper to all $6^6\binom{15}7=300{,}231{,}360$ words leaves 172 candidates.

## The two end sites

Index a local Bell label by $2x+z\in\{0,1,2,3\}$. Put $s(0)=s(3)=0$ and $s(1)=s(2)=1$. Let $D$ be diagonal with entries $i^{s(j)}$, where $i^2=-1$.

By the transition table in Section 2, a normalized doubled local gate has matrix $D R D^*$ in this basis, with outputs indexing the rows. Here $R$ is real orthogonal, since the Bell vectors have equal norm, the matrix is unitary, and conjugation by $D$ makes it real. It fixes index 3. Thus an admissible local index set for a row or column at $j$ is

$$
C(j)=
\begin{cases}
\{0,1,2\} & j\ne3,\\
\{3\} & j=3.
\end{cases}
$$

For a site with frame $(v,w)$ the local index of the global label $h=(x,z)$ is $a=2(x\cdot w)+(z\cdot v)$. Write $h[p]$ for the label obtained by changing just this index to $p$. Its first coordinate changes by $v$ if the high bit changes, and its second by $w$ if the low bit changes. All choices of the other two local labels use the same matrix $R$. This follows by conjugating with the permutation of Bell labels determined by $A$.

Write $G_1,\ldots,G_7$ in time order for the doubled sites, $M$ for the matrix of $Q\otimes Q$ in the Bell basis and $B=G_6\cdots G_2$. All matrices are unitary. Hence

$$
B=G_7^*\,\lambda^2 M\,G_1^*,\qquad \lambda^8=-1.
$$

Fix a global input $h$ of $B$ and a global output $k$. Let $a$ be the local index of $h$ for site 1, and $b$ the local index of $k$ for site 7. The replacements $h[p]$ and $k[q]$ refer to those respective sites. Matrix multiplication gives

$$
B_{k,h}
=\lambda^2 \sum_{p\in C(a),\ q\in C(b)}
 i^{s(p)-s(a)+s(b)-s(q)} M_{k[q],h[p]}\, Z_{p,q},
\qquad
Z_{p,q}=R^{(1)}_{a,p}\,R^{(7)}_{q,b}.
$$

For each fixed pair $a,b$, the unknown array $Z$ is the same for all $h,k$ with these local indices. It is **nonzero** because it is the outer product of a unit row and a unit column restricted to sets containing their supports.

## Rank obstruction

Run the two-set transition rule on just the five sites of $B$. If output $k$ cannot receive a real component from input $h$, the real part of the formula for $B_{k,h}$ vanishes. The imaginary part gives a separate equation whenever that component cannot arrive.

The factor $\lambda^2$ is a nonzero real multiple of either $1+i$ or $1-i$. Test the two choices separately. Multiplying $M$ by eight clears its denominator. We obtain integer homogeneous linear equations in $|C(a)||C(b)|$ unknowns, at most nine. For each choice of sign, full column rank for even one pair $a,b$ contradicts the nonzero outer product. The checker computes rank modulo 65,521, with a compile-time primality check. A nonzero maximal minor there is a nonzero integer minor.

There may be several choices of end sites. Two sites with frames $(v,w),(v',w')$ commute if $w\cdot v'=w'\cdot v=0$. Each acts in the span of the identity, the bit translation by its vector $v$, the sign $(-1)^{w\cdot u}$ on basis state $u$, and their product. The two cross conditions make all generators from different sites commute. A site commuting with all its predecessors can be taken first, and one commuting with all its successors can be taken last, provided these sites are distinct. A contradiction for one such ordering excludes the word.

For all 172 candidates the rank obstruction excludes both signs. This completes the lower bound by finite computation.

## Free NOTs

An arbitrary number of NOTs can be moved to the end. Commuting a translation past a linear map updates the translation vector. Past a one-qubit gate we can conjugate that gate by $X$ on the affected wire. Thus after collecting the CNOTs we can allow a translation of any target output.

A nonidentity translation on three wires is four disjoint swaps. The target stays odd. Conjugation by a translation $r$ multiplies each real Pauli $X^x Z^z$ by $(-1)^{r\cdot z}$. In particular the supports in both checkers are unchanged. For each of the 172 words that pass the support test, the second checker now runs the linear test at all eight possible output translations. All fail.

## Reproduction

Run both checkers, including the unrestricted six-site test.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
c++ -O3 -std=c++20 toffoli.cpp -o toffoli
./toffoli
~~~

The [second checker](toffoli.cpp) tests the fourteen-gate construction and the [two seven-site circuits](seven.pdf) as positive controls. Its final line is

~~~text
Six CNOTs, seven sites: 300231360 words, 172 support candidates, 0 survivors
~~~

The two exhaustive calculations are external to Lean.
