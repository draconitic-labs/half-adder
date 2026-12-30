# Thirteen gates for the reversible half-adder

The minimum total gate count is **13** for the three-wire map

$$
(c,b,a)\longmapsto(c\oplus ab,\ b\oplus a,\ a).
$$

The gate library consists of arbitrary one-qubit unitaries and controlled-NOTs, each costing one. There are no extra wires. The result allows an overall phase.

[Read the four-page proof and circuit](paper.pdf) · [LaTeX source](paper.tex) · [Integer checker](verify.cpp) · [Bell transitions](bell.hpp)

This is [Andreas Klappenecker’s Challenge Problem 2](https://people.engr.tamu.edu/andreas-klappenecker/689/cp2.pdf). [Shende and Markov, Corollary 23](https://arxiv.org/abs/0803.2316) prove that the controlled-NOT count is at least five. Their construction gives the upper bound after combining adjacent gates on the carry wire.

## Seven one-qubit gates for Toffoli

The minimum number of one-qubit gates for Toffoli is **7**, even if NOTs and CNOTs are free. No circuit minimizes both the one-qubit and CNOT counts simultaneously. This answers the two questions in [Shende and Markov, Section 7](https://arxiv.org/abs/0803.2316) in the three-wire model. [Song and Klappenecker](https://arxiv.org/abs/quant-ph/0312225) recorded the conjecture that Toffoli needs at least six CNOTs and eight one-qubit gates. Seven one-qubit gates are enough if seven CNOTs are allowed.

| Map | Fewest CNOTs | Fewest one-qubit gates | Minimum total |
| --- | --- | --- | --- |
| Reversible half-adder | 5 CNOTs and 8 singles | 6 CNOTs and 7 singles | 13 |
| Toffoli | 6 CNOTs and 8 singles | 7 CNOTs and 7 singles | 14 |

[New circuits and direct proof](seven.pdf) · [Source](seven.tex) · [Lean verification](HalfAdder/Seven.lean) · [Toffoli lower bound](Toffoli.md)

The two circuits with seven singles are related by inversion, exchanging the control names and deleting the last CNOT. Each single-qubit gate is a phase or a product of a phase and a Hadamard.

## How the lower bound works

Normalize every one-qubit gate to determinant one. The half-adder is an odd permutation, so the normalized circuit differs from that permutation by a scalar whose eighth power is $-1$. In two copies of the circuit the scalar is squared. In a real basis every nonzero target entry must then have both real and imaginary parts.

In the Bell basis, one-qubit gates on the two copies can only send these parts to certain labels. This gives a finite test covering all possible gate parameters. A circuit of size at most twelve must occur in one of the following searches.

| Case | Words checked | Survivors |
| --- | ---: | ---: |
| At most six one-qubit gates with any number of controlled-NOTs | 17,210,368 | 0 |
| Five controlled-NOTs and at most seven one-qubit gates | 13,343,616 | 0 |

The first search moves the controlled-NOTs to the output, then tests all six-site words up to a linear coordinate change on the first site. Each word is tested against a family of 3,528 possible targets. The second uses the original coordinates, including all orders and orientations of the five controlled-NOTs. Identities can fill unused sites in either case.

## Reproduce the computation

Use a C++20 compiler and the standard library. Keep `bell.hpp` beside the sources. The [original standalone half-adder checker](https://github.com/draconitic-labs/half-adder/blob/3d91be50e11e42710938acb26f87ce1cf16b629c/verify.cpp) is also available.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic verify.cpp -o verify
./verify
```

Expected output

```text
The 13-gate circuit passes the necessary test.
At most six single-qubit gates: 17210368 words, 0 survivors
Five CNOTs and seven single-qubit gates: 13343616 words, 0 survivors
```

The checker builds the Bell transitions and the required target supports from scratch. It uses no floating-point operations or external input files. The phase identity in Section 1 of the proof verifies the 13-gate construction independently.

To typeset the proof, run `pdflatex paper.tex` and `pdflatex seven.tex` twice each with the Latin Modern fonts and TikZ installed.

The [Toffoli proof](Toffoli.md) uses the six-site exclusion above, followed by one more calculation.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic toffoli.cpp -o toffoli
./toffoli
```

It checks the 14-gate construction and the two seven-site circuits, then enumerates 300,231,360 words. Only 172 pass the support test. All 172 fail the linear equations for each of the eight possible final bit translations.

## Lean verification

[The Lean modules](HalfAdder.lean) check four parts of the argument.

- [Circuit.lean](HalfAdder/Circuit.lean) verifies the phase identity and the action on the carry wire for all eight basis inputs.
- [Seven.lean](HalfAdder/Seven.lean) checks both seven-site circuits on arbitrary complex amplitudes, with the six Hadamard normalization factors combined into one division by eight.
- [Local.lean](HalfAdder/Local.lean) verifies the SU(2) row formula and the real and imaginary transitions on a pair of wires.
- [Support.lean](HalfAdder/Support.lean) proves the propagation rule and the need for both tags given the global phase constraint.

Run with Lean 4.36.0 and the pinned Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The reduction from arbitrary three-wire circuits, the gate-count argument and the linear equations are on paper. The two finite searches run in C++. The Lean project covers the results listed above.
