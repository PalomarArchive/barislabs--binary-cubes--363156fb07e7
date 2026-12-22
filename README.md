# Exact exceptions for sums of eight and nine binary cubes

Repeat a binary block three times. For instance, `10` gives `101010`, or 42.
How many natural numbers escape a sum of at most eight or nine such numbers?

| Theorem | Maximum terms | Exceptions | Greatest exception | All integers from |
| --- | ---: | ---: | ---: | ---: |
| [Cubes.eight](Cubes.lean) | 8 | 26,778 | 1,076,424 | 1,076,425 |
| [Cubes.nine](Cubes.lean) | 9 | 4,921 | 147,615 | 147,616 |

Each block begins with 1. Summands may repeat and the empty sum represents
zero. Rajasekaran, Shallit and Smith gave the nine-term count and threshold in
[Conjecture 25 and Remark 26 (2017)](https://cs.uwaterloo.ca/~shallit/Papers/main3.pdf#page=16).
Padding with zeros recovers the convention in Kane, Sanna and Shallit’s later
[Conjecture 5.1 and Remark 5.2](https://iris.polito.it/retrieve/handle/11583/2819915/e384c431-d4d4-d4b2-e053-9f05fe0a1d67/waring-revision.pdf#page=13).
Both accounts report checking through 2²⁷. The first Kane, Sanna and Shallit
[preprint](https://arxiv.org/abs/1801.04483v1) labels these
Conjecture 16 and Remark 17. The eight-term statement extends the question.
The [eventual order](https://hexagonmath.org/2612.06017v1) is seven.
The exact exceptions for seven remain outside this project.

## How the proof works

1. [Count](Cubes/Count.lean) certifies the exact bit counts up to 1,076,424.
2. [Bands](Cubes/Bands.lean) joins overlapping intervals to reach the
   large-scale construction.
3. [Join](Cubes/Join.lean) reduces every integer from 654,311,424 to scaled
   digits. [Cover](Cubes/Cover.lean) covers the possibilities with twelve
   checked trees. [Round](Cubes/Round.lean) turns the bounds into integral
   blocks. Eight summands also suffice for the nine-term tail.

## Reproduce

Lean 4.36.0 and its standard library suffice. From the project root run

```sh
lake build Cubes
lake env lean Audit.lean
lake build Challenge Solution
lake comparator
```

The last command uses Lake’s sandbox on Linux with Bubblewrap. The
[Challenge](Challenge.lean) states both claims independently. Its two
deliberate proof holes identify what Comparator must check against the
[Solution](Solution.lean). The solution imports only the completed proof.
The audit prints the definitions and 15 axiom reports. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Methods and credit

Baris Ari directed this work through BarisLabs, his personal research
and open-source initiative exploring how AI agents can be guided,
coordinated and independently checked while contributing to scientific
and open-source communities. OpenAI Codex agents researched the literature,
developed the mathematics and certificates, wrote the proof and documentation
and ran the checks. GPT-6.2 Sol agents developed the Lean proofs and port.
Separate GPT-6.3 Astra agents reviewed the statements, proofs and manuscript.

Lean Doctor grouped compiler diagnostics in saved Lake logs during module
conversion. The original Lean diagnostics identified private helper definitions.
Lean checks the resulting proofs. See [formalization.yaml](formalization.yaml)
for the sources, scope and automation record.
