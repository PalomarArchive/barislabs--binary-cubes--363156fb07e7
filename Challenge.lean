module

public import Init

/-!
# Exact exceptions for sums of binary cubes

A positive binary cube is the value of a binary block beginning with 1
concatenated three times. For example, the block `10` gives `101010`, or 42.
Summands may repeat. Allowing zero as a summand gives the same representations
under an upper bound on the number of terms, since zero terms can be omitted.

Exactly 26,778 natural numbers fail to be sums of at most eight binary cubes.
The greatest is 1,076,424. For at most nine cubes the corresponding numbers
are 4,921 and 147,615, as predicted by Kane, Sanna and Shallit in Conjecture 5.1
of *Waring's Theorem for Binary Powers*. Each assertion includes all natural
numbers, so every number greater than the stated maximum is representable.
-/

@[expose] public section

namespace Cubes

/-- The multiplier that places copies of a block at offsets 0, 1 and 2 blocks. -/
def step (x : Nat) := 1 + x + x*x

/-- A positive block of length `k+1` repeated three times. -/
def Cube (n : Nat) : Prop :=
  ∃ k a : Nat, 2^k ≤ a ∧ a < 2^(k+1) ∧ n = a * step (2^(k+1))

/-- Representation by at most the given number of positive cubes. -/
def Sums : Nat → Nat → Prop
  | 0, n => n = 0
  | k+1, n => Sums k n ∨ ∃ a b, Cube a ∧ Sums k b ∧ n = a+b

/-- A duplicate-free list of precisely the exceptions, with its length and greatest member. -/
def Exact (k size last : Nat) : Prop :=
  ∃ E : List Nat, E.Nodup ∧ E.length = size ∧
    (∀ n, n ∈ E ↔ ¬ Sums k n) ∧ last ∈ E ∧ ∀ n ∈ E, n ≤ last

/-- Exactly 26,778 naturals need more than eight binary cubes. The last is 1,076,424. -/
theorem eight : Exact 8 26778 1076424 := by
  sorry

/-- Exactly 4,921 naturals need more than nine binary cubes. The last is 147,615. -/
theorem nine : Exact 9 4921 147615 := by
  sorry

end Cubes
