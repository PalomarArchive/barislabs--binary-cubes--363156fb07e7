module

public import Std

@[expose] public section

/-! Binary cubes, following Kane, Sanna and Shallit, Conjecture 5.1.
Formalisation by OpenAI Codex agents directed by Baris Ari (BarisLabs).
The zero word is represented by skipping a summand.
-/
namespace Cubes

def step (x : Nat) := 1 + x + x*x

/-- A positive block of length `k+1` repeated three times. -/
def Cube (n : Nat) : Prop :=
  ∃ k a : Nat, 2^k ≤ a ∧ a < 2^(k+1) ∧ n = a * step (2^(k+1))

/-- Representation by at most the given number of positive cubes. -/
def Sums : Nat → Nat → Prop
  | 0, n => n = 0
  | k+1, n => Sums k n ∨ ∃ a b, Cube a ∧ Sums k b ∧ n = a+b

end Cubes
