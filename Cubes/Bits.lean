module

public import Cubes.BitDefs

@[expose] public section

/-! Correctness of the finite bitset calculation for binary cube sums.
Formalisation by OpenAI Codex agents directed by Baris Ari (BarisLabs).
-/
namespace Cubes

private theorem testBit_shift_iff (bits shift n : Nat) :
    (bits <<< shift).testBit n = true ↔
      ∃ b, bits.testBit b = true ∧ n = shift + b := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hb⟩
    exact ⟨n - shift, hb, by omega⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨by omega, by simpa using hb⟩

/-- The interval layer offers the first `2^k` nonnegative multiples of `stride`. -/
theorem testBit_intervalBits_iff (bits stride k n : Nat) :
    (intervalBits bits stride k).testBit n = true ↔
      ∃ a b, a < 2^k ∧ bits.testBit b = true ∧ n = a * stride + b := by
  induction k generalizing n with
  | zero => simp [intervalBits]
  | succ k ih =>
    simp only [intervalBits, Nat.testBit_or, Bool.or_eq_true, testBit_shift_iff, ih]
    rw [Nat.pow_succ]
    constructor
    · rintro (⟨a, b, ha, hb, rfl⟩ | ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩)
      · exact ⟨a, b, by omega, hb, rfl⟩
      · exact ⟨2^k + a, b, by omega, hb, by rw [Nat.add_mul, Nat.add_assoc]⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      by_cases h : a < 2^k
      · exact Or.inl ⟨a, b, h, hb, rfl⟩
      · let c := a - 2^k
        have hac : a = 2^k + c := by dsimp [c]; omega
        refine Or.inr ⟨c * stride + b, ⟨c, b, ?_, hb, rfl⟩, ?_⟩
        · omega
        · rw [hac, Nat.add_mul, Nat.add_assoc]

private theorem testBit_block (bits k n : Nat) :
    (intervalBits bits (step (2^(k+1))) k <<< (2^k * step (2^(k+1)))).testBit n = true ↔
      ∃ a b, 2^k ≤ a ∧ a < 2^(k+1) ∧ bits.testBit b = true ∧
        n = a * step (2^(k+1)) + b := by
  simp only [testBit_shift_iff, testBit_intervalBits_iff]
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨2^k + a, b, by omega, ?_, hb, ?_⟩
    · rw [Nat.pow_succ]; omega
    · rw [Nat.add_mul, Nat.add_assoc]
  · rintro ⟨a, b, ha, ha', hb, rfl⟩
    let c := a - 2^k
    have hac : a = 2^k + c := by dsimp [c]; omega
    refine ⟨c * step (2^(k+1)) + b, ⟨c, b, ?_, hb, rfl⟩, ?_⟩
    · rw [Nat.pow_succ] at ha'; omega
    · rw [hac, Nat.add_mul, Nat.add_assoc]

/-- One round adds zero or a binary cube from one of the selected lengths. -/
theorem testBit_cubeShiftBits_iff (bits widthCount n : Nat) :
    (cubeShiftBits bits widthCount).testBit n = true ↔
      bits.testBit n = true ∨ ∃ k a b, k < widthCount ∧ 2^k ≤ a ∧ a < 2^(k+1) ∧
        bits.testBit b = true ∧ n = a * step (2^(k+1)) + b := by
  induction widthCount with
  | zero => simp [cubeShiftBits]
  | succ k ih =>
    simp only [cubeShiftBits, Nat.testBit_or, Bool.or_eq_true, testBit_block, ih]
    constructor
    · rintro ((h | ⟨j, a, b, hj, ha, ha', hb, hn⟩) | ⟨a, b, ha, ha', hb, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, a, b, by omega, ha, ha', hb, hn⟩
      · exact Or.inr ⟨k, a, b, by omega, ha, ha', hb, hn⟩
    · rintro (h | ⟨j, a, b, hj, ha, ha', hb, hn⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_eq_of_le (show j ≤ k by omega) with hj' | rfl
        · exact Or.inl (Or.inr ⟨j, a, b, hj', ha, ha', hb, hn⟩)
        · exact Or.inr ⟨a, b, ha, ha', hb, hn⟩

private theorem width_lt_of_cube_le {widthCount k a n : Nat}
    (hn : n < 2^widthCount * step (2^(widthCount+1))) (ha : 2^k ≤ a)
    (hc : a * step (2^(k+1)) ≤ n) : k < widthCount := by
  apply Nat.lt_of_not_ge
  intro h
  have hp : 2^(widthCount+1) ≤ 2^(k+1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_succ h)
  have hs : step (2^(widthCount+1)) ≤ step (2^(k+1)) :=
    Nat.add_le_add (Nat.add_le_add_left hp 1) (Nat.mul_le_mul hp hp)
  have hmin := Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two h) ha) hs
  omega

/-- Every set bit gives a sum, even above the smallest cube from an omitted length. -/
theorem testBit_sumBits_imp (widthCount rounds n : Nat) :
    (sumBits widthCount rounds).testBit n = true → Sums rounds n := by
  induction rounds generalizing n with
  | zero => exact Nat.testBit_one_eq_true_iff_self_eq_zero.mp
  | succ rounds ih =>
    rw [sumBits, testBit_cubeShiftBits_iff, Sums]
    rintro (h | ⟨k, a, b, _, ha, ha', hb, rfl⟩)
    · exact Or.inl (ih n h)
    · exact Or.inr ⟨a * step (2^(k+1)), b, ⟨k, a, ha, ha', rfl⟩, ih b hb, rfl⟩

/-- Below the first omitted cube the bitset recognises all sums of at most `rounds` cubes. -/
theorem testBit_sumBits_iff (widthCount rounds n : Nat)
    (hn : n < 2^widthCount * step (2^(widthCount+1))) :
    (sumBits widthCount rounds).testBit n = true ↔ Sums rounds n := by
  refine ⟨testBit_sumBits_imp widthCount rounds n, ?_⟩
  induction rounds generalizing n with
  | zero => exact Nat.testBit_one_eq_true_iff_self_eq_zero.mpr
  | succ rounds ih =>
    rw [sumBits, testBit_cubeShiftBits_iff, Sums]
    rintro (h | ⟨_, b, ⟨k, a, ha, ha', rfl⟩, hb, rfl⟩)
    · exact Or.inl (ih n hn h)
    · exact Or.inr ⟨k, a, b, width_lt_of_cube_le hn ha (Nat.le_add_right _ _), ha, ha',
        ih b (by omega) hb, rfl⟩

end Cubes
