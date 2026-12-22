module

public import Cubes.Bits

@[expose] public section

/-! Exact finite exception counts and endpoints for eight and nine binary cubes.
Formalisation by OpenAI Codex agents directed by Baris Ari (BarisLabs).
-/
namespace Cubes

private def lowBits (bits width : Nat) : Nat := bits &&& ((1 <<< width) - 1)

private theorem testBit_lowBits (bits width n : Nat) :
    (lowBits bits width).testBit n = (bits.testBit n && decide (n < width)) := by
  simp [lowBits, Nat.shiftLeft_eq, Bool.and_comm]

private def missingBits (rounds limit : Nat) : Nat :=
  lowBits (sumBits 7 rounds) limit ^^^ ((1 <<< limit) - 1)

private theorem testBit_missingBits (rounds limit n : Nat) :
    (missingBits rounds limit).testBit n =
      (decide (n < limit) && !(sumBits 7 rounds).testBit n) := by
  simp only [missingBits, Nat.testBit_xor, testBit_lowBits, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases hn : n < limit
  · cases (sumBits 7 rounds).testBit n <;> simp [hn]
  · simp [hn]

/-- Count ones among the lowest `2^k` bits by splitting into halves. -/
private def countBits : Nat → Nat → Nat
  | 0, bits => bits % 2
  | k + 1, bits =>
    if bits = 0 then 0 else
      let width := 2^k
      countBits k (lowBits bits width) + countBits k (bits >>> width)

private theorem countBits_correct (k bits : Nat) :
    countBits k bits = (List.range (2^k)).countP bits.testBit := by
  induction k generalizing bits with
  | zero =>
    have hr := Nat.mod_lt bits (by decide : 0 < 2)
    rcases (show bits % 2 = 0 ∨ bits % 2 = 1 by omega) with h | h <;>
      simp [countBits, h]
  | succ k ih =>
    by_cases h : bits = 0
    · have hz : (List.range (2^(k+1))).countP (Nat.testBit 0) = 0 :=
        List.countP_eq_zero.mpr fun n _ => by simp
      simp [countBits, h, hz]
    · simp only [countBits, ite_eq_right h]
      rw [ih, ih, Nat.pow_succ, Nat.mul_two,
        List.range_add, List.countP_append, List.countP_map]
      congr 1
      · apply List.countP_congr
        intro n hn
        simp [testBit_lowBits, List.mem_range.mp hn]
      · apply List.countP_congr
        intro n _
        simp

/-- List the exceptions below `limit` using the first seven block lengths. -/
def exceptionsBelow (rounds limit : Nat) : List Nat :=
  (List.range limit).filter fun n => !(sumBits 7 rounds).testBit n

/-- The list contains exactly the exceptions below the bound when no larger length fits. -/
theorem mem_exceptionsBelow_iff (rounds limit n : Nat)
    (hlimit : limit ≤ 2^7 * step (2^(7+1))) :
    n ∈ exceptionsBelow rounds limit ↔ n < limit ∧ ¬ Sums rounds n := by
  rw [exceptionsBelow, List.mem_filter, List.mem_range]
  apply and_congr_right
  intro hn
  have h := testBit_sumBits_iff 7 rounds n (Nat.lt_of_lt_of_le hn hlimit)
  cases hb : (sumBits 7 rounds).testBit n <;> simp_all

private theorem length_exceptionsBelow (rounds limit k : Nat) (h : limit ≤ 2^k) :
    (exceptionsBelow rounds limit).length = countBits k (missingBits rounds limit) := by
  have hsplit : 2^k = limit + (2^k - limit) := by omega
  rw [exceptionsBelow, ← List.countP_eq_length_filter, countBits_correct, hsplit,
    List.range_add, List.countP_append, List.countP_map]
  have htail : ((List.range (2^k - limit)).countP
      ((missingBits rounds limit).testBit ∘ (limit + ·))) = 0 := by
    apply List.countP_eq_zero.mpr
    intro n _
    have hn : ¬ limit + n < limit := by omega
    simp [testBit_missingBits, hn]
  rw [htail, Nat.add_zero]
  apply List.countP_congr
  intro n hn
  simp [testBit_missingBits, List.mem_range.mp hn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- There are 26,778 exceptions to eight cubes up to and including 1,076,424. -/
theorem length_exceptionsBelow_eight : (exceptionsBelow 8 1076425).length = 26778 := by
  rw [length_exceptionsBelow 8 1076425 21 (by decide)]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- There are 4,921 exceptions to nine cubes up to and including 1,076,424. -/
theorem length_exceptionsBelow_nine : (exceptionsBelow 9 1076425).length = 4921 := by
  rw [length_exceptionsBelow 9 1076425 21 (by decide)]
  decide

set_option maxHeartbeats 0 in
/-- The endpoint 1,076,424 is itself an eight-cube exception. -/
theorem eight_cubes_last_exception : ¬ Sums 8 1076424 := by
  rw [← testBit_sumBits_iff 7 8 1076424 (by decide)]
  decide

set_option maxHeartbeats 0 in
/-- The endpoint 147,615 is itself a nine-cube exception. -/
theorem nine_cubes_last_exception : ¬ Sums 9 147615 := by
  rw [← testBit_sumBits_iff 7 9 147615 (by decide)]
  decide

set_option maxHeartbeats 0 in
private theorem missingBits_nine_tail : missingBits 9 1076425 >>> 147616 = 0 := by
  decide

/-- Nine cubes suffice from 147,616 up to and including 1,076,424. -/
theorem nine_cubes_above_last_to_finite {n : Nat} (hlo : 147615 < n) (hhi : n < 1076425) :
    Sums 9 n := by
  have hz := congrArg (fun x : Nat => x.testBit (n - 147616)) missingBits_nine_tail
  simp only [Nat.zero_testBit] at hz
  rw [Nat.testBit_shiftRight, show 147616 + (n - 147616) = n by omega,
    testBit_missingBits] at hz
  apply (testBit_sumBits_iff 7 9 n (Nat.lt_trans hhi (by decide))).mp
  simpa [hhi] using hz

end Cubes
