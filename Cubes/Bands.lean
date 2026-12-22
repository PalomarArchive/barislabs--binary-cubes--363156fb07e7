module

public import Cubes.Bits
public import Cubes.Join

@[expose] public section

/-!
Finite bands below the moment-cover cutoff. A full interval of bits stays full
when translated by overlapping multiples of a block's stride. The certificate
checks the initial interval, and `block_sums` accounts for all the translations.
-/

namespace Cubes

/-- The mask tests whether every bit in `[lo, hi)` is one. -/
private abbrev full (bits lo hi : Nat) : Prop :=
  let mask := (1 <<< (hi - lo)) - 1
  ((bits >>> lo) &&& mask) = mask

/-- Every position inside a certified interval is set. -/
private theorem bit_of_full {bits lo hi n : Nat}
    (h : full bits lo hi) (hl : lo ≤ n) (hu : n < hi) : bits.testBit n = true := by
  unfold full at h
  have hb := congrArg (fun b : Nat => b.testBit (n - lo)) h
  have hn : n - lo < hi - lo := by omega
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true,
    show lo + (n - lo) = n by omega] using hb

/-- Copies of an interval translated by one stride meet when its width is at least the stride. -/
private theorem translate_band {n lo hi stride count : Nat}
    (hp : 0 < stride) (hw : lo + stride ≤ hi) (hl : lo ≤ n)
    (hu : n < hi + count*stride) :
    ∃ z q : Nat, lo ≤ z ∧ z < hi ∧ q ≤ count ∧ n = z + q*stride := by
  let q := (n - lo) / stride
  by_cases hq : q ≤ count
  · have hrem := Nat.mod_lt (n - lo) hp
    have hdiv : (n - lo) % stride + q*stride = n - lo := by
      rw [Nat.mul_comm q]
      exact Nat.mod_add_div (n - lo) stride
    exact ⟨lo + (n - lo) % stride, q, by omega, by omega, hq, by omega⟩
  · have hle : count*stride ≤ q*stride := Nat.mul_le_mul_right _ (by omega)
    have hdiv : q*stride ≤ n - lo := Nat.div_mul_le_self ..
    exact ⟨n - count*stride, count, by omega, by omega, Nat.le_refl _, by omega⟩

/-- Turn an interval of widened bits into sums using `r` blocks of one additional length. -/
private theorem band {bits k r rounds e lo hi n : Nat}
    (hbits : ∀ b, bits.testBit b = true → Sums rounds b)
    (hfull : full (intervalBits bits (step (2^(k+1))) e) lo hi)
    (hw : lo + step (2^(k+1)) ≤ hi) (he : 2^e - 1 ≤ r * (2^k - 1))
    (hl : r * 2^k * step (2^(k+1)) + lo ≤ n)
    (hu : n < r * 2^k * step (2^(k+1)) + hi +
      (r * (2^k - 1) - (2^e - 1)) * step (2^(k+1))) : Sums (r + rounds) n := by
  let p := step (2^(k+1))
  let base := r * 2^k * p
  let extra := r * (2^k - 1) - (2^e - 1)
  change base + lo ≤ n at hl
  change n < base + hi + extra*p at hu
  have hp : 0 < p :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _))
  obtain ⟨z, q, hzlo, hzhi, hq, hn⟩ :=
    translate_band (n := n - base) (count := extra) hp hw (by omega) (by omega)
  obtain ⟨a, b, ha, hb, hz⟩ :=
    (testBit_intervalBits_iff bits p e z).mp (bit_of_full hfull hzlo hzhi)
  have hmax : r * 2^k + q + a ≤ r * (2^(k+1) - 1) := by
    have hpow : 0 < 2^k := Nat.two_pow_pos _
    have hwidth : 2^(k+1) - 1 = 2^k + (2^k - 1) := by
      rw [Nat.pow_succ]
      omega
    rw [hwidth, Nat.mul_add]
    dsimp only [extra] at hq
    omega
  have hgroup := block_sums (k := k) (r := r) (by omega) hmax
  have htotal : n = (r * 2^k + q + a)*p + b := by
    rw [Nat.add_mul, Nat.add_mul]
    dsimp only [base] at hl hn
    omega
  rw [htotal]
  exact sums_add hgroup (hbits b hb)

/-- For four cubes at scale 512, the base may also use one cube at scale 256. -/
private def mixedBase : Nat :=
  sumBits 7 4 ||| ((intervalBits (sumBits 7 3) (step 256) 5) <<< (128 * step 256))

/-- Every set bit of the mixed base has a four-cube representation. -/
private theorem mixedBase_sound (n : Nat) (hn : mixedBase.testBit n = true) : Sums 4 n := by
  rw [mixedBase, Nat.testBit_or, Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact testBit_sumBits_imp 7 4 n hn
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hshift, hbit⟩ := hn
  obtain ⟨a, b, ha, hb, he⟩ := (testBit_intervalBits_iff (sumBits 7 3) (step 256) 5 _).mp hbit
  have hs : Sums 1 ((128 + a) * step 256) := block_sums (k := 7) (r := 1)
    (by change 128 ≤ 128 + a; omega) (by change 128 + a ≤ 255; omega)
  have htotal : n = (128 + a) * step 256 + b := by
    rw [Nat.add_mul]
    omega
  rw [htotal]
  exact sums_add hs (testBit_sumBits_imp 7 3 b hb)

/-- Eight cubes suffice between the finite exception count and the moment-cover cutoff. -/
theorem middle (n : Nat) (hl : 1076425 ≤ n) (hu : n < 2496 * 64^3) : Sums 8 n := by
  by_cases h₁ : n < 8594498
  · have h : full (sumBits 7 8) 1076425 8594498 := by decide +kernel
    exact testBit_sumBits_imp 7 8 n (bit_of_full h hl h₁)
  by_cases h₂ : n < 23493914
  · exact band (k := 7) (r := 1) (e := 3) (lo := 152393) (hi := 7177250)
      (testBit_sumBits_imp 7 7) (by decide +kernel) (by decide) (by decide)
      (by change 8573897 ≤ n; omega) h₂
  by_cases h₃ : n < 38173978
  · exact band (k := 7) (r := 2) (e := 3) (lo := 1232840) (hi := 5080099)
      (testBit_sumBits_imp 7 6) (by decide +kernel) (by decide) (by decide)
      (by change 18075848 ≤ n; omega) h₃
  by_cases h₄ : n < 69159520
  · exact band (k := 7) (r := 4) (e := 5) (lo := 1880480) (hi := 4090243)
      (testBit_sumBits_imp 7 4) (by decide +kernel) (by decide) (by decide)
      (by change 35566496 ≤ n; omega) h₄
  by_cases h₅ : n < 140793418
  · exact band (k := 8) (r := 1) (e := 2) (lo := 160469) (hi := 7363662)
      (testBit_sumBits_imp 7 7) (by decide +kernel) (by decide) (by decide)
      (by change 67400661 ≤ n; omega) h₅
  by_cases h₆ : n < 272913994
  · exact band (k := 8) (r := 2) (e := 2) (lo := 1232756) (hi := 5266511)
      (testBit_sumBits_imp 7 6) (by decide +kernel) (by decide) (by decide)
      (by change 135713140 ≤ n; omega) h₆
  by_cases h₇ : n < 405034570
  · exact band (k := 8) (r := 3) (e := 2) (lo := 1485270) (hi := 3169360)
      (testBit_sumBits_imp 7 5) (by decide +kernel) (by decide) (by decide)
      (by change 203205846 ≤ n; omega) h₇
  by_cases h₈ : n < 547222833
  · exact band (k := 8) (r := 4) (e := 5) (lo := 12124735) (hi := 18494292)
      mixedBase_sound (by decide +kernel) (by decide) (by decide)
      (by change 281085503 ≤ n; omega) h₈
  exact band (k := 9) (r := 1) (e := 1) (lo := 1198291) (hi := 7546948)
    (testBit_sumBits_imp 7 7) (by decide +kernel) (by decide) (by decide)
    (by change 538594003 ≤ n; omega) (by change n < 1080239170; omega)

end Cubes
