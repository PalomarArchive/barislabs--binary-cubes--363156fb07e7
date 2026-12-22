module

public import Cubes.Model

@[expose] public section

/-!
For a fixed block length, fill the interval by choosing the largest next block that
leaves enough for the others. For large `N`, choose a power-of-two scale, split `N`
into base-scale digits, and evaluate the covered moments to recover `N`.
-/
namespace Cubes

/-- Combine two independent representations by binary cubes. -/
theorem sums_add {r s a b : Nat} (ha : Sums r a) (hb : Sums s b) :
    Sums (r + s) (a + b) := by
  induction r generalizing a with
  | zero =>
    have ha0 : a = 0 := ha
    simpa [ha0] using hb
  | succ r ih =>
    rw [Nat.succ_add, Sums]
    rcases ha with ha | ⟨c, d, hc, hd, rfl⟩
    · exact Or.inl (ih ha)
    · exact Or.inr ⟨c, d + b, hc, ih hd, Nat.add_assoc ..⟩

/-- Allowing additional summands preserves every representation. -/
theorem sums_mono {r s n : Nat} (h : r ≤ s) (hn : Sums r n) : Sums s n := by
  induction s with
  | zero => simpa [Nat.eq_zero_of_le_zero h] using hn
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact hn
    · exact Or.inl (ih (Nat.le_of_lt_succ hlt))

/-- A sum of `r` blocks of the same length fills its entire integer interval. -/
theorem block_sums {k r y : Nat}
    (hlo : r * 2^k ≤ y) (hhi : y ≤ r * (2^(k+1) - 1)) :
    Sums r (y * step (2^(k+1))) := by
  induction r generalizing y with
  | zero =>
    have hy : y = 0 := by simpa using hhi
    simp [Sums, hy]
  | succ r ih =>
    let lo := 2^k
    let hi := 2^(k+1) - 1
    have hPow : 2^(k+1) = lo * 2 := Nat.pow_succ 2 k
    have hends : lo ≤ hi := by
      have hpos : 0 < lo := Nat.two_pow_pos k
      dsimp [hi]
      omega
    have hLower : r * lo + lo ≤ y := by
      simpa [lo, Nat.succ_mul] using hlo
    have hUpper : y ≤ r * hi + hi := by
      simpa [hi, Nat.succ_mul] using hhi
    let a := min hi (y - r * lo)
    have haLo : lo ≤ a := Nat.le_min.mpr ⟨hends, by omega⟩
    have haHi : a ≤ hi := Nat.min_le_left ..
    have hHiLt : hi < 2^(k+1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have haY : a ≤ y := Nat.le_trans (Nat.min_le_right ..) (Nat.sub_le ..)
    have hrestLo : r * lo ≤ y - a := by
      have hle : a ≤ y - r * lo := Nat.min_le_right ..
      omega
    have hrestHi : y - a ≤ r * hi := by
      have hmul := Nat.mul_le_mul_left r hends
      dsimp [a]
      rw [Nat.min_def]
      split <;> omega
    have hy : y = a + (y - a) := by omega
    exact Or.inr ⟨a * step (2^(k+1)), (y - a) * step (2^(k+1)),
      ⟨k, a, haLo, Nat.lt_of_le_of_lt haHi hHiLt, rfl⟩, ih hrestLo hrestHi,
      by rw [← Nat.add_mul, ← hy]⟩

/-- Select a band by scaling its left endpoint by successive powers of eight. -/
private theorem select_band (w n : Nat) (hw : 0 < w) (hn : w ≤ n) :
    ∃ k, w * (2^k)^3 ≤ n ∧ n < 8 * (w * (2^k)^3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : n < 8 * w
    · exact ⟨0, by simpa using hn, by simpa using hsmall⟩
    obtain ⟨k, hlo, hhi⟩ := ih (n / 8) (by omega) (by omega)
    have hscale : w * (2^(k+1))^3 = 8 * (w * (2^k)^3) := by
      rw [Nat.pow_succ 2 k, Nat.mul_pow]
      change w * ((2^k)^3 * 8) = 8 * (w * (2^k)^3)
      ac_rfl
    refine ⟨k + 1, ?_, ?_⟩ <;> rw [hscale] <;> omega

/-- Choose the scale `X ≥ 64` whose band contains `N`. -/
private theorem select_scale {n : Nat} (hn : 2496 * 64^3 ≤ n) :
    ∃ k, 2496 * (2^(k+6))^3 ≤ n ∧ n < 19968 * (2^(k+6))^3 := by
  obtain ⟨k, hlo, hhi⟩ := select_band (2496 * 64^3) n (by decide) hn
  have he : 2496 * (2^(k+6))^3 = (2496 * 64^3) * (2^k)^3 := by
    rw [Nat.pow_add, Nat.mul_pow]
    change 2496 * ((2^k)^3 * 64^3) = (2496 * 64^3) * (2^k)^3
    ac_rfl
  refine ⟨k, he ▸ hlo, ?_⟩
  have he' : 19968 * (2^(k+6))^3 = 8 * (2496 * (2^(k+6))^3) := by
    rw [← Nat.mul_assoc]
  rwa [he', he]

/-- Powers of two are nonzero modulo three. -/
private theorem pow_mod_three (k : Nat) : ((2^k : Nat) : Int) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Int.natCast_mul, Int.mul_emod]
    have hlo := Int.emod_nonneg ((2^k : Nat) : Int) (by decide : (3 : Int) ≠ 0)
    have hhi := Int.emod_lt_of_pos ((2^k : Nat) : Int) (by decide : (0 : Int) < 3)
    change (((2^k : Nat) : Int) % 3 * 2) % 3 ≠ 0
    omega

/-- The integer value contributed by a group of equal-length blocks. -/
private def value (x d y : Int) : Int := y * (1 + d*x + (d*x)*(d*x))

/-- Interpret a group's signed interval constraints as a binary cube sum. -/
private theorem sums_of_group {k : Nat} {x d r y : Int}
    (hscale : d*x = ((2^(k+1) : Nat) : Int)) (h : Group x d r y) :
    ∃ n : Nat, Sums r.toNat n ∧ (n : Int) = value x d y := by
  rcases h with ⟨hr, hlo, hhi⟩
  rw [Int.mul_assoc, hscale] at hlo
  rw [hscale] at hhi
  have hy : 0 ≤ y := by
    have hnonneg := Int.mul_nonneg hr (Int.natCast_nonneg (2^(k+1)))
    omega
  have hloNat : r.toNat * 2^k ≤ y.toNat := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hy]
    rw [Nat.pow_succ, Int.natCast_mul, ← Int.mul_assoc] at hlo
    change r * ((2^k : Nat) : Int) * 2 ≤ 2*y at hlo
    rw [Int.mul_comm _ (2 : Int)] at hlo
    omega
  have hhiNat : y.toNat ≤ r.toNat * (2^(k+1) - 1) := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.natCast_sub (Nat.two_pow_pos _),
      Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hy]
    exact hhi
  refine ⟨y.toNat * step (2^(k+1)), block_sums hloNat hhiNat, ?_⟩
  simp [value, hscale, step, Int.toNat_of_nonneg hy]

/-- Evaluate the three moments at a power of two to recover the represented integer. -/
private theorem sums_of_moments {k n : Nat} {A B C : Int}
    (h : Moments ((2^(k+1) : Nat) : Int) A B C)
    (hn : (n : Int) = A + ((2^(k+1) : Nat) : Int) * B + ((2^(k+1) : Nat) : Int)^2 * C) :
    Sums 8 n := by
  let x : Int := ((2^(k+1) : Nat) : Int)
  change (n : Int) = A + x*B + x^2*C at hn
  obtain ⟨r1, r2, r4, r8, r16, r32, y1, y2, y4, y8, y16, y32,
    hr, h1, h2, h4, h8, h16, h32, hA, hB, hC⟩ := h
  have hs (j : Nat) : ((2^j : Nat) : Int) * x = ((2^(j+k+1) : Nat) : Int) := by
    dsimp only [x]
    rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_assoc j k 1]
  obtain ⟨n1, hn1, he1⟩ := sums_of_group (hs 0) h1
  obtain ⟨n2, hn2, he2⟩ := sums_of_group (hs 1) h2
  obtain ⟨n4, hn4, he4⟩ := sums_of_group (hs 2) h4
  obtain ⟨n8, hn8, he8⟩ := sums_of_group (hs 3) h8
  obtain ⟨n16, hn16, he16⟩ := sums_of_group (hs 4) h16
  obtain ⟨n32, hn32, he32⟩ := sums_of_group (hs 5) h32
  have hbudget : r1.toNat + r2.toNat + r4.toNat + r8.toNat + r16.toNat + r32.toNat ≤ 8 := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add, Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg h2.1,
      Int.toNat_of_nonneg h4.1, Int.toNat_of_nonneg h8.1,
      Int.toNat_of_nonneg h16.1, Int.toNat_of_nonneg h32.1]
    exact hr
  have htotal : n1 + n2 + n4 + n8 + n16 + n32 = n := by
    apply Int.natCast_inj.mp
    simp only [Int.natCast_add, he1, he2, he4, he8, he16, he32, hn, ← hA, ← hB, ← hC, value]
    grind
  rw [← htotal]
  exact sums_mono hbudget
    (sums_add (sums_add (sums_add (sums_add (sums_add hn1 hn2) hn4) hn8) hn16) hn32)

/-- The moment cover implies representation by at most eight binary cubes above its cutoff. -/
theorem eventual (hc : Cover) (N : Nat) (hn : 2496 * 64^3 ≤ N) : Sums 8 N := by
  obtain ⟨k, hNlo, hNhi⟩ := select_scale hn
  let x := 2^(k+6)
  let l := N % x
  let m := (N / x) % x
  let h := N / x / x
  have hx : 0 < x := Nat.two_pow_pos _
  have hx64 : 64 ≤ x := by
    change 64 ≤ 2^(k+6)
    rw [Nat.pow_add]
    have hk := Nat.two_pow_pos k
    omega
  have hEven : (x : Int) % 2 = 0 := by
    change ((2^((k+5)+1) : Nat) : Int) % 2 = 0
    rw [Nat.pow_succ, Int.natCast_mul, Int.mul_emod]
    change (((2^(k+5) : Nat) : Int) % 2 * 0) % 2 = 0
    simp
  have hN : N = l + x*m + x*x*h := calc
    N = l + x*(N/x) := (Nat.mod_add_div N x).symm
    _ = l + x*(m+x*h) := congrArg (fun q => l + x*q) (Nat.mod_add_div (N/x) x).symm
    _ = l + x*m + x*x*h := by simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hlo : 2496*x ≤ h := by
    rw [Nat.le_div_iff_mul_le hx, Nat.le_div_iff_mul_le hx]
    simpa [x, Nat.pow_succ, Nat.mul_assoc] using hNlo
  have hhi : h < 19968*x := by
    rw [Nat.div_lt_iff_lt_mul hx, Nat.div_lt_iff_lt_mul hx]
    simpa [x, Nat.pow_succ, Nat.mul_assoc] using hNhi
  have hloInt : 2496 * (x : Int) ≤ (h : Int) := by
    have hc := Int.ofNat_le.mpr hlo
    rwa [Int.natCast_mul] at hc
  have hhiInt : (h : Int) < 19968 * (x : Int) := by
    have hc := Int.ofNat_lt.mpr hhi
    rwa [Int.natCast_mul] at hc
  obtain ⟨s, t, hmoments⟩ := hc x l m h (Int.ofNat_le.mpr hx64) hEven (pow_mod_three _)
    (Int.natCast_nonneg l) (Int.ofNat_lt.mpr (Nat.mod_lt N hx))
    (Int.natCast_nonneg m) (Int.ofNat_lt.mpr (Nat.mod_lt (N/x) hx)) hloInt hhiInt
  refine sums_of_moments (k := k+5) hmoments ?_
  have hcast := congrArg (fun n : Nat => (n : Int)) hN
  simp only [Int.natCast_add, Int.natCast_mul] at hcast
  change (N : Int) = (l : Int) + x*s + x*(m + x*t - s) + (x : Int)^2*(h - t)
  rw [hcast]
  grind

end Cubes
