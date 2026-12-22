module

public import Cubes.Facets

@[expose] public section

namespace Cubes

/-! The three moment equations have an integral base point on scales
1, 2 and 4. After shifting by that point, the remaining equations are
one or two independent null directions. We intersect the permitted
intervals for their scaled coordinates and round the coordinates. -/

private theorem existsBetween (a : Int) (as bs : List Int)
    (h : ∀ l ∈ a::as, ∀ u ∈ bs, l ≤ u) :
    ∃ x : Int, (∀ l ∈ a::as, l ≤ x) ∧ (∀ u ∈ bs, x ≤ u) := by
  let ne : a::as ≠ [] := List.cons_ne_nil a as
  exact ⟨(a::as).max ne, fun _ hl => List.le_max_of_mem hl,
    fun _ hu => h _ (List.max_mem ne) _ hu⟩

private theorem forallMemNil (P : Int → Prop) : (∀ x ∈ ([] : List Int), P x) ↔ True :=
  ⟨fun _ => trivial, fun _ => List.forall_mem_nil P⟩

/-- The carry congruences give a base point supported on the first three scales. -/
private theorem basePoint (A B C : Int)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0) :
    ∃ z1 z2 z4 : Int, z1+z2+z4 = A ∧ z1+2*z2+4*z4 = B ∧ z1+4*z2+16*z4 = C := by
  let z4 := (C-3*B+2*A)/6
  let z2 := B-A-3*z4
  let z1 := A-z2-z4
  refine ⟨z1, z2, z4, ?_, ?_, ?_⟩ <;> dsimp [z1, z2, z4] <;> omega

/-- Rounding to the nearest multiple of `2*s` has error at most `s`. -/
private theorem nearestError (p s : Int) (h : 0 < s) :
    -s ≤ p - (2*s)*((p+s)/(2*s)) ∧ p - (2*s)*((p+s)/(2*s)) ≤ s := by
  have hs : 0 < 2*s := by omega
  have hl := Int.emod_nonneg (p+s) (by omega : 2*s ≠ 0)
  have hu := Int.emod_lt_of_pos (p+s) hs
  have he := Int.emod_add_ediv_mul (p+s) (2*s)
  rw [Int.mul_comm ((p+s)/(2*s)) (2*s)] at he
  exact ⟨by omega, by omega⟩

/--
The first variable is scaled by 2520, the least common multiple of the
absolute nonzero coefficients. Each coordinate then gives integer endpoints.
-/
private theorem choose4 (lo1 hi1 lo2 hi2 lo4 hi4 lo16 hi16 : Int)
    (w1 : lo1 - hi1 ≤ 0)
    (w2 : lo2 - hi2 ≤ 0)
    (w3 : lo4 - hi4 ≤ 0)
    (w4 : lo16 - hi16 ≤ 0)
    (t1a : 45*lo1 + 28*lo2 ≤ 0)
    (t1b : -45*hi1 - 28*hi2 ≤ 0)
    (t2a : 8*lo4 - 5*hi1 ≤ 0)
    (t2b : 5*lo1 - 8*hi4 ≤ 0)
    (t3a : lo1 + 56*lo16 ≤ 0)
    (t3b : -hi1 - 56*hi16 ≤ 0)
    (t4a : -7*hi2 - 18*hi4 ≤ 0)
    (t4b : 7*lo2 + 18*lo4 ≤ 0)
    (t5a : lo2 - 90*hi16 ≤ 0)
    (t5b : 90*lo16 - hi2 ≤ 0)
    (t6a : lo4 + 35*lo16 ≤ 0)
    (t6b : -hi4 - 35*hi16 ≤ 0) :
    ∃ p : Int,
    2520*lo1 ≤ -56*p ∧ -56*p ≤ 2520*hi1 ∧
    2520*lo2 ≤ 90*p ∧ 90*p ≤ 2520*hi2 ∧
    2520*lo4 ≤ -35*p ∧ -35*p ≤ 2520*hi4 ∧
    2520*lo16 ≤ p ∧ p ≤ 2520*hi16 := by
  obtain ⟨p, pLo, pHi⟩ :=
    existsBetween (28*lo2)
      [2520*lo16,
      -45*hi1,
      -72*hi4]
      [-45*lo1,
      -72*lo4,
      28*hi2,
      2520*hi16] (by
      simp only [List.forall_mem_cons, forallMemNil, and_true]
      repeat' first | apply And.intro | omega)
  simp only [List.forall_mem_cons, forallMemNil, and_true] at pLo pHi
  rcases pLo with ⟨pl0, pl1, pl2, pl3⟩
  rcases pHi with ⟨pu0, pu1, pu2, pu3⟩
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Round the null coordinates in doubled units to even integers. -/
private theorem roundBox4 (A B C L1 U1 L2 U2 L4 U4 L16 U16 : Int)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets4 A B C L1 U1 L2 U2 L4 U4 L16 U16) :
    ∃ y1 y2 y4 y16 : Int,
    L1-56 ≤ 2*y1 ∧ 2*y1 ≤ U1+56 ∧
    L2-90 ≤ 2*y2 ∧ 2*y2 ≤ U2+90 ∧
    L4-35 ≤ 2*y4 ∧ 2*y4 ≤ U4+35 ∧
    L16-1 ≤ 2*y16 ∧ 2*y16 ≤ U16+1 ∧
    y1 + y2 + y4 + y16 = A ∧
    y1 + 2*y2 + 4*y4 + 16*y16 = B ∧
    y1 + 4*y2 + 16*y4 + 256*y16 = C := by
  obtain ⟨z1, z2, z4, hzA, hzB, hzC⟩ := basePoint A B C par res
  unfold Facets4 at h
  rcases h with ⟨fW1, fW2, fW4, fW16, f2_1a, f2_1b, f4_1a, f4_1b,
    f4_2a, f4_2b, f16_1a, f16_1b, f16_2a, f16_2b, f16_4a, f16_4b⟩
  -- Subtract twice the integral base point from each tightened interval.
  let lo1 := L1 - 2*z1
  let hi1 := U1 - 2*z1
  let lo2 := L2 - 2*z2
  let hi2 := U2 - 2*z2
  let lo4 := L4 - 2*z4
  let hi4 := U4 - 2*z4
  let lo16 := L16
  let hi16 := U16
  obtain ⟨p, hl1, hu1, hl2, hu2, hl4, hu4, hl16, hu16⟩ :=
    choose4 lo1 hi1 lo2 hi2 lo4 hi4 lo16 hi16
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  clear
    fW1 fW2 fW4 fW16 f2_1a f2_1b f4_1a f4_1b f4_2a f4_2b
    f16_1a f16_1b f16_2a f16_2b f16_4a f16_4b
  let p₀ := (p+2520)/(2*2520)
  obtain ⟨pLower, pUpper⟩ := nearestError p 2520 (by decide)
  let y1 := z1 - 56*p₀
  let y2 := z2 + 90*p₀
  let y4 := z4 - 35*p₀
  let y16 := p₀
  dsimp [lo1, hi1] at hl1 hu1
  dsimp [lo2, hi2] at hl2 hu2
  dsimp [lo4, hi4] at hl4 hu4
  dsimp [lo16, hi16] at hl16 hu16
  refine ⟨y1, y2, y4, y16,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> dsimp [y1, y2, y4, y16] <;> omega

/-- The doubled facet bounds give admissible integer block sums. -/
theorem round4 (x A B C r1 r2 r4 r16 : Int)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr4 : 0 ≤ r4) (hr16 : 0 ≤ r16)
    (count : r1+r2+r4+r16 ≤ 8)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets4 A B C
      (r1*1*x+56) (2*r1*(1*x-1)-56) (r2*2*x+90) (2*r2*(2*x-1)-90)
       (r4*4*x+35) (2*r4*(4*x-1)-35) (r16*16*x+1) (2*r16*(16*x-1)-1)) : Moments x A B C := by
  obtain ⟨y1, y2, y4, y16,
    hl1, hu1, hl2, hu2, hl4, hu4, hl16, hu16, hA, hB, hC⟩ :=
    roundBox4 A B C _ _ _ _ _ _ _ _ par res h
  refine ⟨r1, r2, r4, 0, r16, 0,
    y1, y2, y4, 0, y16, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · refine ⟨hr1, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr2, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr4, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · simp [Group]
  · refine ⟨hr16, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · simp [Group]
  · omega
  · omega
  · omega

/-- Eliminate the first variable, then intersect the bounds on the second. -/
private theorem choose16 (lo1 hi1 lo2 hi2 lo4 hi4 lo8 hi8 lo16 hi16 : Int)
    (w1 : lo1 - hi1 ≤ 0)
    (w2 : lo2 - hi2 ≤ 0)
    (w3 : lo4 - hi4 ≤ 0)
    (w4 : lo8 - hi8 ≤ 0)
    (w5 : lo16 - hi16 ≤ 0)
    (t1a : 35*lo1 + 28*lo2 + 16*lo4 ≤ 0)
    (t1b : -35*hi1 - 28*hi2 - 16*hi4 ≤ 0)
    (t2a : 32*lo8 - 45*hi1 - 28*hi2 ≤ 0)
    (t2b : 45*lo1 + 28*lo2 - 32*hi8 ≤ 0)
    (t3a : 7*lo1 + 4*lo2 + 32*lo16 ≤ 0)
    (t3b : -7*hi1 - 4*hi2 - 32*hi16 ≤ 0)
    (t4a : 5*lo1 - 8*hi4 - 16*hi8 ≤ 0)
    (t4b : 8*lo4 + 16*lo8 - 5*hi1 ≤ 0)
    (t5a : 8*lo4 - 7*hi1 - 112*hi16 ≤ 0)
    (t5b : 7*lo1 + 112*lo16 - 8*hi4 ≤ 0)
    (t6a : lo1 + 8*lo8 + 56*lo16 ≤ 0)
    (t6b : -hi1 - 8*hi8 - 56*hi16 ≤ 0)
    (t7a : 7*lo2 + 18*lo4 + 28*lo8 ≤ 0)
    (t7b : -7*hi2 - 18*hi4 - 28*hi8 ≤ 0)
    (t8a : 20*lo16 - hi2 - 2*hi4 ≤ 0)
    (t8b : lo2 + 2*lo4 - 20*hi16 ≤ 0)
    (t9a : lo2 - 14*hi8 - 90*hi16 ≤ 0)
    (t9b : 14*lo8 + 90*lo16 - hi2 ≤ 0)
    (t10a : lo4 + 7*lo8 + 35*lo16 ≤ 0)
    (t10b : -hi4 - 7*hi8 - 35*hi16 ≤ 0) :
    ∃ p q : Int,
    564480*lo1 ≤ -8*p ∧ -8*p ≤ 564480*hi1 ∧
    564480*lo2 ≤ 14*p - 8*q ∧ 14*p - 8*q ≤ 564480*hi2 ∧
    564480*lo4 ≤ -7*p + 14*q ∧ -7*p + 14*q ≤ 564480*hi4 ∧
    564480*lo8 ≤ p - 7*q ∧ p - 7*q ≤ 564480*hi8 ∧
    564480*lo16 ≤ q ∧ q ≤ 564480*hi16 := by
  -- After elimination, scale the second variable by 10080 to clear denominators.
  obtain ⟨q, qLo, qHi⟩ :=
    existsBetween (10080*lo16)
      [504*lo2 + 1008*lo4,
      112*lo2 - 1568*hi8,
      720*lo4 - 630*hi1,
      -2205*hi1 - 1260*hi2,
      -180*hi1 - 1440*hi8,
      -288*hi4 - 2016*hi8]
      [10080*hi16,
      -2205*lo1 - 1260*lo2,
      -180*lo1 - 1440*lo8,
      -288*lo4 - 2016*lo8,
      -1568*lo8 + 112*hi2,
      -630*lo1 + 720*hi4,
      504*hi2 + 1008*hi4] (by
      simp only [List.forall_mem_cons, forallMemNil, and_true]
      repeat' first | apply And.intro | omega)
  simp only [List.forall_mem_cons, forallMemNil, and_true] at qLo qHi
  rcases qLo with ⟨ql0, ql1, ql2, ql3, ql4, ql5, ql6⟩
  rcases qHi with ⟨qu0, qu1, qu2, qu3, qu4, qu5, qu6⟩
  -- At this value of q, scale the first variable by 564480.
  obtain ⟨p, pLo, pHi⟩ :=
    existsBetween (40320*lo2 + 32*q)
      [564480*lo8 + 392*q,
      -70560*hi1,
      -80640*hi4 + 112*q]
      [-70560*lo1,
      -80640*lo4 + 112*q,
      40320*hi2 + 32*q,
      564480*hi8 + 392*q] (by
      simp only [List.forall_mem_cons, forallMemNil, and_true]
      repeat' first | apply And.intro | omega)
  simp only [List.forall_mem_cons, forallMemNil, and_true] at pLo pHi
  rcases pLo with ⟨pl0, pl1, pl2, pl3⟩
  rcases pHi with ⟨pu0, pu1, pu2, pu3⟩
  refine ⟨p, 56*q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Round the null coordinates in doubled units to even integers. -/
private theorem roundBox16 (A B C L1 U1 L2 U2 L4 U4 L8 U8 L16 U16 : Int)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets16 A B C L1 U1 L2 U2 L4 U4 L8 U8 L16 U16) :
    ∃ y1 y2 y4 y8 y16 : Int,
    L1-8 ≤ 2*y1 ∧ 2*y1 ≤ U1+8 ∧
    L2-22 ≤ 2*y2 ∧ 2*y2 ≤ U2+22 ∧
    L4-21 ≤ 2*y4 ∧ 2*y4 ≤ U4+21 ∧
    L8-8 ≤ 2*y8 ∧ 2*y8 ≤ U8+8 ∧
    L16-1 ≤ 2*y16 ∧ 2*y16 ≤ U16+1 ∧
    y1 + y2 + y4 + y8 + y16 = A ∧
    y1 + 2*y2 + 4*y4 + 8*y8 + 16*y16 = B ∧
    y1 + 4*y2 + 16*y4 + 64*y8 + 256*y16 = C := by
  obtain ⟨z1, z2, z4, hzA, hzB, hzC⟩ := basePoint A B C par res
  unfold Facets16 at h
  rcases h with ⟨fW1, fW2, fW4, fW8, fW16, f2_1a, f2_1b, f4_1a,
    f4_1b, f4_2a, f4_2b, f8_1a, f8_1b, f8_2a, f8_2b, f8_4a,
    f8_4b, f16_1a, f16_1b, f16_2a, f16_2b, f16_4a, f16_4b, f16_8a,
    f16_8b⟩
  -- Subtract twice the integral base point from each tightened interval.
  let lo1 := L1 - 2*z1
  let hi1 := U1 - 2*z1
  let lo2 := L2 - 2*z2
  let hi2 := U2 - 2*z2
  let lo4 := L4 - 2*z4
  let hi4 := U4 - 2*z4
  let lo8 := L8
  let hi8 := U8
  let lo16 := L16
  let hi16 := U16
  obtain ⟨p, q, hl1, hu1, hl2, hu2, hl4, hu4, hl8, hu8, hl16, hu16⟩ :=
    choose16 lo1 hi1 lo2 hi2 lo4 hi4 lo8 hi8 lo16 hi16
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  clear
    fW1 fW2 fW4 fW8 fW16 f2_1a f2_1b f4_1a f4_1b f4_2a
    f4_2b f8_1a f8_1b f8_2a f8_2b f8_4a f8_4b f16_1a f16_1b f16_2a
    f16_2b f16_4a f16_4b f16_8a f16_8b
  let p₀ := (p+564480)/(2*564480)
  obtain ⟨pLower, pUpper⟩ := nearestError p 564480 (by decide)
  let q₀ := (q+564480)/(2*564480)
  obtain ⟨qLower, qUpper⟩ := nearestError q 564480 (by decide)
  let y1 := z1 - 8*p₀
  let y2 := z2 + 14*p₀ - 8*q₀
  let y4 := z4 - 7*p₀ + 14*q₀
  let y8 := p₀ - 7*q₀
  let y16 := q₀
  dsimp [lo1, hi1] at hl1 hu1
  dsimp [lo2, hi2] at hl2 hu2
  dsimp [lo4, hi4] at hl4 hu4
  dsimp [lo8, hi8] at hl8 hu8
  dsimp [lo16, hi16] at hl16 hu16
  refine ⟨y1, y2, y4, y8, y16,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> dsimp [y1, y2, y4, y8, y16] <;> omega

/-- The doubled facet bounds give admissible integer block sums. -/
theorem round16 (x A B C r1 r2 r4 r8 r16 : Int)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr4 : 0 ≤ r4) (hr8 : 0 ≤ r8) (hr16 : 0 ≤ r16)
    (count : r1+r2+r4+r8+r16 ≤ 8)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets16 A B C
      (r1*1*x+8) (2*r1*(1*x-1)-8) (r2*2*x+22) (2*r2*(2*x-1)-22)
       (r4*4*x+21) (2*r4*(4*x-1)-21) (r8*8*x+8) (2*r8*(8*x-1)-8)
       (r16*16*x+1) (2*r16*(16*x-1)-1)) : Moments x A B C := by
  obtain ⟨y1, y2, y4, y8, y16,
    hl1, hu1, hl2, hu2, hl4, hu4, hl8, hu8, hl16, hu16, hA, hB, hC⟩ :=
    roundBox16 A B C _ _ _ _ _ _ _ _ _ _ par res h
  refine ⟨r1, r2, r4, r8, r16, 0,
    y1, y2, y4, y8, y16, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · refine ⟨hr1, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr2, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr4, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr8, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr16, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · simp [Group]
  · omega
  · omega
  · omega

/-- Eliminate the first variable, then intersect the bounds on the second. -/
private theorem choose32 (lo1 hi1 lo2 hi2 lo4 hi4 lo8 hi8 lo32 hi32 : Int)
    (w1 : lo1 - hi1 ≤ 0)
    (w2 : lo2 - hi2 ≤ 0)
    (w3 : lo4 - hi4 ≤ 0)
    (w4 : lo8 - hi8 ≤ 0)
    (w5 : lo32 - hi32 ≤ 0)
    (t1a : 217*lo1 + 180*lo2 + 112*lo4 ≤ 0)
    (t1b : -217*hi1 - 180*hi2 - 112*hi4 ≤ 0)
    (t2a : 32*lo8 - 31*hi1 - 20*hi2 ≤ 0)
    (t2b : 31*lo1 + 20*lo2 - 32*hi8 ≤ 0)
    (t3a : 7*lo1 + 4*lo2 + 224*lo32 ≤ 0)
    (t3b : -7*hi1 - 4*hi2 - 224*hi32 ≤ 0)
    (t4a : 31*lo1 - 56*hi4 - 144*hi8 ≤ 0)
    (t4b : 56*lo4 + 144*lo8 - 31*hi1 ≤ 0)
    (t5a : 8*lo4 - 7*hi1 - 720*hi32 ≤ 0)
    (t5b : 7*lo1 + 720*lo32 - 8*hi4 ≤ 0)
    (t6a : lo1 + 8*lo8 + 280*lo32 ≤ 0)
    (t6b : -hi1 - 8*hi8 - 280*hi32 ≤ 0)
    (t7a : 5*lo2 + 14*lo4 + 28*lo8 ≤ 0)
    (t7b : -5*hi2 - 14*hi4 - 28*hi8 ≤ 0)
    (t8a : 124*lo32 - hi2 - 2*hi4 ≤ 0)
    (t8b : lo2 + 2*lo4 - 124*hi32 ≤ 0)
    (t9a : lo2 - 14*hi8 - 434*hi32 ≤ 0)
    (t9b : 14*lo8 + 434*lo32 - hi2 ≤ 0)
    (t10a : lo4 + 7*lo8 + 155*lo32 ≤ 0)
    (t10b : -hi4 - 7*hi8 - 155*hi32 ≤ 0) :
    ∃ p q : Int,
    17498880*lo1 ≤ -8*p ∧ -8*p ≤ 17498880*hi1 ∧
    17498880*lo2 ≤ 14*p - 56*q ∧ 14*p - 56*q ≤ 17498880*hi2 ∧
    17498880*lo4 ≤ -7*p + 90*q ∧ -7*p + 90*q ≤ 17498880*hi4 ∧
    17498880*lo8 ≤ p - 35*q ∧ p - 35*q ≤ 17498880*hi8 ∧
    17498880*lo32 ≤ q ∧ q ≤ 17498880*hi32 := by
  -- After elimination, scale the second variable by 312480 to clear denominators.
  obtain ⟨q, qLo, qHi⟩ :=
    existsBetween (312480*lo32)
      [2520*lo2 + 5040*lo4,
      720*lo2 - 10080*hi8,
      3472*lo4 - 3038*hi1,
      -9765*hi1 - 5580*hi2,
      -1116*hi1 - 8928*hi8,
      -2016*hi4 - 14112*hi8]
      [312480*hi32,
      -9765*lo1 - 5580*lo2,
      -1116*lo1 - 8928*lo8,
      -2016*lo4 - 14112*lo8,
      -10080*lo8 + 720*hi2,
      -3038*lo1 + 3472*hi4,
      2520*hi2 + 5040*hi4] (by
      simp only [List.forall_mem_cons, forallMemNil, and_true]
      repeat' first | apply And.intro | omega)
  simp only [List.forall_mem_cons, forallMemNil, and_true] at qLo qHi
  rcases qLo with ⟨ql0, ql1, ql2, ql3, ql4, ql5, ql6⟩
  rcases qHi with ⟨qu0, qu1, qu2, qu3, qu4, qu5, qu6⟩
  -- At this value of q, scale the first variable by 17498880.
  obtain ⟨p, pLo, pHi⟩ :=
    existsBetween (1249920*lo2 + 224*q)
      [17498880*lo8 + 1960*q,
      -2187360*hi1,
      -2499840*hi4 + 720*q]
      [-2187360*lo1,
      -2499840*lo4 + 720*q,
      1249920*hi2 + 224*q,
      17498880*hi8 + 1960*q] (by
      simp only [List.forall_mem_cons, forallMemNil, and_true]
      repeat' first | apply And.intro | omega)
  simp only [List.forall_mem_cons, forallMemNil, and_true] at pLo pHi
  rcases pLo with ⟨pl0, pl1, pl2, pl3⟩
  rcases pHi with ⟨pu0, pu1, pu2, pu3⟩
  refine ⟨p, 56*q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Round the null coordinates in doubled units to even integers. -/
private theorem roundBox32 (A B C L1 U1 L2 U2 L4 U4 L8 U8 L32 U32 : Int)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets32 A B C L1 U1 L2 U2 L4 U4 L8 U8 L32 U32) :
    ∃ y1 y2 y4 y8 y32 : Int,
    L1-8 ≤ 2*y1 ∧ 2*y1 ≤ U1+8 ∧
    L2-70 ≤ 2*y2 ∧ 2*y2 ≤ U2+70 ∧
    L4-97 ≤ 2*y4 ∧ 2*y4 ≤ U4+97 ∧
    L8-36 ≤ 2*y8 ∧ 2*y8 ≤ U8+36 ∧
    L32-1 ≤ 2*y32 ∧ 2*y32 ≤ U32+1 ∧
    y1 + y2 + y4 + y8 + y32 = A ∧
    y1 + 2*y2 + 4*y4 + 8*y8 + 32*y32 = B ∧
    y1 + 4*y2 + 16*y4 + 64*y8 + 1024*y32 = C := by
  obtain ⟨z1, z2, z4, hzA, hzB, hzC⟩ := basePoint A B C par res
  unfold Facets32 at h
  rcases h with ⟨fW1, fW2, fW4, fW8, fW32, f2_1a, f2_1b, f4_1a,
    f4_1b, f4_2a, f4_2b, f8_1a, f8_1b, f8_2a, f8_2b, f8_4a,
    f8_4b, f32_1a, f32_1b, f32_2a, f32_2b, f32_4a, f32_4b, f32_8a,
    f32_8b⟩
  -- Subtract twice the integral base point from each tightened interval.
  let lo1 := L1 - 2*z1
  let hi1 := U1 - 2*z1
  let lo2 := L2 - 2*z2
  let hi2 := U2 - 2*z2
  let lo4 := L4 - 2*z4
  let hi4 := U4 - 2*z4
  let lo8 := L8
  let hi8 := U8
  let lo32 := L32
  let hi32 := U32
  obtain ⟨p, q, hl1, hu1, hl2, hu2, hl4, hu4, hl8, hu8, hl32, hu32⟩ :=
    choose32 lo1 hi1 lo2 hi2 lo4 hi4 lo8 hi8 lo32 hi32
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  clear
    fW1 fW2 fW4 fW8 fW32 f2_1a f2_1b f4_1a f4_1b f4_2a
    f4_2b f8_1a f8_1b f8_2a f8_2b f8_4a f8_4b f32_1a f32_1b f32_2a
    f32_2b f32_4a f32_4b f32_8a f32_8b
  let p₀ := (p+17498880)/(2*17498880)
  obtain ⟨pLower, pUpper⟩ := nearestError p 17498880 (by decide)
  let q₀ := (q+17498880)/(2*17498880)
  obtain ⟨qLower, qUpper⟩ := nearestError q 17498880 (by decide)
  let y1 := z1 - 8*p₀
  let y2 := z2 + 14*p₀ - 56*q₀
  let y4 := z4 - 7*p₀ + 90*q₀
  let y8 := p₀ - 35*q₀
  let y32 := q₀
  dsimp [lo1, hi1] at hl1 hu1
  dsimp [lo2, hi2] at hl2 hu2
  dsimp [lo4, hi4] at hl4 hu4
  dsimp [lo8, hi8] at hl8 hu8
  dsimp [lo32, hi32] at hl32 hu32
  refine ⟨y1, y2, y4, y8, y32,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> dsimp [y1, y2, y4, y8, y32] <;> omega

/-- The doubled facet bounds give admissible integer block sums. -/
theorem round32 (x A B C r1 r2 r4 r8 r32 : Int)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr4 : 0 ≤ r4) (hr8 : 0 ≤ r8) (hr32 : 0 ≤ r32)
    (count : r1+r2+r4+r8+r32 ≤ 8)
    (par : (B-C)%2 = 0) (res : (A-C)%3 = 0)
    (h : Facets32 A B C
      (r1*1*x+8) (2*r1*(1*x-1)-8) (r2*2*x+70) (2*r2*(2*x-1)-70)
       (r4*4*x+97) (2*r4*(4*x-1)-97) (r8*8*x+36) (2*r8*(8*x-1)-36)
       (r32*32*x+1) (2*r32*(32*x-1)-1)) : Moments x A B C := by
  obtain ⟨y1, y2, y4, y8, y32,
    hl1, hu1, hl2, hu2, hl4, hu4, hl8, hu8, hl32, hu32, hA, hB, hC⟩ :=
    roundBox32 A B C _ _ _ _ _ _ _ _ _ _ par res h
  refine ⟨r1, r2, r4, r8, 0, r32,
    y1, y2, y4, y8, 0, y32,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · refine ⟨hr1, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr2, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr4, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · refine ⟨hr8, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · simp [Group]
  · refine ⟨hr32, ?_, ?_⟩ <;> simp only [Int.mul_assoc] at * <;> omega
  · omega
  · omega
  · omega

#print axioms round4
#print axioms round16
#print axioms round32

end Cubes
