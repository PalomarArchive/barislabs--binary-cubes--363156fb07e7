module

public import Cubes.Base

@[expose] public section

namespace Cubes

/-- The integer sums of `r` blocks with radix `d*x`. -/
def Group (x d r y : Int) : Prop := 0 ≤ r ∧ r*d*x ≤ 2*y ∧ y ≤ r*(d*x-1)

/-- Match moments of orders zero, one and two at the six scales. -/
def Moments (x A B C : Int) : Prop :=
  ∃ r1 r2 r4 r8 r16 r32 y1 y2 y4 y8 y16 y32 : Int,
    r1+r2+r4+r8+r16+r32 ≤ 8 ∧
    Group x 1 r1 y1 ∧ Group x 2 r2 y2 ∧ Group x 4 r4 y4 ∧
    Group x 8 r8 y8 ∧ Group x 16 r16 y16 ∧ Group x 32 r32 y32 ∧
    y1+y2+y4+y8+y16+y32 = A ∧
    y1+2*y2+4*y4+8*y8+16*y16+32*y32 = B ∧
    y1+4*y2+16*y4+64*y8+256*y16+1024*y32 = C

/-- Carries and bounded block sums for one complete scale range. -/
def Cover : Prop :=
  ∀ x l m h : Int, 64 ≤ x → x % 2 = 0 → x % 3 ≠ 0 → 0 ≤ l → l < x → 0 ≤ m → m < x →
    2496*x ≤ h → h < 19968*x →
    ∃ s t : Int, Moments x (l+x*s) (m+x*t-s) (h-t)

end Cubes
