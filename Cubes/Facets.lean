module

public import Cubes.Model

@[expose] public section

namespace Cubes

/-! Each pair of active scales supplies two inequalities. The linear
functional for scales `i,j` sends a scale `d` to `(d-i)*(d-j)`.
The interval endpoints below are doubled. -/

/-- Width and facet inequalities for scales 1, 2, 4, 16. -/
def Facets4 (A B C L1 U1 L2 U2 L4 U4 L16 U16 : Int) : Prop :=
  L1 ≤ U1 ∧
  L2 ≤ U2 ∧
  L4 ≤ U4 ∧
  L16 ≤ U16 ∧
  2*C - 6*B + 4*A - 6*L4 - 210*L16 ≥ 0 ∧
  -2*C + 6*B - 4*A + 6*U4 + 210*U16 ≥ 0 ∧
  2*C - 10*B + 8*A + 2*U2 - 180*L16 ≥ 0 ∧
  -2*C + 10*B - 8*A - 2*L2 + 180*U16 ≥ 0 ∧
  2*C - 12*B + 16*A - 3*L1 - 168*L16 ≥ 0 ∧
  -2*C + 12*B - 16*A + 3*U1 + 168*U16 ≥ 0 ∧
  2*C - 34*B + 32*A + 14*U2 + 36*U4 ≥ 0 ∧
  -2*C + 34*B - 32*A - 14*L2 - 36*L4 ≥ 0 ∧
  2*C - 36*B + 64*A - 15*L1 + 24*U4 ≥ 0 ∧
  -2*C + 36*B - 64*A + 15*U1 - 24*L4 ≥ 0 ∧
  2*C - 40*B + 128*A - 45*L1 - 28*L2 ≥ 0 ∧
  -2*C + 40*B - 128*A + 45*U1 + 28*U2 ≥ 0

instance (A B C L1 U1 L2 U2 L4 U4 L16 U16 : Int) : Decidable (Facets4 A B C L1 U1 L2 U2 L4 U4 L16 U16) := by
  unfold Facets4
  infer_instance

/-- Width and facet inequalities for scales 1, 2, 4, 8, 16. -/
def Facets16 (A B C L1 U1 L2 U2 L4 U4 L8 U8 L16 U16 : Int) : Prop :=
  L1 ≤ U1 ∧
  L2 ≤ U2 ∧
  L4 ≤ U4 ∧
  L8 ≤ U8 ∧
  L16 ≤ U16 ∧
  2*C - 6*B + 4*A - 6*L4 - 42*L8 - 210*L16 ≥ 0 ∧
  -2*C + 6*B - 4*A + 6*U4 + 42*U8 + 210*U16 ≥ 0 ∧
  2*C - 10*B + 8*A + 2*U2 - 28*L8 - 180*L16 ≥ 0 ∧
  -2*C + 10*B - 8*A - 2*L2 + 28*U8 + 180*U16 ≥ 0 ∧
  2*C - 12*B + 16*A - 3*L1 - 24*L8 - 168*L16 ≥ 0 ∧
  -2*C + 12*B - 16*A + 3*U1 + 24*U8 + 168*U16 ≥ 0 ∧
  2*C - 18*B + 16*A + 6*U2 + 12*U4 - 120*L16 ≥ 0 ∧
  -2*C + 18*B - 16*A - 6*L2 - 12*L4 + 120*U16 ≥ 0 ∧
  2*C - 20*B + 32*A - 7*L1 + 8*U4 - 112*L16 ≥ 0 ∧
  -2*C + 20*B - 32*A + 7*U1 - 8*L4 + 112*U16 ≥ 0 ∧
  2*C - 24*B + 64*A - 21*L1 - 12*L2 - 96*L16 ≥ 0 ∧
  -2*C + 24*B - 64*A + 21*U1 + 12*U2 + 96*U16 ≥ 0 ∧
  2*C - 34*B + 32*A + 14*U2 + 36*U4 + 56*U8 ≥ 0 ∧
  -2*C + 34*B - 32*A - 14*L2 - 36*L4 - 56*L8 ≥ 0 ∧
  2*C - 36*B + 64*A - 15*L1 + 24*U4 + 48*U8 ≥ 0 ∧
  -2*C + 36*B - 64*A + 15*U1 - 24*L4 - 48*L8 ≥ 0 ∧
  2*C - 40*B + 128*A - 45*L1 - 28*L2 + 32*U8 ≥ 0 ∧
  -2*C + 40*B - 128*A + 45*U1 + 28*U2 - 32*L8 ≥ 0 ∧
  2*C - 48*B + 256*A - 105*L1 - 84*L2 - 48*L4 ≥ 0 ∧
  -2*C + 48*B - 256*A + 105*U1 + 84*U2 + 48*U4 ≥ 0

instance (A B C L1 U1 L2 U2 L4 U4 L8 U8 L16 U16 : Int) : Decidable (Facets16 A B C L1 U1 L2 U2 L4 U4 L8 U8 L16 U16) := by
  unfold Facets16
  infer_instance

/-- Width and facet inequalities for scales 1, 2, 4, 8, 32. -/
def Facets32 (A B C L1 U1 L2 U2 L4 U4 L8 U8 L32 U32 : Int) : Prop :=
  L1 ≤ U1 ∧
  L2 ≤ U2 ∧
  L4 ≤ U4 ∧
  L8 ≤ U8 ∧
  L32 ≤ U32 ∧
  2*C - 6*B + 4*A - 6*L4 - 42*L8 - 930*L32 ≥ 0 ∧
  -2*C + 6*B - 4*A + 6*U4 + 42*U8 + 930*U32 ≥ 0 ∧
  2*C - 10*B + 8*A + 2*U2 - 28*L8 - 868*L32 ≥ 0 ∧
  -2*C + 10*B - 8*A - 2*L2 + 28*U8 + 868*U32 ≥ 0 ∧
  2*C - 12*B + 16*A - 3*L1 - 24*L8 - 840*L32 ≥ 0 ∧
  -2*C + 12*B - 16*A + 3*U1 + 24*U8 + 840*U32 ≥ 0 ∧
  2*C - 18*B + 16*A + 6*U2 + 12*U4 - 744*L32 ≥ 0 ∧
  -2*C + 18*B - 16*A - 6*L2 - 12*L4 + 744*U32 ≥ 0 ∧
  2*C - 20*B + 32*A - 7*L1 + 8*U4 - 720*L32 ≥ 0 ∧
  -2*C + 20*B - 32*A + 7*U1 - 8*L4 + 720*U32 ≥ 0 ∧
  2*C - 24*B + 64*A - 21*L1 - 12*L2 - 672*L32 ≥ 0 ∧
  -2*C + 24*B - 64*A + 21*U1 + 12*U2 + 672*U32 ≥ 0 ∧
  2*C - 66*B + 64*A + 30*U2 + 84*U4 + 168*U8 ≥ 0 ∧
  -2*C + 66*B - 64*A - 30*L2 - 84*L4 - 168*L8 ≥ 0 ∧
  2*C - 68*B + 128*A - 31*L1 + 56*U4 + 144*U8 ≥ 0 ∧
  -2*C + 68*B - 128*A + 31*U1 - 56*L4 - 144*L8 ≥ 0 ∧
  2*C - 72*B + 256*A - 93*L1 - 60*L2 + 96*U8 ≥ 0 ∧
  -2*C + 72*B - 256*A + 93*U1 + 60*U2 - 96*L8 ≥ 0 ∧
  2*C - 80*B + 512*A - 217*L1 - 180*L2 - 112*L4 ≥ 0 ∧
  -2*C + 80*B - 512*A + 217*U1 + 180*U2 + 112*U4 ≥ 0

instance (A B C L1 U1 L2 U2 L4 U4 L8 U8 L32 U32 : Int) : Decidable (Facets32 A B C L1 U1 L2 U2 L4 U4 L8 U8 L32 U32) := by
  unfold Facets32
  infer_instance

end Cubes
