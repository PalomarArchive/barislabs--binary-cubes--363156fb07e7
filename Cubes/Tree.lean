module

public import Cubes.Model

@[expose] public section

namespace Cubes

/-- An axis-aligned cut tree for a box of digits scaled by `128 / x`. -/
inductive Plan where
  | hit (s t D a b c e f : Nat)
  | low (i : Nat) (left right : Plan)
  | mid (i : Nat) (left right : Plan)
  | top (i : Nat) (left right : Plan)

abbrev TileTest := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
  Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

/-- The verifier computes every sub-box from its parent. Adjacent children share a face. -/
def Plan.check (test : TileTest) (p r z : Nat) : Plan → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .hit s t D a b c e f, u, U, v, V, L, R => test u U v V L R p r z s t D a b c e f
  | .low i l m, u, U, v, V, L, R => l.check test p r z u i v V L R && m.check test p r z i U v V L R
  | .mid i l m, u, U, v, V, L, R => l.check test p r z u U v i L R && m.check test p r z u U i V L R
  | .top i l m, u, U, v, V, L, R => l.check test p r z u U v V L i && m.check test p r z u U v V i R

/-- Every point in the scaled box admits compatible carries. -/
def Good (p r z u U v V L R : Nat) : Prop :=
  ∀ x l m h : Int, 64 ≤ x → x % 2 = 0 → x % 3 = (z:Int) →
    (m-h)%2 = (p:Int) → (h-l)%3 = (r:Int) →
    u*x ≤ 128*l → 128*l ≤ U*x → v*x ≤ 128*m → 128*m ≤ V*x →
    L*x ≤ 128*h → 128*h ≤ R*x →
    ∃ s t : Int, Moments x (l+x*s) (m+x*t-s) (h-t)

def Sound (test : TileTest) : Prop :=
  ∀ u U v V L R p r z s t D a b c e f : Nat,
    test u U v V L R p r z s t D a b c e f = true → Good p r z u U v V L R

/-- Replaying all leaves suffices, even if a cut happens to lie outside its parent. -/
theorem Plan.sound {test : TileTest} (verified : Sound test) (p r z : Nat)
    (tree : Plan) (u U v V L R : Nat)
    (ok : tree.check test p r z u U v V L R = true) : Good p r z u U v V L R := by
  induction tree generalizing u U v V L R with
  | hit s t D a b c e f => exact verified u U v V L R p r z s t D a b c e f ok
  | low i _ _ left right =>
    simp only [check, Bool.and_eq_true] at ok
    intro x l m h hx he hz hp hr hl hl' hm hm' hh hh'
    rcases Int.le_total (128*l) (i*x) with hcut | hcut
    · exact left _ _ _ _ _ _ ok.1 x l m h hx he hz hp hr hl hcut hm hm' hh hh'
    · exact right _ _ _ _ _ _ ok.2 x l m h hx he hz hp hr hcut hl' hm hm' hh hh'
  | mid i _ _ left right =>
    simp only [check, Bool.and_eq_true] at ok
    intro x l m h hx he hz hp hr hl hl' hm hm' hh hh'
    rcases Int.le_total (128*m) (i*x) with hcut | hcut
    · exact left _ _ _ _ _ _ ok.1 x l m h hx he hz hp hr hl hl' hm hcut hh hh'
    · exact right _ _ _ _ _ _ ok.2 x l m h hx he hz hp hr hl hl' hcut hm' hh hh'
  | top i _ _ left right =>
    simp only [check, Bool.and_eq_true] at ok
    intro x l m h hx he hz hp hr hl hl' hm hm' hh hh'
    rcases Int.le_total (128*h) (i*x) with hcut | hcut
    · exact left _ _ _ _ _ _ ok.1 x l m h hx he hz hp hr hl hl' hm hm' hh hcut
    · exact right _ _ _ _ _ _ ok.2 x l m h hx he hz hp hr hl hl' hm hm' hcut hh'

/-- The full scaled digit box for one residue class. -/
abbrev Full (p r z : Nat) := Good p r z 0 128 0 128 (2496*128) (19968*128)

/-- The two parities, three residues and two nonzero scale classes exhaust the cases. -/
theorem cover_of_full
    (all : ∀ p r z : Nat, p ≤ 1 → r ≤ 2 → 1 ≤ z → z ≤ 2 → Full p r z) : Cover := by
  intro x l m h hx he hz hl hl' hm hm' hh hh'
  apply all ((m-h)%2).toNat ((h-l)%3).toNat (x%3).toNat (by omega) (by omega)
    (by omega) (by omega) x l m h hx he <;> omega

end Cubes

