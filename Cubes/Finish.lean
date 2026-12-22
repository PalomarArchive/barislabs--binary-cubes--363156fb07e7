module

public import Cubes.Bands
public import Cubes.Count
public import Cubes.Join

@[expose] public section

namespace Cubes

/-- A duplicate-free list of precisely the exceptions, with its length and greatest member. -/
def Exact (k size last : Nat) : Prop :=
  ∃ E : List Nat, E.Nodup ∧ E.length = size ∧
    (∀ n, n ∈ E ↔ ¬ Sums k n) ∧ last ∈ E ∧ ∀ n ∈ E, n ≤ last

/-- Convert a count below the cutoff into a count on all natural numbers. -/
private theorem exact_of_tail {k size last : Nat} (small : last < 1076425)
    (count : (exceptionsBelow k 1076425).length = size) (missing : ¬ Sums k last)
    (tail : ∀ n, last < n → Sums k n) : Exact k size last := by
  have le_last {n : Nat} (h : ¬ Sums k n) : n ≤ last :=
    Nat.le_of_not_lt fun hn => h (tail n hn)
  have membership (n : Nat) : n ∈ exceptionsBelow k 1076425 ↔ ¬ Sums k n := by
    rw [mem_exceptionsBelow_iff k 1076425 n (by decide)]
    exact ⟨And.right, fun h => ⟨Nat.lt_of_le_of_lt (le_last h) small, h⟩⟩
  exact ⟨exceptionsBelow k 1076425, List.nodup_range.filter _, count, membership,
    (membership last).mpr missing, fun n hn => le_last ((membership n).mp hn)⟩

/-- The finite bands meet the infinite range at the scale 64. -/
theorem above_eight (hc : Cover) (n : Nat) (hn : 1076424 < n) : Sums 8 n := by
  by_cases h : n < 2496*64^3
  · exact middle n hn h
  · exact eventual hc n (Nat.le_of_not_lt h)

/-- Nine terms inherit the entire eight-term tail. -/
theorem above_nine (hc : Cover) (n : Nat) (hn : 147615 < n) : Sums 9 n := by
  by_cases h : n < 1076425
  · exact nine_cubes_above_last_to_finite hn h
  · exact Or.inl (above_eight hc n (Nat.le_of_not_lt h))

/-- The finite counts and the cover give both exact results. -/
theorem counts_of_cover (hc : Cover) : Exact 8 26778 1076424 ∧ Exact 9 4921 147615 :=
  ⟨exact_of_tail (by decide) length_exceptionsBelow_eight eight_cubes_last_exception
      (above_eight hc),
   exact_of_tail (by decide) length_exceptionsBelow_nine nine_cubes_last_exception
      (above_nine hc)⟩

end Cubes

