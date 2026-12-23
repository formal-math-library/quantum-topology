import Canon.Surface.IdealTriangulation.Balanced
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Tests for balanced edge weights

The balanced weights are computed for four side labellings: the ideal triangle, the
once-punctured monogon (one triangle with two sides on the same edge), the once-punctured torus
and a square cut along a diagonal. The tests check the parity condition face by face, that an
edge which is two sides of a triangle is counted twice, that doubled weights are balanced, that
the answer does not depend on the numbering of the sides of a triangle, that the balanced
weights are those coming from integer weights on the branches of a train track, and the index of
the balanced weights among all weights.
-/

namespace Surface.BalancedSanity

/-- One triangle whose three sides are three different edges: the ideal triangle. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- One triangle two of whose sides are the edge `0`, the third side being the edge `1`: the
once-punctured monogon. -/
def monogon : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- Two triangles with the same three edges: the once-punctured torus. -/
def torus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- Two triangles with sides `0, 1, 4` and `2, 3, 4`: a square cut along the diagonal `4`. -/
def square : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 4], ![2, 3, 4]]

variable {F E : Type*}

/-! ### The parity condition -/

/-- A weight is balanced exactly when, for every triangle, the sum of the weights of its three
sides is zero modulo two. -/
theorem mem_iff_sum_mod_two (side : F → Fin 3 → E) (k : E → ℤ) :
    k ∈ balancedExponents side ↔ ∀ f, (∑ j : Fin 3, k (side f j)) % 2 = 0 := by
  simp only [Fin.sum_univ_three, ← Int.even_iff]
  exact Iff.rfl

/-- Doubled weights are balanced. -/
theorem two_nsmul_mem (side : F → Fin 3 → E) (k : E → ℤ) : 2 • k ∈ balancedExponents side := by
  intro f
  refine ⟨k (side f 0) + k (side f 1) + k (side f 2), ?_⟩
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The sum of the basis weights of two sides of a triangle whose three sides are different
edges is balanced. -/
theorem single_add_single_mem_triangle :
    (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ∈ balancedExponents triangle :=
  fun _ => ⟨1, rfl⟩

/-- The balanced weights do not depend on the numbering of the sides of each triangle: any
permutation of the three sides of every triangle gives the same balanced weights. -/
theorem permute_sides (side : F → Fin 3 → E) (c : F → Equiv.Perm (Fin 3)) :
    balancedExponents (fun f j => side f (c f j)) = balancedExponents side := by
  ext k
  rw [mem_iff_sum_mod_two, mem_iff_sum_mod_two]
  refine forall_congr' fun f => ?_
  rw [Equiv.sum_comp (c f) fun j => k (side f j)]

/-! ### The ideal triangle -/

/-- In the ideal triangle a weight is balanced when the sum of its three values is even. -/
theorem mem_triangle_iff (k : Fin 3 → ℤ) :
    k ∈ balancedExponents triangle ↔ Even (k 0 + k 1 + k 2) :=
  ⟨fun h => h (), fun h _ => h⟩

/-- The weight `(1, 1, 0)` of the ideal triangle is balanced. -/
theorem triangle_mem : (![1, 1, 0] : Fin 3 → ℤ) ∈ balancedExponents triangle :=
  (mem_triangle_iff _).2 (by decide)

/-- The weight `(1, 0, 0)` of the ideal triangle is not balanced. -/
theorem triangle_not_mem : (![1, 0, 0] : Fin 3 → ℤ) ∉ balancedExponents triangle := fun h =>
  absurd ((mem_triangle_iff _).1 h) (by decide)

/-- The weight `(1, 1, 1)` of the ideal triangle is not balanced. -/
theorem triangle_ones_not_mem : (![1, 1, 1] : Fin 3 → ℤ) ∉ balancedExponents triangle := fun h =>
  absurd ((mem_triangle_iff _).1 h) (by decide)

/-! ### An edge that is two sides of one triangle -/

/-- In the once-punctured monogon the repeated edge is counted twice, so a weight is balanced
exactly when its value on the other edge is even. -/
theorem mem_monogon_iff (k : Fin 2 → ℤ) : k ∈ balancedExponents monogon ↔ Even (k 1) := by
  have h : ∀ f : Unit, k (monogon f 0) + k (monogon f 1) + k (monogon f 2) = 2 * k 0 + k 1 :=
    fun _ => by
      show k 0 + k 0 + k 1 = 2 * k 0 + k 1
      ring
  constructor
  · intro hk
    have h1 := hk ()
    rw [h] at h1
    exact (Int.even_add.1 h1).1 (even_two_mul _)
  · intro hk f
    rw [h]
    exact (even_two_mul _).add hk

/-- The weight `1` on the repeated edge of the once-punctured monogon is balanced. -/
theorem monogon_mem : (![1, 0] : Fin 2 → ℤ) ∈ balancedExponents monogon :=
  (mem_monogon_iff _).2 (by decide)

/-- The weight `1` on the edge of the once-punctured monogon that is not repeated is not
balanced. -/
theorem monogon_not_mem : (![0, 1] : Fin 2 → ℤ) ∉ balancedExponents monogon := fun h =>
  absurd ((mem_monogon_iff _).1 h) (by decide)

/-! ### Several triangles -/

/-- In the once-punctured torus the weight `(1, 1, 0)` is balanced. -/
theorem torus_mem : (![1, 1, 0] : Fin 3 → ℤ) ∈ balancedExponents torus :=
  fun _ => ⟨1, rfl⟩

/-- In the once-punctured torus the weight `(1, 0, 0)` is not balanced. -/
theorem torus_not_mem : (![1, 0, 0] : Fin 3 → ℤ) ∉ balancedExponents torus := fun h =>
  absurd (h 0) (by decide)

/-- In the square a weight is balanced when both triangles have an even sum. -/
theorem mem_square_iff (k : Fin 5 → ℤ) :
    k ∈ balancedExponents square ↔ Even (k 0 + k 1 + k 4) ∧ Even (k 2 + k 3 + k 4) := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ f
    fin_cases f
    · exact h0
    · exact h1

/-- A balanced weight of the square. -/
theorem square_mem : (![1, 0, 0, 1, 1] : Fin 5 → ℤ) ∈ balancedExponents square :=
  (mem_square_iff _).2 ⟨by decide, by decide⟩

/-- A weight of the square whose sum is even on the first triangle and odd on the second is not
balanced: the condition is imposed on every triangle. -/
theorem square_not_mem : (![1, 0, 0, 0, 1] : Fin 5 → ℤ) ∉ balancedExponents square := fun h =>
  absurd ((mem_square_iff _).1 h).2 (by decide)

/-! ### Weights on the corners -/

/-- A weight is balanced exactly when, in every triangle, the weights of the three sides are the
sums of pairs of three integers `w 0`, `w 1`, `w 2`, the side `j` carrying the sum of the two
integers other than `w j`; these three integers are then determined by the weight. They are the
weights of the three branches of a train track in the triangle, `w j` being the weight of the
branch that joins the two sides other than `j`. -/
theorem mem_iff_existsUnique_branch_weights (side : F → Fin 3 → E) (k : E → ℤ) :
    k ∈ balancedExponents side ↔
      ∀ f, ∃! w : Fin 3 → ℤ,
        k (side f 0) = w 1 + w 2 ∧ k (side f 1) = w 2 + w 0 ∧ k (side f 2) = w 0 + w 1 := by
  constructor
  · intro h f
    obtain ⟨t, ht⟩ := h f
    refine ⟨![t - k (side f 0), t - k (side f 1), t - k (side f 2)], ⟨?_, ?_, ?_⟩, ?_⟩
    · show k (side f 0) = t - k (side f 1) + (t - k (side f 2))
      omega
    · show k (side f 1) = t - k (side f 2) + (t - k (side f 0))
      omega
    · show k (side f 2) = t - k (side f 0) + (t - k (side f 1))
      omega
    · rintro w ⟨h0, h1, h2⟩
      funext j
      fin_cases j
      · show w 0 = t - k (side f 0)
        omega
      · show w 1 = t - k (side f 1)
        omega
      · show w 2 = t - k (side f 2)
        omega
  · intro h f
    obtain ⟨w, ⟨h0, h1, h2⟩, -⟩ := h f
    exact ⟨w 0 + w 1 + w 2, by omega⟩

/-! ### The index of the balanced weights -/

/-- The balanced weights of the ideal triangle have index two among all weights. -/
theorem index_triangle : (balancedExponents triangle).index = 2 := by
  let φ : (Fin 3 → ℤ) →+ ZMod 2 :=
    ((Int.castAddHom (ZMod 2)).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) +
        (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)))
  have hker : balancedExponents triangle = φ.ker := by
    ext k
    rw [mem_triangle_iff, AddMonoidHom.mem_ker]
    show _ ↔ ((k 0 + k 1 + k 2 : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    rfl
  have hsurj : Function.Surjective φ := by
    intro x
    refine ⟨Pi.single 0 x.val, ?_⟩
    show (((Pi.single (0 : Fin 3) (x.val : ℤ) : Fin 3 → ℤ) 0 +
      (Pi.single (0 : Fin 3) (x.val : ℤ) : Fin 3 → ℤ) 1 +
      (Pi.single (0 : Fin 3) (x.val : ℤ) : Fin 3 → ℤ) 2 : ℤ) : ZMod 2) = x
    simp
  rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end Surface.BalancedSanity
