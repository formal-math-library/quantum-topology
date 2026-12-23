/-
Tests for the element and the regulator of four cosets.
-/
import Canon.Lemmas.Links2.Ptolemy.ShapeCosets
import Canon.Ptolemy.BlochElement
import Canon.Published2.Ptolemy.Element

/-!
# Tests for the element and the regulator of four cosets

* For a tetrahedron of a triangulation the flattenings and the element are those of the library.
* For `SL(2, ℂ)` there is one subsimplex, for `SL(1, ℂ)` there is none.
* Values: the flattenings of numbers that vanish on all edges but one.
* Every flattening is the element of four cosets of `SL(2, ℂ)`, with the same regulator.
-/

namespace Published2.Ptolemy.Sanity

open Complex Matrix

section Comparison

variable {τ : Type*} {g : TetrahedralGluing τ} {n : ℕ} {c ℓ : τ → Index 3 n → ℂ}

/-- Comparison. The flattenings of a Ptolemy assignment on a glued complex are those of the
library. -/
theorem coe_flattening (hc : c ∈ _root_.Ptolemy.variety g n)
    (hℓ : _root_.Ptolemy.IsLogarithm g c ℓ) (t : τ) (α : _root_.Ptolemy.SubsimplexIndex n) :
    (_root_.Ptolemy.flattening g hc hℓ t α).1 =
      flattening (ℓ t) (fun i => α.1 i) α.2 (.refl _) := rfl

/-- Comparison. If the numbers on a tetrahedron are the Ptolemy coordinates of four cosets, the
element of the tetrahedron in the library is the one of the cosets. -/
theorem simplexElement_eq (hc : c ∈ _root_.Ptolemy.variety g n)
    (hℓ : _root_.Ptolemy.IsLogarithm g c ℓ) (t : τ)
    {x : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n}
    (h : IsLift (k := 3) x (ℓ t)) : _root_.Ptolemy.simplexElement g hc hℓ t = element h := rfl

end Comparison

section Values

/-- Value. The flattening of the numbers that are `1` on the edge `01` and `0` on the others. -/
theorem flattening_zero_one :
    flattening (k := 3) (n := 2) (fun t => (t.1 0 * t.1 1 : ℤ)) (fun _ => 0) (by simp) (.refl _) =
      (0, 1) := by
  simp [flattening, edgePoint]

/-- Value. The flattening of the numbers that are `1` on the edge `03` and `0` on the others. -/
theorem flattening_zero_three :
    flattening (k := 3) (n := 2) (fun t => (t.1 0 * t.1 3 : ℤ)) (fun _ => 0) (by simp) (.refl _) =
      (1, 0) := by
  simp [flattening, edgePoint]

/-- Value. The flattening of the numbers that are `1` on the edge `02` and `0` on the others. -/
theorem flattening_zero_two :
    flattening (k := 3) (n := 2) (fun t => (t.1 0 * t.1 2 : ℤ)) (fun _ => 0) (by simp) (.refl _) =
      (-1, -1) := by
  simp [flattening, edgePoint]

/-- Degenerate case. For matrices of size less than two there are no subsimplices. -/
theorem element_eq_zero {n : ℕ} (hn : n < 2)
    {x : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n}
    {ℓ : Index 3 n → ℂ} (h : IsLift (k := 3) x ℓ) : element h = 0 ∧ regulator h = 0 := by
  have : IsEmpty (_root_.Ptolemy.SubsimplexIndex n) := ⟨fun α => by have := α.2; omega⟩
  exact ⟨Fintype.sum_empty _, Fintype.sum_empty _⟩

/-- There is one subsimplex for matrices of size two. -/
theorem subsingleton_subsimplexIndex_two : Subsingleton (_root_.Ptolemy.SubsimplexIndex 2) :=
  ⟨fun α β => by
    have h0 (γ : _root_.Ptolemy.SubsimplexIndex 2) (i : Fin 4) : (γ.1 i : ℕ) = 0 := by
      have h1 := γ.2
      have h2 := Finset.single_le_sum (f := fun i => (γ.1 i : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    exact Subtype.ext (funext fun i => Fin.ext ((h0 α i).trans (h0 β i).symm))⟩

/-- The flattening of the four cosets with Ptolemy coordinates `exp u`, `exp v` and `1`. -/
theorem flattening_shapeLogs (u v : ℂ) :
    flattening (shapeLogs u v) (fun _ => 0) (by simp) (.refl _) = (u, v) := by
  simp [flattening, edgePoint, shapeLogs]

/-- Example. Every flattening `(u, v)` is the element of four cosets of `SL(2, ℂ)`. -/
theorem element_shapeCosets {u v : ℂ} (h : exp u + exp v = 1) :
    element (isLift_shapeLogs h) = ExtendedBloch.PreBlochGroup.symbol ⟨(u, v), h⟩ := by
  have := subsingleton_subsimplexIndex_two
  rw [element, Fintype.sum_subsingleton _ ⟨fun _ => 0, by simp⟩]
  exact congrArg _ (Subtype.ext (flattening_shapeLogs u v))

/-- Example. The regulator of these four cosets is the one of the flattening `(u, v)`. -/
theorem regulator_shapeCosets {u v : ℂ} (h : exp u + exp v = 1) :
    regulator (isLift_shapeLogs h) = ExtendedBloch.regulator ⟨(u, v), h⟩ := by
  have := subsingleton_subsimplexIndex_two
  rw [regulator, Fintype.sum_subsingleton _ ⟨fun _ => 0, by simp⟩]
  exact congrArg _ (Subtype.ext (flattening_shapeLogs u v))

end Values

end Published2.Ptolemy.Sanity
