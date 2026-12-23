import Canon.Published3.TensorCat.GradedLine
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for the graded lines

* The component of `δ_g` in degree `x` is a line for `x = g` and vanishes otherwise.
* The morphisms from `δ_g` to `δ_h` form a line for `g = h` and vanish otherwise.
* The tensor product of `δ_g` and `δ_h` is `δ_{gh}`, and the unit object is `δ_1`.
* Over a field, the graded lines are simple, and every simple object is a graded line of exactly one
  degree.
-/

namespace Published3.GradedLineTest

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

section Ring

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The number of basis vectors of `δ_g` in degree `x`. -/
theorem card_deg_gradedLine [DecidableEq G] (g x : G) :
    Nat.card {i : (gradedLine k ω g).ι // (gradedLine k ω g).deg i = x} = if x = g then 1 else 0 := by
  split_ifs with h
  · subst h
    exact @Nat.card_unique _ ⟨⟨PUnit.unit, rfl⟩⟩
      ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
  · have : IsEmpty {i : (gradedLine k ω g).ι // (gradedLine k ω g).deg i = x} :=
      ⟨fun a => h a.2.symm⟩
    exact Nat.card_of_isEmpty

/-- The graded lines multiply as the elements of the group. -/
theorem nonempty_gradedLine_tensor_gradedLine_iso (g h : G) :
    Nonempty (gradedLine k ω g ⊗ gradedLine k ω h ≅ gradedLine k ω (g * h)) :=
  ⟨VecG.monoIso (X := VecG.single k ω g ⊗ VecG.single k ω h) (Y := VecG.single k ω (g * h))
    (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1⟩

/-- The unit object is the line in degree one. -/
theorem nonempty_unit_iso_gradedLine : Nonempty (𝟙_ (VecG k ω) ≅ gradedLine k ω 1) :=
  ⟨Iso.refl _⟩

end Ring

section Field

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The morphisms between two graded lines. -/
theorem finrank_gradedLine_hom_gradedLine [DecidableEq G] (g h : G) :
    Module.finrank k (gradedLine k ω g ⟶ gradedLine k ω h) = if g = h then 1 else 0 :=
  VecG.finrank_single_hom_single g h

/-- A graded line is a simple object. -/
theorem simple_gradedLine (g : G) : Simple (gradedLine k ω g) :=
  VecG.single_simple g

/-- Every simple object is a graded line, of exactly one degree. -/
theorem existsUnique_nonempty_iso_gradedLine (X : VecG k ω) [Simple X] :
    ∃! g : G, Nonempty (X ≅ gradedLine k ω g) := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
  have e : X ≅ VecG.single k ω (X.deg i) := (asIso (VecG.incl X i)).symm
  exact ⟨X.deg i, ⟨e⟩, fun g ⟨e'⟩ => (VecG.single_iso_iff.1 ⟨e.symm ≪≫ e'⟩).symm⟩

end Field

end Published3.GradedLineTest
