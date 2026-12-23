/-
The theory of a modular category sees only evaluations.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallVector
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory

/-!
# Substitution in the theory of a modular category

All objects of a modular category are projective, so a linear relation between evaluations of
expressions with an end holds between the closed values of every cube family.

## Main results

* `BordismPresentation.ModularFunctor.allProjective`: every object is projective.
* `BordismPresentation.ModularFunctor.HasInvariantValue.respectsEval`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open TensorCat
open RibbonDiagramB.OtherBridge (line)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Every object of a modular category is projective. -/
theorem allProjective [RightRigidCategory C] (h : IsModular ℂ θ) : AllProjective C := fun X =>
  have := h.1.1
  projective_of_isSemisimple_of_isLocallyFinite ℂ X

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [Fintype (TensorCat.SimpleClass C)]

/-- The theory of a modular category respects evaluations. -/
theorem HasInvariantValue.respectsEval {I : InvariantData θ} {D : ℂ} {T : GraphTheory C}
    (h : IsModular ℂ θ) (hT : HasInvariantValue I D T) : RespectsEval θ T := by
  intro ι _ X Y E c hends hsum V hV hfam
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨Z, hZ, hval⟩ := hT.exists_value_homMk
  have hP : ∃ e ∈ (line X).ends ++ (line Y).ends,
      Projective e.1 := by
    rw [RibbonDiagramB.OtherBridge.ends_line, RibbonDiagramB.OtherBridge.ends_line]
    obtain ⟨e, l, he⟩ := List.exists_cons_of_ne_nil hends
    exact ⟨e, he ▸ List.mem_cons_self, allProjective h _⟩
  have hv : ∀ a, T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (V a) (hV a)) =
      Z (V a) := fun a => hval (V a) (hV a)
  simp only [hv]
  exact hZ.sum_mul_eq_zero_of_isCubeFamily isFiniteTensorCategory_of_isFusion h1 h.1.2
    (isDistinguishedInvertible_unit h) I.isMul I.isCounit I.isIntegral.2 I.isTrace hP c hsum
    hfam hV

end BordismPresentation.ModularFunctor

end
