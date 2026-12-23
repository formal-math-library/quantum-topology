/-
Handle cobordisms with linearly related expressions on the arc.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Substitution

/-!
# Linear relations of the maps of a cube family

In a theory that respects evaluations, a linear relation between the evaluations of the
expressions of a cube family of cobordisms holds between the maps that the theory gives to them.

## Main results

* `BordismPresentation.ModularFunctor.RespectsEval.sum_smul_map_eq_zero`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **Replacement in a cube, as maps.** A linear relation between evaluations holds between the
maps of every cube family of cobordisms with these expressions. -/
theorem RespectsEval.sum_smul_map_eq_zero (h : RespectsEval θ Th) {ι : Type} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y} (c : ι → ℂ)
    (hends : RibbonDiagramB.ends X ++ RibbonDiagramB.ends Y ≠ [])
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) {S T : Cob (cobordismLaws C)}
    {W : ι → DecoratedCobordism S.surface T.surface} (hW : IsCubeFamily W E)
    (hA : ∀ a, (W a).IsAdmissible) (x : Th.functor.obj S) :
    ∑ a, c a • Th.functor.map (Cob.homMk (W a) (hA a)) x = 0 := by
  have hx := (Th.span S).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
    let V := fun a => (Cob.glue ⟨M, hM⟩ ⟨W a, hA a⟩).1
    have hV : ∀ a, M.IsGluing (W a) (V a) := fun a => Cob.isGluing_glue ⟨M, hM⟩ ⟨W a, hA a⟩
    have hVA : ∀ a, (V a).IsAdmissible := fun a => (Cob.glue ⟨M, hM⟩ ⟨W a, hA a⟩).2
    have e : ∀ a, Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) M hM ≫ Cob.homMk (W a) (hA a) =
        Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (V a) (hVA a) := fun a =>
      Cob.homMk_comp hM (hA a) (hVA a) (hV a)
    show ∑ a, c a • Th.functor.map (Cob.homMk (W a) (hA a))
      (Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) M hM)) = 0
    simp only [Th.map_vector, e]
    exact h.sum_smul_vector_eq_zero c hends hsum (hW.glued_right hV) hVA
  | zero => simp
  | add y z _ _ hy hz => simp [smul_add, Finset.sum_add_distrib, hy, hz]
  | smul r y _ hy =>
    simp only [map_smul, smul_comm (c _) r, ← Finset.smul_sum, hy, smul_zero]

end BordismPresentation.ModularFunctor

end
