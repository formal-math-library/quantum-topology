/-
Theories that see only the evaluations of what a cube shows.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.GraphTheory

/-!
# Substitution in a theory

The vector of a filling in a graph theory, and the passage from linear relations between closed
values of cube families to relations between vectors.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory.vector`: the vector of a filling.
* `BordismPresentation.ModularFunctor.RespectsEval θ Th`: the closed values of cube families with
  an end see only the evaluations.

## Main results

* `BordismPresentation.ModularFunctor.RespectsEval.sum_smul_vector_eq_zero`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace GraphTheory

variable (Th : GraphTheory C) {X Y : Cob (cobordismLaws C)}

/-- The vector of a filling. -/
def vector (f : 𝟙_ (Cob (cobordismLaws C)) ⟶ X) : Th.functor.obj X :=
  (Th.monoidal.εIso.hom ≫ Th.functor.map f) (1 : ℂ)

/-- The functor moves vectors to vectors. -/
theorem map_vector (f : 𝟙_ (Cob (cobordismLaws C)) ⟶ X) (g : X ⟶ Y) :
    Th.functor.map g (Th.vector f) = Th.vector (f ≫ g) := by
  simp [vector]

/-- A closed cobordism gives the multiple by its value of the vector of the empty one. -/
theorem vector_closed (f : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C))) :
    Th.vector f = Th.value f • (Th.monoidal.εIso.hom : _ ⟶ _) (1 : ℂ) := by
  have h : Th.monoidal.εIso.hom ≫ Th.functor.map f =
      Th.value f • Th.monoidal.εIso.hom := by
    have e := congrArg (fun φ => φ ≫ Th.monoidal.εIso.hom) (Th.map_closed f)
    simpa [Linear.smul_comp] using e
  rw [vector, h]
  rfl

end GraphTheory

/-- The values of a theory see only the evaluations: a linear relation between those of
expressions with some end holds between the values of all admissible closed cube families with
these expressions. -/
def RespectsEval [Preadditive C] [Linear ℂ C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (Th : GraphTheory C) : Prop :=
  ∀ {ι : Type} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    (E : ι → RibbonDiagramB C X Y) (c : ι → ℂ),
    RibbonDiagramB.ends X ++ RibbonDiagramB.ends Y ≠ [] →
    ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 →
    ∀ (V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (hV : ∀ a, (V a).IsAdmissible), IsCubeFamily V E →
      ∑ a, c a * Th.value
        (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (V a) (hV a)) = 0

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **Replacement in a cube.** A linear relation between evaluations holds between the vectors of
every cube family of fillings. -/
theorem RespectsEval.sum_smul_vector_eq_zero (h : RespectsEval θ Th) {ι : Type} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y} (c : ι → ℂ)
    (hends : RibbonDiagramB.ends X ++ RibbonDiagramB.ends Y ≠ [])
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) {T : Cob (cobordismLaws C)}
    {W : ι → DecoratedCobordism DecoratedSurface.empty T.surface} (hW : IsCubeFamily W E)
    (hA : ∀ a, (W a).IsAdmissible) :
    ∑ a, c a • Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (W a) (hA a)) = 0 := by
  refine Th.separates T _ fun g => ?_
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk g
  simp only [map_sum, map_smul, Th.map_vector, Th.vector_closed, smul_smul]
  rw [← Finset.sum_smul]
  let V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty :=
    fun a => (Cob.glue ⟨W a, hA a⟩ ⟨N, hN⟩).1
  have hV : ∀ a, (W a).IsGluing N (V a) := fun a => Cob.isGluing_glue ⟨W a, hA a⟩ ⟨N, hN⟩
  have hVA : ∀ a, (V a).IsAdmissible := fun a => (Cob.glue ⟨W a, hA a⟩ ⟨N, hN⟩).2
  have e : ∀ a, Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (W a) (hA a) ≫ Cob.homMk N hN =
      Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (V a) (hVA a) := fun a =>
    Cob.homMk_comp (hA a) hN (hVA a) (hV a)
  simp only [e]
  rw [h E c hends hsum V hVA (hW.glued_left hV), zero_smul]

end BordismPresentation.ModularFunctor

end
