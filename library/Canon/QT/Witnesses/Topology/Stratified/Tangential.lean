import Canon.Topology.Stratified.Tangential
import Canon.Topology.Stratified.Tangential.Sanity

open CategoryTheory MonoidalCategory TangentialStructure

namespace QT.Witnesses.Topology.Stratified.Tangential

/-- The object `ℝ³ = EuclideanSpace ℝ (Fin 3)` of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10. -/
def realThree : VectInj := ⟨3⟩

/-- The underlying vector space of `realThree` is three-dimensional. -/
theorem finrank_space_realThree : Module.finrank ℝ realThree.space = 3 :=
  finrank_euclideanSpace_fin

/-- The unstructured tangential structure `id : Vectinj → Vectinj`, the terminal object of
`Cat_∞/Vectinj`: a lift along it is no structure at all.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10. -/
noncomputable def idStr : TangentialStructure :=
  ⟨VectInj.Simplicial, EnrichedFunctor.id SSet.{0} _⟩

/-- The structure functor of `idStr` is the identity on objects. -/
theorem idStr_obj (V : VectInj.Simplicial) : idStr.toVectInj.obj V = V := rfl

/-- The maps of `edgeConst`, sending every hom-simplex to the identity of `ℝ¹`. -/
noncomputable def edgeConstMap (a b : Bool) : edgeHom a b ⟶ (edgeObj ⟶[SSet.{0}] edgeObj) :=
  CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj

/-- The tangent functor of the interval, the walking edge `0 → 1` sent constantly to `ℝ¹`
(both objects to `ℝ¹`, the edge `Δ[1]` to the constant path at `id`). -/
noncomputable def edgeConst :
    @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched VectInj.Simplicial _ :=
  letI := edgeEnriched
  { obj _ := edgeObj
    map := edgeConstMap
    map_id a := by
      change edgeId a ≫ CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj = _
      rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
        (edgeId a ≫ CartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
    map_comp a b c := by
      change edgeComp a b c ≫ CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj =
        ((CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj) ⊗ₘ
          (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj)) ≫ eComp SSet.{0} _ _ _
      rw [← tensorHom_comp_tensorHom, Category.assoc, eId_tensorHom_eComp]
      simp only [← Category.assoc]
      exact congrArg (· ≫ eId SSet.{0} edgeObj) (CartesianMonoidalCategory.toUnit_unique _ _) }

/-- The functor from the walking edge to the point `∗ = (framed 1).carrier`. -/
noncomputable def edgeToPoint :
    @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched (framed 1).carrier _ :=
  letI := edgeEnriched
  { obj _ := ()
    map _ _ := CartesianMonoidalCategory.toUnit _
    map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
    map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _ }

/-- A `1`-framing of the interval: the walking edge `0 → 1` (hom `Δ[1]`) with tangent functor
constant at `ℝ¹` lifts along the `1`-framing `framed 1`, by the functor to the point and the
identity of `ℝ¹` at both objects; naturality holds against the nondegenerate `1`-simplex of
`Hom(0, 1)`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (remaining sentences), p. 10. -/
noncomputable def intervalFraming : @Lift (framed 1) Bool edgeEnriched edgeConst :=
  letI := edgeEnriched
  Lift.ofStrict (τ := framed 1) (T := edgeConst) edgeToPoint
    { app _ := eId SSet.{0} edgeObj
      naturality _ _ := (unitBraiding_tensorHom_eId_eComp _).trans
        (eId_tensorHom_eComp _).symm }
    { app _ := eId SSet.{0} edgeObj
      naturality _ _ := (unitBraiding_tensorHom_eId_eComp _).trans
        (eId_tensorHom_eComp _).symm }
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)

end QT.Witnesses.Topology.Stratified.Tangential

