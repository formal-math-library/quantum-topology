import Canon.Topology.Stratified.VariFraming.Bundle
import Canon.Models.EuclideanStrictFraming
import Canon.Models.OneLoopScale
import Canon.Models.ExitCollage
import Canon.Lemmas.ComplementaryLemmas.ExitTangent.Fibrations

namespace Stratified.VariFramingBundleExamples

open CategoryTheory MonoidalCategory SimplicialCategory
open VectInj.Framed EuclideanStrictFraming

/-- A square with identity sides on the left is a pullback (in simplicial sets). -/
theorem isPullback_id_left {A B : SSet.{0}} (f : A ⟶ B) (h : B = B) :
    IsPullback f (𝟙 A) (𝟙 B ≫ eqToHom h) f := by
  rw [eqToHom_refl, Category.comp_id]
  exact IsPullback.of_vert_isIso ⟨by simp⟩

/-- A formal inhabitant of the record of Theorem 2.9: `Exit = Bun = Vectinj`, `T` the identity,
closed and embedding morphisms the isomorphisms (the identity is a localization there), `dim` the
rank. Not an exit-path category of stratified spaces. -/
noncomputable def vectInjExit : ExitTangent where
  Exit := VectInj.Simplicial
  Bun := VectInj.Simplicial
  proj := EnrichedFunctor.id SSet.{0} _
  isDwyerKanFibration_proj := ComplementaryLemmas.ExitTangent.isDwyerKanFibration_id _
  closed := MorphismProperty.isomorphisms _
  embedding := MorphismProperty.isomorphisms _
  tangent := EnrichedFunctor.id SSet.{0} _
  isLocalization := ComplementaryLemmas.ExitTangent.isLocalization_id _ (sup_le le_rfl le_rfl)
  dim := VectInj.dimension
  dim_tangent _ := rfl

/-- The localization clause bites: `ε : ℤ≥0 → Vectinj` is not a localization at all morphisms of
`ℤ≥0`, since the image of `0 ≤ 1` would be invertible and `Vectinj` has no map `ℝ¹ → ℝ⁰`. So
`(ℤ≥0, ε)` with every morphism closed is no record of Theorem 2.9. -/
theorem not_isLocalization_euclidean_top :
    ¬ NatPoset.euclidean.homotopyCategoryMap.IsLocalization ⊤ := by
  intro hL
  let a : HomotopyCategory NatPoset.Simplicial := (⟨0⟩ : NatPoset)
  let b : HomotopyCategory NatPoset.Simplicial := (⟨1⟩ : NatPoset)
  let v := (TopCat.toSSetObjEquiv (TopCat.of {_u : Unit // (0 : ℕ) ≤ 1})
    (Opposite.op (SimplexCategory.mk 0))).symm (ContinuousMap.const _ ⟨(), Nat.zero_le 1⟩)
  let f : a ⟶ b := SSet.π₀.mk v
  have hinv := Localization.inverts NatPoset.euclidean.homotopyCategoryMap ⊤ f trivial
  have key : ∀ g : NatPoset.euclidean.homotopyCategoryMap.obj b ⟶
      NatPoset.euclidean.homotopyCategoryMap.obj a, False := fun g => by
    induction g using SSet.π₀.rec with
    | mk w =>
      let z : stdSimplex ℝ (Fin 1) := default
      exact absurd (VectInj.Framed.dim_le_of_injective (TopCat.toSSetObjEquiv _ _ w z).2)
        (by decide)
  exact key (inv (NatPoset.euclidean.homotopyCategoryMap.map f))

/-- A bundle over `vectInjExit` whose base is `ℤ≥0`, classified by `ε`, with `Exit(X) = ℤ≥0` and
`Exit(X) → Exit` equal to `ε`: the pullback of the identity along `ε`. -/
noncomputable def natBundle : vectInjExit.Bundle NatPoset.Simplicial where
  ExitX := NatPoset.Simplicial
  classify := NatPoset.euclidean
  base := EnrichedFunctor.id SSet.{0} _
  fiberwise := NatPoset.euclidean
  comm_obj _ := rfl
  existsUnique_obj k _ h := ⟨k, ⟨rfl, h.symm⟩, fun _ hy => hy.1⟩
  isPullback_map _ _ := isPullback_id_left _ _

/-- The bundle over `vectInjExit` whose base is `Vectinj` itself, classified by the identity. -/
noncomputable def idBundle : vectInjExit.Bundle VectInj.Simplicial where
  ExitX := VectInj.Simplicial
  classify := EnrichedFunctor.id SSet.{0} _
  base := EnrichedFunctor.id SSet.{0} _
  fiberwise := EnrichedFunctor.id SSet.{0} _
  comm_obj _ := rfl
  existsUnique_obj k _ h := ⟨k, ⟨rfl, h.symm⟩, fun _ hy => hy.1⟩
  isPullback_map _ _ := isPullback_id_left _ _

/-- The bundle over `vectInjExit` whose base is `[n]`, classified by display (2). -/
noncomputable def boundedBundle (n : ℕ) :
    vectInjExit.Bundle (TransportEnrichment TopCat.toSSet.{0} (Bounded n)) where
  ExitX := TransportEnrichment TopCat.toSSet.{0} (Bounded n)
  classify := bounded n
  base := EnrichedFunctor.id SSet.{0} _
  fiberwise := bounded n
  comm_obj _ := rfl
  existsUnique_obj k _ h := ⟨k, ⟨rfl, h.symm⟩, fun _ hy => hy.1⟩
  isPullback_map _ _ := isPullback_id_left _ _

/-- Composing an enriched functor with the identity gives it back. -/
theorem comp_id_eq {E : Type} [EnrichedCategory SSet.{0} E]
    (F : EnrichedFunctor SSet.{0} E VectInj.Simplicial) :
    EnrichedFunctor.comp SSet.{0} F (EnrichedFunctor.id SSet.{0} _) = F := by
  cases F
  simp only [EnrichedFunctor.comp, EnrichedFunctor.id, Category.comp_id]

/-- `Tπ` of `natBundle` is `ε`: at `ℤ≥0 ∋ 3` it is `ℝ³`, not `ℝ⁰` (the rank, not the base). -/
theorem natBundle_tangent_obj_three : natBundle.tangent.obj ⟨3⟩ = ⟨3⟩ := by
  rw [ExitTangent.Bundle.tangent]
  exact congrArg (fun F => F.obj (⟨3⟩ : NatPoset.Simplicial)) (comp_id_eq NatPoset.euclidean)

/-- `ε_π` of `natBundle`, through the printed `dim`, is `ℝ³` at `3`. -/
theorem natBundle_dimensionBundle_obj_three :
    natBundle.dimensionBundle.obj ⟨3⟩ = (⟨3⟩ : VectInj) := rfl

/-- `ε_π` of `idBundle`, through the printed `dim` (here the rank), is `ℝ²` at `ℝ²`. -/
theorem idBundle_dimensionBundle_obj_two :
    idBundle.dimensionBundle.obj (show VectInj.Simplicial from ⟨2⟩) = (⟨2⟩ : VectInj) := rfl

/-- The vertex `-id` of the mapping space `ℝ¹ → ℝ¹` of `Vectinj`. -/
noncomputable def negOne : ((show VectInj.Simplicial from ⟨1⟩) ⟶[SSet.{0}]
    (show VectInj.Simplicial from ⟨1⟩)).obj (Opposite.op (SimplexCategory.mk 0)) :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _
    (⟨-ContinuousLinearMap.id ℝ _, fun x y h => neg_injective (by simpa using h)⟩ :
      {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f}))

/-- `ε_π` of `idBundle` at the vertex `-id` of `ℝ¹ → ℝ¹` is the standard inclusion, the identity:
the dimension bundle forgets the map (`ℤ≥0` is a poset). -/
theorem idBundle_dimensionBundle_negOne :
    (TopCat.toSSetObjEquiv _ _ ((idBundle.dimensionBundle.map (show VectInj.Simplicial from ⟨1⟩)
      (show VectInj.Simplicial from ⟨1⟩)).app _ negOne) default).1 =
      ContinuousLinearMap.id ℝ _ :=
  pad_self 1

/-- `Tπ` of `idBundle` at the vertex `-id` of `ℝ¹ → ℝ¹` is `-id`: so `ε_π` and `Tπ` differ
there (a vari-framing must identify them up to a coherent identification, which fails). -/
theorem idBundle_tangent_negOne :
    (TopCat.toSSetObjEquiv _ _ ((idBundle.tangent.map (show VectInj.Simplicial from ⟨1⟩)
      (show VectInj.Simplicial from ⟨1⟩)).app _ negOne) default).1 =
      -ContinuousLinearMap.id ℝ _ := by
  change (TopCat.toSSetObjEquiv _ _ negOne default).1 = _
  simp only [negOne, Equiv.apply_symm_apply, ContinuousMap.const_apply]
  rfl

/-- The `Bundle` record, the identity and `ε_π`: at `idBundle`, `ε_π ≠ Tπ`. -/
theorem idBundle_dimensionBundle_ne_tangent_negOne :
    (TopCat.toSSetObjEquiv _ _ ((idBundle.dimensionBundle.map (show VectInj.Simplicial from ⟨1⟩)
      (show VectInj.Simplicial from ⟨1⟩)).app _ negOne) default).1 ≠
    (TopCat.toSSetObjEquiv _ _ ((idBundle.tangent.map (show VectInj.Simplicial from ⟨1⟩)
      (show VectInj.Simplicial from ⟨1⟩)).app _ negOne) default).1 := by
  rw [idBundle_dimensionBundle_negOne, idBundle_tangent_negOne]
  have key : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) ≠
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    intro h
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
      f (EuclideanSpace.single 0 1) 0) h
    norm_num at this
  exact key

/-- The fibrancy statement of the model bites on every mapping space: it holds exactly when each
map of mapping spaces of the endpoint functor is a Kan fibration. -/
theorem isFibrantModel_iff :
    IsFibrantModel ↔ ∀ a b : VectInj.Framed.Simplicial, SSet.modelCategoryQuillen.J.rlp
      ((EnrichedFunctor.transport TopCat.toSSet endpointTop).map a b) :=
  isDwyerKanFibration_endpoint_iff

/-- The `[n]` form of the fibrancy statement, on every mapping space. -/
theorem isFibrantModelAtMost_iff (n : ℕ) :
    IsFibrantModelAtMost n ↔
      ∀ a b : TransportEnrichment TopCat.toSSet.{0} (AtMost n), SSet.modelCategoryQuillen.J.rlp
        ((EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).map a b) :=
  isDwyerKanFibration_endpointAtMost_iff n

/-- The definition at `natBundle`: `ε` over `ℤ≥0` is vari-framed. -/
theorem nonempty_variFraming_natBundle : Nonempty (VariFraming natBundle) := by
  unfold VariFraming ExitTangent.Bundle.tangent
  change Nonempty (TangentialStructure.Lift tangential
    (EnrichedFunctor.comp SSet.{0} NatPoset.euclidean (EnrichedFunctor.id SSet.{0} _)))
  rw [comp_id_eq]
  exact ⟨liftOfStrict framing⟩

/-- The unwinding applied at `natBundle`: every vari-framing has a frame of `ℝ³`, the printed
dimension at `3`. -/
theorem variFraming_natBundle_dim_three (L : VariFraming natBundle) :
    ∃ x : L.source, (L.functor.obj x).dim = 3 := by
  obtain ⟨x, hx⟩ := L.exists_source_dim (⟨3⟩ : NatPoset.Simplicial)
  exact ⟨x, (VariFraming.dim_functor_obj L x).trans
    (hx.trans (congrArg VectInj.dim natBundle_tangent_obj_three))⟩

/-- The unwinding with the printed `dim` applied at `natBundle`: a frame over `n` is of `ℝⁿ`. -/
theorem variFraming_natBundle_dim_eq (L : VariFraming natBundle) (x : L.source) :
    (L.functor.obj x).dim = (show NatPoset from L.proj.obj x).val :=
  VariFraming.dim_functor_obj_eq L x

/-- The unwinding with `ε_π` applied at `natBundle`: a vari-framing followed by the endpoint of
the model is `ℝ³` at an object over `3`, the value of `ε_π` there. -/
theorem variFraming_natBundle_toVectInj_three (L : VariFraming natBundle) (x : L.source)
    (hx : L.proj.obj x = (⟨3⟩ : NatPoset.Simplicial)) :
    VectInj.Framed.tangential.toVectInj.obj (L.functor.obj x) = (⟨3⟩ : VectInj) := by
  refine (VariFraming.toVectInj_obj_eq_dimensionBundle_obj L x).trans ?_
  rw [hx]
  exact natBundle_dimensionBundle_obj_three

/-- At `natBundle`, `ε_π` is `Tπ` on objects (at `3`). -/
theorem natBundle_dimensionBundle_eq_tangent_three :
    natBundle.dimensionBundle.obj (⟨3⟩ : NatPoset.Simplicial) = natBundle.tangent.obj ⟨3⟩ :=
  ExitTangent.Bundle.dimensionBundle_obj_eq_tangent_obj natBundle _

/-- No record of Theorem 2.9 has its tangent ranks bounded by any `n`: the localization clause
reaches rank `n + 1`. So `Exit` is never the exit-path category of one stratified space (a smooth
`ℝⁿ`, or a space with two strata of dimensions `0` and `n`), whose ranks are at most `n`. -/
theorem not_tangent_dim_le (U : ExitTangent) (n : ℕ) :
    ¬ ∀ e : U.Exit, (U.tangent.obj e).dim ≤ n := by
  intro h
  obtain ⟨e, he⟩ := U.exists_tangent_obj_dim (n + 1)
  have := h e
  omega

/-- Non-example: the identity of `Vectinj` (the bundle `idBundle`) has no vari-framing, though
its rank is its `dim`: the monodromy `-1` of `ℝ¹` is not undone by any Moore path of frames. -/
theorem isEmpty_variFraming_idBundle : IsEmpty (VariFraming idBundle) := by
  unfold VariFraming ExitTangent.Bundle.tangent
  change IsEmpty (TangentialStructure.Lift tangential
    (EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.id SSet.{0} VectInj.Simplicial)
      (EnrichedFunctor.id SSet.{0} _)))
  rw [comp_id_eq]
  exact isEmpty_lift_id

/-- The bundle over `vectInjExit` whose base is the free category on one loop, classified by the
one-loop `scale` (`loop ↦ 2 • id` on `ℝ¹`). -/
noncomputable def scaleBundle :
    vectInjExit.Bundle (TransportEnrichment TopCat.toSSet.{0} OneLoopModel.OneLoop) where
  ExitX := TransportEnrichment TopCat.toSSet.{0} OneLoopModel.OneLoop
  classify := OneLoopModel.scale
  base := EnrichedFunctor.id SSet.{0} _
  fiberwise := OneLoopModel.scale
  comm_obj _ := rfl
  existsUnique_obj k _ h := ⟨k, ⟨rfl, h.symm⟩, fun _ hy => hy.1⟩
  isPullback_map _ _ := isPullback_id_left _ _

/-- `Tπ` of `scaleBundle` is the one-loop `scale`, which has no strict vari-framing: the
vari-framing is wider than the strict one. -/
theorem scaleBundle_tangent : scaleBundle.tangent = OneLoopModel.scale :=
  comp_id_eq _

/-- The one-loop `scale` bundle is vari-framed (the loop `2 • id` lies in the identity component
of `GL₁`): a vari-framing that is not strict. -/
theorem nonempty_variFraming_scaleBundle : Nonempty (VariFraming scaleBundle) := by
  unfold VariFraming
  rw [scaleBundle_tangent]
  exact ⟨OneLoopModel.scaleLift⟩

/-- The strict special case maps in: the vari-framing of `natBundle` from the strict one
sends `5` to the frame of `ℝ⁵`. -/
theorem ofStrict_natBundle_obj_five :
    ((VariFraming.ofStrict (π := natBundle)
      (by
        unfold ExitTangent.Bundle.tangent
        change StrictVariFraming
          (EnrichedFunctor.comp SSet.{0} NatPoset.euclidean (EnrichedFunctor.id SSet.{0} _))
        rw [comp_id_eq]
        exact framing)).functor.obj (⟨5⟩ : NatPoset.Simplicial)).dim = 5 :=
  rfl

/-- The `[n]` form at `boundedBundle n`: display (2) over `[n]` is `n`-vari-framed. -/
theorem nonempty_variFramingAtMost_boundedBundle (n : ℕ) :
    Nonempty (VariFramingAtMost n (boundedBundle n)) := by
  unfold VariFramingAtMost ExitTangent.Bundle.tangent
  change Nonempty (TangentialStructure.Lift (tangentialAtMost n)
    (EnrichedFunctor.comp SSet.{0} (bounded n) (EnrichedFunctor.id SSet.{0} _)))
  rw [comp_id_eq]
  exact ⟨liftOfStrictAtMost (boundedFraming n) n (bounded_obj_dim_le n)⟩

/-- The `[n]` unwinding applied at `boundedBundle 2` (which is `2`-vari-framed): every
`2`-vari-framing has, for `k ≤ 2`, a frame of `ℝᵏ`, and the rank of `Tπ` there is at most `2`. -/
theorem variFramingAtMost_boundedBundle_dim (L : VariFramingAtMost 2 (boundedBundle 2))
    (k : TransportEnrichment TopCat.toSSet.{0} (Bounded 2)) :
    ∃ x : L.source, (L.functor.obj x).1.dim = ((boundedBundle 2).tangent.obj k).dim ∧
      ((boundedBundle 2).tangent.obj k).dim ≤ 2 := by
  obtain ⟨x, hx⟩ := L.exists_source_dim k
  exact ⟨x, (VariFramingAtMost.dim_functor_obj L x).trans hx,
    hx ▸ VariFramingAtMost.tangent_dim_le L x⟩

/-- The comparison at `boundedBundle 2`: a `2`-vari-framing is a vari-framing, whose frames have
the dimensions of `Tπ` (a comparison that dropped the identification, or changed the functor,
would not keep this). -/
theorem toVariFraming_boundedBundle_dim (L : VariFramingAtMost 2 (boundedBundle 2))
    (x : L.source) :
    (L.toVariFraming.functor.obj x).dim = ((boundedBundle 2).tangent.obj (L.proj.obj x)).dim :=
  VariFraming.dim_functor_obj L.toVariFraming x

/-- The comparison back, at `boundedBundle 2`: the vari-framing obtained from a `2`-vari-framing
is again a `2`-vari-framing, since the rank of `Tπ` is at most `2`. -/
theorem nonempty_toAtMost_boundedBundle :
    Nonempty (VariFramingAtMost 2 (boundedBundle 2)) := by
  obtain ⟨L⟩ := nonempty_variFramingAtMost_boundedBundle 2
  exact ⟨L.toVariFraming.toAtMost 2 (bounded_obj_dim_le 2)⟩

/-- AFR's ⸤exactly the same⸥ at `boundedBundle 2`: through the equivalence, every vari-framing of
display (2) over `[2]` is a `2`-vari-framing whose frame over `k` has dimension `k`. -/
theorem equivAtMost_boundedBundle_symm_dim (L : VariFraming (boundedBundle 2))
    (x : ((VariFraming.equivAtMost 2 (bounded_obj_dim_le 2)).symm L).source) :
    (((VariFraming.equivAtMost 2 (bounded_obj_dim_le 2)).symm L).functor.obj x).1.dim =
      (show Bounded 2 from
        ((VariFraming.equivAtMost 2 (bounded_obj_dim_le 2)).symm L).proj.obj x).1.val :=
  VariFramingAtMost.dim_functor_obj (π := boundedBundle 2)
    ((VariFraming.equivAtMost 2 (bounded_obj_dim_le 2)).symm L) x

/-- The `[n]` form bites: `ε` over all of `ℤ≥0` has no `2`-vari-framing (the rank `3` at `3`
exceeds `2`), though it has a vari-framing. -/
theorem isEmpty_variFramingAtMost_two_natBundle : IsEmpty (VariFramingAtMost 2 natBundle) :=
  ⟨fun L => by
    obtain ⟨x, hx⟩ := L.exists_source_dim (⟨3⟩ : NatPoset.Simplicial)
    have h := VariFramingAtMost.tangent_dim_le L x
    rw [hx, natBundle_tangent_obj_three] at h
    exact absurd h (by decide)⟩

/-- The point with tangent space `ℝ⁰` lifts along the model: the object `(0, 1)`, with the
identity of `ℝ⁰` as the identification. -/
theorem nonempty_lift_framed_zero :
    Nonempty (TangentialStructure.Lift tangential (TangentialStructure.framed 0).toVectInj) := by
  let a : VectInj.Framed := ⟨0, .refl ℝ _⟩
  let F : EnrichedFunctor SSet.{0} (TangentialStructure.framed 0).carrier tangential.carrier :=
    { obj _ := a
      map _ _ := eId SSet.{0} (C := VectInj.Framed.Simplicial) a
      map_id _ := Category.id_comp _
      map_comp _ _ _ := (eId_tensorHom_eComp (D := VectInj.Framed.Simplicial) (P := a) (Q := a)
        (eId SSet.{0} (C := VectInj.Framed.Simplicial) a)).symm }
  have h : (EnrichedFunctor.comp SSet.{0} F tangential.toVectInj).map () () =
      (TangentialStructure.framed 0).toVectInj.map () () :=
    tangential.toVectInj.map_id a
  exact ⟨TangentialStructure.Lift.ofStrict (τ := tangential) F
      { app X := eId SSet.{0} ((TangentialStructure.framed 0).toVectInj.obj X)
        naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
          ((congrArg ((λ_ _).hom ≫ ·) h).trans (eId_tensorHom_eComp _).symm) }
      { app X := eId SSet.{0} ((TangentialStructure.framed 0).toVectInj.obj X)
        naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
          ((congrArg ((λ_ _).hom ≫ ·) h.symm).trans (eId_tensorHom_eComp _).symm) }
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)⟩

section Point

attribute [local instance] TangentialStructure.pointEnriched

/-- A stratified space over `vectInjExit`, read as `X → ∗`: a point, with `T_X = ℝ⁰`. -/
noncomputable def pointSpace : vectInjExit.Space where
  ExitX := Unit
  classify := (TangentialStructure.framed 0).toVectInj
  base := EnrichedFunctor.id SSet.{0} Unit
  fiberwise := (TangentialStructure.framed 0).toVectInj
  comm_obj _ := rfl
  existsUnique_obj k _ h := ⟨k, ⟨rfl, h.symm⟩, fun _ hy => hy.1⟩
  isPullback_map _ _ := isPullback_id_left _ _

/-- The case `K = ∗`: the point with `T_X = ℝ⁰` has a vari-framing, which sends it to a frame of
`ℝ⁰`. -/
theorem nonempty_variFramingOfSpace_point :
    ∃ L : VariFramingOfSpace pointSpace, ∃ x : L.source,
      (L.functor.obj x).dim = 0 := by
  obtain ⟨L⟩ : Nonempty (VariFramingOfSpace pointSpace) := by
    unfold VariFramingOfSpace VariFraming ExitTangent.Bundle.tangent
    change Nonempty (TangentialStructure.Lift tangential
      (EnrichedFunctor.comp SSet.{0} (TangentialStructure.framed 0).toVectInj
        (EnrichedFunctor.id SSet.{0} _)))
    rw [comp_id_eq]
    exact nonempty_lift_framed_zero
  obtain ⟨x, hx⟩ := L.exists_source_dim (show pointSpace.ExitX from ())
  exact ⟨L, x, (VariFraming.dim_functor_obj L x).trans hx⟩

/-- The point with `T_X = ℝ⁰` is `0`-vari-framed (AFR's comparison at `n = 0`): its vari-framing
lands in the model of `[0]`, since the rank of `T_X` is `0`. -/
theorem nonempty_variFramingAtMost_zero_point :
    Nonempty (@VariFramingAtMost 0 vectInjExit Unit _ pointSpace) := by
  obtain ⟨L, -⟩ := nonempty_variFramingOfSpace_point
  exact ⟨VariFraming.toAtMost 0 L (fun _ => le_rfl)⟩

/-- The pullback clause bites: over the point, `Exit(X) → Exit` is injective on objects (two
objects with the same image lie over the same pair, so they are equal). -/
theorem space_fiberwise_obj_injective (X : vectInjExit.Space) :
    Function.Injective X.fiberwise.obj := by
  intro x y h
  obtain ⟨z, -, hz⟩ := X.existsUnique_obj (X.base.obj x) (X.fiberwise.obj x) (X.comm_obj x)
  exact (hz x ⟨rfl, rfl⟩).trans (hz y ⟨Subsingleton.elim _ _, h.symm⟩).symm

/-- Non-example: a commuting square over the point that is no pullback. `ℤ≥0` sent constantly to
`ℝ⁰` commutes with the point classified by `ℝ⁰`, but it is no bundle: no `X → ∗` over
`vectInjExit` has the objects of `ℤ≥0` with `Exit(X) → Exit` constant at `ℝ⁰`. -/
theorem not_const_space (X : vectInjExit.Space) (f : X.ExitX ≃ NatPoset) :
    ¬ ∀ x, X.fiberwise.obj x = (show VectInj.Simplicial from ⟨0⟩) := fun h => by
  have hxy := space_fiberwise_obj_injective X ((h (f.symm ⟨0⟩)).trans (h (f.symm ⟨1⟩)).symm)
  have h01 := congrArg (fun x => (f x).val) hxy
  simp at h01

end Point

end Stratified.VariFramingBundleExamples

namespace Stratified.VariFramingCollageExamples

open CategoryTheory MonoidalCategory SimplicialCategory ExitCollage

/-- A record of Theorem 2.9 that is not the identity of `Vectinj`: `Exit` is the collage of
`Vectinj` with the points of `ℝⁿ` (one stratum) and of `ℝ ⊃ {0}` (`0`, `+`, `−`), `T` the
identity on `Vectinj` and the tangent space of the stratum on points, `dim` the dimension of the
stratum. `T` is a localization (it has a fully faithful right adjoint) at the maps that it inverts,
among them the embedding `+ → ℝ¹`, which is no isomorphism of `π₀ Exit`. The closed morphisms are
taken to be the isomorphisms. `Bun` has one object for `Vectinj` and one per space, and `proj`
forgets the point. -/
noncomputable def collageExit : ExitTangent where
  Exit := ExitCollage.Exit
  Bun := ExitCollage.Bun
  proj := ExitCollage.proj
  isDwyerKanFibration_proj :=
    ComplementaryLemmas.ExitTangent.isDwyerKanFibration_transport projTop subsingleton_bunHom
      fun
        | .vect, .vect => fun _ _ => rfl
        | .sp _, .vect => fun _ h => h.elim PEmpty.elim
        | .vect, .sp _ => fun h _ => h.elim PEmpty.elim
        | .sp _, .sp _ => fun h _ => h.elim fun f => congrArg BunObj.sp f.2
  closed := MorphismProperty.isomorphisms _
  embedding :=
    (MorphismProperty.isomorphisms _).inverseImage ExitCollage.tangent.homotopyCategoryMap
  tangent := ExitCollage.tangent
  isLocalization := by
    have h : (MorphismProperty.isomorphisms (HomotopyCategory ExitCollage.Exit) ⊔
        (MorphismProperty.isomorphisms _).inverseImage ExitCollage.tangent.homotopyCategoryMap) =
        (MorphismProperty.isomorphisms _).inverseImage ExitCollage.tangent.homotopyCategoryMap :=
      sup_eq_right.2 fun _ _ f hf => by
        have : IsIso f := hf
        exact Functor.map_isIso ExitCollage.tangent.homotopyCategoryMap f
    rw [h]
    exact ExitCollage.isLocalization_tangent
  dim := ExitCollage.dim
  dim_tangent e := (Obj.stratumDim_eq (show Obj from e)).symm

/-- `T` is not the identity at the collage record: the point `+` of `ℝ ⊃ {0}` and `ℝ¹` of
`Vectinj` are two objects of `Exit` with one image `ℝ¹`. -/
theorem collageExit_tangent_obj_pos :
    collageExit.tangent.obj (show collageExit.Exit from Obj.pt .pos) =
        collageExit.tangent.obj (show collageExit.Exit from Obj.vect 1) ∧
      (show collageExit.Exit from Obj.pt .pos) ≠ (show collageExit.Exit from Obj.vect 1) :=
  ⟨rfl, fun h => Obj.noConfusion h⟩

/-- The localization clause does work at the collage record: the embedding `+ → ℝ¹` lies in the
class of closed and embedding morphisms, and is no isomorphism of `π₀ Exit` (nothing maps back). -/
theorem exists_embedding_not_isIso :
    ∃ f : (show HomotopyCategory collageExit.Exit from Obj.pt .pos) ⟶
        (show HomotopyCategory collageExit.Exit from Obj.vect 1),
      (collageExit.closed ⊔ collageExit.embedding) f ∧ ¬ IsIso f :=
  ⟨ExitCollage.adj.unit.app (show HomotopyCategory ExitCollage.Exit from Obj.pt .pos),
    Or.inr (show IsIso (ExitCollage.tangent.homotopyCategoryMap.map
      (ExitCollage.adj.unit.app (show HomotopyCategory ExitCollage.Exit from Obj.pt .pos)))
      from inferInstance),
    fun h => (isEmpty_hom_vect_pt 1 .pos).false (@inv _ _ _ _ (ExitCollage.adj.unit.app
      (show HomotopyCategory ExitCollage.Exit from Obj.pt .pos)) h)⟩

/-- Near miss: the same `T` with only the isomorphisms as closed and embedding morphisms is no
record of Theorem 2.9: a localization at the isomorphisms reflects isomorphisms, and `T` inverts
the embedding `+ → ℝ¹`, which is no isomorphism. -/
theorem not_isLocalization_isomorphisms :
    ¬ ExitCollage.tangent.homotopyCategoryMap.IsLocalization (MorphismProperty.isomorphisms _) := by
  intro hL
  let E := Localization.uniq (𝟭 (HomotopyCategory ExitCollage.Exit))
    ExitCollage.tangent.homotopyCategoryMap (MorphismProperty.isomorphisms _)
  let e : 𝟭 _ ⋙ E.functor ≅ ExitCollage.tangent.homotopyCategoryMap :=
    Localization.compUniqFunctor _ _ _
  let f := ExitCollage.adj.unit.app (show HomotopyCategory ExitCollage.Exit from Obj.pt .pos)
  have h1 : IsIso (ExitCollage.tangent.homotopyCategoryMap.map f) := inferInstance
  have h2 : IsIso (E.functor.map f) := (NatIso.isIso_map_iff e f).2 h1
  have h3 : IsIso f := isIso_of_reflects_iso f E.functor
  exact (isEmpty_hom_vect_pt 1 .pos).false (@inv _ _ _ _ f h3)

/-- At the collage record `dim` is the dimension of the stratum, not of the ambient line: `0` at
the point `0` of `ℝ ⊃ {0}`, `1` at `+`; and `T` there is `ℝ⁰`, resp. `ℝ¹`. -/
theorem collageExit_dim_tangent_zero_pos :
    (collageExit.dim.obj (show collageExit.Exit from Obj.pt .zero)).val = 0 ∧
      (collageExit.dim.obj (show collageExit.Exit from Obj.pt .pos)).val = 1 ∧
      (collageExit.tangent.obj (show collageExit.Exit from Obj.pt .zero)).dim = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `proj` of the collage record is not the identity: the points `0` and `+` of `ℝ ⊃ {0}` are two
objects of `Exit` over one object of `Bun`. -/
theorem collageExit_proj_obj_zero_pos :
    collageExit.proj.obj (show collageExit.Exit from Obj.pt .zero) =
        collageExit.proj.obj (show collageExit.Exit from Obj.pt .pos) ∧
      (show collageExit.Exit from Obj.pt .zero) ≠ (show collageExit.Exit from Obj.pt .pos) :=
  ⟨rfl, fun h => Pt.noConfusion (Obj.pt.inj h)⟩

section Spaces

attribute [local instance] TangentialStructure.pointEnriched

/-- A space over the collage record, read as `X → ∗`: `Exit(X)` is the fiber of `proj` over the
object of `Bun` of the space, its points and exit paths. -/
noncomputable def spaceOf (s : Space) : collageExit.Space where
  ExitX := TransportEnrichment TopCat.toSSet.{0} (Fib s)
  classify := ExitCollage.classify s
  base := ExitCollage.base s
  fiberwise := (EnrichedFunctor.transport TopCat.toSSet (fiberTop s) :
    EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (Fib s)) ExitCollage.Exit)
  comm_obj x := congrArg BunObj.sp (show Fib s from x).2
  existsUnique_obj k e h := by
    cases e with
    | vect n => exact absurd h (fun h' => BunObj.noConfusion h')
    | pt a =>
      exact ⟨(⟨a, BunObj.sp.inj h⟩ : Fib s), ⟨rfl, rfl⟩,
        fun y hy => Subtype.ext (Obj.pt.inj hy.2)⟩
  isPullback_map x y := by
    refine @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ ?_ ?_
      ⟨@hom_ext_toSSet_subsingleton _ _ (subsingleton_bunHom (.sp s) (.sp s)) _ _⟩
    · change IsIso (TopCat.toSSet.map (𝟙 _))
      infer_instance
    · exact ExitCollage.isIso_classify_map s

/-- `ℝ ⊃ {0}` with its two strata, over the collage record. -/
noncomputable abbrev lineSpace : collageExit.Space := spaceOf .line

/-- `ℝⁿ` with one stratum, over the collage record. -/
noncomputable abbrev euclidSpace (n : ℕ) : collageExit.Space := spaceOf (.euclid n)

/-- The point `0` of `ℝ ⊃ {0}`, as an object of `Exit(X)`. -/
abbrev zeroPt : lineSpace.ExitX := (⟨.zero, rfl⟩ : Fib .line)

/-- The point `+` of `ℝ ⊃ {0}`, as an object of `Exit(X)`. -/
abbrev posPt : lineSpace.ExitX := (⟨.pos, rfl⟩ : Fib .line)

/-- `base : Exit(X) → ∗` of `ℝ ⊃ {0}` is not the identity: `0` and `+` are two objects with one
image. -/
theorem lineSpace_base_obj :
    lineSpace.base.obj zeroPt = lineSpace.base.obj posPt ∧ zeroPt ≠ posPt :=
  ⟨rfl, fun h => Pt.noConfusion (congrArg Subtype.val h)⟩

/-- The pullback clause cuts `Exit(X)` out of `Exit`: no point of `ℝ ⊃ {0}` goes to `ℝ¹` of
`Vectinj`, though `+` and `ℝ¹` have one tangent space. -/
theorem lineSpace_fiberwise_obj_ne_vect (x : lineSpace.ExitX) :
    lineSpace.fiberwise.obj x ≠ (show collageExit.Exit from Obj.vect 1) :=
  fun h => nomatch (show Obj.pt (show Fib .line from x).1 = Obj.vect 1 from h)

/-- `T_X` of a space over the collage record is the tangent functor of its fiber. -/
theorem spaceOf_tangent (s : Space) :
    (spaceOf s).tangent = EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s) :=
  transport_comp (fiberTop s) tangentTop

/-- Each `spaceOf s` is vari-framed: `T_X` is its own rank bundle on the nose. -/
theorem nonempty_variFramingOfSpace (s : Space) :
    Nonempty (VariFramingOfSpace (spaceOf s)) := by
  unfold VariFramingOfSpace VariFraming
  rw [spaceOf_tangent]
  exact ⟨VectInj.Framed.liftOfStrict (fiberFraming s)⟩

/-- `ℝ ⊃ {0}` is vari-framed, and the frames vary: every vari-framing sends the point `0` to a
frame of `ℝ⁰` and the point `+` to a frame of `ℝ¹`. -/
theorem variFraming_lineSpace :
    Nonempty (VariFramingOfSpace lineSpace) ∧ ∀ L : VariFramingOfSpace lineSpace,
      (∃ x : L.source, (L.functor.obj x).dim = 0) ∧ ∃ x : L.source, (L.functor.obj x).dim = 1 :=
  ⟨nonempty_variFramingOfSpace .line, fun L =>
    ⟨(L.exists_source_dim zeroPt).imp fun x hx => (VariFraming.dim_functor_obj L x).trans hx,
      (L.exists_source_dim posPt).imp fun x hx => (VariFraming.dim_functor_obj L x).trans hx⟩⟩

/-- `ℝ³` is vari-framed, with its frame of `ℝ³` at its point, the printed dimension there. -/
theorem variFraming_euclidSpace_three :
    Nonempty (VariFramingOfSpace (euclidSpace 3)) ∧ ∀ L : VariFramingOfSpace (euclidSpace 3),
      ∃ x : L.source, (L.functor.obj x).dim = 3 :=
  ⟨nonempty_variFramingOfSpace (.euclid 3), fun L =>
    (L.exists_source_dim (show (euclidSpace 3).ExitX from (⟨.euclid 3, rfl⟩ : Fib (.euclid 3)))).imp
      fun x hx => (VariFraming.dim_functor_obj L x).trans hx⟩

/-- The unwinding with the printed `dim` at `ℝ ⊃ {0}`: a frame over `0` has the dimension `0` of its
stratum, not the dimension `1` of the line. -/
theorem variFraming_lineSpace_dim_eq (L : VariFramingOfSpace lineSpace) (x : L.source)
    (hx : L.proj.obj x = zeroPt) :
    (L.functor.obj x).dim = (collageExit.dim.obj (lineSpace.fiberwise.obj zeroPt)).val ∧
      (collageExit.dim.obj (lineSpace.fiberwise.obj zeroPt)).val ≠ 1 :=
  ⟨hx ▸ VariFraming.dim_functor_obj_eq L x, Nat.zero_ne_one⟩

/-- The unwinding with `ε_π` at `ℝ ⊃ {0}`: a vari-framing followed by the endpoint of the model
is `ε_X` on objects, `ℝ¹` over `+`. -/
theorem variFraming_lineSpace_toVectInj_pos (L : VariFramingOfSpace lineSpace) (x : L.source)
    (hx : L.proj.obj x = posPt) :
    VectInj.Framed.tangential.toVectInj.obj (L.functor.obj x) =
      lineSpace.dimensionBundle.obj posPt :=
  hx ▸ VariFraming.toVectInj_obj_eq_dimensionBundle_obj L x

end Spaces

end Stratified.VariFramingCollageExamples

namespace ComplementaryLemmas.ExitTangent

open CategoryTheory SimplicialCategory Stratified

/-- Points lie on strata of every dimension. -/
theorem exists_dim_obj_eq (U : Stratified.ExitTangent) (n : ℕ) :
    ∃ e : U.Exit, (U.dim.obj e).val = n :=
  (U.exists_tangent_obj_dim n).imp fun _ he => (U.dim_tangent _).symm.trans he

/-- The points of a bundle depend on its classifying functor up to equivalence alone: if the fibre
through a point `x` is equivalent to the fibre of a second bundle over `k'`, then this fibre has a
point which is equivalent to `x` in `Exit`. -/
theorem exists_fiberwise_iso {U : Stratified.ExitTangent} {K K' : Type}
    [EnrichedCategory SSet.{0} K] [EnrichedCategory SSet.{0} K'] (π : U.Bundle K)
    (π' : U.Bundle K') (x : π.ExitX) (k' : K')
    (i : (show HomotopyCategory U.Bun from π.classify.obj (π.base.obj x)) ≅
      (show HomotopyCategory U.Bun from π'.classify.obj k')) :
    ∃ x' : π'.ExitX, π'.base.obj x' = k' ∧
      Nonempty ((show HomotopyCategory U.Exit from π.fiberwise.obj x) ≅
        (show HomotopyCategory U.Exit from π'.fiberwise.obj x')) := by
  obtain ⟨e, j, he, -⟩ := U.isDwyerKanFibration_proj.isIsofibration (π.fiberwise.obj x)
    (π'.classify.obj k') (eqToIso (π.comm_obj x) ≪≫ i)
  obtain ⟨x', ⟨hx', hx''⟩, -⟩ := π'.existsUnique_obj k' e he
  exact ⟨x', hx', ⟨j ≪≫ eqToIso hx''.symm⟩⟩

section Spaces

attribute [local instance] TangentialStructure.pointEnriched

/-- Of two equivalent spaces one is empty if and only if the other is. -/
theorem isEmpty_iff_of_iso {U : Stratified.ExitTangent} (X Y : U.Space)
    (i : (show HomotopyCategory U.Bun from X.classify.obj ()) ≅
      (show HomotopyCategory U.Bun from Y.classify.obj ())) :
    IsEmpty X.ExitX ↔ IsEmpty Y.ExitX :=
  ⟨fun _ => ⟨fun y => isEmptyElim (exists_fiberwise_iso Y X y () i.symm).choose⟩,
    fun _ => ⟨fun x => isEmptyElim (exists_fiberwise_iso X Y x () i).choose⟩⟩

end Spaces

end ComplementaryLemmas.ExitTangent
