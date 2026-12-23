/-
The field theory of a modular functor after Turaev as a theory on admissible cobordisms.
-/
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory

/-!
# The graph theory of a Reshetikhin–Turaev theory

Turaev's construction is stated on a theory of all decorated cobordisms, while the theorems on
handles, spheres and gluings are proved for theories on admissible cobordisms with the values of
the surgery invariant.  A theory of the first kind restricts to one of the second: its spaces
and maps stay the same.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.admissibleFunctor`: the restriction.
* `FarTopology.ConformalBlocks.Skein.admissibleCoreMonoidal`: its monoidal structure.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_closedValue_locallyEquivalent`: on admissible closed
  cobordisms a theory has the values of the surgery invariant, and it does not see local
  equivalence.
* `FarTopology.ConformalBlocks.Skein.kirbyElement_eq_regularElement`: the Kirby element is the
  regular element.
* `FarTopology.ConformalBlocks.Skein.exists_graphTheory_of_isGraphTQFT`: the graph theory.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT.RT
open BordismPresentation.ModularFunctor
open scoped TensorProduct

noncomputable section

universe w v u

namespace FarTopology.ConformalBlocks.Skein

section Restriction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (h : IsGraphFunctor obj map μ η) (hfin : ∀ S, Module.Finite k (obj S))

/-- A theory of finite-dimensional spaces as a functor on admissible cobordisms. -/
def admissibleFunctor : Cob (cobordismLaws C) ⥤ FGModuleCat.{w} k where
  obj X := ⟨obj X.surface, hfin X.surface⟩
  map {X Y} f := ObjectProperty.homMk (Quotient.lift (s := Cob.admissibleSetoid X.surface Y.surface)
    (fun M => map M.1) (fun M N hd => h.map_congr M.1 N.1 hd) f)
  map_id X := ObjectProperty.hom_ext _
    (h.map_id X.surface _ (Cob.isMappingCylinder_cylinder (SurfaceIso.refl X.surface)))
  map_comp {_ _ _} := by
    rintro ⟨M⟩ ⟨N⟩
    exact ObjectProperty.hom_ext _ (h.map_comp M.1 N.1 _ (Cob.isGluing_glue M N))

/-- The functor of a theory takes disjoint unions to tensor products. -/
theorem admissibleFunctor_map_tensor {S T S' T' : Cob (cobordismLaws C)} (f : S ⟶ T)
    (g : S' ⟶ T') :
    (((admissibleFunctor h hfin).map f).hom ⊗ₘ ((admissibleFunctor h hfin).map g).hom) ≫
        (μ T.surface T'.surface).hom =
      (μ S.surface S'.surface).hom ≫ ((admissibleFunctor h hfin).map (f ⊗ₘ g)).hom := by
  induction f using Quotient.inductionOn with | _ M => ?_
  induction g using Quotient.inductionOn with | _ N => ?_
  exact h.μ_natural M.1 N.1 _ (Cob.isDisjointUnion_union M N)

/-- The monoidal structure of the functor of a theory. -/
def admissibleCoreMonoidal : (admissibleFunctor h hfin).CoreMonoidal where
  εIso := ObjectProperty.isoMk _ η
  μIso X Y := ObjectProperty.isoMk _ (μ X.surface Y.surface)
  μIso_hom_natural_left {X Y} f Z := ObjectProperty.hom_ext _ <| by
    have := admissibleFunctor_map_tensor h hfin f (𝟙 Z)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, ObjectProperty.FullSubcategory.id_hom,
      tensorHom_id] at this
  μIso_hom_natural_right {X Y} Z f := ObjectProperty.hom_ext _ <| by
    have := admissibleFunctor_map_tensor h hfin (𝟙 Z) f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, ObjectProperty.FullSubcategory.id_hom,
      id_tensorHom] at this
  associativity X Y Z := ObjectProperty.hom_ext _ (h.associativity X.surface Y.surface Z.surface _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.sumAssoc X.surface Y.surface Z.surface)))
  left_unitality X := ObjectProperty.hom_ext _ (h.left_unitality X.surface _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.emptySum X.surface)))
  right_unitality X := ObjectProperty.hom_ext _ (h.right_unitality X.surface _
    (Cob.isMappingCylinder_cylinder (SurfaceIso.sumEmpty X.surface)))

end Restriction

section Values

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **The values of a theory on admissible closed cobordisms** are those of an extension of the
surgery invariant, and locally equivalent cobordisms have one map. -/
theorem exists_closedValue_locallyEquivalent (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (d : SurgeryData k θ)
    (h : ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ η) :
    ∃ Z₀, Spanning.IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z₀ ∧
      (∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, X.IsAdmissible →
          η.hom ≫ map X ≫ η.inv = Z₀ X • 𝟙 (𝟙_ (ModuleCat.{v} k))) ∧
      ∀ {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T),
        DefectTQFT.LocallyEquivalent θ M M' → map M = map M' := by
  obtain ⟨Z₀, hZ₀, -⟩ := exists_isGraphTQFT_rank hθ d hD
  obtain ⟨Z, hcongr, hmul, -, hconn, hagree, hsub⟩ := exists_closedValue hθ hD
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor h.1
  obtain ⟨Y, hY, hne⟩ := exists_connected_map_ne_zero hθ hD ⟨obj, map, μ, η, h⟩
  change η.hom ≫ map Y ≫ η.inv ≠ 0 at hne
  have hδ : D / TensorCat.gaussSum k θ (-1) ≠ 0 :=
    div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))
  -- a connected closed cobordism has the value of `Z`
  have hconn' : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier →
      η.hom ≫ map X ≫ η.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{v} k)) := fun X hX => by
    obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless h X hX
    obtain ⟨T', hT', -, hval'⟩ := hconn X hX
    obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT' hT.symm)
    rw [hval z hz, hval' z hz]
  -- the weight multiplies by the anomaly
  have hcδ : (c : k) = D / TensorCat.gaussSum k θ (-1) := by
    obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless h Y hY
    obtain ⟨T', hT', -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless h
      (DefectTQFT.MappingCylinder.reweight Y (Y.weight + 1)) hY
    obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT' hT.symm)
    have h1 : η.hom ≫ map (DefectTQFT.MappingCylinder.reweight Y (Y.weight + 1)) ≫ η.inv =
        (D / TensorCat.gaussSum k θ (-1)) • (η.hom ≫ map Y ≫ η.inv) := by
      rw [hval z hz, hval' z hz, smul_smul, ← mul_assoc, ReshetikhinTuraev.anomalyFactor,
        ReshetikhinTuraev.anomalyFactor, ← zpow_one_add₀ hδ,
        show 1 + Y.weight = (DefectTQFT.MappingCylinder.reweight Y (Y.weight + 1)).weight from
          add_comm _ _]
    rw [hc, add_sub_cancel_left, zpow_one, Linear.smul_comp, Linear.comp_smul, ← sub_eq_zero,
      ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
    exact h1.resolve_right hne
  have hall : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, η.hom ≫ map X ≫ η.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
    refine DefectTQFT.closed_induction (fun X hX => ?_) hconn' fun P Q X hX hP hQ => ?_
    · rw [DefectTQFT.map_of_isEmpty h.1 (fun X n => hc X n) X hX,
        hagree d Z₀ hZ₀ X fun x => isEmptyElim x, hZ₀.parts X,
        finprod_mem_congr (t := ∅) (Set.eq_empty_of_forall_notMem fun U hU =>
          isEmptyElim hU.2.nonempty.some) fun _ _ => rfl,
        finprod_mem_empty, mul_one, Units.val_zpow_eq_zpow_val, hcδ]
    · have h3 : (η.hom ≫ map P ≫ η.inv) ≫ η.hom ≫ map Q ≫ η.inv =
          (Z P • 𝟙 (𝟙_ (ModuleCat.{v} k))) ≫ (Z Q • 𝟙 (𝟙_ (ModuleCat.{v} k))) := by rw [hP, hQ]
      have h4 : map X = map P ≫ map Q := h.1.map_comp P Q X hX
      rw [h4, hmul P Q X hX]
      simpa [smul_smul, mul_comm] using h3
  refine ⟨Z₀, hZ₀, fun X hX => by rw [hall X, hagree d Z₀ hZ₀ X hX], fun {S T} M M' he => ?_⟩
  have hsep := fun (U : DecoratedSurface C) (x : obj U)
      (hx : ∀ N : DecoratedCobordism U DecoratedSurface.empty, (map N).hom x = 0) =>
    SkeinStructure.GraphBasis.IsUniversalConstruction.separates h.2.1 x hx
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h.2.1 S) ?_)
  rintro _ ⟨P, rfl⟩
  rw [← sub_eq_zero]
  refine hsep T _ fun N => ?_
  rw [map_sub, sub_eq_zero]
  obtain ⟨Q, hQ⟩ := DecoratedCobordism.exists_isGluing P M
  obtain ⟨Q', hQ'⟩ := DecoratedCobordism.exists_isGluing P M'
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing Q N
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing Q' N
  have hZX : Z X = Z X' := DefectTQFT.LocallyEquivalent.value_eq (θ := θ) (Z := Z) hcongr
    (fun E V hE hV => by
      have h0 := hsub V E ![1, -1] hV (by simp [hE])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0) ((he.gluing_right hQ hQ').gluing_left hX hX')
  have e : map X = map X' :=
    (cancel_mono η.inv).1 ((cancel_epi η.hom).1 ((hall X).trans (hZX ▸ (hall X').symm)))
  have e1 : map X = (map P ≫ map M) ≫ map N :=
    (h.1.map_comp Q N X hX).trans (congrArg (· ≫ map N) (h.1.map_comp P M Q hQ))
  have e2 : map X' = (map P ≫ map M') ≫ map N :=
    (h.1.map_comp Q' N X' hX').trans (congrArg (· ≫ map N) (h.1.map_comp P M' Q' hQ'))
  rw [e1, e2] at e
  exact congrArg (fun g => g.hom (η.hom.hom (1 : k))) e

end Values

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- **The Kirby element of the surgery data is the regular element.** -/
theorem kirbyElement_eq_regularElement (hθ : TensorCat.IsModular ℂ θ) (d : SurgeryData ℂ θ) :
    d.Λ = regularElement ℂ θ d.i := by
  classical
  have := hθ.1.1
  refine d.hnd.hom_ext ?_
  rw [← cancel_epi (λ_ d.F).inv, d.kirby]
  refine eq_of_leg_eq_out (k := ℂ) d.hF fun b => ?_
  rw [kirbyLoop_out hθ d.hw, out_comp_form_regularElement hθ d.hw]

/-- **The graph theory.**  A Reshetikhin–Turaev theory restricts to a graph theory with the values
of the surgery invariant: the spaces of the two are identified so that an admissible cobordism,
a disjoint union and the unit keep their meaning. -/
theorem exists_graphTheory_of_isGraphTQFT (hθ : TensorCat.IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    (h : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ η) :
    ∃ (Th : GraphTheory C) (I : InvariantData θ)
      (e : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S),
      HasInvariantValue I D Th ∧
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
        e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x)) ∧
      (∀ (S T : DecoratedSurface C) (x : Th.functor.obj ⟨S⟩) (y : Th.functor.obj ⟨T⟩),
        e (S.sum T) ((Th.monoidal.μIso ⟨S⟩ ⟨T⟩).hom (x ⊗ₜ[ℂ] y)) =
          (μ S T).hom.hom (e S x ⊗ₜ[ℂ] e T y)) ∧
      e DecoratedSurface.empty (Th.monoidal.εIso.hom (1 : ℂ)) = η.hom.hom (1 : ℂ) := by
  have := hθ.1.1
  obtain ⟨d⟩ := nonempty_surgeryData ℂ hθ
  obtain ⟨Z₀, hZ₀, hclosed, hequiv⟩ := exists_closedValue_locallyEquivalent hθ hD d h
  have hfill : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      ∃ M' : DecoratedCobordism S T, M'.IsAdmissible ∧ map M = map M' := fun M => by
    obtain ⟨M', hM', he⟩ :=
      DefectTQFT.exists_isAdmissible_locallyEquivalent d.hθ (d.projective _) M
    exact ⟨M', hM', hequiv M M' he⟩
  have hfin := finite_obj hθ hD ⟨obj, map, μ, η, h⟩
  have hΛ := kirbyElement_eq_regularElement hθ d
  let I : InvariantData θ :=
    { coend := d.F, leg := d.i, isCoend := d.hF, pairing := d.w, isPairing := d.hw
      isNondegenerate := d.hnd, mul := d.m, isMul := d.hm, counit := d.ε, isCounit := d.hε
      twist := d.θF, leg_twist := d.hθF, isIntegral := hΛ ▸ ⟨d.hΛ, d.hΛi⟩
      modTrace := d.t, isTrace := d.ht
      trace_smul_id := fun P f => by
        rw [d.ht_eq, TensorCat.endScalar_smul_id_eq TensorCat.IsTensor.unit_end]
      normalised := fun P p hp L hL => (d.hN P p hp L (hΛ ▸ hL)).trans d.hd }
  have hI : Spanning.IsInvariantExtension θ I.isCoend (regularElement ℂ θ I.leg) I.modTrace D
      (TensorCat.gaussSum ℂ θ (-1)) Z₀ := hΛ ▸ hZ₀
  let Th : GraphTheory C :=
    { functor := admissibleFunctor h.1 hfin
      monoidal := admissibleCoreMonoidal h.1 hfin
      braided := fun X Y => ObjectProperty.hom_ext _ (h.1.braided X.surface Y.surface _
        (Cob.isMappingCylinder_cylinder (SurfaceIso.sumComm X.surface Y.surface)))
      value := DGGPR.Universal.value hI.congr
      map_closed := fun f => by
        induction f using Quotient.inductionOn with | _ M => ?_
        exact ObjectProperty.hom_ext _ (hclosed M.1 M.2)
      span := fun X => by
        refine eq_top_iff.2 (le_of_eq_of_le
          (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings h.2.1 X.surface).symm
          (Submodule.span_mono ?_))
        rintro _ ⟨M, rfl⟩
        obtain ⟨M', hM', he⟩ := hfill M
        exact ⟨Quotient.mk _ ⟨M', hM'⟩,
          congrArg (fun f => (η.hom ≫ f).hom (1 : ℂ)) he.symm⟩
      separates := fun X x hx =>
        SkeinStructure.GraphBasis.IsUniversalConstruction.separates h.2.1 x fun N => by
          obtain ⟨N', hN', he⟩ := hfill N
          rw [he]
          exact hx (Quotient.mk _ ⟨N', hN'⟩) }
  exact ⟨Th, I, fun S => LinearEquiv.refl ℂ (obj S), ⟨Z₀, hI, rfl⟩, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, rfl⟩

end FarTopology.ConformalBlocks.Skein

end
