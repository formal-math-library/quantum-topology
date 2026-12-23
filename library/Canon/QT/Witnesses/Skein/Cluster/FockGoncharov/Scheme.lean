import Canon.Skein.Cluster.FockGoncharov.Scheme
import Canon.Skein.Cluster.FockGoncharov.Scheme.Sanity

noncomputable section

open CategoryTheory AlgebraicGeometry SchemeSanity

namespace QT.Witnesses.Skein.Cluster.FockGoncharov.Scheme

/-- Composites of open immersions into an affine scheme with equal pullbacks on function fields
are equal. -/
theorem comp_eq_of_functionFieldPullback {Z Y₁ Y₂ : Scheme.{0}} [IsIntegral Z] [IrreducibleSpace Y₁]
    [IrreducibleSpace Y₂] {R : CommRingCat.{0}} [IrreducibleSpace (Spec R)]
    (p : Z ⟶ Y₁) (q : Y₁ ⟶ Spec R) (p' : Z ⟶ Y₂) (q' : Y₂ ⟶ Spec R) [IsOpenImmersion p]
    [hq : IsOpenImmersion q] [IsOpenImmersion p'] [hq' : IsOpenImmersion q']
    (h : ∀ F, p.functionFieldPullback.hom (q.functionFieldPullback.hom F) =
      p'.functionFieldPullback.hom (q'.functionFieldPullback.hom F)) : p ≫ q = p' ≫ q' := by
  refine ext_of_germ _ _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, appTop_germ, appTop_germ, appTop_germ, appTop_germ]
  exact h _

/-- Composites of flat morphisms into an affine scheme with equal pullbacks on function fields
are equal. -/
theorem comp_eq_of_flatFunctionFieldPullback {Z Y₁ Y₂ : Scheme.{0}} [IsIntegral Z]
    [IrreducibleSpace Y₁] [IrreducibleSpace Y₂] {R : CommRingCat.{0}} [IrreducibleSpace (Spec R)]
    (p : Z ⟶ Y₁) (q : Y₁ ⟶ Spec R) (p' : Z ⟶ Y₂) (q' : Y₂ ⟶ Spec R) [Flat p] [hq : Flat q]
    [Flat p'] [hq' : Flat q']
    (h : ∀ F, p.flatFunctionFieldPullback.hom (q.flatFunctionFieldPullback.hom F) =
      p'.flatFunctionFieldPullback.hom (q'.flatFunctionFieldPullback.hom F)) :
    p ≫ q = p' ≫ q' := by
  refine ext_of_germ _ _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, appTop_germ_flat, appTop_germ_flat, appTop_germ_flat,
    appTop_germ_flat]
  exact h _

/-- The structure map `R → K(Spec R)` is the germ at the generic point of a global section. -/
theorem algebraMap_eq_germ (r : AddMonoidAlgebra ℤ ℤ) :
    algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField r =
      (torusScheme ℤ ℤ).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ ℤ))).inv r) :=
  rfl

/-- `𝔾_m = Spec ℚ[ℤ]` as a positive torus. -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms. -/
abbrev gmB : PositiveTorus.Birational := gm

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`), the cluster `𝒳`-mutation of rank one. -/
def gmInversion : gmB ⟶ gmB :=
  PositiveTorus.monomialIso (H₁ := gm) (H₂ := gm) (AddEquiv.neg ℤ)

/-- The inversion of `𝔾_m` is an involution on function fields. -/
theorem gmInversion_pullback_pullback (F : (torusScheme ℚ ℤ).functionField) :
    gmInversion.pullback (gmInversion.pullback F) = F := by
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) F) = F
  rw [← RingEquiv.trans_apply, latticeTorus.monomialPullback,
    ← IsFractionRing.ringEquivOfRingEquiv_comp]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- The transition maps of the rank-one cluster `𝒳`-space: `𝟙` within a chart, else inversion. -/
def clusterXTransition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

/-- The transitions of the rank-one cluster `𝒳`-space compose. -/
theorem clusterXTransition_comp (a b c : Bool) :
    clusterXTransition a b ≫ clusterXTransition b c = clusterXTransition a c := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun F => ?_)
  cases a <;> cases b <;> cases c <;> first
    | rfl
    | exact gmInversion_pullback_pullback F

/-- The rank-one cluster `𝒳`-space (FG, *Cluster ensembles*, §1.1 and Definition 1.3): two
charts `𝔾_m`, related by the mutation `x ↦ x⁻¹`. -/
def clusterXRankOne : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => clusterXTransition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := fun {a b c} _ _ => (clusterXTransition_comp a b c).symm }

/-- The base chart `false` of the rank-one cluster `𝒳`-space. -/
def base : clusterXRankOne.G := Chaotic.of false

/-- The comparison `K(Spec ℤ[ℤ]) ≃ ℚ(x)` of function fields. -/
abbrev ffe : (torusScheme ℤ ℤ).functionField ≃+* (torusScheme ℚ ℤ).functionField :=
  latticeTorus.functionFieldEquiv ℤ

/-- `ℤ[ℤ]` is a domain with fraction field `K(Spec ℤ[ℤ])`. -/
instance : IsFractionRing (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ ℤ))

/-- The inversion `x ↦ x⁻¹` on `ℤ[ℤ]`. -/
def invRing : AddMonoidAlgebra ℤ ℤ ≃+* AddMonoidAlgebra ℤ ℤ :=
  (AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg ℤ)).toRingEquiv

/-- The inversion `x ↦ x⁻¹` of the scheme `𝔾_m = Spec ℤ[ℤ]`. -/
def gmInv : torusScheme ℤ ℤ ⟶ torusScheme ℤ ℤ :=
  Spec.map (RingEquiv.toCommRingCatIso invRing).hom

/-- The inversion of `𝔾_m` is an isomorphism. -/
instance : IsIso gmInv := by unfold gmInv; infer_instance

/-- The inversion on `ℤ[ℤ]` commutes with `ℤ[ℤ] ⊆ ℚ[ℤ]`. -/
theorem mapRingHom_invRing (r : AddMonoidAlgebra ℤ ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (invRing r) =
      AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single v a =>
    simp only [invRing, RingEquiv.coe_mk, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    exact (congrArg (AddMonoidAlgebra.map _) (AddMonoidAlgebra.domCongr_single _ _ _)).trans
      (AddMonoidAlgebra.map_single _ _ _)

/-- The inversion of `𝔾_m` pulls functions back by `x ↦ x⁻¹`, read on `ℚ(x)`. -/
theorem gmInv_functionFieldPullback (F : (torusScheme ℤ ℤ).functionField) :
    ffe (gmInv.functionFieldPullback.hom F) = gmInversion.pullback (ffe F) := by
  have : ffe.toRingHom.comp gmInv.functionFieldPullback.hom =
      gmInversion.pullback.toRingHom.comp ffe.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ ℤ))
      (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have hg : gmInv.functionFieldPullback.hom (algebraMap _ _ r) = algebraMap _ _ (invRing r) := by
      rw [algebraMap_eq_germ, algebraMap_eq_germ, ← appTop_germ]
      congr 1
      change ((Scheme.ΓSpecIso _).inv ≫ gmInv.appTop) r = _
      rw [gmInv, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    rw [hg, functionFieldEquiv_algebraMap, functionFieldEquiv_algebraMap, mapRingHom_invRing]
    exact (latticeTorus.monomialPullback_algebraMap (AddEquiv.neg ℤ) _).symm
  exact RingHom.congr_fun this F

/-- The inversion of `𝔾_m` on `K(Spec ℤ[ℤ])`, through the comparison with `ℚ(x)`. -/
theorem gmInv_functionFieldPullback' (F : (torusScheme ℤ ℤ).functionField) :
    gmInv.functionFieldPullback.hom F = ffe.symm (gmInversion.pullback (ffe F)) :=
  ffe.eq_symm_apply.2 (gmInv_functionFieldPullback F)

/-- The charts of `X*`: `false ↦ 𝟙`, `true ↦ x ↦ x⁻¹`. -/
def chartOf : Bool → (torusScheme ℤ ℤ ⟶ torusScheme ℤ ℤ)
  | true => gmInv
  | false => 𝟙 _

/-- The charts of `X*` are open immersions. -/
instance chartOf_isOpenImmersion (b : Bool) : IsOpenImmersion (chartOf b) := by
  cases b <;> dsimp [chartOf] <;> infer_instance

/-- The charts of `X*`, indexed by the universal covering groupoid, are open immersions. -/
instance chartOf_fst_isOpenImmersion (c : Σ α : clusterXRankOne.G, α ⟶ base) :
    IsOpenImmersion (chartOf c.1) :=
  chartOf_isOpenImmersion c.1

/-- The charts of `X*` are related by the transitions: `ψ*_b^* = ψ_{b,a}^* ∘ ψ*_a^*`. -/
theorem chartOf_pullback (a b : Bool) (F : (torusScheme ℤ ℤ).functionField) :
    ffe ((chartOf b).functionFieldPullback.hom F) =
      (clusterXTransition b a).pullback (ffe ((chartOf a).functionFieldPullback.hom F)) := by
  cases a <;> cases b <;>
    simp only [chartOf, functionFieldPullback_id, gmInv_functionFieldPullback] <;> first
    | rfl
    | exact (gmInversion_pullback_pullback _).symm

/-- The charts, read as embeddings of `X**`, are compatible: `i_a^* = i_b^* ∘ ψ_{b,a}^*`. -/
theorem chartOf_compatible (a b : Bool) (F : (torusScheme ℤ ℤ).functionField) :
    (chartOf a).functionFieldPullback.hom F =
      (chartOf b).functionFieldPullback.hom
        (ffe.symm ((clusterXTransition b a).pullback (ffe F))) := by
  cases a <;> cases b <;>
    simp only [chartOf, functionFieldPullback_id, gmInv_functionFieldPullback',
      RingEquiv.apply_symm_apply]
  · exact (ffe.symm_apply_apply F).symm
  · exact (ffe.symm_apply_apply F).symm.trans
      (congrArg ffe.symm (gmInversion_pullback_pullback (ffe F))).symm
  · rfl
  · rfl

/-- `X* = 𝔾_m` for the rank-one cluster `𝒳`-space (FG, *Moduli of local systems*, Lemma 4.2): the
two charts `𝔾_m = Spec ℤ[ℤ]` glued along the mutation `x ↦ x⁻¹`, an isomorphism, so the gluing is
`𝔾_m` over `ℤ` with charts `𝟙` (chart `false`) and `x ↦ x⁻¹` (chart `true`). -/
def xStarA1 : clusterXRankOne.GluedScheme base where
  toScheme := torusScheme ℤ ℤ
  chart c := chartOf c.1
  isOpenImmersion c := chartOf_isOpenImmersion c.1
  iSup_opensRange := eq_top_iff.2 fun x _ =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨⟨base, 𝟙 base⟩, x, rfl⟩
  pullback_chart c d F := chartOf_pullback c.1 d.1 F
  maximal c d U _ φ _ hφ :=
    comp_eq_of_functionFieldPullback (R := .of (AddMonoidAlgebra ℤ ℤ)) U.ι (chartOf d.1) φ
      (chartOf c.1) (hq := chartOf_isOpenImmersion d.1) (hq' := chartOf_isOpenImmersion c.1)
      fun F => (congrArg U.ι.functionFieldPullback.hom
        (ffe.eq_symm_apply.2 (chartOf_pullback c.1 d.1 F))).trans (hφ _).symm

/-- `X** = 𝔾_m` for the rank-one cluster `𝒳`-space (FG, *Moduli of local systems*, §4.4): the
embeddings `𝟙` (chart `false`) and `x ↦ x⁻¹` (chart `true`) of `𝔾_m = Spec ℤ[ℤ]` are compatible
with the mutation, and every integral scheme with compatible embeddings (flat monomorphisms) into
both charts factors through chart `false`. -/
def xStarStarA1 : clusterXRankOne.CoreScheme base where
  toScheme := torusScheme ℤ ℤ
  embed c := chartOf c.1
  flat c := inferInstanceAs (Flat (chartOf c.1))
  mono c := inferInstanceAs (Mono (chartOf c.1))
  isCompatible c d F := chartOf_compatible c.1 d.1 F
  universal Z _ j _ _ hj := by
    refine ⟨j ⟨base, 𝟙 base⟩, fun c => ?_, fun u hu =>
      (Category.comp_id u).symm.trans (hu ⟨base, 𝟙 base⟩)⟩
    obtain ⟨a, f⟩ := c
    cases a
    · exact Category.comp_id _
    · refine (comp_eq_of_flatFunctionFieldPullback (R := .of (AddMonoidAlgebra ℤ ℤ))
        (j ⟨base, 𝟙 base⟩) gmInv (j ⟨Chaotic.of true, f⟩) (𝟙 (torusScheme ℤ ℤ))
        (hq := inferInstanceAs (Flat (chartOf true)))
        (hq' := inferInstanceAs (Flat (chartOf false))) fun F => ?_).trans (Category.comp_id _)
      exact (congrArg (j ⟨base, 𝟙 base⟩).flatFunctionFieldPullback.hom
        (gmInv_functionFieldPullback' F)).trans
          ((hj ⟨Chaotic.of true, f⟩ ⟨base, 𝟙 base⟩ F).symm.trans
            (congrArg (j ⟨Chaotic.of true, f⟩).flatFunctionFieldPullback.hom
              (flatFunctionFieldPullback_id F).symm))

/-- The swap `a ↦ ¬a` of the two seeds of the rank-one cluster `𝒳`-space. -/
def swap : clusterXRankOne.G ⥤ clusterXRankOne.G where
  obj a := Chaotic.of (!(show Bool from a))
  map _ := Chaotic.hom _ _

/-- The transitions are invariant under exchanging the two seeds. -/
theorem clusterXTransition_not (a b : Bool) :
    clusterXTransition (!a) (!b) = clusterXTransition a b := by
  cases a <;> cases b <;> rfl

/-- The automorphism of the rank-one cluster `𝒳`-space exchanging its two seeds (an element of
the cluster modular group, FG, *Cluster ensembles*, §1.1 and §2): the functor `swap` on the
coordinate groupoid, with identity components `𝔾_m → 𝔾_m`. In coordinates it is `x ↦ x⁻¹`. -/
def clusterXSwap : clusterXRankOne.Hom clusterXRankOne where
  μ := swap
  m :=
    { app := fun _ => 𝟙 gm
      naturality := fun a b _ => by
        change PositiveTorus.Birational.toPos.map (clusterXTransition a b) ≫ 𝟙 gm =
          𝟙 gm ≫ PositiveTorus.Birational.toPos.map (clusterXTransition (!a) (!b))
        exact (Category.comp_id _).trans
          ((congrArg _ (clusterXTransition_not a b).symm).trans (Category.id_comp _).symm) }

/-- The seed swap is a strict (monomial) morphism. -/
theorem clusterXSwap_isStrict : clusterXSwap.IsStrict :=
  fun _ => ⟨AddMonoidHom.id _, fun _ => rfl⟩

/-- The seed swap moves the base seed. -/
theorem clusterXSwap_obj_base : clusterXSwap.μ.obj base ≠ base :=
  fun h => Bool.noConfusion (h : (true : Bool) = false)

end QT.Witnesses.Skein.Cluster.FockGoncharov.Scheme
