import Canon.RepresentationTheory.GeometricLanglands.Laumon
import Canon.RepresentationTheory.GeometricLanglands.Laumon.Sanity
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon LaumonSanity

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Laumon

/-- The automorphism `-1` of the flag `0 ⊂ O = O = ⋯` on `X_T = 𝔸¹_ℚ`.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
def flagNegAut : Flag.Hom unitFlag unitFlag where
  iso _ := negIso _
  comm _ := by
    simp only [negIso, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Category.id_comp]

/-- `-1` on the flag induces `-1` on every graded piece. -/
theorem grMap_flagNegAut (j : ℕ) :
    Flag.grMap (flagNegAut : unitFlag ⟶ unitFlag) j = -𝟙 _ := by
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, Flag.grMap, flagNegAut, negIso, cokernel.π_desc,
    cokernel.map, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg,
    Category.comp_id]

/-- The `Ω`-flag `0 ⊂ O` with the graded piece `Ω^0 = O ≅ F_1` twisted by `-1`. -/
def unitOmegaFlagNeg : OmegaFlag lineStructure basePoint (fun _ ↦ unitLine) 1 where
  toFlag := unitFlag
  gr j h := by
    obtain rfl : j = 0 := by omega
    exact unitGrIso ≪≫ negIso _

/-- The isomorphism of `Ω`-flags `unitOmegaFlag ≅ unitOmegaFlagNeg` given by `-1` on the flag.
Catalogue: rt-con-laumon-s-stack-q. -/
def omegaFlagNegHom : OmegaFlag.Hom unitOmegaFlag unitOmegaFlagNeg where
  flag := flagNegAut
  gr_comm j h := by
    obtain rfl : j = 0 := by omega
    change unitGrIso.hom ≫ Flag.grMap (flagNegAut : unitFlag ⟶ unitFlag) 0 =
      (unitGrIso ≪≫ negIso _).hom
    rw [grMap_flagNegAut]
    simp only [Iso.trans_hom, negIso]

/-- The rank-1 point `L = O`, `s_0 = -1 : O → O` of naive `Q` on `𝔸¹_ℚ`. -/
def naiveQOneNeg : NaiveQ lineStructure basePoint (fun _ ↦ unitLine) 1 where
  flag := unitFlag
  top_rank := unitF_rank
  gr_rank := naiveQOne.gr_rank
  sec := fun | 0 => (unitGrIso ≪≫ negIso _).hom | _ + 1 => 0
  sec_mono j h := by
    obtain rfl : j = 0 := by omega
    exact (inferInstance : Mono (unitGrIso ≪≫ negIso _).hom)
  sec_quot j h := by
    obtain rfl : j = 0 := by omega
    exact ⟨_, isTorsionFamily_of_isZero (isZero_cokernel_of_epi (unitGrIso ≪≫ negIso _).hom)⟩

/-- The isomorphism `(L = O, s_0 = 1) ≅ (L = O, s_0 = -1)` of points of naive `Q` on `𝔸¹_ℚ`,
given by `-1` on the flag.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
def naiveQNegHom : NaiveQ.Hom naiveQOne naiveQOneNeg where
  flag := flagNegAut
  sec_comm j := by
    cases j with
    | zero =>
      change unitGrIso.hom ≫ Flag.grMap (flagNegAut : unitFlag ⟶ unitFlag) 0 =
        (unitGrIso ≪≫ negIso _).hom
      rw [grMap_flagNegAut]
      simp only [Iso.trans_hom, negIso]
    | succ k =>
      change (0 : _ ⟶ _) ≫ Flag.grMap (flagNegAut : unitFlag ⟶ unitFlag) (k + 1) = 0
      exact zero_comp

/-- The rank-1 point `M^0 = M = O`, `β = 1` of FGV's `Q̃` on `𝔸¹_ℚ`, with the flag `0 ⊂ O`.
Catalogue: rt-con-flagged-modification-stack-q. -/
def flaggedModificationOne : FlaggedModification lineStructure basePoint (fun _ ↦ unitLine) 1 where
  sheaf := unitF
  sheaf_fp := unitF_fp
  flag := unitOmegaFlag
  bundle_rank := unitF_rank
  emb := 𝟙 unitF
  emb_mono := ⟨fun g h w ↦ (Category.comp_id g).symm.trans (w.trans (Category.comp_id h))⟩
  quot := ⟨_, isTorsionFamily_of_isZero (isZero_cokernel_of_epi (𝟙 unitF))⟩

/-- The same point of FGV's `Q̃` with the graded piece twisted by `-1`. -/
def flaggedModificationOneNeg :
    FlaggedModification lineStructure basePoint (fun _ ↦ unitLine) 1 :=
  { flaggedModificationOne with flag := unitOmegaFlagNeg }

/-- The isomorphism of points of FGV's `Q̃` on `𝔸¹_ℚ` given by `-1` on `M^0` and on `M`.
Catalogue: rt-con-flagged-modification-stack-q. -/
def flaggedModificationNegHom :
    FlaggedModification.Hom flaggedModificationOne flaggedModificationOneNeg where
  flag := omegaFlagNegHom
  sheaf := negIso unitF
  emb_comm := by
    change 𝟙 unitF ≫ (-𝟙 unitF) = (-𝟙 unitF) ≫ 𝟙 unitF
    rw [Category.id_comp, Category.comp_id]

/-- The point `O ⊂ O ⊕ k(0)` of `HL^1_1` on `𝔸¹_ℚ`: `M' = O`, `M/M' = k(0)` of length 1.
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
def heckeLaumonOne :
    HeckeLaumon lineStructure basePoint (IsLocallyFreeWithRank fun _ ↦ 1) 1 where
  sub := unitF
  sub_mem := unitF_rank
  sheaf := unitF ⊞ skyF
  emb := biprod.inl
  emb_mono := inferInstance
  quot := isTorsionFamily_of_iso skyF_torsion (cokernelBiprodInlIso).symm

/-- The automorphism `(-1, -1)` of the point `O ⊂ O ⊕ k(0)` of `HL^1_1`.
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
def heckeLaumonOneNegAut : HeckeLaumon.Hom heckeLaumonOne heckeLaumonOne :=
  heckeNegAut heckeLaumonOne

/-- The point `(O ⊂ O ⊕ k(0), pt)` of `(HL^1_1)'`, with `ϱ_1(pt) = O ≅ M'` by `-1`. -/
def restrictedHeckeLaumonOneNeg : RestrictedHeckeLaumon (d := 1) rhoOne :=
  { restrictedHeckeLaumonOne with iso := negIso _ }

/-- The isomorphism of points of `(HL^1_1)'` on `𝔸¹_ℚ`: `(-1, -1)` on `O ⊂ O ⊕ k(0)`, the
identity on `pt ∈ E^0_1`. Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
def restrictedHeckeLaumonNegHom :
    RestrictedHeckeLaumon.Hom restrictedHeckeLaumonOne restrictedHeckeLaumonOneNeg where
  hl := heckeNegAut restrictedHeckeLaumonOne.toHeckeLaumon
  pt := 𝟙 _
  iso_comm := by
    change 𝟙 unitF ≫ (-𝟙 unitF) = 𝟙 unitF ≫ (-𝟙 unitF)
    rfl

/-- The identity of the point `(t(t - 1), (0, 1))` of `IntMod^2_1` on `𝔸¹_ℚ` (its `Mod^2_1` is
discrete, so this is its only automorphism).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
def intModZeroOneId : IntMod.Hom intModZeroOne intModZeroOne where
  mod := 𝟙 _
  pts_eq := rfl

section ExtClassModel

variable {Y : Scheme.{0}} {y₀ : Y} (hy : ∀ x : Y, x ⤳ y₀)
include hy

/-- On a scheme with a point `y₀` specialising every point, an open containing `y₀` is `⊤`. -/
theorem eq_top_of_mem_of_specializes {U : Y.Opens} (h : y₀ ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun x _ ↦ (hy x).mem_open U.isOpen h

/-- On such a (local) scheme an epimorphism of `O`-modules is surjective on global sections: the
cokernel presheaf of `π` dies in its sheafification, which is locally injective, and every cover
of `Y` contains `Y`. -/
theorem exists_val_app_top_eq {E M : Y.Modules} (π : E ⟶ M) [Epi π]
    (m : M.val.obj (Opposite.op ⊤)) : ∃ e, π.val.app (Opposite.op ⊤) e = m := by
  let g := (Scheme.Modules.toPresheafOfModules Y).map π
  let q := cokernel.π g
  let a := PresheafOfModules.sheafification (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf)
    (𝟙 Y.ringCatSheaf.obj)
  let A : Y.Modules := a.obj (cokernel g)
  let η : cokernel g ⟶ (Scheme.Modules.toPresheafOfModules Y).obj A := adj.unit.app _
  let h : M ⟶ A := Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage (q ≫ η)
  have hh : (Scheme.Modules.toPresheafOfModules Y).map h = q ≫ η :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.map_preimage _
  have h0 : h = 0 := by
    rw [← cancel_epi π, comp_zero]
    apply (Scheme.Modules.toPresheafOfModules Y).map_injective
    rw [Functor.map_comp, hh]
    change g ≫ q ≫ η = _
    rw [← Category.assoc, cokernel.condition, zero_comp]
    rfl
  have hq : q ≫ η = 0 := by
    rw [← hh, h0]
    rfl
  have hη : (PresheafOfModules.toPresheaf _).map η =
      CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (cokernel g).presheaf :=
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app _ _
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Y)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (cokernel g).presheaf)
    (q.app (Opposite.op ⊤) m) 0 (by
      rw [← hη, map_zero]
      exact congr_arg (fun f ↦ f.app (Opposite.op ⊤) m) hq)
  obtain ⟨V, f, hf, hV⟩ := hmem y₀ trivial
  obtain rfl := eq_top_of_mem_of_specializes hy hV
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  have hq0 : q.app (Opposite.op ⊤) m = 0 := by
    have hf' : (cokernel g).map (𝟙 (Opposite.op ⊤)) (q.app _ m) =
        (cokernel g).map (𝟙 (Opposite.op ⊤)) 0 := hf
    rwa [PresheafOfModules.map_id] at hf'
  let G := PresheafOfModules.evaluation Y.ringCatSheaf.obj (Opposite.op (⊤ : Y.Opens))
  have hc : cokernel.π (G.map g) m = 0 := by
    have e := congr_arg (fun f ↦ f.hom m) (π_comp_cokernelComparison g G)
    simp only [ModuleCat.hom_comp] at e
    have hinj : Function.Injective (cokernelComparison g G) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [map_zero]
    exact e.trans hq0
  have hr := congr_arg (ModuleCat.cokernelIsoRangeQuotient (G.map g)).hom.hom hc
  rw [map_zero] at hr
  have e := congr_arg (fun f ↦ f.hom m)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (G.map g))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] at e
  have h1 : (LinearMap.range (G.map g).hom).mkQ m = 0 := e.symm.trans hr
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (G.map g).hom)).1 h1
  exact ⟨x, hx⟩

/-- On such a scheme every epimorphism onto `O` splits. -/
theorem exists_splitting_unit {E : Y.Modules}
    (π : E ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) [Epi π] : ∃ σ, σ ≫ π = 𝟙 _ := by
  obtain ⟨e, he⟩ :=
    exists_val_app_top_eq hy π (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤))
  let s : E.sections := PresheafOfModules.sectionsMk
    (fun U ↦ E.val.map (homOfLE le_top : U.unop ⟶ ⊤).op e) (fun U V i ↦ by
      rw [← PresheafOfModules.map_comp_apply]; rfl)
  refine ⟨E.unitHomEquiv.symm s, (SheafOfModules.unitHomEquiv_symm_comp s π).trans ?_⟩
  refine (Equiv.symm_apply_eq _).2 (PresheafOfModules.sections_ext _ _ fun U ↦ ?_)
  change π.val.app U (E.val.map (homOfLE le_top : U.unop ⟶ ⊤).op e) =
    (1 : Y.ringCatSheaf.obj.obj U)
  refine (PresheafOfModules.naturality_apply π.val (homOfLE le_top : U.unop ⟶ ⊤).op e).trans ?_
  exact (congr_arg _ he).trans (PresheafOfModules.unit_map_one _ _)

/-- On such a scheme every epimorphism onto an object isomorphic to `O` splits. -/
theorem exists_splitting_of_iso {E C : Y.Modules} (π : E ⟶ C)
    (u : C ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) [Epi π] : ∃ σ, σ ≫ π = 𝟙 _ := by
  have : Epi u.hom := ⟨fun g h w ↦ (Iso.cancel_iso_hom_left u g h).1 w⟩
  have : Epi (π ≫ u.hom) := epi_comp π u.hom
  obtain ⟨σ, hσ⟩ := exists_splitting_unit hy (π ≫ u.hom)
  refine ⟨u.hom ≫ σ, ?_⟩
  have h2 : σ ≫ π = u.inv := (Iso.comp_hom_eq_id u).1 ((Category.assoc _ _ _).trans hσ)
  exact (Category.assoc _ _ _).trans ((congr_arg (u.hom ≫ ·) h2).trans u.hom_inv_id)

end ExtClassModel

/-- `ℚ⟦t⟧`. -/
abbrev discRing : CommRingCat.{0} := CommRingCat.of (PowerSeries ℚ)

/-- The formal disc `D = Spec ℚ⟦t⟧ → Spec ℚ`. -/
abbrev discStructure : Spec discRing ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (PowerSeries ℚ)))

/-- `O_D`, the input `Ω^i` for every `i`. -/
abbrev discUnit : (Spec discRing).Modules := SheafOfModules.unit (Spec discRing).ringCatSheaf

/-- `D_T = D ×_ℚ Spec ℚ → D`, an isomorphism. -/
abbrev discFst : family discStructure basePoint ⟶ Spec discRing :=
  pullback.fst discStructure basePoint.hom

instance : IsIso discFst := by dsimp [discFst]; infer_instance

/-- The closed point of `D_T`. -/
def discClosedPoint : family discStructure basePoint :=
  inv discFst (IsLocalRing.closedPoint (PowerSeries ℚ))

/-- Every point of `D_T` specialises to the closed point. -/
theorem specializes_discClosedPoint (x : family discStructure basePoint) :
    x ⤳ discClosedPoint := by
  have h := (IsLocalRing.specializes_closedPoint (discFst x)).map (inv discFst).continuous
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at h
  exact h

/-- `O_D ⊠ O_T ≅ O_{D_T}`. -/
def discConstUnitIso :
    family.const discStructure basePoint discUnit ≅
      SheafOfModules.unit (family discStructure basePoint).ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorIsoPullback discFst).app discUnit).symm ≪≫
    Scheme.Modules.restrictUnitIso discFst

/-- On the formal disc `D = Spec ℚ⟦t⟧` over `T = Spec ℚ`, every epimorphism `E ↠ O_D ⊠ O_T`
splits, since `D_T` is local. In particular every extension `O ↪ E ↠ O` splits. -/
theorem disc_extension_splits {E : (family discStructure basePoint).Modules}
    (π : E ⟶ family.const discStructure basePoint discUnit) [Epi π] :
    ∃ σ : family.const discStructure basePoint discUnit ⟶ E, σ ≫ π = 𝟙 _ :=
  exists_splitting_of_iso specializes_discClosedPoint π discConstUnitIso

/-- The class in `Ext^1` of a split short exact sequence is `0`. -/
theorem extClass_eq_zero_of_splitting.{w, v, u} {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) (σ : S.X₃ ⟶ S.X₂)
    (hσ : σ ≫ S.g = 𝟙 S.X₃) : hS.extClass = (0 : Abelian.Ext.{w} S.X₃ S.X₁ 1) := by
  rw [← Abelian.Ext.mk₀_id_comp hS.extClass, ← hσ, ← Abelian.Ext.mk₀_comp_mk₀_assoc,
    hS.comp_extClass, Abelian.Ext.comp_zero]

/-- The extension class on the formal disc `D = Spec ℚ⟦t⟧` over `T = Spec ℚ`, `Ω^i = O_D`: the
class in `Ext^1(O, O)` of every short exact `O ↪ E ↠ O` is `0`, since `D_T` is local. This is
stated for Mathlib's extension class, not for a structure of chosen classes.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem discExtClass.{w} [HasExt.{w} (family discStructure basePoint).Modules]
    {E : (family discStructure basePoint).Modules}
    (ι : family.const discStructure basePoint discUnit ⟶ E)
    (π : E ⟶ family.const discStructure basePoint discUnit) (w : ι ≫ π = 0)
    (hS : (ShortComplex.mk ι π w).ShortExact) :
    hS.extClass = (0 : Abelian.Ext.{w} (family.const discStructure basePoint discUnit)
      (family.const discStructure basePoint discUnit) 1) := by
  have : Epi π := hS.epi_g
  obtain ⟨σ, hσ⟩ := disc_extension_splits π
  exact extClass_eq_zero_of_splitting hS σ hσ

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Laumon

