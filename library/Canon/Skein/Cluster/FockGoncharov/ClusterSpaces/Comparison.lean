import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Uniqueness


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace GluedComparison

theorem functionFieldPullback_germ {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) [IsOpenImmersion f] (U : Y.Opens) (hU : genericPoint Y ∈ U) (s : Γ(Y, U))
    (hZ : f (genericPoint Z) ∈ U) :
    f.functionFieldPullback.hom (Y.presheaf.germ U (genericPoint Y) hU s) =
      Z.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Z) hZ (f.app U s) := by
  have h := f.germ_stalkMap U (genericPoint Z) hZ
  have h' := congrArg (fun k => k.hom s) h
  simp only [CommRingCat.comp_apply] at h'
  rw [← h', Scheme.Hom.functionFieldPullback, CommRingCat.comp_apply]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr]
  exact congrArg (fun k => k.hom s) (Y.presheaf.germ_stalkSpecializes (U := U) hU
    (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f)))

theorem functionFieldPullback_comp_apply {Z Y W : Scheme.{0}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] [IrreducibleSpace W] (f : Z ⟶ Y) (g : Y ⟶ W) [IsOpenImmersion f]
    [IsOpenImmersion g] (F : W.functionField) :
    (f ≫ g).functionFieldPullback.hom F =
      f.functionFieldPullback.hom (g.functionFieldPullback.hom F) := by
  obtain ⟨U, hU, s, rfl⟩ := W.presheaf.exists_germ_eq F
  have hY : g (genericPoint Y) ∈ U := by
    rw [genericPoint_eq_of_isOpenImmersion g]; exact hU
  have hZ : f (genericPoint Z) ∈ g ⁻¹ᵁ U := by
    show g (f (genericPoint Z)) ∈ U
    rw [genericPoint_eq_of_isOpenImmersion f]; exact hY
  rw [functionFieldPullback_germ (f ≫ g) U hU s hZ, functionFieldPullback_germ g U hU s hY,
    functionFieldPullback_germ f (g ⁻¹ᵁ U) hY (g.app U s) hZ, Scheme.Hom.comp_app]
  rfl

theorem functionFieldPullback_surjective {Z Y : Scheme.{0}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] (f : Z ⟶ Y) [IsOpenImmersion f] :
    Function.Surjective f.functionFieldPullback.hom := by
  have : IsIso f.functionFieldPullback := by
    unfold Scheme.Hom.functionFieldPullback
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso f.functionFieldPullback).2

end GluedComparison

namespace AlgebraicGeometry.PositiveSpace.GluedScheme

open GluedComparison

variable {X : PositiveSpace.{0}} {α₀ : X.G}

theorem hom_ext (G : X.GluedScheme α₀) {Y : Scheme.{0}} {f g : G.toScheme ⟶ Y}
    (h : ∀ c, G.chart c ≫ f = G.chart c ≫ g) : f = g := by
  refine Scheme.hom_ext_of_forall f g fun x => ?_
  have hx : x ∈ ⨆ c, (G.chart c).opensRange := by
    rw [G.iSup_opensRange]
    trivial
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine ⟨(G.chart c).opensRange, hc, ?_⟩
  rw [← cancel_epi (G.chart c).isoOpensRange.hom, ← Category.assoc, ← Category.assoc,
    Scheme.Hom.isoOpensRange_hom_ι]
  exact h c

def chartCover (G : X.GluedScheme α₀) : G.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers (Σ α : X.G, α ⟶ α₀) (fun c => torusScheme ℤ (X.ψ.obj c.1).Λ) G.chart
    fun x => by
      have hx : x ∈ ⨆ c, (G.chart c).opensRange := by
        rw [G.iSup_opensRange]
        trivial
      obtain ⟨c, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
      exact ⟨c, y, hy⟩

def overlap (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens :=
  G.chart d ⁻¹ᵁ (G.chart c).opensRange

theorem range_overlap (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    Set.range ((G.overlap c d).ι ≫ G.chart d) ⊆ Set.range (G.chart c) := by
  rintro _ ⟨y, rfl⟩
  have hy : (G.overlap c d).ι y ∈ G.overlap c d :=
    (Scheme.Opens.range_ι (G.overlap c d)).le ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact hy

def overlapMap (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    (G.overlap c d).toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ :=
  IsOpenImmersion.lift (G.chart c) ((G.overlap c d).ι ≫ G.chart d) (G.range_overlap c d)

theorem overlapMap_chart (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    G.overlapMap c d ≫ G.chart c = (G.overlap c d).ι ≫ G.chart d :=
  IsOpenImmersion.lift_fac _ _ _

instance _root_.GluedComparison.isOpenImmersion_overlapMap (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) :
    IsOpenImmersion (G.overlapMap c d) := by
  have : IsOpenImmersion (G.overlapMap c d ≫ G.chart c) := by
    rw [G.overlapMap_chart]
    infer_instance
  exact IsOpenImmersion.of_comp _ (G.chart c)

theorem genericPoint_mem_overlap (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    genericPoint (torusScheme ℤ (X.ψ.obj d.1).Λ) ∈ G.overlap c d := by
  show G.chart d (genericPoint _) ∈ Set.range (G.chart c)
  rw [genericPoint_eq_of_isOpenImmersion (G.chart d)]
  exact ⟨genericPoint _, genericPoint_eq_of_isOpenImmersion (G.chart c)⟩

instance _root_.GluedComparison.nonempty_overlap (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) :
    Nonempty (G.overlap c d) :=
  ⟨⟨_, G.genericPoint_mem_overlap c d⟩⟩

theorem overlapMap_functionFieldPullback (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    (G.overlapMap c d).functionFieldPullback.hom F =
      (G.overlap c d).ι.functionFieldPullback.hom ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F))) := by
  obtain ⟨F', rfl⟩ := functionFieldPullback_surjective (G.chart c) F
  rw [← functionFieldPullback_comp_apply,
    MonomialGluing.functionFieldPullback_congr_apply (G.overlapMap_chart c d),
    functionFieldPullback_comp_apply]
  congr 1
  rw [RingEquiv.eq_symm_apply]
  exact G.pullback_chart c d F'

theorem chart_agree (G₁ G₂ : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    pullback.fst (G₁.chart c) (G₁.chart d) ≫ G₂.chart c =
      pullback.snd (G₁.chart c) (G₁.chart d) ≫ G₂.chart d := by
  have hmax := G₂.maximal c d (G₁.overlap c d) (G₁.overlapMap c d)
    (G₁.overlapMap_functionFieldPullback c d)
  have hr : Set.range (pullback.snd (G₁.chart c) (G₁.chart d)) ⊆
      Set.range (G₁.overlap c d).ι := by
    rintro _ ⟨z, rfl⟩
    refine (Scheme.Opens.range_ι (G₁.overlap c d)).ge ?_
    show G₁.chart d (pullback.snd (G₁.chart c) (G₁.chart d) z) ∈ Set.range (G₁.chart c)
    refine ⟨pullback.fst (G₁.chart c) (G₁.chart d) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  set p := IsOpenImmersion.lift (G₁.overlap c d).ι
    (pullback.snd (G₁.chart c) (G₁.chart d)) hr with hp
  have hp' : p ≫ (G₁.overlap c d).ι = pullback.snd (G₁.chart c) (G₁.chart d) :=
    IsOpenImmersion.lift_fac _ _ _
  have hfst : p ≫ G₁.overlapMap c d = pullback.fst (G₁.chart c) (G₁.chart d) := by
    rw [← cancel_mono (G₁.chart c), Category.assoc, G₁.overlapMap_chart, ← Category.assoc, hp',
      pullback.condition]
  rw [← hfst, ← hp', Category.assoc, Category.assoc, hmax]

def comparison (G₁ G₂ : X.GluedScheme α₀) : G₁.toScheme ⟶ G₂.toScheme :=
  (G₁.chartCover).glueMorphisms (fun c => G₂.chart c) fun c d => G₁.chart_agree G₂ c d

@[reassoc]
theorem chart_comparison (G₁ G₂ : X.GluedScheme α₀) (c : Σ α : X.G, α ⟶ α₀) :
    G₁.chart c ≫ G₁.comparison G₂ = G₂.chart c :=
  Scheme.Cover.ι_glueMorphisms (G₁.chartCover) (fun c => G₂.chart c)
    (fun c d => G₁.chart_agree G₂ c d) c

def iso (G₁ G₂ : X.GluedScheme α₀) : G₁.toScheme ≅ G₂.toScheme where
  hom := G₁.comparison G₂
  inv := G₂.comparison G₁
  hom_inv_id := G₁.hom_ext fun c => by
    rw [chart_comparison_assoc, chart_comparison, Category.comp_id]
  inv_hom_id := G₂.hom_ext fun c => by
    rw [chart_comparison_assoc, chart_comparison, Category.comp_id]

theorem chart_iso_hom (G₁ G₂ : X.GluedScheme α₀) (c : Σ α : X.G, α ⟶ α₀) :
    G₁.chart c ≫ (G₁.iso G₂).hom = G₂.chart c :=
  G₁.chart_comparison G₂ c

theorem eq_iso_hom (G₁ G₂ : X.GluedScheme α₀) (h : G₁.toScheme ⟶ G₂.toScheme)
    (hc : ∀ c, G₁.chart c ≫ h = G₂.chart c) : h = (G₁.iso G₂).hom :=
  G₁.hom_ext fun c => (hc c).trans (G₁.chart_iso_hom G₂ c).symm

theorem iso_self (G : X.GluedScheme α₀) : G.iso G = Iso.refl _ :=
  Iso.ext (G.eq_iso_hom G (𝟙 _) fun _ => Category.comp_id _).symm

theorem iso_trans (G₁ G₂ G₃ : X.GluedScheme α₀) : G₁.iso G₂ ≪≫ G₂.iso G₃ = G₁.iso G₃ :=
  Iso.ext (G₁.eq_iso_hom G₃ _ fun c => by
    rw [Iso.trans_hom, ← Category.assoc, chart_iso_hom, chart_iso_hom])

end AlgebraicGeometry.PositiveSpace.GluedScheme

namespace GluedComparison

instance finite_birational (H : PositiveTorus.Birational) : Module.Finite ℤ H.Λ :=
  (H : PositiveTorus).finite

abbrev structureMap (Λ : Type) [AddCommGroup Λ] : torusScheme ℤ Λ ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ Λ)))

instance locallyOfFiniteType_structureMap (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] :
    LocallyOfFiniteType (structureMap Λ) := by
  rw [structureMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  have : AddGroup.FG Λ := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 this
  exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg ℤ Λ)

end GluedComparison

namespace AlgebraicGeometry.PositiveSpace

open GluedComparison

variable {X : PositiveSpace.{0}} {α₀ : X.G}

def transitionRingHom (c d : Σ α : X.G, α ⟶ α₀) :
    AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ →+* (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField :=
  (latticeTorus.functionFieldEquiv (X.ψ.obj d.1).Λ).symm.toRingHom.comp
    ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback.toRingHom.comp
      ((latticeTorus.functionFieldEquiv (X.ψ.obj c.1).Λ).toRingHom.comp
        (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
          (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)))

def transitionGeneric (c d : Σ α : X.G, α ⟶ α₀) :
    Spec (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ :=
  Spec.map (CommRingCat.ofHom (transitionRingHom c d))

def transitionRationalMap (c d : Σ α : X.G, α ⟶ α₀) :
    torusScheme ℤ (X.ψ.obj d.1).Λ ⤏ torusScheme ℤ (X.ψ.obj c.1).Λ :=
  Scheme.RationalMap.ofFunctionField (structureMap (X.ψ.obj d.1).Λ)
    (structureMap (X.ψ.obj c.1).Λ) (transitionGeneric c d) (specZIsTerminal.hom_ext _ _)

theorem fromFunctionField_transitionRationalMap (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionRationalMap c d).fromFunctionField = transitionGeneric c d := by
  unfold transitionRationalMap
  exact Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _

end AlgebraicGeometry.PositiveSpace

namespace GluedComparison

theorem fromSpecStalkOfMem_comp_eq {Y : Scheme.{0}} (U : Y.Opens) (x : Y) (hx : x ∈ U)
    {A : CommRingCat.{0}} (φ : U.toScheme ⟶ Spec A) (r : A ⟶ Y.presheaf.stalk x)
    (h : φ.appTop ≫ U.topIso.hom ≫ Y.presheaf.germ U x hx = (Scheme.ΓSpecIso A).hom ≫ r) :
    U.fromSpecStalkOfMem x hx ≫ φ = Spec.map r := by
  have e : U.toScheme.toSpecΓ = U.toSpecΓ ≫ Spec.map U.topIso.hom := by
    rw [Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id,
      Category.comp_id]
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso A).hom), Category.assoc, SpecMap_ΓSpecIso_hom,
    Scheme.toSpecΓ_naturality, e, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ_assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, Category.assoc, h]

theorem appTop_germ_eq {Λc Λd : Type} [AddCommGroup Λc] [Module.Free ℤ Λc] [AddCommGroup Λd]
    [Module.Free ℤ Λd] (U : (torusScheme ℤ Λd).Opens) [Nonempty U]
    (hx : genericPoint (torusScheme ℤ Λd) ∈ U)
    (φ : U.toScheme ⟶ torusScheme ℤ Λc) [IsOpenImmersion φ]
    (T : (torusScheme ℤ Λc).functionField →+* (torusScheme ℤ Λd).functionField)
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom (T F)) :
    φ.appTop ≫ U.topIso.hom ≫ (torusScheme ℤ Λd).presheaf.germ U _ hx =
      (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (T.comp (algebraMap (AddMonoidAlgebra ℤ Λc) _)) := by
  ext s
  apply RingHom.injective U.ι.functionFieldPullback.hom
  have hZ : U.ι (genericPoint U.toScheme) ∈ U := by
    rw [genericPoint_eq_of_isOpenImmersion U.ι]
    exact hx
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hφ, MonomialGluing.algebraMap_eq_germ, Iso.hom_inv_id_apply,
    ← MonomialGluing.appTop_germ, functionFieldPullback_germ U.ι U hx _ hZ]
  refine Eq.trans ?_ (U.toScheme.presheaf.germ_res_apply (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)) _
    (show genericPoint U.toScheme ∈ U.ι ⁻¹ᵁ U from hZ) (φ.appTop s))
  congr 1

end GluedComparison

namespace AlgebraicGeometry.PositiveSpace

variable {X : PositiveSpace.{0}} {α₀ : X.G}

theorem le_domain_transitionRationalMap (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    U ≤ (transitionRationalMap c d).domain := by
  have hη : genericPoint (torusScheme ℤ (X.ψ.obj d.1).Λ) ∈ U := by
    obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty U›
    exact (genericPoint_specializes y).mem_open U.2 hy
  have hdense : Dense (U : Set (torusScheme ℤ (X.ψ.obj d.1).Λ)) :=
    U.2.dense ⟨_, hη⟩
  let P : (torusScheme ℤ (X.ψ.obj d.1).Λ).PartialMap (torusScheme ℤ (X.ψ.obj c.1).Λ) :=
    ⟨U, hdense, φ⟩
  suffices hP : P.toRationalMap = transitionRationalMap c d by
    rw [← hP]
    exact P.le_domain_toRationalMap
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, fromFunctionField_transitionRationalMap]
  change U.fromSpecStalkOfMem _ _ ≫ φ = Spec.map _
  refine GluedComparison.fromSpecStalkOfMem_comp_eq U _ _ φ _ ?_
  exact GluedComparison.appTop_germ_eq U _ φ
    ((latticeTorus.functionFieldEquiv _).symm.toRingHom.comp
      ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback.toRingHom.comp
        (latticeTorus.functionFieldEquiv _).toRingHom)) hφ

theorem GluedScheme.overlap_le_domain (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    G.overlap c d ≤ (transitionRationalMap c d).domain :=
  le_domain_transitionRationalMap c d _ (G.overlapMap c d) (G.overlapMap_functionFieldPullback c d)

end AlgebraicGeometry.PositiveSpace

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry.PositiveSpace

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] (s : LatticeSeed I Λ)

def aClusterSchemeIso (G₁ G₂ : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    G₁.toScheme ≅ G₂.toScheme :=
  G₁.iso G₂

def xClusterSchemeIso (G₁ G₂ : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    G₁.toScheme ≅ G₂.toScheme :=
  G₁.iso G₂

end ClusterEnsemble.LatticeSeed
