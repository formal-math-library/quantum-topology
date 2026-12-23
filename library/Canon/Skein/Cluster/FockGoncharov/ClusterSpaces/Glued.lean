import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionDomain
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Gluing

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.PositiveSpace

variable {X : PositiveSpace.{0}} {α₀ : X.G}

namespace TransitionLoci

variable (L : X.TransitionLoci α₀)

/-- The image of the generic point of the torus of the base chart `(α₀, 𝟙)` specializes to every
point of every chart: the chart of `c` carries the generic point of `H_c` into the locus glued to
the base chart.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem chart_genericPoint_specializes (c : Σ α : X.G, α ⟶ α₀)
    (y : torusScheme ℤ (X.ψ.obj c.1).Λ) :
    L.chart ⟨α₀, 𝟙 α₀⟩ (genericPoint _) ⤳ L.chart c y := by
  have hg : genericPoint (torusScheme ℤ (X.ψ.obj c.1).Λ) ∈ L.domain ⟨α₀, 𝟙 α₀⟩ c :=
    genericPoint_mem _
  let z : (L.domain ⟨α₀, 𝟙 α₀⟩ c).toScheme := ⟨_, hg⟩
  have h1 : L.chart ⟨α₀, 𝟙 α₀⟩ (L.map ⟨α₀, 𝟙 α₀⟩ c z) = L.chart c (genericPoint _) := by
    have := congrArg (fun f => f z) (L.map_chart c ⟨α₀, 𝟙 α₀⟩)
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have h2 := (genericPoint_specializes (L.map ⟨α₀, 𝟙 α₀⟩ c z)).map
    (L.chart ⟨α₀, 𝟙 α₀⟩).continuous
  rw [h1] at h2
  exact h2.trans ((genericPoint_specializes y).map (L.chart c).continuous)

/-- The glued scheme is irreducible: it is the closure of the image under the base chart of the
generic point of the base torus.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
instance irreducibleSpace_glued : IrreducibleSpace L.glued := by
  rw [irreducibleSpace_def]
  have h : (⊤ : Set L.glued) = closure {L.chart ⟨α₀, 𝟙 α₀⟩ (genericPoint _)} := by
    rw [Set.top_eq_univ]
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨c, y, rfl⟩ := Scheme.GlueData.ι_jointly_surjective L.glueData x
    exact specializes_iff_mem_closure.1 (L.chart_genericPoint_specializes c y)
  rw [h]
  exact isIrreducible_singleton.closure

/-- The glued scheme is reduced: each of its stalks is the stalk of a torus.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
instance isReduced_glued : IsReduced L.glued := by
  have : ∀ x : L.glued, _root_.IsReduced (L.glued.presheaf.stalk x) := by
    intro x
    obtain ⟨c, y, rfl⟩ := Scheme.GlueData.ι_jointly_surjective L.glueData x
    have := Scheme.GlueData.ι_isOpenImmersion L.glueData c
    have : IsReduced (L.glueData.U c) :=
      (inferInstance : IsReduced (torusScheme ℤ (X.ψ.obj c.1).Λ))
    have : _root_.IsReduced ((L.glueData.U c).presheaf.stalk y) := isReduced_stalk_of_isReduced _ y
    let e := (asIso ((L.glueData.ι c).stalkMap y)).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e e.injective
  exact isReduced_of_isReduced_stalk _

/-- The glued scheme is integral.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
instance isIntegral_glued : IsIntegral L.glued :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The chart of `d` pulls a function back as the chart of `c` followed by the transition:
`ψ*_d F = T_{cd} (ψ*_c F)` on `K(H_d)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the charts are related by the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem chart_functionFieldPullback (c d : Σ α : X.G, α ⟶ α₀) (F : L.glued.functionField) :
    (L.chart d).functionFieldPullback.hom F =
      transitionFunctionField c d ((L.chart c).functionFieldPullback.hom F) := by
  apply RingHom.injective (L.domain c d).ι.functionFieldPullback.hom
  rw [← GluedComparison.functionFieldPullback_comp_apply,
    ← MonomialGluing.functionFieldPullback_congr_apply (L.map_chart d c),
    GluedComparison.functionFieldPullback_comp_apply]
  exact L.isCompatible_map c d _

/-- The clause `pullback_chart` of a gluing: the charts of `L.glued` pull functions back by the
transitions `ψ_{f_d ≫ f_c⁻¹}`, read through `K(Spec ℤ[Λ]) ≃ ℚ(Λ)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the charts are related by the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem pullback_chart (c d : Σ α : X.G, α ⟶ α₀) (F : L.glued.functionField) :
    latticeTorus.functionFieldEquiv _ ((L.chart d).functionFieldPullback.hom F) =
      (X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _ ((L.chart c).functionFieldPullback.hom F)) := by
  rw [L.chart_functionFieldPullback c d F]
  simp only [transitionFunctionField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

/-- The clause `maximal` of a gluing: an open immersion `φ : U → H_c` of a non-empty open
`U ⊆ H_d` compatible with the transition is glued by the charts, `U ↪ H_d → X* = φ ≫ ψ*_c`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the gluing is along the maximal opens on which the transitions are defined).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem maximal (c d : Σ α : X.G, α ⟶ α₀) (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens)
    [Nonempty U] (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    U.ι ≫ L.chart d = φ ≫ L.chart c := by
  have hc : IsCompatible c d U.ι φ := hφ
  have hU : U ≤ L.domain c d := L.le_domain c d U φ hc
  have hk : φ = (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE hU ≫ L.map c d :=
    hc.eq (((L.isCompatible_map c d).comp_left
      ((torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE hU)).of_eq (Scheme.homOfLE_ι _ _) rfl)
  rw [hk, Category.assoc, L.map_chart d c, ← Category.assoc, Scheme.homOfLE_ι]

/-- The scheme `X*` glued from the tori of a positive space along the loci `L` of its transitions,
with its charts: a gluing of `X` in the sense of `PositiveSpace.GluedScheme` (integral, covered by
the charts, the charts related by the transitions, every compatible open immersion glued).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the space `X*` obtained by gluing the tori along the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def gluedScheme : X.GluedScheme α₀ where
  toScheme := L.glued
  chart := L.chart
  iSup_opensRange := L.iSup_opensRange_chart
  pullback_chart := L.pullback_chart
  maximal := L.maximal

/-- The scheme of `L.gluedScheme` is `L.glued`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
@[simp]
theorem gluedScheme_toScheme : L.gluedScheme.toScheme = L.glued :=
  rfl

/-- The charts of `L.gluedScheme` are those of `L.glued`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
@[simp]
theorem gluedScheme_chart (c : Σ α : X.G, α ⟶ α₀) : L.gluedScheme.chart c = L.chart c :=
  rfl

end TransitionLoci

/-- An open immersion `φ : U → H_c` of a non-empty open `U ⊆ H_d` whose rational map is the
transition `ψ_{f_d ≫ f_c⁻¹}` pulls functions back by the transition: the converse of
`toRationalMap_eq_transitionRationalMap`. With it, an open is admissible as soon as the transition's
rational map restricts to an open immersion on it.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the charts are related by the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isCompatible_of_toRationalMap_eq (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hP : (⟨U, OpenImmersionLocus.dense_of_nonempty U, φ⟩ :
      (torusScheme ℤ (X.ψ.obj d.1).Λ).PartialMap _).toRationalMap =
        transitionRationalMap c d) :
    IsCompatible c d U.ι φ := by
  have hη : genericPoint (torusScheme ℤ (X.ψ.obj d.1).Λ) ∈ U :=
    OpenImmersionLocus.genericPoint_mem U
  have hS := congrArg Scheme.RationalMap.fromFunctionField hP
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    fromFunctionField_transitionRationalMap] at hS
  change U.fromSpecStalkOfMem _ hη ≫ φ = transitionGeneric c d at hS
  let r := (Scheme.ΓSpecIso _).inv ≫ φ.appTop ≫ U.topIso.hom ≫
    (torusScheme ℤ (X.ψ.obj d.1).Λ).presheaf.germ U _ hη
  have hr : U.fromSpecStalkOfMem _ hη ≫ φ = Spec.map r :=
    GluedComparison.fromSpecStalkOfMem_comp_eq U _ hη φ r (by simp [r])
  have hrr : r = CommRingCat.ofHom (transitionRingHom c d) :=
    Spec.map_injective (hr.symm.trans hS)
  have key : (φ.functionFieldPullback.hom).comp (algebraMap _ _) =
      ((U.ι.functionFieldPullback.hom).comp (transitionFunctionField c d)).comp
        (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ) _) := by
    refine RingHom.ext fun a => ?_
    have ha : (torusScheme ℤ (X.ψ.obj d.1).Λ).presheaf.germ U _ hη
        (U.topIso.hom (φ.appTop ((Scheme.ΓSpecIso _).inv a))) = transitionRingHom c d a :=
      congrArg (fun k : CommRingCat.of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ) ⟶ _ => k.hom a) hrr
    have hZ : U.ι (genericPoint U.toScheme) ∈ U := by
      rw [genericPoint_eq_of_isOpenImmersion U.ι]
      exact hη
    simp only [RingHom.comp_apply]
    change _ = U.ι.functionFieldPullback.hom (transitionRingHom c d a)
    rw [← ha, MonomialGluing.algebraMap_eq_germ, ← MonomialGluing.appTop_germ,
      GluedComparison.functionFieldPullback_germ U.ι U hη _ hZ]
    refine (U.toScheme.presheaf.germ_res_apply
      (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)) _ hZ _).symm.trans ?_
    congr 1
  intro F
  exact congrArg (fun h => h F)
    (IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)) key)

/-- Any gluing of `X` makes every gluing open non-empty: `transitionDomain c d` is the open
`U_{cd}` of the gluing, which holds the generic point of `H_d`. So the hypothesis of
`transitionLociOfNonempty` is necessary for `X*` to exist.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the gluing of the tori).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem GluedScheme.nonempty_transitionDomain (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    Nonempty (transitionDomain c d) := by
  have h := GluedComparison.nonempty_overlap G c d
  rw [G.overlap_eq_transitionDomain c d] at h
  exact h

/-- The loci of the transitions of a positive space, from the open `transitionDomain c d` (the
supremum of the admissible opens) and the open immersion `transitionOn c d`, under the hypothesis
that every `transitionDomain c d` is non-empty (not proved here; necessary by
`GluedScheme.nonempty_transitionDomain`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4
(the gluing is along the maximal opens on which the transitions are defined).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionLociOfNonempty
    (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d)) :
    X.TransitionLoci α₀ where
  domain := transitionDomain
  nonempty_domain := h
  map := transitionOn
  isOpenImmersion_map _ _ := inferInstance
  isCompatible_map c d := by
    have := h c d
    exact transitionOn_functionFieldPullback c d
  le_domain c d U _ φ _ hφ := le_transitionDomain c d U φ hφ

/-- The scheme `X*` of a positive space, glued along `transitionDomain` by `transitionOn`, under
the hypothesis that every `transitionDomain c d` is non-empty (not proved here; necessary by
`GluedScheme.nonempty_transitionDomain`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the scheme is obtained by gluing the charts along the open sets on which the transition
maps are defined.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def gluedSchemeOfNonempty
    (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d)) : X.GluedScheme α₀ :=
  (transitionLociOfNonempty h).gluedScheme

/-- A positive space has a gluing exactly when every `transitionDomain c d` is non-empty.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_gluedScheme_iff :
    Nonempty (X.GluedScheme α₀) ↔
      ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d) :=
  ⟨fun ⟨G⟩ => G.nonempty_transitionDomain, fun h => ⟨gluedSchemeOfNonempty h⟩⟩

end AlgebraicGeometry.PositiveSpace
