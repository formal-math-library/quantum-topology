import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Comparison

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OpenImmersionLocus

/-- A non-empty open of an irreducible scheme is dense.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem dense_of_nonempty {Y : Scheme.{0}} [IrreducibleSpace Y] (U : Y.Opens) [h : Nonempty U] :
    Dense (U : Set Y) :=
  U.2.dense (let ⟨y⟩ := h; ⟨y.1, y.2⟩)

/-- The generic point of an irreducible scheme lies in every non-empty open.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem genericPoint_mem {Y : Scheme.{0}} [IrreducibleSpace Y] (U : Y.Opens) [h : Nonempty U] :
    genericPoint Y ∈ U :=
  let ⟨y⟩ := h
  (genericPoint_specializes y.1).mem_open U.2 y.2

/-- A partial map whose rational map is `r` is the restriction of the representative of `r` on
the domain of definition (reduced source, separated target).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem homOfLE_toPartialMap_hom {Y Z : Scheme.{0}} [IsReduced Y] [Z.IsSeparated]
    (P : Y.PartialMap Z) (r : Y ⤏ Z) (hP : P.toRationalMap = r)
    (h : P.domain ≤ r.toPartialMap.domain) :
    Y.homOfLE h ≫ r.toPartialMap.hom = P.hom := by
  subst hP
  exact P.toPartialMap_toRationalMap_restrict

/-- The inverse of an open immersion `φ : U → Y`, restricted to the image of a smaller open
`W ⊆ U`, is the inverse of `φ` restricted to `W`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem homOfLE_isoOpensRange_inv {X Y : Scheme.{0}} {U W : X.Opens} (hWU : W ≤ U)
    (φ : U.toScheme ⟶ Y) [IsOpenImmersion φ] (e : W.toScheme ⟶ Y) [IsOpenImmersion e]
    (he : X.homOfLE hWU ≫ φ = e) (hle : e.opensRange ≤ φ.opensRange) :
    Y.homOfLE hle ≫ φ.isoOpensRange.inv ≫ U.ι = e.isoOpensRange.inv ≫ W.ι := by
  have h1 : e.isoOpensRange.hom ≫ Y.homOfLE hle = X.homOfLE hWU ≫ φ.isoOpensRange.hom := by
    rw [← cancel_mono φ.opensRange.ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, Scheme.Hom.isoOpensRange_hom_ι, he]
  rw [← cancel_epi e.isoOpensRange.hom, Iso.hom_inv_id_assoc, reassoc_of% h1,
    Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]

/-- The inverse of an open immersion `φ` sends the point `φ x` of its image back to `x`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isoOpensRange_inv_homOfLE {Y Z : Scheme.{0}} (φ : Z ⟶ Y) [IsOpenImmersion φ]
    {V : Y.Opens} (hV : V ≤ φ.opensRange) (z : V) (x : Z) (hx : φ x = z.1) :
    φ.isoOpensRange.inv (Y.homOfLE hV z) = x := by
  have h : Y.homOfLE hV z = φ.isoOpensRange.hom x := by
    apply Subtype.ext
    have k := congrArg (fun f : Z ⟶ Y => f x) (Scheme.Hom.isoOpensRange_hom_ι φ)
    simp only [Scheme.Hom.comp_apply] at k
    rw [Scheme.homOfLE_apply, ← hx, ← k]
    rfl
  rw [h, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

/-- Two open immersions `φ₁ : U₁ → Y`, `φ₂ : U₂ → Y` from opens of a separated scheme `X` into an
integral scheme `Y`, which agree on a non-empty `U₁ ∩ U₂`, identify no two distinct points: their
inverses agree on the overlap of the images (they agree on the dense image of `U₁ ∩ U₂`, and `X`
is separated).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem eq_of_apply_eq {X Y : Scheme.{0}} [X.IsSeparated] [IsIntegral Y]
    {U₁ U₂ : X.Opens} (φ₁ : U₁.toScheme ⟶ Y) (φ₂ : U₂.toScheme ⟶ Y)
    [IsOpenImmersion φ₁] [IsOpenImmersion φ₂] (hne : ((U₁ ⊓ U₂ : X.Opens) : Set X).Nonempty)
    (h : X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ φ₁ = X.homOfLE inf_le_right ≫ φ₂)
    (x : U₁.toScheme) (y : U₂.toScheme) (hxy : φ₁ x = φ₂ y) : U₁.ι x = U₂.ι y := by
  set e := X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ φ₁ with he
  have hW₁ : e.opensRange ≤ φ₁.opensRange := by
    rintro _ ⟨w, rfl⟩
    exact ⟨X.homOfLE inf_le_left w, (Scheme.Hom.comp_apply _ _ w).symm⟩
  have hW₂ : e.opensRange ≤ φ₂.opensRange := by
    rintro _ ⟨w, rfl⟩
    refine ⟨X.homOfLE inf_le_right w, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← h]
  have hle : e.opensRange ≤ φ₁.opensRange ⊓ φ₂.opensRange := le_inf hW₁ hW₂
  have hdense : Dense (e.opensRange : Set Y) := by
    obtain ⟨p, hp⟩ := hne
    let q : (U₁ ⊓ U₂ : X.Opens) := ⟨p, hp⟩
    exact e.opensRange.2.dense ⟨e q, q, rfl⟩
  have : IsDominant (Y.homOfLE hle) := Opens.isDominant_homOfLE hdense hle
  have key : Y.homOfLE (inf_le_left : φ₁.opensRange ⊓ φ₂.opensRange ≤ _) ≫
      φ₁.isoOpensRange.inv ≫ U₁.ι =
      Y.homOfLE inf_le_right ≫ φ₂.isoOpensRange.inv ≫ U₂.ι := by
    refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _)
      (Y.homOfLE hle) ?_
    rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc,
      homOfLE_isoOpensRange_inv inf_le_left φ₁ e rfl, homOfLE_isoOpensRange_inv inf_le_right φ₂ e
        h.symm]
  have hz : φ₁ x ∈ φ₁.opensRange ⊓ φ₂.opensRange := ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
  let p : (φ₁.opensRange ⊓ φ₂.opensRange : Y.Opens).toScheme := ⟨φ₁ x, hz⟩
  have k := congrArg
    (fun f : (φ₁.opensRange ⊓ φ₂.opensRange : Y.Opens).toScheme ⟶ X => f p) key
  have l₁ : (Y.homOfLE (inf_le_left : φ₁.opensRange ⊓ φ₂.opensRange ≤ _) ≫
      φ₁.isoOpensRange.inv ≫ U₁.ι) p = U₁.ι x := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, isoOpensRange_inv_homOfLE φ₁ _ _ x rfl]
  have l₂ : (Y.homOfLE (inf_le_right : φ₁.opensRange ⊓ φ₂.opensRange ≤ _) ≫
      φ₂.isoOpensRange.inv ≫ U₂.ι) p = U₂.ι y := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      isoOpensRange_inv_homOfLE φ₂ _ _ y hxy.symm]
  exact l₁.symm.trans (k.trans l₂)

end OpenImmersionLocus

namespace AlgebraicGeometry.PositiveSpace

open GluedComparison OpenImmersionLocus

variable {X : PositiveSpace.{0}} {α₀ : X.G}

/-- An open `U ⊆ H_d` is admissible for the transition from the chart `d` to the chart `c` when
it is non-empty and carries an open immersion `φ : U → H_c` pulling functions back by the
birational map `ψ_{f_d ≫ f_c⁻¹}`: these are the opens along which the tori over ℤ are glued.
This differs from the source, whose tori are over ℚ, where the open can be larger (this is the
hypothesis of the `maximal` clause of a gluing).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the variety is glued from tori along the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def IsAdmissibleOpen (c d : Σ α : X.G, α ⟶ α₀) (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) :
    Prop :=
  ∃ (_ : Nonempty U) (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) (_ : IsOpenImmersion φ),
    ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))

/-- The open of `H_d` along which the transition `ψ_{f_d ≫ f_c⁻¹}` glues `H_d` to `H_c`: the
supremum of the admissible opens. (Empty if no open is admissible. `H_d` here is `Spec ℤ[Λ]`; the
open depends on that base: proper for `A ↦ 2/A`.)
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the tori of the seeds are glued along the transition maps; this is the open on which that
gluing takes place.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionDomain (c d : Σ α : X.G, α ⟶ α₀) : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens :=
  sSup {U | IsAdmissibleOpen c d U}

/-- Every admissible open lies in `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem le_transitionDomain (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    U ≤ transitionDomain c d :=
  le_sSup ⟨inferInstance, φ, inferInstance, hφ⟩

/-- `transitionDomain c d` lies in the domain of definition of the rational map of the transition.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionDomain_le_domain (c d : Σ α : X.G, α ⟶ α₀) :
    transitionDomain c d ≤ (transitionRationalMap c d).domain := by
  refine sSup_le ?_
  rintro U ⟨_, φ, _, hφ⟩
  exact le_domain_transitionRationalMap c d U φ hφ

/-- The gluing map of the transition: `transitionOn c d : transitionDomain c d → H_c`, the
representative of the rational map `ψ_{f_d ≫ f_c⁻¹}` on its domain of definition, restricted to
`transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the transitions between seed tori are given as rational maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionOn (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionDomain c d).toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ :=
  (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE
    (transitionDomain_le_domain c d : _ ≤ (transitionRationalMap c d).toPartialMap.domain) ≫
      (transitionRationalMap c d).toPartialMap.hom

/-- An admissible `(U, φ)` has the rational map of the transition.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem toRationalMap_eq_transitionRationalMap (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    (⟨U, dense_of_nonempty U, φ⟩ :
      (torusScheme ℤ (X.ψ.obj d.1).Λ).PartialMap _).toRationalMap =
      transitionRationalMap c d := by
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, fromFunctionField_transitionRationalMap]
  change U.fromSpecStalkOfMem _ _ ≫ φ = Spec.map _
  refine GluedComparison.fromSpecStalkOfMem_comp_eq U _ _ φ _ ?_
  exact GluedComparison.appTop_germ_eq U _ φ
    ((latticeTorus.functionFieldEquiv _).symm.toRingHom.comp
      ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback.toRingHom.comp
        (latticeTorus.functionFieldEquiv _).toRingHom)) hφ

/-- On an admissible open `U`, `transitionOn c d` is the open immersion `φ` of `U`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem homOfLE_transitionOn (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (hφ : ∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE (le_transitionDomain c d U φ hφ) ≫
      transitionOn c d = φ := by
  refine (Scheme.homOfLE_homOfLE_assoc _ _ _ _).trans ?_
  exact homOfLE_toPartialMap_hom _ _ (toRationalMap_eq_transitionRationalMap c d U φ hφ) _

/-- The gluing map `transitionOn c d` is an open immersion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
instance _root_.OpenImmersionLocus.isOpenImmersion_transitionOn (c d : Σ α : X.G, α ⟶ α₀) :
    IsOpenImmersion (transitionOn c d) := by
  refine IsOpenImmersion.of_forall_source_exists _ ?_ ?_
  · intro x y hxy
    obtain ⟨U₁, ⟨_, φ₁, _, hφ₁⟩, hx⟩ := TopologicalSpace.Opens.mem_sSup.1 x.2
    obtain ⟨U₂, ⟨_, φ₂, _, hφ₂⟩, hy⟩ := TopologicalSpace.Opens.mem_sSup.1 y.2
    have e₁ := homOfLE_transitionOn c d U₁ φ₁ hφ₁
    have e₂ := homOfLE_transitionOn c d U₂ φ₂ hφ₂
    let x₁ : Scheme.Opens.toScheme U₁ := ⟨x.1, hx⟩
    let y₂ : Scheme.Opens.toScheme U₂ := ⟨y.1, hy⟩
    have hx₁ : x = (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE
        (le_transitionDomain c d U₁ φ₁ hφ₁) x₁ :=
      Subtype.ext (Scheme.homOfLE_apply _ x₁).symm
    have hy₂ : y = (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE
        (le_transitionDomain c d U₂ φ₂ hφ₂) y₂ :=
      Subtype.ext (Scheme.homOfLE_apply _ y₂).symm
    have hx' : transitionOn c d x = φ₁ x₁ :=
      Eq.trans (congrArg (transitionOn c d) hx₁)
        ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f => f x₁) e₁))
    have hy' : transitionOn c d y = φ₂ y₂ :=
      Eq.trans (congrArg (transitionOn c d) hy₂)
        ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f => f y₂) e₂))
    apply Subtype.ext
    refine eq_of_apply_eq φ₁ φ₂ ⟨_, genericPoint_mem U₁, genericPoint_mem U₂⟩ ?_ x₁
      y₂ (hx'.symm.trans (hxy.trans hy'))
    exact (congrArg (_ ≫ ·) e₁).symm.trans ((Scheme.homOfLE_homOfLE_assoc _ _ _ _).trans
      ((Scheme.homOfLE_homOfLE_assoc _ _ _ _).symm.trans (congrArg (_ ≫ ·) e₂)))
  · intro x
    obtain ⟨U, ⟨_, φ, _, hφ⟩, hx⟩ := TopologicalSpace.Opens.mem_sSup.1 x.2
    refine ⟨_, (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE (le_transitionDomain c d U φ hφ),
      inferInstance, ⟨⟨x.1, hx⟩, ?_⟩, ?_⟩
    · exact Subtype.ext (Scheme.homOfLE_apply _ _)
    · have hφi : IsOpenImmersion φ := inferInstance
      exact Eq.mpr (congrArg (fun f => IsOpenImmersion f) (homOfLE_transitionOn c d U φ hφ)) hφi

/-- When `transitionDomain c d` is non-empty, `transitionOn c d` pulls functions back by the
transition `ψ_{f_d ≫ f_c⁻¹}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionOn_functionFieldPullback (c d : Σ α : X.G, α ⟶ α₀)
    [Nonempty (transitionDomain c d)] (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    (transitionOn c d).functionFieldPullback.hom F =
      (transitionDomain c d).ι.functionFieldPullback.hom ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F))) := by
  obtain ⟨x⟩ := ‹Nonempty (transitionDomain c d)›
  obtain ⟨U, ⟨_, φ, _, hφ⟩, -⟩ := TopologicalSpace.Opens.mem_sSup.1 x.2
  let j := (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE (le_transitionDomain c d U φ hφ)
  apply RingHom.injective j.functionFieldPullback.hom
  rw [← functionFieldPullback_comp_apply, ← functionFieldPullback_comp_apply]
  rw [MonomialGluing.functionFieldPullback_congr_apply (homOfLE_transitionOn c d U φ hφ),
    MonomialGluing.functionFieldPullback_congr_apply (Scheme.homOfLE_ι _ _)]
  exact hφ F

/-- When non-empty, `transitionDomain c d` is admissible.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isAdmissibleOpen_transitionDomain (c d : Σ α : X.G, α ⟶ α₀)
    [Nonempty (transitionDomain c d)] : IsAdmissibleOpen c d (transitionDomain c d) :=
  ⟨inferInstance, transitionOn c d, inferInstance, transitionOn_functionFieldPullback c d⟩

/-- For every gluing `G`, the open `U_{cd}` that `G` glues lies in `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem GluedScheme.overlap_le_transitionDomain (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    G.overlap c d ≤ transitionDomain c d :=
  le_transitionDomain c d _ (G.overlapMap c d) (G.overlapMap_functionFieldPullback c d)

/-- For every gluing `G`, every admissible open lies in the open `U_{cd}` that `G` glues (the
`maximal` clause).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem GluedScheme.transitionDomain_le_overlap (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) : transitionDomain c d ≤ G.overlap c d := by
  refine sSup_le ?_
  rintro U ⟨_, φ, _, hφ⟩ u hu
  have hm := G.maximal c d U φ hφ
  show G.chart d u ∈ Set.range (G.chart c)
  let v : Scheme.Opens.toScheme U := ⟨u, hu⟩
  exact ⟨φ v, (Scheme.Hom.comp_apply φ (G.chart c) v).symm.trans
    ((congrArg (fun f => f v) hm.symm).trans (Scheme.Hom.comp_apply U.ι (G.chart d) v))⟩

/-- For every gluing `G` of `X`, the open `U_{cd}` of `H_d` that `G` glues to `H_c` is
`transitionDomain c d`: the gluing opens are fixed by `X` alone.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the seed tori are glued along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem GluedScheme.overlap_eq_transitionDomain (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) : G.overlap c d = transitionDomain c d :=
  le_antisymm (G.overlap_le_transitionDomain c d) (G.transitionDomain_le_overlap c d)

/-- For every gluing `G`, the transition `φ_{cd}` that `G` reads off is `transitionOn c d` on
`U_{cd}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem GluedScheme.overlapMap_eq (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    G.overlapMap c d = (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE
      (G.overlap_le_transitionDomain c d) ≫ transitionOn c d :=
  (homOfLE_transitionOn c d _ (G.overlapMap c d) (G.overlapMap_functionFieldPullback c d)).symm

/-- The transition `ψ_{f_d ≫ f_c⁻¹}` on function fields over `ℤ`: `K(H_c) ≃ K(H_d)`, read through
`K(Spec ℤ[Λ]) ≃ ℚ(Λ)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the transitions between seed tori are given as birational maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionPullback (c d : Σ α : X.G, α ⟶ α₀) :
    (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField ≃+*
      (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField :=
  (latticeTorus.functionFieldEquiv _).trans
    ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback.trans (latticeTorus.functionFieldEquiv _).symm)

/-- The transition on function fields, unfolded: `F ↦ ψ^* F` through `K(Spec ℤ[Λ]) ≃ ℚ(Λ)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionPullback_apply (c d : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    transitionPullback c d F = (latticeTorus.functionFieldEquiv (X.ψ.obj d.1).Λ).symm
      ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv (X.ψ.obj c.1).Λ F)) :=
  rfl

/-- The transitions compose: `T_{de} ∘ T_{cd} = T_{ce}` (the functor `ψ`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionPullback_trans (c d e : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    transitionPullback d e (transitionPullback c d F) = transitionPullback c e F := by
  have h : X.ψ.map (e.2 ≫ Groupoid.inv d.2) ≫ X.ψ.map (d.2 ≫ Groupoid.inv c.2) =
      X.ψ.map (e.2 ≫ Groupoid.inv c.2) := by
    rw [← Functor.map_comp]
    congr 1
    simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
  rw [transitionPullback_apply, transitionPullback_apply, transitionPullback_apply,
    RingEquiv.apply_symm_apply, ← h]
  rfl

/-- The transition of a chart into itself is the identity.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionPullback_self (c : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) : transitionPullback c c F = F := by
  have h : X.ψ.map (c.2 ≫ Groupoid.inv c.2) = 𝟙 _ := by
    rw [Groupoid.comp_inv, CategoryTheory.Functor.map_id]
  rw [transitionPullback_apply, h]
  exact (latticeTorus.functionFieldEquiv _).symm_apply_apply F

/-- The image of the gluing map `transitionOn c d` in `H_c` lies in the gluing open of the
transition back, `transitionDomain d c`: the inverse of `transitionOn c d` on its image is
admissible for the transition back.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem opensRange_transitionOn_le (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionOn c d).opensRange ≤ transitionDomain d c := by
  rcases isEmpty_or_nonempty (transitionDomain c d) with hD | hD
  · rintro _ ⟨x, rfl⟩
    exact (hD.false x).elim
  let t := transitionOn c d
  let D := transitionDomain c d
  have hV : Nonempty t.opensRange := by
    obtain ⟨x⟩ := hD
    exact ⟨⟨t x, x, rfl⟩⟩
  let φ' : t.opensRange.toScheme ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ := t.isoOpensRange.inv ≫ D.ι
  refine le_transitionDomain d c t.opensRange φ' fun F => ?_
  change φ'.functionFieldPullback.hom F =
    t.opensRange.ι.functionFieldPullback.hom (transitionPullback d c F)
  apply RingHom.injective t.isoOpensRange.hom.functionFieldPullback.hom
  rw [← functionFieldPullback_comp_apply, ← functionFieldPullback_comp_apply,
    MonomialGluing.functionFieldPullback_congr_apply
      (Iso.hom_inv_id_assoc t.isoOpensRange D.ι),
    MonomialGluing.functionFieldPullback_congr_apply (Scheme.Hom.isoOpensRange_hom_ι t)]
  refine Eq.trans ?_ (transitionOn_functionFieldPullback c d _).symm
  change _ = D.ι.functionFieldPullback.hom (transitionPullback c d (transitionPullback d c F))
  rw [transitionPullback_trans, transitionPullback_self]

/-- The transition `t_{cd}` of the gluing: the gluing map of the transition back,
`transitionOn d c : transitionDomain d c → H_d`, lands in `transitionDomain c d`; this is the map
`V_{cd} → V_{dc}` between the two gluing opens (in `H_c` and `H_d`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the seed tori are glued along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionMap (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionDomain d c).toScheme ⟶ (transitionDomain c d).toScheme :=
  IsOpenImmersion.lift (transitionDomain c d).ι (transitionOn d c) (by
    rw [Scheme.Opens.range_ι]
    exact opensRange_transitionOn_le d c)

/-- `t_{cd}` followed by the inclusion of `transitionDomain c d` is the gluing map
`transitionOn d c`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionMap_ι (c d : Σ α : X.G, α ⟶ α₀) :
    transitionMap c d ≫ (transitionDomain c d).ι = transitionOn d c :=
  IsOpenImmersion.lift_fac _ _ _

/-- The transition `t_{cd}` is an open immersion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
instance _root_.OpenImmersionLocus.isOpenImmersion_transitionMap (c d : Σ α : X.G, α ⟶ α₀) :
    IsOpenImmersion (transitionMap c d) := by
  have : IsOpenImmersion (transitionMap c d ≫ (transitionDomain c d).ι) := by
    rw [transitionMap_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (transitionDomain c d).ι

/-- The gluing open of a chart into itself is the whole torus.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionDomain_self (c : Σ α : X.G, α ⟶ α₀) : transitionDomain c c = ⊤ := by
  refine top_le_iff.1 (le_transitionDomain c c ⊤ (⊤ : (torusScheme ℤ _).Opens).ι fun F => ?_)
  change _ = (⊤ : (torusScheme ℤ (X.ψ.obj c.1).Λ).Opens).ι.functionFieldPullback.hom
    (transitionPullback c c F)
  rw [transitionPullback_self]

/-- The gluing map of a chart into itself is the inclusion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionOn_self (c : Σ α : X.G, α ⟶ α₀) :
    transitionOn c c = (transitionDomain c c).ι := by
  have : Nonempty (transitionDomain c c) := by
    rw [transitionDomain_self]
    infer_instance
  have h := homOfLE_transitionOn c c (transitionDomain c c) (transitionDomain c c).ι fun F => by
    change _ = (transitionDomain c c).ι.functionFieldPullback.hom (transitionPullback c c F)
    rw [transitionPullback_self]
  rw [Scheme.homOfLE_rfl, Category.id_comp] at h
  exact h

/-- The transition `t_{cc}` of a chart with itself is the identity.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionMap_self (c : Σ α : X.G, α ⟶ α₀) : transitionMap c c = 𝟙 _ := by
  rw [← cancel_mono (transitionDomain c c).ι, transitionMap_ι, transitionOn_self,
    Category.id_comp]

/-- On an open `W ⊆ H_e` inside `transitionDomain d e` whose image under `transitionOn d e` lies in
`transitionDomain c d`, the composite of the two gluing maps pulls functions back by the transition
`T_{ce}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem lift_comp_transitionOn_functionFieldPullback (c d e : Σ α : X.G, α ⟶ α₀)
    (W : (torusScheme ℤ (X.ψ.obj e.1).Λ).Opens) [Nonempty W] (hW : W ≤ transitionDomain d e)
    (hr : Set.range ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) ⊆
      Set.range (transitionDomain c d).ι)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    haveI : IsOpenImmersion (IsOpenImmersion.lift (transitionDomain c d).ι
        ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr) :=
      IsOpenImmersion.of_comp _ (transitionDomain c d).ι
    (IsOpenImmersion.lift (transitionDomain c d).ι
        ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr ≫
      transitionOn c d).functionFieldPullback.hom F =
      W.ι.functionFieldPullback.hom (transitionPullback c e F) := by
  let ℓ := IsOpenImmersion.lift (transitionDomain c d).ι
    ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr
  have hℓ : ℓ ≫ (transitionDomain c d).ι =
      (torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion ℓ := by
    have : IsOpenImmersion (ℓ ≫ (transitionDomain c d).ι) := by
      rw [hℓ]
      infer_instance
    exact IsOpenImmersion.of_comp _ (transitionDomain c d).ι
  have : Nonempty (transitionDomain c d) := by
    obtain ⟨w⟩ := ‹Nonempty W›
    exact ⟨ℓ w⟩
  have : Nonempty (transitionDomain d e) := by
    obtain ⟨w⟩ := ‹Nonempty W›
    exact ⟨(torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW w⟩
  rw [functionFieldPullback_comp_apply, transitionOn_functionFieldPullback c d F]
  rw [← transitionPullback_trans c d e, ← functionFieldPullback_comp_apply,
    MonomialGluing.functionFieldPullback_congr_apply hℓ, functionFieldPullback_comp_apply,
    transitionOn_functionFieldPullback d e, ← functionFieldPullback_comp_apply,
    MonomialGluing.functionFieldPullback_congr_apply (Scheme.homOfLE_ι _ _)]
  rfl

/-- The cocycle condition, first half: an open `W ⊆ H_e` inside `transitionDomain d e` whose image
under `transitionOn d e` lies in `transitionDomain c d` lies in `transitionDomain c e`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem le_transitionDomain_of_comp (c d e : Σ α : X.G, α ⟶ α₀)
    (W : (torusScheme ℤ (X.ψ.obj e.1).Λ).Opens) [Nonempty W] (hW : W ≤ transitionDomain d e)
    (hr : Set.range ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) ⊆
      Set.range (transitionDomain c d).ι) :
    W ≤ transitionDomain c e :=
  haveI : IsOpenImmersion (IsOpenImmersion.lift (transitionDomain c d).ι
      ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr) :=
    IsOpenImmersion.of_comp _ (transitionDomain c d).ι
  le_transitionDomain c e W _ (lift_comp_transitionOn_functionFieldPullback c d e W hW hr)

/-- The cocycle condition: on an open `W ⊆ H_e` inside `transitionDomain d e` whose image under
`transitionOn d e` lies in `transitionDomain c d`, gluing `H_e` to `H_d` and then `H_d` to `H_c` is
gluing `H_e` to `H_c`: `ψ_{cd} ∘ ψ_{de} = ψ_{ce}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the seed tori are glued along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem homOfLE_transitionOn_of_comp (c d e : Σ α : X.G, α ⟶ α₀)
    (W : (torusScheme ℤ (X.ψ.obj e.1).Λ).Opens) [Nonempty W] (hW : W ≤ transitionDomain d e)
    (hr : Set.range ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) ⊆
      Set.range (transitionDomain c d).ι) :
    (torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE (le_transitionDomain_of_comp c d e W hW hr) ≫
      transitionOn c e =
      IsOpenImmersion.lift (transitionDomain c d).ι
        ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr ≫ transitionOn c d :=
  haveI : IsOpenImmersion (IsOpenImmersion.lift (transitionDomain c d).ι
      ((torusScheme ℤ (X.ψ.obj e.1).Λ).homOfLE hW ≫ transitionOn d e) hr) :=
    IsOpenImmersion.of_comp _ (transitionDomain c d).ι
  homOfLE_transitionOn c e W _ (lift_comp_transitionOn_functionFieldPullback c d e W hW hr)

/-- The transitions are inverse to each other: `t_{dc} ≫ t_{cd} = 𝟙` on `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionMap_comp_transitionMap (c d : Σ α : X.G, α ⟶ α₀) :
    transitionMap d c ≫ transitionMap c d = 𝟙 _ := by
  rcases isEmpty_or_nonempty (transitionDomain c d) with hD | hD
  · exact Scheme.hom_ext_of_forall _ _ fun x => (hD.false x).elim
  have hr : Set.range ((torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE
      (le_refl (transitionDomain c d)) ≫ transitionOn c d) ⊆
      Set.range (transitionDomain d c).ι := by
    rw [Scheme.homOfLE_rfl, Category.id_comp, Scheme.Opens.range_ι]
    exact opensRange_transitionOn_le c d
  have h := homOfLE_transitionOn_of_comp d c d (transitionDomain c d) le_rfl hr
  have hℓ : IsOpenImmersion.lift (transitionDomain d c).ι
      ((torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE (le_refl (transitionDomain c d)) ≫
        transitionOn c d) hr = transitionMap d c := by
    rw [← cancel_mono (transitionDomain d c).ι, IsOpenImmersion.lift_fac, transitionMap_ι,
      Scheme.homOfLE_rfl, Category.id_comp]
  rw [hℓ, transitionOn_self] at h
  rw [← cancel_mono (transitionDomain c d).ι, Category.assoc, transitionMap_ι, ← h,
    Scheme.homOfLE_ι, Category.id_comp]

/-- The transition isomorphism `t_{cd} : transitionDomain d c ≅ transitionDomain c d` between the
gluing opens in `H_c` and in `H_d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the seed tori are glued along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionIso (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionDomain d c).toScheme ≅ (transitionDomain c d).toScheme where
  hom := transitionMap c d
  inv := transitionMap d c
  hom_inv_id := transitionMap_comp_transitionMap d c
  inv_hom_id := transitionMap_comp_transitionMap c d

/-- The image of the gluing map `transitionOn c d` is the gluing open of the transition back.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem opensRange_transitionOn (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionOn c d).opensRange = transitionDomain d c := by
  refine le_antisymm (opensRange_transitionOn_le c d) fun y hy => ?_
  let p : (transitionDomain d c).toScheme := ⟨y, hy⟩
  refine ⟨transitionMap c d p, ?_⟩
  have e1 : transitionOn c d (transitionMap c d p) =
      (transitionDomain d c).ι (transitionMap d c (transitionMap c d p)) :=
    (congrArg (fun f => f (transitionMap c d p)) (transitionMap_ι d c)).symm.trans
      (Scheme.Hom.comp_apply _ _ _)
  have e2 : transitionMap d c (transitionMap c d p) = p :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun f => f p) (transitionMap_comp_transitionMap d c))
  exact e1.trans (congrArg (transitionDomain d c).ι e2)

end AlgebraicGeometry.PositiveSpace
