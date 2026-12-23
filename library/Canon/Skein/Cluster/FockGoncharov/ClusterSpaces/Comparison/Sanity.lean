import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Comparison

noncomputable section

namespace GluedComparisonSanity

open CategoryTheory AlgebraicGeometry MonomialGluing AlgebraicGeometry.PositiveSpace

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects. -/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`. -/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`. -/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`. -/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected. -/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

/-- `𝔾_m = Spec ℚ[ℤ]` as a positive torus. -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms. -/
abbrev gmB : PositiveTorus.Birational := gm

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`). -/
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

/-- The transitions: `𝟙` within a chart, else the inversion. -/
def transition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

/-- The transitions compose. -/
theorem transition_comp (a b c : Bool) :
    transition a b ≫ transition b c = transition a c := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun F => ?_)
  cases a <;> cases b <;> cases c
  all_goals
    try exact gmInversion_pullback_pullback F
  all_goals rfl

/-- The rank-one cluster X-space for `ε = 0`: two charts `𝔾_m` (the seed and its mutation)
related by `x ↦ x⁻¹`. -/
def rankOneX : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => transition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := fun {a b c} _ _ => (transition_comp a b c).symm }

/-- The base chart `false` (the seed itself). -/
def base : rankOneX.G := Chaotic.of false

/-- The chart of the mutated seed, `true`. -/
def trueObj : rankOneX.G := Chaotic.of true

/-- The lattice isomorphism of the chart `b`: the identity for the base, `v ↦ -v` else. -/
def chartEquiv : Bool → (ℤ ≃+ ℤ)
  | false => AddEquiv.refl ℤ
  | true => AddEquiv.neg ℤ

/-- The transitions of the rank-one X-space into the base chart are monomial. -/
def rankOneMonomial : rankOneX.MonomialTransitions base where
  equiv c := chartEquiv c.1
  pullback_eq c := by
    obtain ⟨b, f⟩ := c
    cases b
    · exact (MonomialGluing.monomialPullback_refl (Λ := ℤ)).symm
    · rfl

/-- `X*` of the rank-one X-space: `𝔾_m` over `ℤ`, with charts `𝟙` and `x ↦ x⁻¹`. -/
def xStar : rankOneX.GluedScheme base := rankOneMonomial.gluedScheme

/-- The base chart `(false, 𝟙)`. -/
abbrev cB : Σ α : rankOneX.G, α ⟶ base := ⟨base, 𝟙 base⟩

/-- The chart of the mutated seed `(true, the unique morphism)`. -/
abbrev cT : Σ α : rankOneX.G, α ⟶ base := ⟨trueObj, Chaotic.hom _ _⟩

/-- The torus `𝔾_m = Spec ℤ[ℤ]`. -/
abbrev T : Scheme.{0} := torusScheme ℤ ℤ

/-- The inversion `σ : x ↦ x⁻¹` of the torus over `ℤ`. -/
def σ : T ⟶ T := monomialMap (AddEquiv.neg ℤ)

/-- The inversion is an isomorphism. -/
instance isIso_σ : IsIso σ := isIso_monomialMap _

/-- The inversion is an open immersion. -/
instance isOpenImmersion_σ : IsOpenImmersion σ := IsOpenImmersion.of_isIso σ

/-- The inclusion of the open `U_{cd}` of a gluing is an open immersion (for a named gluing, the
instance is passed by this lemma). -/
theorem isOpenImmersion_overlap_ι {X : PositiveSpace.{0}} {α₀ : X.G} (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) : IsOpenImmersion (G.overlap c d).ι :=
  inferInstance

/-- The charts of `xStar` followed by `σ` are isomorphisms. -/
theorem isIso_chart_σ (c : Σ α : rankOneX.G, α ⟶ base) :
    IsIso (rankOneMonomial.chart c ≫ σ) :=
  IsIso.comp_isIso' (rankOneMonomial.isIso_chart c) isIso_σ

/-- A second gluing of the hand model at `false`: the torus `T`, the chart of `(α, f)` being the
chart of `xStar` followed by `σ`. All clauses of a gluing hold. -/
def xStarσ : rankOneX.GluedScheme base where
  toScheme := T
  chart c := rankOneMonomial.chart c ≫ σ
  isOpenImmersion c := by
    have := isIso_chart_σ c
    infer_instance
  iSup_opensRange := by
    have := isIso_chart_σ cB
    refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨cB,
      (inv (rankOneMonomial.chart cB ≫ σ)) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  pullback_chart c d F := by
    have := rankOneMonomial.isIso_chart c
    have := rankOneMonomial.isIso_chart d
    have e1 := @GluedComparison.functionFieldPullback_comp_apply _ _ _ _ _ _
      (rankOneMonomial.chart c) σ _ isOpenImmersion_σ F
    have e2 := @GluedComparison.functionFieldPullback_comp_apply _ _ _ _ _ _
      (rankOneMonomial.chart d) σ _ isOpenImmersion_σ F
    refine (congrArg (latticeTorus.functionFieldEquiv _) e2).trans
      ((rankOneMonomial.pullback_chart c d _).trans ?_)
    exact congrArg (fun x => (rankOneX.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
      (latticeTorus.functionFieldEquiv _ x)) e1.symm
  maximal c d U _ φ _ hφ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ)
      (rankOneMonomial.gluedScheme.maximal c d U φ hφ)).trans (Category.assoc _ _ _))

/-- The character `X^v` in `ℤ[ℤ]`. -/
abbrev chi (v : ℤ) : AddMonoidAlgebra ℤ ℤ := AddMonoidAlgebra.single v 1

/-- The character `X^v` in `ℚ(x)`. -/
abbrev chiQ (v : ℤ) : (torusScheme ℚ ℤ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)

/-- The character `X` as a function on `T = Spec ℤ[ℤ]`. -/
def chiZ : T.functionField :=
  algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField (chi 1)

/-- `X` on `Spec ℤ[ℤ]` is `X` in `ℚ(x)`. -/
theorem equiv_chiZ : latticeTorus.functionFieldEquiv ℤ chiZ = chiQ 1 := by
  rw [chiZ, functionFieldEquiv_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  norm_num

/-- `X ≠ X⁻¹` in `ℚ(x)`. -/
theorem chiQ_one_ne : chiQ 1 ≠ chiQ (-1) := by
  intro h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) _ h
  have := congrArg (fun p : AddMonoidAlgebra ℚ ℤ => p.coeff 1) h'
  simp only [AddMonoidAlgebra.coeff_single] at this
  norm_num at this

/-- The map of tori of `v ↦ -v` pulls `X` back to `X⁻¹`, read on `ℚ(x)`. -/
theorem monomialMap_neg_pullback :
    latticeTorus.functionFieldEquiv ℤ ((monomialMap (AddEquiv.neg ℤ)).functionFieldPullback.hom
      chiZ) = chiQ (-1) := by
  rw [monomialMap_functionFieldPullback, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The map of tori of the identity lattice map pulls `X` back to `X`, read on `ℚ(x)`. -/
theorem monomialMap_refl_pullback :
    latticeTorus.functionFieldEquiv ℤ ((monomialMap (AddEquiv.refl ℤ)).functionFieldPullback.hom
      chiZ) = chiQ 1 := by
  rw [monomialMap_functionFieldPullback, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.refl_apply]

/-- `σ` is not the identity of `T`. -/
theorem σ_ne_id : σ ≠ 𝟙 T := by
  intro h
  have h1 : latticeTorus.functionFieldEquiv ℤ (σ.functionFieldPullback.hom chiZ) = chiQ (-1) :=
    monomialMap_neg_pullback
  rw [functionFieldPullback_congr_apply h, functionFieldPullback_id_apply, equiv_chiZ] at h1
  exact chiQ_one_ne h1

/-- The chart cover of `xStar` has two different members: the chart of the seed and the chart of
its mutation (a cover by one torus taken twice, or charts glued by the identity, fails). -/
theorem chartCover_ne : xStar.chartCover.f cT ≠ xStar.chartCover.f cB := by
  intro h
  apply chiQ_one_ne
  have h' : rankOneMonomial.chart cT = rankOneMonomial.chart cB := h
  have := rankOneMonomial.isIso_chart cT
  have := rankOneMonomial.isIso_chart cB
  have hT : IsOpenImmersion (rankOneMonomial.chart cT) := IsOpenImmersion.of_isIso _
  have hB : IsOpenImmersion (rankOneMonomial.chart cB) := IsOpenImmersion.of_isIso _
  have hκ := @functionFieldPullback_congr_apply _ _ _ _ _ _ hT hB h' chiZ
  have h2 := congrArg (latticeTorus.functionFieldEquiv ℤ) hκ
  exact (monomialMap_refl_pullback.symm.trans h2.symm).trans monomialMap_neg_pullback

/-- The open `U_{cd}` that `xStar` glues from the mutated chart into the base chart is the whole
torus (the charts are isomorphisms): a reading of the overlap as empty, or as a proper open,
fails here. -/
theorem overlap_eq_top : xStar.overlap cB cT = ⊤ := by
  have := rankOneMonomial.isIso_chart cB
  have h : (rankOneMonomial.chart cB).opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
  change xStar.chart cT ⁻¹ᵁ (rankOneMonomial.chart cB).opensRange = ⊤
  rw [h]
  rfl

/-- The transition `φ_{cd}` that `xStar` reads off, from the mutated chart into the base chart, is
not the inclusion of `U_{cd}`: it pulls `X` back to `X⁻¹` (formula (13) at `ε = 0`, pdf p. 8), so a
reading that glues by the identity fails. -/
theorem overlapMap_ne : xStar.overlapMap cB cT ≠ (xStar.overlap cB cT).ι := by
  intro h
  have hι := isOpenImmersion_overlap_ι xStar cB cT
  have h1 := xStar.overlapMap_functionFieldPullback cB cT chiZ
  have h1' := (@functionFieldPullback_congr_apply _ _ _ _ _ _
    (GluedComparison.isOpenImmersion_overlapMap xStar cB cT) hι h chiZ).symm.trans h1
  have h2 := RingHom.injective _ h1'
  have h3 := congrArg (latticeTorus.functionFieldEquiv (rankOneX.ψ.obj cT.fst).Λ) h2
  rw [RingEquiv.apply_symm_apply] at h3
  apply chiQ_one_ne
  refine (equiv_chiZ.symm.trans h3).trans ?_
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (latticeTorus.functionFieldEquiv ℤ chiZ) = _
  rw [equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- `chart_agree` at the two gluings and the two charts of the hand model. -/
example : Limits.pullback.fst (xStar.chart cB) (xStar.chart cT) ≫ xStarσ.chart cB =
    Limits.pullback.snd (xStar.chart cB) (xStar.chart cT) ≫ xStarσ.chart cT :=
  xStar.chart_agree xStarσ cB cT

/-- The comparison `xStar ⟶ xStarσ` is computed: it is `σ` (by the uniqueness clause, from the
charts alone). -/
theorem comparison_xStarσ : xStar.comparison xStarσ = σ :=
  (xStar.eq_iso_hom xStarσ σ fun _ => rfl).symm

/-- The isomorphism `xStar ≅ xStarσ` is `σ`, not the identity, although both schemes are the torus
`T` (a comparison that ignores the charts fails). -/
theorem iso_xStarσ_ne : (xStar.iso xStarσ).hom ≠ 𝟙 T := by
  change xStar.comparison xStarσ ≠ 𝟙 T
  rw [comparison_xStarσ]
  exact σ_ne_id

/-- `chart_iso_hom` at the mutated chart: the comparison carries the chart `x ↦ x⁻¹` of `xStar` to
the chart of `xStarσ`. -/
example : xStar.chart cT ≫ (xStar.iso xStarσ).hom = xStarσ.chart cT :=
  xStar.chart_iso_hom xStarσ cT

/-- The comparison back, `xStarσ ⟶ xStar`, is inverse to `σ`: computed through `iso_trans` and
`iso_self`. -/
theorem iso_back_comp_σ : (xStarσ.iso xStar).hom ≫ σ = 𝟙 _ := by
  have h := congrArg Iso.hom (xStarσ.iso_trans xStar xStarσ)
  rw [xStarσ.iso_self, Iso.trans_hom] at h
  rw [← comparison_xStarσ]
  exact h

/-- `hom_ext` at `xStar`: a morphism out of `xStar` is fixed by its values on the two charts; here
the composite `xStar ⟶ xStarσ ⟶ xStar` is the identity. -/
theorem comparison_comp_comparison :
    xStar.comparison xStarσ ≫ xStarσ.comparison xStar = 𝟙 _ :=
  xStar.hom_ext fun c => by
    rw [← Category.assoc, xStar.chart_comparison, xStarσ.chart_comparison, Category.comp_id]

/-- The general comparison agrees with the monomial comparison
`MonomialTransitions.gluedSchemeIso`. -/
theorem iso_eq_gluedSchemeIso :
    (rankOneMonomial.gluedSchemeIso xStarσ).hom = (xStar.iso xStarσ).hom :=
  xStar.eq_iso_hom xStarσ _ fun c => rankOneMonomial.gluedSchemeIso_chart xStarσ c

/-- The transition from the mutated chart into the base chart, on coordinate rings, is computed:
`X ↦ X⁻¹` (formula (13) at `ε = 0`, pdf p. 8), read on `ℚ(x)`. -/
theorem transitionRingHom_mut :
    latticeTorus.functionFieldEquiv ℤ (transitionRingHom cB cT (chi 1)) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The transition of the base chart into itself, on coordinate rings, fixes `X`. -/
theorem transitionRingHom_base :
    latticeTorus.functionFieldEquiv ℤ (transitionRingHom cB cB (chi 1)) = chiQ 1 := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.functionFieldEquiv ℤ chiZ)) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ]

/-- The two transitions at the generic point differ: the transition read off the mutation is not
the identity's (a reading that glues the tori by the identity fails). -/
theorem transitionGeneric_ne : transitionGeneric cB cT ≠ transitionGeneric cB cB := by
  intro h
  have h1 : transitionRingHom cB cT (chi 1) = transitionRingHom cB cB (chi 1) :=
    congrArg (fun f => f.hom (chi 1)) (Spec.map_injective h)
  exact chiQ_one_ne (transitionRingHom_base.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ) h1).symm.trans transitionRingHom_mut))

/-- The rational maps of the two transitions differ (Mathlib's `Scheme.RationalMap`): through the
value at the generic point. -/
theorem transitionRationalMap_ne : transitionRationalMap cB cT ≠ transitionRationalMap cB cB := by
  intro h
  exact transitionGeneric_ne ((fromFunctionField_transitionRationalMap cB cT).symm.trans
    ((congrArg Scheme.RationalMap.fromFunctionField h).trans
      (fromFunctionField_transitionRationalMap cB cB)))

/-- The open that `xStar` glues from the mutated chart lies in the domain of the transition's
rational map (`overlap_le_domain`, applied); here it is the whole torus, so the rational map
`x ↦ x⁻¹` is defined on all of `𝔾_m` over `ℤ` (a reading of the domain as a proper open fails). -/
theorem transitionRationalMap_domain_eq_top : (transitionRationalMap cB cT).domain = ⊤ := by
  have h := xStar.overlap_le_domain cB cT
  rw [overlap_eq_top] at h
  exact top_le_iff.1 h

namespace RankOneSeed

open ClusterEnsemble LatticeSeed

/-- The rank-one seed: `I = Fin 1`, `I₀ = ∅`, `ε = 0`, `d = 1`. -/
def r1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by rw [Matrix.zero_apply, Int.cast_zero]⟩
  d := ![1]
  d_pos := by decide
  gcd_d _ := by decide
  skew _ _ := by rw [Matrix.zero_apply, Matrix.zero_apply, zero_div, zero_div, neg_zero]

/-- The lattice seed of `r1`. -/
abbrev R : LatticeSeed (Fin 1) (Fin 1 → ℤ) := r1.toLatticeSeed

/-- The object of `R` in `G_{|R|}`. -/
def baseR : (xPositiveSpace R).G := ⟨⟨⟨R⟩⟩, rfl⟩

/-- The monomial transitions of `X_{|R|}` into the object of `R`. -/
abbrev M : (xPositiveSpace R).MonomialTransitions baseR := xMonomialTransitionsOfRankOne R

/-- The chart of the base `(R, 𝟙)`. -/
abbrev cBase : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- The character lattice `Λ = ℤ¹` of the seed torus of `R`. -/
abbrev L : Type := ((xPositiveSpace R).ψ.obj baseR).Λ

/-- The seed torus `Spec ℤ[Λ]` of `R`. -/
abbrev TR : Scheme.{0} := torusScheme ℤ L

/-- The inversion `X^v ↦ X^{-v}` of the seed torus. -/
def σR : TR ⟶ TR := monomialMap (AddEquiv.neg L)

/-- The inversion is an isomorphism. -/
instance isIso_σR : IsIso σR := isIso_monomialMap _

/-- The charts of `xClusterSchemeOfRankOne R` followed by `σR` are isomorphisms. -/
theorem isIso_chart_σR (c : Σ α : (xPositiveSpace R).G, α ⟶ baseR) :
    IsIso (M.chart c ≫ σR) :=
  IsIso.comp_isIso' (M.isIso_chart c) isIso_σR

/-- A second term of the type `(xPositiveSpace R).GluedScheme _`: the torus, the chart of `(α, f)`
being the chart of `xClusterSchemeOfRankOne R` followed by `σR`. -/
def twistedR : (xPositiveSpace R).GluedScheme baseR where
  toScheme := TR
  chart c := M.chart c ≫ σR
  isOpenImmersion c := by
    have := isIso_chart_σR c
    infer_instance
  iSup_opensRange := by
    have := isIso_chart_σR cBase
    refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨cBase,
      (inv (M.chart cBase ≫ σR)) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  pullback_chart c d F := by
    have := M.isIso_chart c
    have := M.isIso_chart d
    rw [MonomialGluing.functionFieldPullback_comp_apply,
      MonomialGluing.functionFieldPullback_comp_apply]
    exact M.pullback_chart c d _
  maximal c d U _ φ _ hφ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σR)
      (M.gluedScheme.maximal c d U φ hφ)).trans (Category.assoc _ _ _))

/-- `twistedR` is a term of the type `(xPositiveSpace R).GluedScheme _`. -/
example : (xPositiveSpace R).GluedScheme ⟨⟨⟨R⟩⟩, rfl⟩ := twistedR

/-- The character `X^v` of `Λ`, in `ℚ(Λ)`. -/
abbrev chiR (v : L) : (torusScheme ℚ L).functionField :=
  algebraMap (AddMonoidAlgebra ℚ L) _ (AddMonoidAlgebra.single v 1)

/-- `X^v ≠ X^w` in `ℚ(Λ)` for `v ≠ w`. -/
theorem chiR_ne {v w : L} (h : v ≠ w) : chiR v ≠ chiR w := by
  classical
  intro hc
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ L) _ hc
  have h5 := congrArg (fun p : AddMonoidAlgebra ℚ L => p.coeff v) h'
  simp only [AddMonoidAlgebra.coeff_single] at h5
  simp only [Finsupp.single_apply, if_neg (Ne.symm h)] at h5
  norm_num at h5

/-- `σR` pulls the character `X^v` back to `X^{-v}`, read on `ℚ(Λ)`. -/
theorem σR_pullback (v : L) :
    latticeTorus.functionFieldEquiv L (σR.functionFieldPullback.hom
      (algebraMap _ _ (AddMonoidAlgebra.single v (1 : ℤ)))) = chiR (-v) := by
  unfold σR
  rw [monomialMap_functionFieldPullback, functionFieldEquiv_algebraMap,
    latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]
  norm_num

/-- The vector `(1) ∈ Λ = ℤ¹`. -/
abbrev one : L := (fun _ => 1 : Fin 1 → ℤ)

/-- `(1) ≠ -(1)` in `ℤ¹`. -/
theorem one_ne_neg : one ≠ -one := by
  intro he
  have h0 : (1 : ℤ) = -1 := congrFun he 0
  norm_num at h0

/-- The inversion is not the identity of the seed torus. -/
theorem σR_ne_id : σR ≠ 𝟙 TR := by
  intro h
  have h1 := σR_pullback one
  rw [functionFieldPullback_congr_apply h, functionFieldPullback_id_apply,
    functionFieldEquiv_algebraMap] at h1
  refine chiR_ne one_ne_neg (Eq.trans ?_ h1)
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  norm_num

/-- The typed comparison of the two terms of `(xPositiveSpace R).GluedScheme _` is computed: it is
the inversion `σR` (from the charts alone, by the uniqueness clause). -/
theorem xClusterSchemeIso_twistedR :
    (xClusterSchemeIso R (xClusterSchemeOfRankOne R) twistedR).hom = σR :=
  ((xClusterSchemeOfRankOne R).eq_iso_hom twistedR σR fun _ => rfl).symm

/-- The typed comparison is not the identity. -/
theorem xClusterSchemeIso_twistedR_ne :
    (xClusterSchemeIso R (xClusterSchemeOfRankOne R) twistedR).hom ≠ 𝟙 TR := by
  rw [xClusterSchemeIso_twistedR]
  exact σR_ne_id

/-- The typed comparison agrees with the rank-one comparison `xClusterSchemeIsoOfRankOne`. -/
theorem xClusterSchemeIso_eq_rankOne :
    (xClusterSchemeIso R (xClusterSchemeOfRankOne R) twistedR).hom =
      (xClusterSchemeIsoOfRankOne R twistedR).hom :=
  ((xClusterSchemeOfRankOne R).eq_iso_hom twistedR _ fun c =>
    xClusterSchemeIsoOfRankOne_chart R twistedR c).symm

end RankOneSeed

end GluedComparisonSanity
