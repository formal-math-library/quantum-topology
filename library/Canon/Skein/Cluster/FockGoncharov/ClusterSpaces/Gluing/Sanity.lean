import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Gluing

noncomputable section

namespace GluingSanity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonomialGluing
  AlgebraicGeometry.PositiveSpace

/-- The loci of the transitions of a positive space whose transitions into the base are monomial:
every domain is the whole torus, and the transition `H_d → H_c` is `(chart c)⁻¹ ∘ chart d`. -/
def monomialLoci {X : PositiveSpace.{0}} {α₀ : X.G} (M : X.MonomialTransitions α₀) :
    X.TransitionLoci α₀ where
  domain _ _ := ⊤
  map c d := (⊤ : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens).ι ≫ M.chart d ≫ inv (M.chart c)
  isOpenImmersion_map _ _ := inferInstance
  isCompatible_map c d F := by
    rw [GluedComparison.functionFieldPullback_comp_apply,
      GluedComparison.functionFieldPullback_comp_apply]
    congr 1
    apply (latticeTorus.functionFieldEquiv _).injective
    have h2 : (M.chart c).functionFieldPullback.hom
        ((inv (M.chart c)).functionFieldPullback.hom F) = F := by
      rw [← GluedComparison.functionFieldPullback_comp_apply,
        functionFieldPullback_congr_apply (IsIso.hom_inv_id (M.chart c)),
        functionFieldPullback_id_apply]
    have h := M.pullback_chart c d ((inv (M.chart c)).functionFieldPullback.hom F)
    rw [h2] at h
    rw [h, transitionFunctionField]
    exact (RingEquiv.apply_symm_apply _ _).symm
  le_domain _ _ _ _ _ _ _ := le_top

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

/-- The loci of the transitions of the hand model: the whole tori, with the transitions
`(chart c)⁻¹ ∘ chart d`. -/
def xLoci : rankOneX.TransitionLoci base := monomialLoci rankOneMonomial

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

/-- The character `X` as a function on `T = Spec ℤ[ℤ]`. -/
def chiZ : T.functionField :=
  algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)

/-- The character `X^v` in `ℚ(x)`. -/
abbrev chiQ (v : ℤ) : (torusScheme ℚ ℤ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)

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

/-- The transition from the mutated chart into the base chart on function fields is computed:
`X ↦ X⁻¹` (formula (13) at `ε = 0`, pdf p. 8), read on `ℚ(x)`. -/
theorem transitionFunctionField_cB_cT :
    latticeTorus.functionFieldEquiv ℤ (transitionFunctionField cB cT chiZ) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The transition the other way, from the base chart into the mutated chart, is `X ↦ X⁻¹` too. -/
theorem transitionFunctionField_cT_cB :
    latticeTorus.functionFieldEquiv ℤ (transitionFunctionField cT cB chiZ) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The transition between the two charts is not the identity on function fields (a reading of
the transition as the identity of `𝔾_m` fails). -/
theorem transitionFunctionField_cB_cT_ne : transitionFunctionField cB cT chiZ ≠ chiZ := by
  intro h
  apply chiQ_one_ne
  rw [← equiv_chiZ, ← transitionFunctionField_cB_cT, h]

/-- `transitionFunctionField_comp` applied: going to the mutated chart and back is the identity,
here `X ↦ X⁻¹ ↦ X`. -/
theorem transitionFunctionField_round :
    transitionFunctionField cT cB (transitionFunctionField cB cT chiZ) = chiZ :=
  (transitionFunctionField_comp cT cB cT chiZ).trans (transitionFunctionField_self cT chiZ)

/-- Compatibility at the hand model, both morphisms read as maps into `T` (every chart of the hand
model is the torus `T`; instance search does not see through the charts' tori). -/
abbrev IsCompat (c d : Σ α : rankOneX.G, α ⟶ base) {W : Scheme.{0}} [IsIntegral W]
    (j g : W ⟶ T) [hj : IsOpenImmersion j] [hg : IsOpenImmersion g] : Prop :=
  @IsCompatible rankOneX base c d W _ j g hj hg

/-- The identity of `T` is an open immersion. -/
instance isOpenImmersion_id : IsOpenImmersion (𝟙 T) := IsOpenImmersion.of_isIso _

/-- An open immersion into the torus of a chart of the hand model, read as a map into `T`. -/
theorem toT {W : Scheme.{0}} (c : Σ α : rankOneX.G, α ⟶ base)
    (f : W ⟶ torusScheme ℤ (rankOneX.ψ.obj c.1).Λ) [h : IsOpenImmersion f] :
    @IsOpenImmersion W T f :=
  h

/-- If an open immersion is compatible with itself over a transition between two charts of the
hand model, the transition is the identity on function fields. -/
theorem transition_eq_of_isCompat_self (c d : Σ α : rankOneX.G, α ⟶ base) {W : Scheme.{0}}
    [IsIntegral W] (j : W ⟶ T) [IsOpenImmersion j] (h : IsCompat c d j j) (F : T.functionField) :
    transitionFunctionField c d F = F :=
  RingHom.injective _ (h F).symm

/-- If `g` is compatible with `j` over a transition between two charts of the hand model and
`g = j`, the transition is the identity on function fields. -/
theorem transition_eq_of_isCompat_eq (c d : Σ α : rankOneX.G, α ⟶ base) {W : Scheme.{0}}
    [IsIntegral W] (j g : W ⟶ T) [IsOpenImmersion j] [IsOpenImmersion g] (h : IsCompat c d j g)
    (hg : g = j) (F : T.functionField) : transitionFunctionField c d F = F := by
  subst hg
  exact transition_eq_of_isCompat_self c d g h F

/-- The inversion `σ` is compatible with the transition from the mutated chart to the base chart
over the identity `𝟙 T`: `σ^* = 𝟙^* ∘ ψ^*`. -/
theorem isCompatible_σ : IsCompat cB cT (𝟙 T) σ := fun F => by
  refine Eq.trans ?_ (functionFieldPullback_id_apply _).symm
  apply (latticeTorus.functionFieldEquiv _).injective
  refine (monomialMap_functionFieldPullback (AddEquiv.neg ℤ) F).trans ?_
  change _ = latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ F)))
  rw [RingEquiv.apply_symm_apply]

/-- The identity is not compatible with the transition from the mutated chart to the base chart (a
reading that glues the two tori by the identity fails). -/
theorem not_isCompatible_id : ¬ IsCompat cB cT (𝟙 T) (𝟙 T) := fun h =>
  transitionFunctionField_cB_cT_ne (transition_eq_of_isCompat_self cB cT (𝟙 T) h chiZ)

/-- `IsCompatible.eq` applied: the only open immersion `T → T` compatible with the transition over
`𝟙 T` is `σ`; in particular it is not the identity. -/
theorem eq_σ_of_isCompatible (g : T ⟶ T) [hg : IsOpenImmersion g] (h : IsCompat cB cT (𝟙 T) g) :
    g = σ :=
  @IsCompatible.eq rankOneX base T _ cB cT (𝟙 T) g σ isOpenImmersion_id hg isOpenImmersion_σ h
    isCompatible_σ

/-- `domain_self` applied: the locus of a chart to itself is the whole torus. -/
example : xLoci.domain cT cT = ⊤ := xLoci.domain_self cT

/-- `map_self` applied: the transition of the mutated chart to itself is the inclusion. -/
example : xLoci.map cT cT = (xLoci.domain cT cT).ι := xLoci.map_self cT

/-- `range_map_subset` applied at the two different charts. -/
example : Set.range (xLoci.map cT cB) ⊆ Set.range (xLoci.domain cB cT).ι :=
  xLoci.range_map_subset cB cT

/-- The transition `map cT cB` of the loci is not the inclusion of its domain. -/
theorem map_ne_ι : xLoci.map cT cB ≠ (xLoci.domain cT cB).ι := by
  intro h
  have := toT cB (xLoci.domain cT cB).ι
  have := toT cT (xLoci.map cT cB)
  have hc : IsCompat cT cB (xLoci.domain cT cB).ι (xLoci.map cT cB) := xLoci.isCompatible_map cT cB
  exact transitionFunctionField_cB_cT_ne (transitionFunctionField_round.symm.trans
    (transition_eq_of_isCompat_eq cT cB _ _ hc h _)).symm

/-- The transition `trans cB cT` of the overlaps of the glue datum is not the identity (both
overlaps are the whole torus here, so the two sides have the same type). -/
theorem trans_ne_id : xLoci.trans cB cT ≠ 𝟙 _ := by
  intro h
  apply map_ne_ι
  exact (xLoci.trans_ι cB cT).symm.trans
    ((congrArg (· ≫ (xLoci.domain cB cT).ι) h).trans (Category.id_comp _))

/-- The transition `trans'` of the triple overlaps is not the identity. -/
theorem trans'_ne_id : xLoci.trans' cB cT cB ≠ 𝟙 _ := by
  intro h
  have e := xLoci.trans'_fst_ι cB cT cB
  rw [h] at e
  have e' := (Category.id_comp _).symm.trans e
  have := toT cB (pullback.fst (xLoci.domain cT cB).ι (xLoci.domain cB cB).ι ≫
    (xLoci.domain cT cB).ι)
  have := toT cT (pullback.fst (xLoci.domain cT cB).ι (xLoci.domain cB cB).ι ≫ xLoci.map cT cB)
  have hc : IsCompat cT cB
      (pullback.fst (xLoci.domain cT cB).ι (xLoci.domain cB cB).ι ≫ (xLoci.domain cT cB).ι :
        _ ⟶ torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ)
      (pullback.fst (xLoci.domain cT cB).ι (xLoci.domain cB cB).ι ≫ xLoci.map cT cB :
        _ ⟶ torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ) :=
    (xLoci.isCompatible_map cT cB).comp_left _
  exact transitionFunctionField_cB_cT_ne (transitionFunctionField_round.symm.trans
    (transition_eq_of_isCompat_eq cT cB _ _ hc e'.symm _)).symm

/-- The cocycle applied at the charts `cB, cT, cB`. -/
example : xLoci.trans' cB cT cB ≫ xLoci.trans' cT cB cB ≫ xLoci.trans' cB cB cT = 𝟙 _ :=
  xLoci.cocycle cB cT cB

/-- The glue datum's transition `t cB cT` is the module's `trans`, and it is not the identity. -/
theorem glueData_t_ne_id : xLoci.glueData.t cB cT ≠ 𝟙 _ :=
  trans_ne_id

/-- `map_chart` applied at the two charts. -/
example : xLoci.map cT cB ≫ xLoci.chart cT = (xLoci.domain cT cB).ι ≫ xLoci.chart cB :=
  xLoci.map_chart cB cT

/-- `iSup_opensRange_chart` applied: the two charts cover the glued scheme. -/
example : ⨆ c, (xLoci.chart c).opensRange = ⊤ := xLoci.iSup_opensRange_chart

/-- The glued scheme has two different charts: the chart of the mutated seed is not the chart of
the seed (a gluing by the identity would make them equal). -/
theorem chart_ne : xLoci.chart cT ≠ xLoci.chart cB := by
  intro h
  apply map_ne_ι
  have e := xLoci.map_chart cB cT
  rw [h] at e
  exact (cancel_mono (xLoci.chart cB)).1 e

/-- Every object of the covering groupoid of the hand model is one of the two charts. -/
theorem cases_chart (c : Σ α : rankOneX.G, α ⟶ base) : c = cB ∨ c = cT := by
  obtain ⟨b, f⟩ := c
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The chart of the seed is onto the glued scheme: the whole mutated torus is glued onto it (a
disjoint union of the tori, without identification, fails). -/
theorem chart_cB_surjective : Function.Surjective (xLoci.chart cB) := by
  intro x
  obtain ⟨c, y, rfl⟩ := Scheme.GlueData.ι_jointly_surjective xLoci.glueData x
  rcases cases_chart c with rfl | rfl
  · exact ⟨y, rfl⟩
  · refine ⟨xLoci.map cB cT ⟨y, trivial⟩, ?_⟩
    have e := congrArg (fun f : (xLoci.domain cB cT).toScheme ⟶ xLoci.glued => f ⟨y, trivial⟩)
      (xLoci.map_chart cT cB)
    exact e.trans rfl

end GluingSanity
