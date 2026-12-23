import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Loci

noncomputable section

namespace TransitionLociSanity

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

/-- The character `X^v` in `ℚ(x)`. -/
abbrev chiQ (v : ℤ) : (torusScheme ℚ ℤ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)

/-- The character `X` as a function on `T = Spec ℤ[ℤ]`. -/
def chiZ : T.functionField :=
  algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField
    (AddMonoidAlgebra.single 1 1)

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

/-- The open `U_{cd}` that `xStar` glues from the mutated chart into the base chart is the whole
torus (the charts are isomorphisms). -/
theorem overlap_eq_top : xStar.overlap cB cT = ⊤ := by
  have := rankOneMonomial.isIso_chart cB
  have h : (rankOneMonomial.chart cB).opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
  change xStar.chart cT ⁻¹ᵁ (rankOneMonomial.chart cB).opensRange = ⊤
  rw [h]
  rfl

/-- The transition `φ_{cd}` that `xStar` reads off, from the mutated chart into the base chart, is
not the inclusion of `U_{cd}`: it pulls `X` back to `X⁻¹` (formula (13) at `ε = 0`, pdf p. 8). -/
theorem overlapMap_ne : xStar.overlapMap cB cT ≠ (xStar.overlap cB cT).ι := by
  intro h
  have hι : IsOpenImmersion (xStar.overlap cB cT).ι := inferInstance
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

/-- The loci of the transitions of the hand model, given by its gluing `xStar`. -/
abbrev xLoci : rankOneX.TransitionLoci base := xStar.transitionLoci

/-- `GluedScheme.nonempty_transitionDomain`, applied: the gluing `xStar` makes the gluing open of
the mutation non-empty. -/
example : Nonempty (transitionDomain cB cT) := xStar.nonempty_transitionDomain cB cT

/-- `GluedScheme.transitionLoci_domain`, applied, and the locus of the mutation computed: it is the
whole torus (a reading of the locus as empty, or as a proper open, fails here). -/
theorem xLoci_domain_eq_top : xLoci.domain cB cT = ⊤ :=
  (xStar.transitionLoci_domain cB cT).trans overlap_eq_top

/-- `TransitionLoci.domain_eq`, applied: the locus of the mutation is `transitionDomain cB cT`,
which is therefore the whole torus. -/
theorem transitionDomain_eq_top : transitionDomain cB cT = ⊤ :=
  (xLoci.domain_eq cB cT).symm.trans xLoci_domain_eq_top

/-- `TransitionLoci.map_eq`, applied: the map of the locus of the mutation is the gluing map
`transitionOn cB cT`, restricted. -/
example : xLoci.map cB cT = T.homOfLE (xLoci.domain_le_transitionDomain cB cT) ≫
    transitionOn cB cT :=
  xLoci.map_eq cB cT

/-- The map of the locus of the mutation is not the inclusion: the tori are glued by `x ↦ x⁻¹`,
not by the identity (a reading that glues along the identity fails). -/
theorem xLoci_map_ne : xLoci.map cB cT ≠ (xLoci.domain cB cT).ι := by
  intro h
  apply overlapMap_ne
  refine (xStar.overlapMap_eq cB cT).trans ?_
  change T.homOfLE _ ≫ xLoci.map cB cT = _
  rw [h]
  exact Scheme.homOfLE_ι _ _

/-- `GluedScheme.map_chart`, applied at the mutation: on the whole torus, the chart of the mutated
seed is `x ↦ x⁻¹` followed by the chart of the seed. -/
example : (xLoci.domain cB cT).ι ≫ xStar.chart cT = xLoci.map cB cT ≫ xStar.chart cB :=
  xStar.map_chart cB cT

/-- The relation of the charts, read through the map of the loci, is not the naive one: the chart
of the mutated seed is not the chart of the seed on the locus (its map is not the inclusion, and
the chart of the seed is a monomorphism). -/
theorem chart_cT_ne : (xLoci.domain cB cT).ι ≫ xStar.chart cT ≠
    (xLoci.domain cB cT).ι ≫ xStar.chart cB := by
  intro h
  exact xLoci_map_ne ((cancel_mono (xStar.chart cB)).1 ((xStar.map_chart cB cT).symm.trans h))

/-- Every gluing open of the hand model is non-empty (read off the gluing `xStar`). -/
theorem hX : ∀ c d : Σ α : rankOneX.G, α ⟶ base, Nonempty (transitionDomain c d) :=
  xStar.nonempty_transitionDomain

/-- `transitionLoci`, exercised: its locus of the mutation is the whole torus and its map is not the
inclusion. -/
theorem transitionLoci_mutation : (transitionLoci rankOneX base hX).domain cB cT = ⊤ ∧
    (transitionLoci rankOneX base hX).map cB cT ≠
      ((transitionLoci rankOneX base hX).domain cB cT).ι :=
  ⟨transitionDomain_eq_top, xLoci_map_ne⟩

/-- `TransitionLoci.eq_transitionLoci` and `TransitionLoci.subsingleton`, applied: the loci read
off the gluing and the loci built from the gluing opens are one term. -/
example : xLoci = transitionLoci rankOneX base hX :=
  (TransitionLoci.subsingleton).elim _ _

/-- `TransitionLoci.eq_transitionLoci`, applied at the loci of the gluing. -/
example : xLoci = transitionLoci rankOneX base xLoci.nonempty_transitionDomain :=
  xLoci.eq_transitionLoci

/-- `nonempty_transitionLoci_iff`, applied: the hand model has loci, since its gluing opens are
non-empty. -/
example : Nonempty (rankOneX.TransitionLoci base) :=
  (nonempty_transitionLoci_iff rankOneX base).2 hX

/-- The gluing open of the mutation is non-empty (read off the gluing `xStar`). -/
instance nonempty_cB_cT : Nonempty (transitionDomain cB cT) := hX cB cT

/-- `isCompatible_transitionOn`, applied at the mutation. -/
example : IsCompatible cB cT (transitionDomain cB cT).ι (transitionOn cB cT) :=
  isCompatible_transitionOn cB cT

/-- The glue datum over the loci built here (`TransitionLoci.glueData` of the gluing file): its
transition of the mutation, followed by the inclusion of its target, is the map `x ↦ x⁻¹` of the
locus back, not an inclusion. -/
example : (transitionLoci rankOneX base hX).trans cT cB ≫
    ((transitionLoci rankOneX base hX).domain cT cB).ι = transitionOn cB cT :=
  (transitionLoci rankOneX base hX).trans_ι cT cB

/-- The transition of the overlaps of the glue datum is not an inclusion: followed by the
inclusion of its target, it is `x ↦ x⁻¹`, not the inclusion of its source (a reading that glues
the overlaps by the identity fails). -/
theorem trans_ne : (transitionLoci rankOneX base hX).trans cT cB ≫
    ((transitionLoci rankOneX base hX).domain cT cB).ι ≠
      ((transitionLoci rankOneX base hX).domain cB cT).ι := by
  rw [TransitionLoci.trans_ι]
  exact xLoci_map_ne

/-- `transitionLoci_trans`, applied: the transition of the overlaps of the glue datum is the
transition map `transitionMap cT cB` of the file of the transition domains. -/
example : (transitionLoci rankOneX base hX).trans cT cB = transitionMap cT cB :=
  transitionLoci_trans hX cT cB

/-- `isAdmissibleOpen_iff`, applied: the gluing open of the mutation is admissible, with the
gluing map as the compatible open immersion. -/
example : IsAdmissibleOpen cB cT (transitionDomain cB cT) :=
  (isAdmissibleOpen_iff cB cT _).2
    ⟨transitionOn cB cT, inferInstance, isCompatible_transitionOn cB cT⟩

/-- The inclusion of a gluing open is an open immersion (for any positive space). -/
theorem isOpenImmersion_transitionDomain_ι {X : PositiveSpace.{0}} {α₀ : X.G}
    (c d : Σ α : X.G, α ⟶ α₀) : IsOpenImmersion (transitionDomain c d).ι :=
  inferInstance

/-- The inclusion of the gluing open of the mutation, read as a map into the torus of the base
chart (the two tori of the hand model are the same `𝔾_m`). -/
def ιT : (transitionDomain cB cT).toScheme ⟶ torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ :=
  (transitionDomain cB cT).ι

/-- `ιT` is an open immersion. -/
instance isOpenImmersion_ιT : IsOpenImmersion ιT :=
  isOpenImmersion_transitionDomain_ι cB cT

/-- A non-example: the inclusion of the gluing open is not compatible with the transition
`x ↦ x⁻¹` (the compatible map is unique, and it is not the inclusion). -/
theorem not_isCompatible_ι : ¬ IsCompatible cB cT (transitionDomain cB cT).ι ιT := fun h => by
  have e : transitionOn cB cT = ιT := (isCompatible_transitionOn cB cT).eq h
  exact xLoci_map_ne e

/-- `transitionFunctionField_apply`, applied at `X`: both readings of the transition send `X` to
`X⁻¹`'s preimage, and they are the same function. -/
example : transitionFunctionField cB cT chiZ = transitionPullback cB cT chiZ :=
  transitionFunctionField_apply cB cT chiZ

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

/-- The loci of the transitions of the standing cluster X-space of the rank-one seed, read off its
monomial gluing. -/
def xRankOneLoci : (xPositiveSpace R).TransitionLoci ⟨⟨⟨R⟩⟩, rfl⟩ :=
  GluedScheme.transitionLoci (xClusterSchemeOfRankOne R)

/-- `GluedScheme.nonempty_transitionDomain`, applied at the standing rank-one X-space: every gluing
open of its transitions is non-empty. -/
example : ∀ c d : Σ α : (xPositiveSpace R).G, α ⟶ ⟨⟨⟨R⟩⟩, rfl⟩,
    Nonempty (transitionDomain c d) :=
  GluedScheme.nonempty_transitionDomain (xClusterSchemeOfRankOne R)

/-- The loci of the standing rank-one X-space are the ones built from its gluing opens. -/
example : xRankOneLoci = transitionLoci (xPositiveSpace R) ⟨⟨⟨R⟩⟩, rfl⟩
    xRankOneLoci.nonempty_transitionDomain :=
  xRankOneLoci.eq_transitionLoci

end RankOneSeed

end TransitionLociSanity
