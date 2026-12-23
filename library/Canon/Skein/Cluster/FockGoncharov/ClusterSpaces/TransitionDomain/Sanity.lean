import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionDomain

noncomputable section

namespace TransitionDomainSanity

open CategoryTheory AlgebraicGeometry MonomialGluing AlgebraicGeometry.PositiveSpace
  OpenImmersionLocus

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

/-- The gluing open of the transition `x ↦ x⁻¹` from the mutated chart into the base chart is the
whole torus: computed through `GluedScheme.overlap_eq_transitionDomain` at `xStar` (a reading of
the gluing open as empty, or as a proper open, fails here). -/
theorem transitionDomain_eq_top : transitionDomain cB cT = ⊤ :=
  (xStar.overlap_eq_transitionDomain cB cT).symm.trans overlap_eq_top

/-- The gluing open of the mutation is non-empty (it is the whole torus). -/
instance nonempty_transitionDomain : Nonempty (transitionDomain cB cT) := by
  rw [transitionDomain_eq_top]
  exact ⟨⟨genericPoint T, trivial⟩⟩

/-- `isOpenImmersion_transitionOn`, applied: the gluing map of the mutation is an open
immersion. -/
example : IsOpenImmersion (transitionOn cB cT) := inferInstance

/-- `GluedScheme.overlapMap_eq`, applied: the transition that `xStar` reads off is the gluing map
`transitionOn cB cT` on its open. -/
example : xStar.overlapMap cB cT = T.homOfLE (xStar.overlap_le_transitionDomain cB cT) ≫
    transitionOn cB cT :=
  xStar.overlapMap_eq cB cT

/-- The gluing map of the mutation is not the inclusion of its open: the tori are glued by
`x ↦ x⁻¹`, not by the identity (a reading that glues by the identity, or by the domain of
definition's inclusion, fails). -/
theorem transitionOn_ne : transitionOn cB cT ≠ (transitionDomain cB cT).ι := by
  intro h
  apply overlapMap_ne
  refine (xStar.overlapMap_eq cB cT).trans ?_
  rw [h]
  exact Scheme.homOfLE_ι _ _

/-- `isAdmissibleOpen_transitionDomain`, applied: the whole torus is admissible for the mutation,
with the gluing map `transitionOn cB cT`. -/
example : IsAdmissibleOpen cB cT (transitionDomain cB cT) :=
  isAdmissibleOpen_transitionDomain cB cT

/-- The whole torus is admissible for the mutation (`IsAdmissibleOpen`, exercised at `⊤`). -/
theorem isAdmissibleOpen_top : IsAdmissibleOpen cB cT ⊤ := by
  have h := isAdmissibleOpen_transitionDomain cB cT
  rw [transitionDomain_eq_top] at h
  exact h

/-- `transitionDomain_le_domain`, applied: the gluing open lies in the domain of definition of the
rational map `x ↦ x⁻¹`, which is therefore the whole torus. -/
theorem transitionRationalMap_domain_eq_top : (transitionRationalMap cB cT).domain = ⊤ :=
  top_le_iff.1 (transitionDomain_eq_top ▸ transitionDomain_le_domain cB cT)

/-- `homOfLE_transitionOn`, applied at the admissible open `U_{cd}` of `xStar` with its transition:
the gluing map restricts to it. -/
example : T.homOfLE (le_transitionDomain cB cT (xStar.overlap cB cT) (xStar.overlapMap cB cT)
    (xStar.overlapMap_functionFieldPullback cB cT)) ≫ transitionOn cB cT =
    xStar.overlapMap cB cT :=
  homOfLE_transitionOn cB cT _ _ (xStar.overlapMap_functionFieldPullback cB cT)

/-- `OpenImmersionLocus.eq_of_apply_eq`, applied: the inversion `σ` of `𝔾_m`, on the whole torus
taken twice, identifies no two points. -/
example (x y : (⊤ : T.Opens).toScheme) (h : ((⊤ : T.Opens).ι ≫ σ) x = ((⊤ : T.Opens).ι ≫ σ) y) :
    (⊤ : T.Opens).ι x = (⊤ : T.Opens).ι y :=
  eq_of_apply_eq (U₁ := ⊤) (U₂ := ⊤) _ _ ⟨genericPoint T, trivial, trivial⟩ rfl x y h

/-- The transition from the base chart to the mutated chart on function fields sends `X` to
`X⁻¹` (formula (13) at `ε = 0`, pdf p. 8), read on `ℚ(x)`: computed. -/
theorem transitionPullback_BT :
    latticeTorus.functionFieldEquiv ℤ (transitionPullback cB cT chiZ) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The transition back, from the mutated chart to the base chart, also sends `X` to `X⁻¹`:
computed. -/
theorem transitionPullback_TB :
    latticeTorus.functionFieldEquiv ℤ (transitionPullback cT cB chiZ) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- The transition is not the identity on function fields (a reading that glues by the identity
fails). -/
theorem transitionPullback_BT_ne : transitionPullback cB cT chiZ ≠ chiZ := by
  intro h
  apply chiQ_one_ne
  rw [← equiv_chiZ, ← transitionPullback_BT, h]

/-- `transitionPullback_trans`, applied: mutating twice is the identity, `T_{TB} ∘ T_{BT} = T_{BB}`
on `X`, and `T_{BB}` fixes `X` (`transitionPullback_self`). -/
example : transitionPullback cT cB (transitionPullback cB cT chiZ) = chiZ :=
  (transitionPullback_trans cB cT cB chiZ).trans (transitionPullback_self cB chiZ)

/-- The open `U_{cd}` that `xStar` glues from the base chart into the mutated chart is the whole
torus (the charts are isomorphisms). -/
theorem overlap_TB_eq_top : xStar.overlap cT cB = ⊤ := by
  have := rankOneMonomial.isIso_chart cT
  have h : (rankOneMonomial.chart cT).opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
  change xStar.chart cB ⁻¹ᵁ (rankOneMonomial.chart cT).opensRange = ⊤
  rw [h]
  rfl

/-- The gluing open of the transition back is the whole torus too. -/
theorem transitionDomain_TB_eq_top : transitionDomain cT cB = ⊤ :=
  (xStar.overlap_eq_transitionDomain cT cB).symm.trans overlap_TB_eq_top

/-- The gluing open of the transition back is non-empty. -/
instance nonempty_transitionDomain_TB : Nonempty (transitionDomain cT cB) := by
  rw [transitionDomain_TB_eq_top]
  exact ⟨⟨genericPoint T, trivial⟩⟩

/-- `opensRange_transitionOn`, applied: the image of the gluing map `x ↦ x⁻¹` of the mutation is
the gluing open of the transition back, the whole torus. -/
example : (transitionOn cB cT).opensRange = ⊤ :=
  (opensRange_transitionOn cB cT).trans transitionDomain_TB_eq_top

/-- The inclusion of a gluing open is an open immersion (for a named positive space, the instance
is passed by this lemma). -/
theorem isOpenImmersion_transitionDomain_ι {X : PositiveSpace.{0}} {α₀ : X.G}
    (c d : Σ α : X.G, α ⟶ α₀) : IsOpenImmersion (transitionDomain c d).ι :=
  inferInstance

/-- A gluing map whose transition moves some function is not the inclusion of its open. -/
theorem transitionOn_ne_ι {c d : Σ α : rankOneX.G, α ⟶ base} [Nonempty (transitionDomain c d)]
    (F : (torusScheme ℤ (rankOneX.ψ.obj c.1).Λ).functionField)
    (hF : transitionPullback c d F ≠ F) : transitionOn c d ≠ (transitionDomain c d).ι := by
  intro h
  apply hF
  have k := (@functionFieldPullback_congr_apply _ _ _ _ _ _ (isOpenImmersion_transitionOn c d)
    (isOpenImmersion_transitionDomain_ι c d) h F).symm.trans
    (transitionOn_functionFieldPullback c d F)
  exact (RingHom.injective _ k).symm

/-- The transition map `t_{BT}`, followed by the inclusion of its target, is the gluing map of the
transition back, which is not the inclusion: the two gluing opens are identified by `x ↦ x⁻¹`,
not by the identity. -/
theorem transitionMap_BT_ne :
    transitionMap cB cT ≫ (transitionDomain cB cT).ι ≠ (transitionDomain cT cB).ι := by
  rw [transitionMap_ι]
  refine transitionOn_ne_ι chiZ fun h => chiQ_one_ne ?_
  rw [← equiv_chiZ, ← transitionPullback_TB, h]

/-- `transitionMap_comp_transitionMap`, applied: the transitions of the mutation are inverse. -/
example : transitionMap cT cB ≫ transitionMap cB cT = 𝟙 _ :=
  transitionMap_comp_transitionMap cB cT

/-- `transitionIso`, exercised: its inverse is the transition map back, and composing gives the
identity of the gluing open in the base chart. -/
example : (transitionIso cB cT).hom ≫ (transitionIso cB cT).inv = 𝟙 _ :=
  (transitionIso cB cT).hom_inv_id

/-- `transitionIso` is not the identity-like gluing: its underlying map, followed by the inclusion
of its target, is not the inclusion of its source. -/
example : (transitionIso cB cT).hom ≫ (transitionDomain cB cT).ι ≠ (transitionDomain cT cB).ι :=
  transitionMap_BT_ne

/-- `transitionMap_self` and `transitionDomain_self`, applied at the mutated chart (degenerate:
the identity transition). -/
example : transitionMap cT cT = 𝟙 _ ∧ transitionDomain cT cT = ⊤ :=
  ⟨transitionMap_self cT, transitionDomain_self cT⟩

/-- The whole torus of the base chart, glued by `x ↦ x⁻¹` into the mutated chart, lands in the
gluing open of the transition back into the base chart. -/
theorem range_BTB : Set.range (T.homOfLE (le_of_eq transitionDomain_TB_eq_top.symm) ≫
    transitionOn cT cB) ⊆ Set.range (transitionDomain cB cT).ι := by
  intro x _
  rw [Scheme.Opens.range_ι, transitionDomain_eq_top]
  trivial

/-- `le_transitionDomain_of_comp`, applied: gluing the base chart to the mutated chart and back
lands in the gluing open of the base chart with itself. -/
example : (⊤ : T.Opens) ≤ transitionDomain cB cB :=
  le_transitionDomain_of_comp cB cT cB ⊤ (le_of_eq transitionDomain_TB_eq_top.symm) range_BTB

/-- `homOfLE_transitionOn_of_comp`, applied (the cocycle condition at `(B, T, B)`): `x ↦ x⁻¹`
followed by `x ↦ x⁻¹` is the gluing map of the base chart with itself. -/
example : T.homOfLE (le_transitionDomain_of_comp cB cT cB ⊤
    (le_of_eq transitionDomain_TB_eq_top.symm) range_BTB) ≫ transitionOn cB cB =
    IsOpenImmersion.lift (transitionDomain cB cT).ι
      (T.homOfLE (le_of_eq transitionDomain_TB_eq_top.symm) ≫ transitionOn cT cB) range_BTB ≫
      transitionOn cB cT :=
  homOfLE_transitionOn_of_comp cB cT cB ⊤ _ range_BTB

/-- If the gluing open of a transition is the whole torus `H_d`, the transition sends the germ of
every global section of `H_c` to a Laurent polynomial with integer coefficients on `H_d`: the
inverse of the inclusion followed by the gluing map is a morphism `H_d → H_c`. -/
theorem exists_algebraMap_of_eq_top {X : PositiveSpace.{0}} {α₀ : X.G}
    (c d : Σ α : X.G, α ⟶ α₀) (h : transitionDomain c d = ⊤)
    (s : Γ(torusScheme ℤ (X.ψ.obj c.1).Λ, ⊤)) :
    ∃ r : AddMonoidAlgebra ℤ (X.ψ.obj d.1).Λ,
      transitionPullback c d ((torusScheme ℤ (X.ψ.obj c.1).Λ).germToFunctionField ⊤ s) =
        algebraMap _ (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField r := by
  have : Nonempty (transitionDomain c d) := by
    rw [h]
    infer_instance
  have : IsIso (transitionDomain c d).ι := by
    rw [h]
    exact inferInstanceAs (IsIso (Scheme.topIso _).hom)
  let ψ := inv (transitionDomain c d).ι ≫ transitionOn c d
  have hψ : ∀ F, ψ.functionFieldPullback.hom F = transitionPullback c d F := by
    intro F
    rw [GluedComparison.functionFieldPullback_comp_apply, transitionOn_functionFieldPullback,
      ← GluedComparison.functionFieldPullback_comp_apply,
      functionFieldPullback_congr_apply (IsIso.inv_hom_id (transitionDomain c d).ι),
      functionFieldPullback_id_apply]
    rfl
  refine ⟨(Scheme.ΓSpecIso _).hom (ψ.appTop s), ?_⟩
  rw [← hψ, ← appTop_germ, algebraMap_eq_germ]
  congr 1
  exact (Iso.hom_inv_id_apply _ _).symm

namespace RankOneA

open ClusterEnsemble LatticeSeed Module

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

theorem hR : (0 : Fin 1) ∉ R.frozen := Set.notMem_empty 0

/-- The mutation `μ_0 : R → μ_0 R`. -/
abbrev e0 : R.ClusterStep (R.mutate 0 hR) := ClusterStep.mutate 0 hR

/-- The object of `R` in its component `G_{|R|}`. -/
def baseR : ClusterModularGroupoid.Component R := ⟨⟨⟨R⟩⟩, rfl⟩

/-- The object of the mutated seed in the component of `R`. -/
def mutObj : ClusterModularGroupoid.Component R :=
  ⟨⟨⟨R.mutate 0 hR⟩⟩, Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map e0)))⟩

/-- The class of `μ_0` in `G_{|R|}`. -/
def mutHom : baseR ⟶ mutObj :=
  ObjectProperty.homMk
    ((CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e0))

/-- The chart of the seed `R` of `A_{|R|}` at the base `R`. -/
abbrev cR : Σ α : (aPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 _⟩

/-- The chart of the mutated seed of `A_{|R|}` at the base `R`. -/
abbrev cM : Σ α : (aPositiveSpace R).G, α ⟶ baseR := ⟨mutObj, Groupoid.inv mutHom⟩

/-- The A-mutation pulls `A'` back to `2 / A` (formula (14), pdf p. 8, with both monomials `1`). -/
theorem aMut_pullback :
    (R.aMutationIso 0 hR).pullback
      (algebraMap (AddMonoidAlgebra ℚ (R.mutate 0 hR).aPositive.Λ)
        (torusScheme ℚ (R.mutate 0 hR).aPositive.Λ).functionField
        (AddMonoidAlgebra.single ((R.mutate 0 hR).quasidualBasis 0) (1 : ℚ))) =
    2 / algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) (torusScheme ℚ R.aPositive.Λ).functionField
      (AddMonoidAlgebra.single (R.quasidualBasis 0) (1 : ℚ)) := by
  have h0 : R.toSeed.exchangeExponent 0 (Seed.integral_row hR) 0 = 0 := exchangeExponent_self_eq_zero R 0 hR
  have hP : (R.toSeed.aPlus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aPlus, Fin.prod_univ_one, h0, Int.toNat_zero, pow_zero]
  have hM : (R.toSeed.aMinus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero, pow_zero]
  rw [aMutationIso_pullback_basis R 0 hR (aGeneric_isUnit R 0 hR) 0]
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis,
    toMul_ofMul, hP, hM, Units.val_one]
  rw [div_eq_mul_inv, mul_comm]; norm_num
  left; rfl

/-- `aStep` on the mutation is the A-mutation. -/
theorem aStep_e0 : aStep.map e0 = R.aMutationIso 0 hR := rfl

/-- The transition of the gluing from the base chart into the mutated chart is the class of
`μ_0`. -/
theorem map_cR_cM : (aPositiveSpace R).ψ.map (cR.2 ≫ Groupoid.inv cM.2) =
    (aPositiveSpace R).ψ.map mutHom := by
  congr 1

/-- The gluing open of the rank-one A-mutation `A ↦ 2/A` over `ℤ` is not the whole torus: on the
whole torus the transition would send the unit `A'⁻¹` to `A/2`, which is not a Laurent polynomial
with integer coefficients. (A reading of the gluing open as the whole torus, as for the X-side
`x ↦ x⁻¹`, fails here; the open is `D(2)`, not computed here.) -/
theorem transitionDomain_ne_top : transitionDomain cM cR ≠ ⊤ := by
  intro h
  have hmap : (aPositiveSpace R).ψ.map mutHom = aStep.map e0 := Category.id_comp _
  let q' : (R.mutate 0 hR).aPositive.Λ := (R.mutate 0 hR).quasidualBasis 0
  obtain ⟨r, hr⟩ := exists_algebraMap_of_eq_top cM cR h
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ (R.mutate 0 hR).aPositive.Λ))).inv
      (AddMonoidAlgebra.single (-q') 1))
  have h0 := congrArg (latticeTorus.functionFieldEquiv _)
    ((transitionPullback_apply cM cR _).symm.trans hr)
  rw [RingEquiv.apply_symm_apply, map_cR_cM, hmap, aStep_e0] at h0
  have h1 : (R.aMutationIso 0 hR).pullback (latticeTorus.functionFieldEquiv
      (R.mutate 0 hR).aPositive.Λ (algebraMap (AddMonoidAlgebra ℤ (R.mutate 0 hR).aPositive.Λ)
        (torusScheme ℤ (R.mutate 0 hR).aPositive.Λ).functionField
        (AddMonoidAlgebra.single (-q') 1))) =
      latticeTorus.functionFieldEquiv R.aPositive.Λ
        (algebraMap (AddMonoidAlgebra ℤ R.aPositive.Λ)
          (torusScheme ℤ R.aPositive.Λ).functionField r) := h0
  let A : (torusScheme ℚ R.aPositive.Λ).functionField :=
    algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) _
      (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)
  have hinv : algebraMap (AddMonoidAlgebra ℚ (R.mutate 0 hR).aPositive.Λ)
      (torusScheme ℚ (R.mutate 0 hR).aPositive.Λ).functionField
      (AddMonoidAlgebra.single (-q') 1) =
      (algebraMap (AddMonoidAlgebra ℚ (R.mutate 0 hR).aPositive.Λ)
        (torusScheme ℚ (R.mutate 0 hR).aPositive.Λ).functionField
        (AddMonoidAlgebra.single q' 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have hs : (AddMonoidAlgebra.single (-q') (1 : ℚ)) * AddMonoidAlgebra.single q' 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
      rfl
    rw [hs, map_one]
  have hm : AddMonoidAlgebra.mapRingHom (R.mutate 0 hR).aPositive.Λ (Int.castRingHom ℚ)
      (AddMonoidAlgebra.single (-q') 1) = AddMonoidAlgebra.single (-q') 1 := by
    simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    norm_num
  have hL : (R.aMutationIso 0 hR).pullback (latticeTorus.functionFieldEquiv
      (R.mutate 0 hR).aPositive.Λ (algebraMap (AddMonoidAlgebra ℤ (R.mutate 0 hR).aPositive.Λ)
        (torusScheme ℤ (R.mutate 0 hR).aPositive.Λ).functionField
        (AddMonoidAlgebra.single (-q') 1))) = A / 2 := by
    rw [functionFieldEquiv_algebraMap, hm, hinv, map_inv₀, aMut_pullback, inv_div]
  let r' : AddMonoidAlgebra ℤ R.aPositive.Λ := r
  let m : AddMonoidAlgebra ℚ R.aPositive.Λ := AddMonoidAlgebra.mapRingHom R.aPositive.Λ
    (Int.castRingHom ℚ) r'
  have h2 : A / 2 = algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) _ m :=
    hL.symm.trans (h1.trans (functionFieldEquiv_algebraMap _))
  have h2ne : (2 : (torusScheme ℚ R.aPositive.Λ).functionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ)
      (torusScheme ℚ R.aPositive.Λ).functionField) 2]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
    rw [← map_ofNat (algebraMap ℚ (AddMonoidAlgebra ℚ R.aPositive.Λ)) 2]
    exact (map_ne_zero_iff _ (algebraMap ℚ _).injective).2 two_ne_zero
  have : NeZero (2 : (torusScheme ℚ R.aPositive.Λ).functionField) := ⟨h2ne⟩
  have h3 : A = algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ)
      (torusScheme ℚ R.aPositive.Λ).functionField (m + m) := by
    rw [map_add, ← h2]
    exact (add_halves A).symm
  have h4 := congrArg (fun p : AddMonoidAlgebra ℚ R.aPositive.Λ => p.coeff (R.quasidualBasis 0))
    (IsFractionRing.injective (AddMonoidAlgebra ℚ R.aPositive.Λ) _ h3)
  let q : R.aPositive.Λ := R.quasidualBasis 0
  change (Finsupp.single q (1 : ℚ)) q = m.coeff q + m.coeff q at h4
  rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_mapRingHom, eq_intCast] at h4
  have h5 : (1 : ℤ) = r'.coeff (R.quasidualBasis 0) + r'.coeff (R.quasidualBasis 0) := by
    exact_mod_cast h4
  omega

/-- On the X-side the gluing open of the mutation is the whole torus, on the A-side it is not:
the two sides of the rank-one seed glue differently (a reading that uses one gluing open for both
sides fails). -/
example : transitionDomain cB cT = ⊤ ∧ transitionDomain cM cR ≠ ⊤ :=
  ⟨transitionDomain_eq_top, transitionDomain_ne_top⟩

end RankOneA

end TransitionDomainSanity
