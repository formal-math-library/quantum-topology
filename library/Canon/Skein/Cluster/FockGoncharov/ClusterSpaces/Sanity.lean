import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces

noncomputable section

namespace MonomialGluingSanity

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

/-- The pullback of the identity lattice map is the identity. -/
theorem monomialPullback_refl :
    latticeTorus.monomialPullback (AddEquiv.refl ℤ) = RingEquiv.refl _ := by
  rw [latticeTorus.monomialPullback]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.refl ℤ)).toRingEquiv = RingEquiv.refl _ := by
    rw [AddMonoidAlgebra.domCongr_refl]
    rfl
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]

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
    · exact monomialPullback_refl.symm
    · rfl

/-- `X*` of the rank-one X-space: `𝔾_m` over `ℤ`, with charts `𝟙` and `x ↦ x⁻¹`. -/
def xStar : rankOneX.GluedScheme base := rankOneMonomial.gluedScheme

/-- The character `X^v` in `ℤ[ℤ]`. -/
abbrev chi (v : ℤ) : AddMonoidAlgebra ℤ ℤ := AddMonoidAlgebra.single v 1

/-- The character `X^v` in `ℚ(x)`. -/
abbrev chiQ (v : ℤ) : (torusScheme ℚ ℤ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)

/-- The character `X` as a function on `X* = Spec ℤ[ℤ]`. -/
def chiZ : xStar.toScheme.functionField :=
  algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField (chi 1)

/-- The chart of the mutated seed, `true`. -/
def trueObj : rankOneX.G := Chaotic.of true

/-- `monomialRing` at `v ↦ -v`: `X + 3X² ↦ X⁻¹ + 3X⁻²` (a reading that ignores the lattice
map, or applies it to coefficients, fails). -/
theorem monomialRing_neg_value :
    monomialRing (AddEquiv.neg ℤ) (AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single 2 3) =
      AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single (-2) 3 := by
  simp only [monomialRing, map_add, AlgEquiv.coe_ringEquiv, AddMonoidAlgebra.domCongr_single,
    AddEquiv.neg_apply]

/-- The isomorphism of tori of `v ↦ -v` pulls the character `X` back to `X⁻¹`, read on `ℚ(x)`
(the map `x ↦ x⁻¹`, not the identity and not `x ↦ -x`). -/
theorem monomialMap_neg_pullback :
    latticeTorus.functionFieldEquiv ℤ ((monomialMap (AddEquiv.neg ℤ)).functionFieldPullback.hom
      (algebraMap _ _ (chi 1))) = chiQ (-1) := by
  rw [monomialMap_functionFieldPullback, functionFieldEquiv_algebraMap,
    latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]
  norm_num

/-- The chart of `X*` at the mutated seed pulls `X` back to `X⁻¹`: it is the mutation
`μ*X' = X⁻¹` of formula (13) at `ε = 0` (pdf p. 8), not the identity. -/
theorem xStar_chart_true :
    latticeTorus.functionFieldEquiv ℤ
      ((xStar.chart ⟨trueObj, Chaotic.hom _ _⟩).functionFieldPullback.hom chiZ) = chiQ (-1) :=
  monomialMap_neg_pullback

/-- The chart of `X*` at the base seed pulls `X` back to `X`. -/
theorem xStar_chart_false :
    latticeTorus.functionFieldEquiv ℤ
      ((xStar.chart ⟨base, 𝟙 base⟩).functionFieldPullback.hom chiZ) = chiQ 1 := by
  change latticeTorus.functionFieldEquiv ℤ
    ((monomialMap (AddEquiv.refl ℤ)).functionFieldPullback.hom (algebraMap _ _ (chi 1))) = chiQ 1
  rw [monomialMap_functionFieldPullback, functionFieldEquiv_algebraMap,
    latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.domCongr_single, AddEquiv.refl_apply]
  norm_num

/-- Equal open immersions have equal pullbacks on function fields. -/
theorem functionFieldPullback_congr {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f g : Z ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    f.functionFieldPullback = g.functionFieldPullback := by
  subst h; rfl

/-- `X ≠ X⁻¹` in `ℚ(x)`. -/
theorem chiQ_one_ne : chiQ 1 ≠ chiQ (-1) := by
  intro h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) _ h
  have := congrArg (fun p : AddMonoidAlgebra ℚ ℤ => p.coeff 1) h'
  simp only [AddMonoidAlgebra.coeff_single] at this
  norm_num at this

/-- The two charts of `X*` are different maps `𝔾_m → X*`: the charts are the seed tori related
by the mutation, not one torus taken twice (a reading that collapses the charts of the two
seeds, or glues by the identity, fails). -/
theorem xStar_charts_ne :
    xStar.chart ⟨base, 𝟙 base⟩ ≠ xStar.chart ⟨trueObj, Chaotic.hom _ _⟩ := by
  intro h
  apply chiQ_one_ne
  have hκ := @functionFieldPullback_congr _ _ _ _ _ _ (xStar.isOpenImmersion ⟨base, 𝟙 base⟩)
    (xStar.isOpenImmersion ⟨trueObj, Chaotic.hom _ _⟩) h
  rw [← xStar_chart_false, ← xStar_chart_true, hκ]
  rfl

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

theorem hR : (0 : Fin 1) ∉ R.frozen := Set.notMem_empty 0

/-- The mutation `μ_0 : R → μ_0 R`. -/
abbrev e0 : R.ClusterStep (R.mutate 0 hR) := ClusterStep.mutate 0 hR

/-- The object of `R` in `G_{|R|}`. -/
def baseR : (xPositiveSpace R).G := ⟨⟨⟨R⟩⟩, rfl⟩

/-- The object of `μ_0 R` in `G_{|R|}`. -/
def mutObj : (xPositiveSpace R).G :=
  ⟨⟨⟨R.mutate 0 hR⟩⟩, Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map e0)))⟩

/-- The class of `μ_0 : R → μ_0 R` in `G_{|R|}`. -/
def mutHom : baseR ⟶ mutObj :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e0))

/-- `X*` of the rank-one seed: a term of the type `(xPositiveSpace R).GluedScheme _`, the glued
scheme of `X_{|R|}` at the object of `R`. -/
def xStarR : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeOfRankOne R

/-- `X*` of the rank-one seed is integral (a field of the glued scheme), so irreducible. -/
instance : IrreducibleSpace xStarR.toScheme :=
  haveI := xStarR.isIntegral
  inferInstance

/-- The charts of `X*` of the rank-one seed are open immersions (a field of the glued scheme). -/
instance (c : Σ α : (xPositiveSpace R).G, α ⟶ baseR) : IsOpenImmersion (xStarR.chart c) :=
  xStarR.isOpenImmersion c

/-- The term is one of the type `(xPositiveSpace R).GluedScheme _` (a pin of the type). -/
example : (xPositiveSpace R).GluedScheme ⟨⟨⟨R⟩⟩, rfl⟩ := xStarR

/-- The character `X^v` of `Λ = ℤ¹`, in `ℚ(Λ)`. -/
abbrev chiR (v : Fin 1 → ℤ) : (torusScheme ℚ (Fin 1 → ℤ)).functionField :=
  algebraMap (AddMonoidAlgebra ℚ (Fin 1 → ℤ)) _ (AddMonoidAlgebra.single v 1)

/-- Formula (13) at `ε = 0` on `X*`: the chart of the mutated seed `μ_0 R` pulls every function
on `X*` back by the X-mutation, and this pullback fixes every character `X^v` of the seed torus
`Hom(Λ, 𝔾_m)`. Read in the mutated seed's coordinate `X'_0 = X^{e'_0} = X^{-e_0}`, this is
`μ*X'_0 = X_0⁻¹`. A reading of the mutation as `X^v ↦ X^{-v}` on the fixed lattice (the print's
`X'_k ↦ X_k⁻¹` taken with `X'_k = X^{e_k}`) fails here (pdf p. 8, (13)). -/
theorem xStarR_chart_mut (v : Fin 1 → ℤ) (F : (torusScheme ℤ (Fin 1 → ℤ)).functionField)
    (hF : latticeTorus.functionFieldEquiv (Fin 1 → ℤ) F = chiR v) :
    latticeTorus.functionFieldEquiv (Fin 1 → ℤ)
      ((xStarR.chart ⟨mutObj, Groupoid.inv mutHom⟩).functionFieldPullback.hom F) = chiR v := by
  have h := (xMonomialTransitionsOfRankOne R).chart_functionFieldPullback
    ⟨mutObj, Groupoid.inv mutHom⟩ F
  refine h.trans ?_
  have hi : (xPositiveSpace R).ψ.map (Groupoid.inv mutHom) =
      Groupoid.inv ((xPositiveSpace R).ψ.map mutHom) := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
  change ((xPositiveSpace R).ψ.map (Groupoid.inv mutHom)).pullback _ = _
  rw [hi]
  change ((xPositiveSpace R).ψ.map mutHom).pullback.symm _ = _
  have hs : (xPositiveSpace R).ψ.map mutHom = R.xMutationIso 0 hR := Category.id_comp _
  rw [hs]
  refine ((R.xMutationIso 0 hR).pullback.symm_apply_eq).2 ?_
  refine hF.trans ?_
  refine Eq.symm ((xMutationIso_pullback_single R 0 hR v).trans ?_)
  have hn : ((R.mutate 0 hR).basis.constr ℤ fun i => if i = 0 then (0 : ℤ)
      else -⌊R.toSeed.ε i 0⌋) v = 0 := by
    have hf : (fun i : Fin 1 => if i = 0 then (0 : ℤ) else -⌊R.toSeed.ε i 0⌋) = 0 := by
      funext i; rw [if_pos (Subsingleton.elim i 0)]; rfl
    rw [hf, map_zero, LinearMap.zero_apply]
  rw [hn, zpow_zero, mul_one]
  rfl

/-- A character `X^x` is not the constant `2 = X^0 + X^0` in `ℚ[M]`. -/
theorem single_ne_one_add_one {M : Type} [AddCommGroup M] (x : M) :
    AddMonoidAlgebra.single x (1 : ℚ) ≠
      AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 0 1 := by
  classical
  intro h
  have h5 := congrArg (fun p : AddMonoidAlgebra ℚ M => p.coeff x) h
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single] at h5
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h5
  split_ifs at h5 <;> norm_num at h5

/-- The rank-one A-mutation `A ↦ 2 / A` is NOT monomial: `IsMono` is not the property of every
positive birational isomorphism (the cluster A-scheme is not reached by the monomial gluing). -/
theorem not_isMono_aMutation : ¬ IsMono (H₁ := R.aPositive) (H₂ := (R.mutate 0 hR).aPositive)
    (R.aMutationIso 0 hR) := by
  rintro ⟨e, he⟩
  have h0 : R.toSeed.exchangeExponent 0 (Seed.integral_row hR) 0 = 0 := exchangeExponent_self_eq_zero R 0 hR
  have hP : (R.toSeed.aPlus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aPlus, Fin.prod_univ_one, h0, Int.toNat_zero, pow_zero]
  have hM : (R.toSeed.aMinus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero, pow_zero]
  have hA := aMutationIso_pullback_basis R 0 hR (aGeneric_isUnit R 0 hR) 0
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis,
    toMul_ofMul, hP, hM, Units.val_one] at hA
  rw [he, latticeTorus.monomialPullback_algebraMap] at hA
  simp only [if_true, Units.val_mul, IsUnit.unit_spec] at hA
  set a : (torusScheme ℚ R.aPositive.Λ).functionFieldˣ :=
    Additive.toMul (R.aGeneric (R.quasidualBasis 0)) with ha
  have ha' : (a : (torusScheme ℚ R.aPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) _
        (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) := rfl
  have h2 := congrArg (· * (a : (torusScheme ℚ R.aPositive.Λ).functionField)) hA
  simp only [mul_comm _ (a : (torusScheme ℚ R.aPositive.Λ).functionField),
    ← mul_assoc, Units.mul_inv, one_mul] at h2
  rw [ha', ← map_mul] at h2
  erw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.single_mul_single, mul_one] at h2
  rw [show (1 + 1 : (torusScheme ℚ R.aPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) _ (1 + 1) by rw [map_add, map_one]] at h2
  have h4 := IsFractionRing.injective (AddMonoidAlgebra ℚ R.aPositive.Λ) _ h2
  exact single_ne_one_add_one _ h4

end MonomialGluingSanity
