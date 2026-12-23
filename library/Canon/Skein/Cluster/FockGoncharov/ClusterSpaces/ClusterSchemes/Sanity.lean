import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.ClusterSchemes

noncomputable section

namespace ClusterSchemesGluedSanity

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PositiveSpace ClusterEnsemble
  ClusterEnsemble.LatticeSeed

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

/-- `μ₀ R`. -/
abbrev R1 : LatticeSeed (Fin 1) (Fin 1 → ℤ) := R.mutate 0 hR

/-- `e'_0 = -e_0`: the mutation at `0` flips the basis vector. -/
theorem R1_basis (i : Fin 1) : R1.basis i = -R.basis i := by
  rw [mutate_basis_apply, if_pos (Subsingleton.elim i 0), Subsingleton.elim i 0]

/-- The seed isomorphism `σ = 1 : μ₀ R → R` (the form is `0` on both sides up to sign). -/
def flipIso : R1.Iso R where
  σ := 1
  frozen_iff _ := Iff.rfl
  d_eq _ := rfl
  form_eq a b := by
    rw [R1_basis, R1_basis]
    simp
    rfl

/-- The loop `σ ∘ μ₀ : R → R`. -/
abbrev flip : R.ClusterTransformation R :=
  (Quiver.Path.nil.cons (ClusterStep.mutate (s := R) 0 hR)).cons (ClusterStep.iso flipIso)

/-- The object of `R` in `G_{|R|}`. -/
def baseR : ClusterModularGroupoid.Component R :=
  ⟨⟨⟨R⟩⟩, rfl⟩

/-- The class of the loop `σ ∘ μ₀` in `G_{|R|}`. -/
def flipHom : baseR ⟶ baseR :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath flip)))

open scoped Classical in
/-- Rank one: where defined, the X-mutation `μ₀` fixes the point (`x(e'_0) = x(-e_0)`). -/
theorem xMap_mutate_rankOne (K : Type) [CommRing K] (x : (Fin 1 → ℤ) →+ Additive Kˣ) :
    (ClusterStep.mutate (s := R) 0 hR).xMap K x = none ∨
      (ClusterStep.mutate (s := R) 0 hR).xMap K x = some x := by
  simp only [ClusterStep.xMap]
  split_ifs with hx
  · right
    refine congrArg some (AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (R.xMutation 0 hR x hx).toIntLinearMap) (g := x.toIntLinearMap)
      ((R.mutate 0 hR).basis.ext fun i => ?_))
    apply Additive.toMul.injective
    simp only [LatticeSeed.xMutation, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul]
    rw [if_pos (Subsingleton.elim i 0), Subsingleton.elim i 0, mutate_basis_apply, if_pos rfl,
      map_neg, toMul_neg]
  · left
    rfl

/-- `ψ_X` does not send the class of `σ ∘ μ₀` to `𝟙`: at the generic point it would fix the
point, but it sends `X^{e₀}` to `X^{-e₀}`, and `e₀ ≠ -e₀`. -/
theorem xPositiveSpace_map_flipHom_ne_id : (xPositiveSpace R).ψ.map flipHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ R.xPositive.Λ).functionField).comp
      flip.xPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_fst_pointOf (s := R) (RingHom.id _) flip
  rw [hid] at hg
  have e0 : (flip.toriMap (torusScheme ℚ R.xPositive.Λ).functionField).1
      (R.xPoint (RingHom.id _)) =
      ((ClusterStep.mutate (s := R) 0 hR).xMap _ (R.xPoint (RingHom.id _))).bind
        ((ClusterStep.iso flipIso).xMap _) := rfl
  rw [e0] at hg
  rcases xMap_mutate_rankOne _ (R.xPoint (RingHom.id _)) with h1 | h1 <;> rw [h1] at hg
  · cases hg
  rw [Option.bind_some] at hg
  simp only [ClusterStep.xMap, Option.some.injEq] at hg
  have hv := congrArg (fun y => (y (R.basis 0)).toMul) hg
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply] at hv
  have hs : flipIso.σ.symm 0 = 0 := Subsingleton.elim _ _
  rw [hs, R1_basis] at hv
  have e : ∀ w, ((R.xPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ R.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ R.xPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h3 := congrArg Units.val hv
  rw [e, e] at h3
  have h5 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ R.xPositive.Λ) _ h3)) 0
  have hb : R.basis = Pi.basisFun ℤ (Fin 1) := rfl
  simp [hb] at h5

open scoped Classical in
/-- Rank one: where defined, the A-mutation `μ₀` is `a(f'_0) = 2 / a(f_0)` (`A⁺ = A⁻ = 1`), the
factor `2` given as a unit `u` of value `1 + 1`. -/
theorem aMap_mutate_rankOne (K : Type) [CommRing K] (a : R.quasidualLattice →+ Additive Kˣ) :
    (ClusterStep.mutate (s := R) 0 hR).aMap K a = none ∨
      ∃ (b : (R.mutate 0 hR).quasidualLattice →+ Additive Kˣ) (u : Kˣ),
        (ClusterStep.mutate (s := R) 0 hR).aMap K a = some b ∧ (u : K) = 1 + 1 ∧
        (b ((R.mutate 0 hR).quasidualBasis 0)).toMul = (a (R.quasidualBasis 0)).toMul⁻¹ * u := by
  simp only [ClusterStep.aMap]
  split_ifs with ha
  · right
    have h0 : R.toSeed.exchangeExponent 0 (Seed.integral_row hR) 0 = 0 := exchangeExponent_self_eq_zero R 0 hR
    refine ⟨_, ha.unit, rfl, ?_, ?_⟩
    · rw [IsUnit.unit_spec]
      simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero,
        pow_zero, Units.val_one]
    · simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe,
        Module.Basis.constr_basis, toMul_ofMul]
      exact if_pos trivial
  · left
    rfl

/-- The A-transition of `σ ∘ μ₀` pulls the character `A = X^{f₀}` back to `2 A⁻¹` (in `ℚ(Λ°)`):
the exchange relation of rank one, pdf p. 8, formula (14), specialised to a single exchangeable
variable, where both monomials of the exchange binomial equal `1`. -/
theorem aPullback_flipHom :
    ((aPositiveSpace R).ψ.map flipHom).pullback
        (algebraMap (AddMonoidAlgebra ℚ ((aPositiveSpace R).ψ.obj baseR).Λ) _
          (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)) =
      algebraMap (AddMonoidAlgebra ℚ ((aPositiveSpace R).ψ.obj baseR).Λ) _
        (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2) := by
  set K := (torusScheme ℚ R.aPositive.Λ).functionField
  have hg := ClusterTransformation.toriMap_snd_pointOf (s := R) (RingHom.id K) flip
  have e0 : (flip.toriMap K).2 (R.aPoint (RingHom.id K)) =
      ((ClusterStep.mutate (s := R) 0 hR).aMap K (R.aPoint (RingHom.id K))).bind
        ((ClusterStep.iso flipIso).aMap K) := rfl
  rw [e0] at hg
  rcases aMap_mutate_rankOne K (R.aPoint (RingHom.id K)) with h1 | ⟨b, u, h1, hu, hb⟩ <;>
    rw [h1] at hg
  · cases hg
  rw [Option.bind_some] at hg
  have hg' : b.comp (R.quasidualBasis.equiv R1.quasidualBasis
      flipIso.σ.symm).toLinearMap.toAddMonoidHom =
      R.aPoint ((RingHom.id K).comp flip.aPathIso.pullback.toRingHom) :=
    Option.some.inj hg
  have hv := congrArg (fun y => ((y (R.quasidualBasis 0)).toMul : K)) hg'
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply] at hv
  have hs : flipIso.σ.symm 0 = 0 := Subsingleton.elim _ _
  rw [hs, hb, Units.val_mul, Units.val_inv_eq_inv_val, hu] at hv
  have hA : ((R.aPoint (RingHom.id K) (R.quasidualBasis 0)).toMul : K) =
      algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
        (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) := rfl
  have hP : ((R.aPoint ((RingHom.id K).comp flip.aPathIso.pullback.toRingHom)
      (R.quasidualBasis 0)).toMul : K) =
      flip.aPathIso.pullback (algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
        (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)) := rfl
  have hinv : algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
        (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) *
      algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
        (AddMonoidAlgebra.single (-R.quasidualBasis 0) 1) = 1 := by
    rw [← map_mul]
    have hm : (AddMonoidAlgebra.single (R.quasidualBasis 0) 1 *
        AddMonoidAlgebra.single (-R.quasidualBasis 0) 1 :
          AddMonoidAlgebra ℚ R.quasidualLattice) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      rfl
    exact (congrArg (algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K) hm).trans (map_one _)
  have h2 : algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
      (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2) =
      algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K
        (AddMonoidAlgebra.single (-R.quasidualBasis 0) 1) * (1 + 1) := by
    rw [mul_add, mul_one, ← map_add]
    have ha : (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2 :
          AddMonoidAlgebra ℚ R.quasidualLattice) =
        AddMonoidAlgebra.single (-R.quasidualBasis 0) 1 +
          AddMonoidAlgebra.single (-R.quasidualBasis 0) 1 := by
      rw [← AddMonoidAlgebra.single_add, one_add_one_eq_two]
    exact congrArg (algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) K) ha
  rw [hA, hP, inv_eq_of_mul_eq_one_right hinv, ← h2] at hv
  exact hv.symm

/-- `ψ_A` does not send the class of `σ ∘ μ₀` to `𝟙`: it pulls `A` back to `2 A⁻¹`, and the
coefficient of `A` in `2 A⁻¹` is `0` or `2`, never `1`. -/
theorem aPositiveSpace_map_flipHom_ne_id : (aPositiveSpace R).ψ.map flipHom ≠ 𝟙 _ := by
  intro h
  have h1 := aPullback_flipHom
  have h2 : ((aPositiveSpace R).ψ.map flipHom).pullback
        (algebraMap (AddMonoidAlgebra ℚ ((aPositiveSpace R).ψ.obj baseR).Λ) _
          (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)) =
      algebraMap (AddMonoidAlgebra ℚ ((aPositiveSpace R).ψ.obj baseR).Λ) _
          (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) :=
    congrArg (fun g => PositiveBirationalIso.pullback g
      (algebraMap (AddMonoidAlgebra ℚ ((aPositiveSpace R).ψ.obj baseR).Λ) _
        (AddMonoidAlgebra.single (R.quasidualBasis 0) 1))) h
  rw [h2] at h1
  have h3 := congrArg (AddMonoidAlgebra.lift ℚ ℚ ((aPositiveSpace R).ψ.obj baseR).Λ 1)
    (IsFractionRing.injective _ _ h1)
  erw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single] at h3
  norm_num at h3

/-- The closed A-scheme of the rank-one seed (its transition of `σ ∘ μ₀` glues along `D(2)`). -/
abbrev aStar : (aPositiveSpace R).GluedScheme baseR := aClusterSchemeGlued R

/-- The charts of `(R, 𝟙)` and `(R, σ ∘ μ₀)` of `aClusterSchemeGlued R` differ: the A-transition
`A ↦ 2 A⁻¹` is not the identity, so the torus of `R` is not glued to itself by the identity. -/
theorem aStar_chart_flipHom_ne :
    aStar.chart ⟨baseR, flipHom⟩ ≠ aStar.chart ⟨baseR, 𝟙 baseR⟩ := fun h =>
  aPositiveSpace_map_flipHom_ne_id (aStar.map_eq_id_of_chart_eq flipHom h)

/-- The class of `σ ∘ μ₀` acts on `aClusterSchemeGlued R` non-trivially. -/
theorem aStar_action_flipHom_ne_id : (aStar.action flipHom).hom ≠ 𝟙 _ := fun h =>
  aPositiveSpace_map_flipHom_ne_id (aStar.map_eq_id_of_action_hom_eq_id flipHom h)

/-- ⸤The⸥ A-scheme of rank one, at its re-indexing along `σ ∘ μ₀`: exactly one chart-compatible
morphism. -/
theorem aStar_unique_rebase :
    ∃! f : aStar.toScheme ⟶ (aStar.rebase flipHom).toScheme,
      ∀ c, aStar.chart c ≫ f = (aStar.rebase flipHom).chart c :=
  aClusterSchemeGlued_existsUnique R (aStar.rebase flipHom)

/-- The chart of `(R, 𝟙)` of the universal covering groupoid at `R`, on the A-side. -/
abbrev cA : Σ α : (aPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- The chart of `(R, σ ∘ μ₀)`, on the A-side. -/
abbrev dA : Σ α : (aPositiveSpace R).G, α ⟶ baseR := ⟨baseR, flipHom⟩

/-- The transition from `dA` to `cA` is the class of `σ ∘ μ₀`. -/
theorem transition_dA_cA : dA.2 ≫ Groupoid.inv cA.2 = flipHom := by
  change flipHom ≫ Groupoid.inv (𝟙 baseR) = flipHom
  rw [Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]

/-- `2 A⁻¹ = 2 · A⁻¹` among the Laurent polynomials with integer coefficients. -/
theorem single_neg_two :
    (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2 : AddMonoidAlgebra ℤ R.quasidualLattice) =
      2 * AddMonoidAlgebra.single (-R.quasidualBasis 0) 1 := by
  rw [two_mul, ← AddMonoidAlgebra.single_add, one_add_one_eq_two]

/-- The open of the A-torus of `R` along which the transition `σ ∘ μ₀` glues the chart of
`(R, σ ∘ μ₀)` to the chart of `(R, 𝟙)` lies in `D(2)`: `A ↦ 2 / A` is an open immersion at most
where `2` is a unit. -/
theorem aTransitionDomain_le_D2 :
    transitionDomain cA dA ≤ (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) := by
  have h := transitionDomain_le_basicOpen_single cA dA (R.quasidualBasis 0)
    (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2) (by
      rw [transition_dA_cA, aPullback_flipHom]
      erw [AddMonoidAlgebra.mapRingHom_single, map_ofNat])
  refine h.trans (le_of_eq ?_)
  change (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv
        (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2)) = _
  rw [single_neg_two, map_mul, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ ((isUnit_single_one (-R.quasidualBasis 0)).map
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv.hom),
    inf_top_eq]

/-- `2` is not a unit of `ℤ[Λ°]`: the augmentation `X^v ↦ 1` sends it to `2 ∈ ℤ`. -/
theorem not_isUnit_two : ¬ IsUnit (2 : AddMonoidAlgebra ℤ R.quasidualLattice) := by
  intro h
  have h' := h.map (AddMonoidAlgebra.lift ℤ ℤ R.quasidualLattice 1)
  rw [map_ofNat, Int.isUnit_iff] at h'
  omega

/-- `D(2)` is not the whole A-torus over `ℤ`: the points of characteristic `2` lie outside. -/
theorem D2_ne_top : (torusScheme ℤ R.quasidualLattice).basicOpen
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) ≠ ⊤ := by
  intro htop
  rw [basicOpen_eq_of_affine] at htop
  have h : ⨆ _ : Unit, PrimeSpectrum.basicOpen (2 : AddMonoidAlgebra ℤ R.quasidualLattice) = ⊤ :=
    by rw [ciSup_const]; exact htop
  rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff, Set.range_const,
    Ideal.span_singleton_eq_top] at h
  exact not_isUnit_two h

/-- The loci of the transitions of the closed A-scheme of rank one (`GluedScheme.transitionLoci`):
a term of `TransitionLoci` whose gluing opens are not all the whole torus. -/
def aLoci : (aPositiveSpace R).TransitionLoci baseR := GluedScheme.transitionLoci aStar

/-- The gluing open of `aLoci` from the chart of `σ ∘ μ₀` to the chart of the seed lies in
`D(2)`. -/
theorem aLoci_domain_le_D2 :
    aLoci.domain cA dA ≤ (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) :=
  (aLoci.domain_eq cA dA).le.trans aTransitionDomain_le_D2

/-- Against reading the gluing of `aLoci` as defined everywhere: the gluing open of `aLoci` from
the chart of `σ ∘ μ₀` to the chart of the seed is not `⊤`, since it lies in the proper open
`D(2)`. -/
theorem aLoci_domain_ne_top : aLoci.domain cA dA ≠ ⊤ := by
  intro h
  have h2 := aLoci_domain_le_D2
  rw [h] at h2
  exact D2_ne_top (top_unique h2)

/-- The clause `le_domain` of `aLoci` in earnest: every non-empty open of the A-torus that carries
an open immersion compatible with the transition of `σ ∘ μ₀` lies in `D(2)`, a proper open. -/
theorem le_D2_of_isCompatible
    (U : (torusScheme ℤ ((aPositiveSpace R).ψ.obj dA.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ) [IsOpenImmersion φ]
    (h : IsCompatible cA dA U.ι φ) :
    U ≤ (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) :=
  (aLoci.le_domain cA dA U φ h).trans aLoci_domain_le_D2

/-- The closed X-scheme of the rank-one seed. -/
abbrev xStar : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeGlued R

/-- The standing rank-one gluing (monomial transitions), a construction of its own. -/
abbrev xStarMonomial : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeOfRankOne R

/-- The chart of `(R, 𝟙)`. -/
abbrev cB : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- ⸤The⸥ X-scheme, at a second construction: exactly one chart-compatible morphism goes from
`xClusterSchemeGlued R` to the standing monomial gluing (the closed form of the test
`xClusterSchemeOf_rankOne` under `glue`). -/
theorem xStar_unique_monomial :
    ∃! f : xStar.toScheme ⟶ xStarMonomial.toScheme,
      ∀ c, xStar.chart c ≫ f = xStarMonomial.chart c :=
  xClusterSchemeGlued_existsUnique R xStarMonomial

/-- The rank-one term `xClusterSchemeGluedOfRankOne R` (glued from the standing gluing's
non-emptiness) is the closed X-scheme. -/
theorem xStar_eq_gluedOfRankOne : xClusterSchemeGluedOfRankOne R = xClusterSchemeGlued R :=
  xClusterSchemeGluedOfRankOne_eq R

/-- The charts of `(R, 𝟙)` and `(R, σ ∘ μ₀)` of `xClusterSchemeGlued R` differ: the tori are not
glued along the identity. A reading that glued every torus to every other by the identity (so that
`X*` were a single torus with all charts equal) fails here. -/
theorem xStar_chart_flipHom_ne : xStar.chart ⟨baseR, flipHom⟩ ≠ xStar.chart cB := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStar.map_eq_id_of_chart_eq flipHom h)

/-- The class of `σ ∘ μ₀` acts on `xClusterSchemeGlued R` non-trivially (the closed form of the
test `xClusterSchemeOf_action_flipHom_ne_id` under `glue`). -/
theorem xStar_action_flipHom_ne_id : (xStar.action flipHom).hom ≠ 𝟙 _ := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStar.map_eq_id_of_action_hom_eq_id flipHom h)

/-- The X-scheme of rank one exists, read at the seed. -/
theorem nonempty_xStar : Nonempty ((xPositiveSpace R).GluedScheme ⟨⟨⟨R⟩⟩, rfl⟩) :=
  nonempty_xClusterScheme R

/-- The closed X-scheme of the `A₂` seed. -/
abbrev xStarA2 : (xPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
  xClusterSchemeGlued A2Pentagon.lattice

/-- The closed A-scheme of the `A₂` seed. -/
abbrev aStarA2 : (aPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
  aClusterSchemeGlued A2Pentagon.lattice

/-- On the `A₂` seed: the class `stepHom` of `σ₁₀ ∘ μ₁` acts on `X*` with exact order five: not
`𝟙`, its square not `𝟙`, its fifth power `𝟙` (Corollary 2.18, pdf p. 24, the pentagon
periodicity for the `A₂` cluster modular group; the closed form of the test
`a2_xStar_order_five`). -/
theorem a2_xStar_order_five :
    (xStarA2.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (xStarA2.action A2Pentagon.stepHom).hom ≫ (xStarA2.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (xStarA2.action A2Pentagon.stepHom).hom ≫ (xStarA2.action A2Pentagon.stepHom).hom ≫
        (xStarA2.action A2Pentagon.stepHom).hom ≫ (xStarA2.action A2Pentagon.stepHom).hom ≫
        (xStarA2.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  let h := A2Pentagon.xAction_stepHom_order_five xStarA2
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- On the `A₂` seed: `stepHom` acts on `A*` non-trivially, with fifth power the identity
(Proposition 1.8, pdf p. 9; the closed form of the test `a2_aStar_pentagon` under `glue`). -/
theorem a2_aStar_pentagon :
    (aStarA2.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (aStarA2.action A2Pentagon.stepHom).hom ≫ (aStarA2.action A2Pentagon.stepHom).hom ≫
        (aStarA2.action A2Pentagon.stepHom).hom ≫ (aStarA2.action A2Pentagon.stepHom).hom ≫
        (aStarA2.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  A2Pentagon.aAction_stepHom aStarA2

/-- On the `A₂` seed: the charts of `A*` at `(base, 𝟙)` and at `(base, stepHom)` differ, since
`ψ_A` does not send `stepHom` to `𝟙`. A reading of `A*` as one torus with all charts equal, or as
a gluing of the X-tori, fails here. -/
theorem a2_aStar_chart_ne :
    aStarA2.chart ⟨A2Pentagon.base, A2Pentagon.stepHom⟩ ≠
      aStarA2.chart ⟨A2Pentagon.base, 𝟙 A2Pentagon.base⟩ := fun h =>
  A2Pentagon.aPositiveSpace_map_stepHom_ne_id
    (aStarA2.map_eq_id_of_chart_eq A2Pentagon.stepHom h)

/-- On the `A₂` seed: ⸤the⸥ A-scheme, at a second gluing: `A*` re-indexed along `stepHom` (whose
chart of `(α, f)` is the chart of `(α, f ≫ stepHom⁻¹)` of `A*`) receives exactly one
chart-compatible morphism from `A*`. -/
theorem a2_aStar_unique_rebase :
    ∃! f : aStarA2.toScheme ⟶ (aStarA2.rebase A2Pentagon.stepHom).toScheme,
      ∀ c, aStarA2.chart c ≫ f = (aStarA2.rebase A2Pentagon.stepHom).chart c :=
  aClusterSchemeGlued_existsUnique A2Pentagon.lattice (aStarA2.rebase A2Pentagon.stepHom)

/-- On the `A₂` seed: ⸤the⸥ X-scheme, at its re-indexing along `stepHom`. -/
theorem a2_xStar_unique_rebase :
    ∃! f : xStarA2.toScheme ⟶ (xStarA2.rebase A2Pentagon.stepHom).toScheme,
      ∀ c, xStarA2.chart c ≫ f = (xStarA2.rebase A2Pentagon.stepHom).chart c :=
  xClusterSchemeGlued_existsUnique A2Pentagon.lattice (xStarA2.rebase A2Pentagon.stepHom)

/-- On the `A₂` seed: both schemes exist. -/
theorem a2_nonempty :
    Nonempty ((aPositiveSpace A2Pentagon.lattice).GluedScheme ⟨⟨⟨A2Pentagon.lattice⟩⟩, rfl⟩) ∧
      Nonempty ((xPositiveSpace A2Pentagon.lattice).GluedScheme ⟨⟨⟨A2Pentagon.lattice⟩⟩, rfl⟩) :=
  ⟨nonempty_aClusterScheme _, nonempty_xClusterScheme _⟩

/-- On the `A₂` seed: the other readings of the two terms are the closed terms (the hypothesis of
`aClusterSchemeOfNonempty` discharged by the non-emptiness of every transition domain; the
hypothesis `glue` discharged by `PositiveSpace.gluedScheme`). -/
theorem a2_readings :
    aClusterSchemeOfNonempty A2Pentagon.lattice (fun c d => nonempty_transitionDomain c d) =
        aClusterSchemeGlued A2Pentagon.lattice ∧
      xClusterSchemeOfNonempty A2Pentagon.lattice (fun c d => nonempty_transitionDomain c d) =
        xClusterSchemeGlued A2Pentagon.lattice ∧
      aClusterSchemeOf PositiveSpace.gluedScheme A2Pentagon.lattice =
        aClusterSchemeGlued A2Pentagon.lattice ∧
      xClusterSchemeOf PositiveSpace.gluedScheme A2Pentagon.lattice =
        xClusterSchemeGlued A2Pentagon.lattice :=
  ⟨aClusterSchemeOfNonempty_eq _ _, xClusterSchemeOfNonempty_eq _ _,
    aClusterSchemeOf_gluedScheme _, xClusterSchemeOf_gluedScheme _⟩

end ClusterSchemesGluedSanity
