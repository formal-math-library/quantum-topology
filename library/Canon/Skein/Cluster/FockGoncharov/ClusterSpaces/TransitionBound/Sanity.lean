import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionBound
import Canon.Models.TwoOverX

noncomputable section

namespace ClusterTransitionDomainSanity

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

/-- The chart of `(R, 𝟙)` of the universal covering groupoid at `R`. -/
abbrev cA : Σ α : (aPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- The chart of `(R, σ ∘ μ₀)`. -/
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

/-- The open of the A-torus of `R` along which the transition `σ ∘ μ₀` glues the
chart of `(R, σ ∘ μ₀)` to the chart of `(R, 𝟙)` lies in `D(2)`: `A ↦ 2 / A` is an open immersion
at most where `2` is a unit. -/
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

/-- The transitions need not be glued along the whole torus: the A-transition of `σ ∘ μ₀` in
rank one has `transitionDomain cA dA ≠ ⊤`, since its domain lies in `D(2)`, which is not `⊤`. -/
theorem aTransitionDomain_ne_top : transitionDomain cA dA ≠ ⊤ := by
  intro h
  have h2 := aTransitionDomain_le_D2
  rw [h] at h2
  exact D2_ne_top (top_unique h2)

/-- `D(2)` is not empty: `2` is not nilpotent in `ℤ[Λ°]` (the augmentation sends it to `2`). -/
theorem nonempty_D2 :
    Nonempty (PrimeSpectrum.basicOpen (2 : AddMonoidAlgebra ℤ R.quasidualLattice)) := by
  have hne : PrimeSpectrum.basicOpen (2 : AddMonoidAlgebra ℤ R.quasidualLattice) ≠ ⊥ := by
    rw [Ne, PrimeSpectrum.basicOpen_eq_bot_iff]
    rintro ⟨n, hn⟩
    have h := congrArg (AddMonoidAlgebra.lift ℤ ℤ R.quasidualLattice 1) hn
    rw [map_pow, map_ofNat, map_zero] at h
    exact pow_ne_zero n two_ne_zero h
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne
  exact ⟨⟨x, hx⟩⟩

/-- The second half: `D(2)` lies in the open along which the transition `σ ∘ μ₀`
glues: on `D(2) ≅ Spec ℤ[A^{±1}][1/2]` the map `A ↦ 2 / A` is an open immersion into the chart
(an involution of `ℤ[A^{±1}][1/2]`) pulling functions back by the transition. -/
theorem D2_le_aTransitionDomain :
    (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) ≤
      transitionDomain cA dA := by
  have hθ : TwoOverX.theta (R.quasidualBasis.coord 0).toAddMonoidHom
      (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) =
      algebraMap (TwoOverX.Lau R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice)
        (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2) := by
    have hc : (R.quasidualBasis.coord 0).toAddMonoidHom (R.quasidualBasis 0) = 1 := by simp
    have hchi : ((TwoOverX.chi (Multiplicative.ofAdd (R.quasidualBasis 0)) :
        (TwoOverX.Lau2 R.quasidualLattice)ˣ) : TwoOverX.Lau2 R.quasidualLattice) =
        algebraMap (TwoOverX.Lau R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice)
          (AddMonoidAlgebra.single (R.quasidualBasis 0) 1) := rfl
    have hinv : (((TwoOverX.chi (Multiplicative.ofAdd (R.quasidualBasis 0)))⁻¹ :
        (TwoOverX.Lau2 R.quasidualLattice)ˣ) : TwoOverX.Lau2 R.quasidualLattice) =
        algebraMap (TwoOverX.Lau R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice)
          (AddMonoidAlgebra.single (-R.quasidualBasis 0) 1) := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hchi, ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      exact map_one _
    have htwo : ((TwoOverX.two : (TwoOverX.Lau2 R.quasidualLattice)ˣ) :
        TwoOverX.Lau2 R.quasidualLattice) = 2 := by
      rw [TwoOverX.two, IsUnit.unit_spec, map_ofNat]
    rw [TwoOverX.theta_single, hc, zpow_one, hinv, htwo, single_neg_two, map_mul, map_ofNat]
  rw [basicOpen_eq_of_affine]
  let U : (torusScheme ℤ ((aPositiveSpace R).ψ.obj dA.1).Λ).Opens :=
    PrimeSpectrum.basicOpen (2 : AddMonoidAlgebra ℤ R.quasidualLattice)
  let e := basicOpenIsoSpecAway (R := CommRingCat.of (AddMonoidAlgebra ℤ R.quasidualLattice)) 2
  let φ : U.toScheme ⟶ torusScheme ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ :=
    e.hom ≫ Spec.map (CommRingCat.ofHom
      (TwoOverX.theta (R.quasidualBasis.coord 0).toAddMonoidHom))
  have hU : Nonempty U := nonempty_D2
  have hφi : IsOpenImmersion φ := by
    change IsOpenImmersion (e.hom ≫ Spec.map (CommRingCat.ofHom
      (TwoOverX.theta (R.quasidualBasis.coord 0).toAddMonoidHom)))
    infer_instance
  refine le_transitionDomain cA dA U φ ?_
  rw [transition_dA_cA]
  intro F
  have h : φ.functionFieldPullback.hom = U.ι.functionFieldPullback.hom.comp
      (((latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj dA.1).Λ).symm.toRingHom).comp
        ((((aPositiveSpace R).ψ.map flipHom).pullback.toRingHom).comp
          (latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj cA.1).Λ).toRingHom)) := by
    apply IsLocalization.ringHom_ext
      (nonZeroDivisors (AddMonoidAlgebra ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ))
    refine TwoOverX.ringHom_ext_rankOne (L := ((aPositiveSpace R).ψ.obj cA.1).Λ)
      R.quasidualBasis _ _ ?_
    have hpull : (latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj dA.1).Λ).symm
        (((aPositiveSpace R).ψ.map flipHom).pullback
          (latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj cA.1).Λ
            (algebraMap (AddMonoidAlgebra ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ) _
              (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)))) =
        algebraMap (AddMonoidAlgebra ℤ ((aPositiveSpace R).ψ.obj dA.1).Λ) _
          (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2) := by
      rw [RingEquiv.symm_apply_eq, MonomialGluing.functionFieldEquiv_algebraMap,
        MonomialGluing.functionFieldEquiv_algebraMap]
      convert aPullback_flipHom using 3
      · exact (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (congrArg _ (map_one _))
      · exact (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (congrArg _ (map_ofNat _ 2))
    have n1 := congrArg (fun k => k.hom (AddMonoidAlgebra.single (R.quasidualBasis 0) 1 :
        AddMonoidAlgebra ℤ R.quasidualLattice))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (TwoOverX.theta (R.quasidualBasis.coord 0).toAddMonoidHom)))
    have n2 := congrArg (fun k => k.hom (AddMonoidAlgebra.single (-R.quasidualBasis 0) 2 :
        AddMonoidAlgebra ℤ R.quasidualLattice))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap
        (AddMonoidAlgebra ℤ R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at n1 n2
    have inner := n1.symm.trans ((congrArg _ hθ).trans n2)
    have hι : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap
        (AddMonoidAlgebra ℤ R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice))) =
        Scheme.Opens.ι (X := Spec (.of (AddMonoidAlgebra ℤ R.quasidualLattice)))
          (PrimeSpectrum.basicOpen 2) :=
      basicOpenIsoSpecAway_hom_SpecMap _
    have key := congrArg e.hom.appTop.hom inner
    have e1 : φ.appTop = (Spec.map (CommRingCat.ofHom
        (TwoOverX.theta (R.quasidualBasis.coord 0).toAddMonoidHom))).appTop ≫ e.hom.appTop :=
      Scheme.Hom.comp_appTop _ _
    have e2 : U.ι.appTop = (Spec.map (CommRingCat.ofHom (algebraMap
        (AddMonoidAlgebra ℤ R.quasidualLattice) (TwoOverX.Lau2 R.quasidualLattice)))).appTop ≫
        e.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, hι]
      rfl
    have chain : φ.functionFieldPullback.hom
        (algebraMap (AddMonoidAlgebra ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ) _
          (AddMonoidAlgebra.single (R.quasidualBasis 0) 1)) =
        U.ι.functionFieldPullback.hom
          ((latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj dA.1).Λ).symm
            (((aPositiveSpace R).ψ.map flipHom).pullback
              (latticeTorus.functionFieldEquiv ((aPositiveSpace R).ψ.obj cA.1).Λ
                (algebraMap (AddMonoidAlgebra ℤ ((aPositiveSpace R).ψ.obj cA.1).Λ) _
                  (AddMonoidAlgebra.single (R.quasidualBasis 0) 1))))) := by
      rw [hpull, MonomialGluing.algebraMap_eq_germ, MonomialGluing.algebraMap_eq_germ,
        ← MonomialGluing.appTop_germ, ← MonomialGluing.appTop_germ, e1, e2]
      convert congrArg (U.toScheme.germToFunctionField ⊤) key using 3 <;> rfl
    refine (RingHom.comp_apply _ _ _).trans (chain.trans ?_)
    refine Eq.trans ?_ (RingHom.comp_apply _ _ _).symm
    refine Eq.trans ?_ (RingHom.comp_apply _ _ _).symm
    refine congrArg U.ι.functionFieldPullback.hom ?_
    refine Eq.trans ?_ (RingHom.comp_apply _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (RingHom.comp_apply _ _ _).symm)
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    congr
  have hF := RingHom.congr_fun h F
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hF
  convert hF using 2

/-- Both halves: the transition domain of `σ ∘ μ₀` on the rank-one A-torus is `D(2)`. -/
theorem aTransitionDomain_eq_D2 :
    transitionDomain cA dA = (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) :=
  le_antisymm aTransitionDomain_le_D2 D2_le_aTransitionDomain

/-- The transition domain of `σ ∘ μ₀` on the rank-one A-torus is not empty: an instance of the
non-emptiness that every gluing of the tori needs. -/
theorem nonempty_aTransitionDomain : Nonempty (transitionDomain cA dA) := by
  obtain ⟨x⟩ := nonempty_D2
  have hx : x.1 ∈ (torusScheme ℤ R.quasidualLattice).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ R.quasidualLattice))).inv 2) := by
    rw [basicOpen_eq_of_affine]
    exact x.2
  exact ⟨⟨x.1, D2_le_aTransitionDomain hx⟩⟩

end ClusterTransitionDomainSanity
