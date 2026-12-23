import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity

noncomputable section

namespace PositiveSpaceSanity

open AlgebraicGeometry

namespace ShearXY

/-- The function field `ℚ(x, y)` of `𝔾_m²`. -/
abbrev K : Type := (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField

/-- Exponents `ℕ² → ℤ²`. -/
def expCast : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

theorem expCast_apply (n : Fin 2 →₀ ℕ) (i : Fin 2) : expCast n i = (n i : ℤ) := rfl

theorem expCast_injective : Function.Injective expCast := by
  intro a b h
  ext i
  have := congrArg (fun m : Fin 2 →₀ ℤ => m i) h
  simpa [expCast_apply] using this

/-- `ℚ[x, y] → ℚ[x^{±1}, y^{±1}]`. -/
def toLaurent : MvPolynomial (Fin 2) ℚ →+* AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℚ expCast

theorem toLaurent_injective : Function.Injective toLaurent :=
  AddMonoidAlgebra.mapDomain_injective expCast_injective

theorem toLaurent_single (n : Fin 2 →₀ ℕ) (r : ℚ) :
    toLaurent (AddMonoidAlgebra.single n r) = AddMonoidAlgebra.single (expCast n) r :=
  AddMonoidAlgebra.mapDomain_single

/-- `ℚ[x, y] → ℚ[x^{±1}, y^{±1}] → ℚ(x, y)`. -/
instance algebraMvPolynomial : Algebra (MvPolynomial (Fin 2) ℚ) K :=
  ((algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K).comp toLaurent).toAlgebra

theorem algebraMap_mvPolynomial (p : MvPolynomial (Fin 2) ℚ) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K p =
      algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K (toLaurent p) := rfl

instance faithfulSMul_mvPolynomial : FaithfulSMul (MvPolynomial (Fin 2) ℚ) K :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K).comp toLaurent_injective)

/-- Every Laurent polynomial is a quotient of polynomials with a non-zero denominator. -/
theorem exists_div (a : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) :
    ∃ p q : MvPolynomial (Fin 2) ℚ, algebraMap (MvPolynomial (Fin 2) ℚ) K q ≠ 0 ∧
      algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K a =
        algebraMap (MvPolynomial (Fin 2) ℚ) K p / algebraMap (MvPolynomial (Fin 2) ℚ) K q := by
  have hinj := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin 2) ℚ) K).mp
    inferInstance
  have hne : ∀ q : MvPolynomial (Fin 2) ℚ, q ≠ 0 → algebraMap (MvPolynomial (Fin 2) ℚ) K q ≠ 0 :=
    fun q hq => (map_ne_zero_iff _ hinj).mpr hq
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    let mp : Fin 2 →₀ ℕ := Finsupp.mapRange Int.toNat rfl m
    let mn : Fin 2 →₀ ℕ := Finsupp.mapRange Int.toNat rfl (-m)
    have hm : expCast mp = m + expCast mn := by
      ext i
      simp only [expCast_apply, Finsupp.coe_add, Pi.add_apply, mp, mn, Finsupp.mapRange_apply,
        Finsupp.coe_neg, Pi.neg_apply]
      omega
    refine ⟨AddMonoidAlgebra.single mp 1, AddMonoidAlgebra.single mn 1,
      hne _ (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero), ?_⟩
    rw [eq_div_iff (hne _ (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)),
      algebraMap_mvPolynomial, algebraMap_mvPolynomial, toLaurent_single, toLaurent_single,
      ← map_mul, hm]
    congr 1
    rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨p₁, q₁, hq₁, e₁⟩ := hx
    obtain ⟨p₂, q₂, hq₂, e₂⟩ := hy
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_add, e₁, e₂, div_add_div _ _ hq₁ hq₂, map_add, map_mul, map_mul, map_mul]
    ring
  | smul r x hx =>
    obtain ⟨p, q, hq, e⟩ := hx
    refine ⟨MvPolynomial.C r * p, q, hq, ?_⟩
    have hC : algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K (algebraMap ℚ _ r) =
        algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.C r) :=
      RingHom.congr_fun (Subsingleton.elim
        ((algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K).comp (algebraMap ℚ _))
        ((algebraMap (MvPolynomial (Fin 2) ℚ) K).comp MvPolynomial.C)) r
    rw [Algebra.smul_def, map_mul, hC, e, map_mul, mul_div_assoc]

/-- `ℚ(x, y)` is also the fraction field of `ℚ[x, y]`. -/
instance isFractionRing_mvPolynomial : IsFractionRing (MvPolynomial (Fin 2) ℚ) K := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) z
  obtain ⟨p₁, q₁, -, e₁⟩ := exists_div a
  obtain ⟨p₂, q₂, -, e₂⟩ := exists_div b
  refine ⟨p₁ * q₂, q₁ * p₂, ?_⟩
  rw [e₁, e₂, div_div_div_eq, map_mul, map_mul]

/-- The substitution `x ↦ x + c y`, `y ↦ y` of `ℚ[x, y]`. -/
def shearHom (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]

theorem shearHom_comp (c d : ℚ) : (shearHom c).comp (shearHom d) = shearHom (c + d) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [shearHom]
    ring
  · simp [shearHom]

theorem shearHom_zero : shearHom 0 = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [shearHom]
  · simp [shearHom]

/-- The automorphism `x ↦ x + y`, `y ↦ y` of `ℚ[x, y]`. -/
def shearPoly : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  AlgEquiv.ofAlgHom (shearHom 1) (shearHom (-1))
    (by rw [shearHom_comp, add_neg_cancel, shearHom_zero])
    (by rw [shearHom_comp, neg_add_cancel, shearHom_zero])

/-- Its extension to `ℚ(x, y)`. -/
def shearPullback : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (A := MvPolynomial (Fin 2) ℚ) (B := MvPolynomial (Fin 2) ℚ)
    shearPoly.toRingEquiv

theorem shearPullback_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    shearPullback (algebraMap (MvPolynomial (Fin 2) ℚ) K p) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K (shearPoly p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

theorem x_eq (j : Fin 2) :
    algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j) := by
  rw [algebraMap_mvPolynomial]
  congr 1
  rw [MvPolynomial.X, ← MvPolynomial.single_eq_monomial, toLaurent_single]
  congr 1
  ext i
  simp [expCast_apply, Finsupp.single_apply]

theorem shearPullback_x0 :
    shearPullback (algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single 0 1) 1)) =
      algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
          (AddMonoidAlgebra.single (Finsupp.single 0 1) 1) +
        algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
          (AddMonoidAlgebra.single (Finsupp.single 1 1) 1) := by
  rw [x_eq, x_eq, shearPullback_algebraMap, ← map_add]
  congr 1
  simp [shearPoly, shearHom]

theorem shearPullback_x1 :
    shearPullback (algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single 1 1) 1)) =
      algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single 1 1) 1) := by
  rw [x_eq, shearPullback_algebraMap]
  congr 1
  simp [shearPoly, shearHom]

/-- `x + y` is a positive function. -/
theorem x0_add_x1_mem :
    algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single 0 1) 1) +
      algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) K
        (AddMonoidAlgebra.single (Finsupp.single 1 1) 1) ∈
      (PositiveTorus.standard 2).positiveFunctions := by
  classical
  have hne : (Finsupp.single (1 : Fin 2) (1 : ℤ)) ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun m : Fin 2 →₀ ℤ => m 1) h
    norm_num [Finsupp.single_apply] at this
  rw [← map_add]
  refine latticeTorus.map_mem_positiveRationalFunctions _
    (fun v => ((PositiveTorus.standard 2).character v).2) ?_ fun v => ?_
  · intro h
    have h1 := congrArg
      (fun q : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ) => q.coeff (Finsupp.single 0 1)) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg hne, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    norm_num at h1
  · simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply]
    split_ifs <;> norm_num

theorem mapsTo_shearPullback :
    Set.MapsTo shearPullback (PositiveTorus.standard 2).positiveFunctions
      (PositiveTorus.standard 2).positiveFunctions := by
  refine latticeTorus.mapsTo_positiveRationalFunctions_of_basis shearPullback.toRingHom
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change shearPullback _ ∈ _
    rw [shearPullback_x0]
    exact x0_add_x1_mem
  · change shearPullback _ ∈ _
    rw [shearPullback_x1]
    exact ((PositiveTorus.standard 2).character (Finsupp.single 1 1)).2

end ShearXY

universe w

/-- The positive map `x′ = x + y`, `y′ = y` of `𝔾_m²` (Fock–Goncharov's example; the inverse
substitution `x = x′ − y′` is not positive). -/
def shear : PositiveMap (PositiveTorus.standard 2) (PositiveTorus.standard 2) where
  pullback f := ⟨ShearXY.shearPullback f, ShearXY.mapsTo_shearPullback f.2⟩
  map_add' _ _ _ e := by simp only [e, map_add]
  map_mul' _ _ _ e := by simp only [e, map_mul]

/-- FG, p. 54: the positive map `x′ = x + y`, `y′ = y`
(its inverse is not positive) still
induces `ψ_*`: at `x` the point `ψ_* l` takes the value `l(x) + l(y)`, over any semifield `P`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem mapPos_shear_x0 {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (l : (PositiveTorus.standard 2).Point P) :
    (PositiveTorus.Point.mapPos shear l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 0 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1)) +
        l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) :=
  l.map_add' _ _ _ ShearXY.shearPullback_x0

/-- FG: `ψ_*` of `x′ = x + y`, `y′ = y` in coordinates:
the point with coordinates
`(p, q)` at `(x, y)` goes to the point with coordinates `(p + q, q)`, over any semifield `P`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem mapPos_shear_values {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (l : (PositiveTorus.standard 2).Point P) :
    (PositiveTorus.Point.mapPos shear l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 0 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1)) +
        l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) ∧
    (PositiveTorus.Point.mapPos shear l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) :=
  ⟨mapPos_shear_x0 l, congrArg l.toFun (Subtype.ext ShearXY.shearPullback_x1)⟩

end PositiveSpaceSanity
