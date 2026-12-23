import Canon.RingTheory.WittVector.Cohen
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

universe u v

variable (p : ℕ)

local notation "𝕎" => WittVector p

/-- `W(K) → K`, `x ↦ x_0`. -/
local instance instAlgebraWittVectorSelf [Fact p.Prime] (K : Type*) [CommRing K] :
    Algebra (𝕎 K) K :=
  WittVector.constantCoeff.toAlgebra

section Cohen

/-- For `E` perfect of characteristic `p`, the Witt vectors `W(E)` are a Cohen ring of `E`.
Catalogue: nt-con-cohen-ring. -/
theorem wittVector_isCohenRing [Fact p.Prime] (E : Type*) [Field E] [CharP E p] [PerfectRing E p] :
    IsCohenRing p (𝕎 E) E where
  surjective_algebraMap := WittVector.constantCoeff_surjective p
  ker_algebraMap := WittVector.ker_constantCoeff
  isAdicComplete := inferInstance
  isSMulRegular x y h := by
    have h' : (x - y) * (p : 𝕎 E) = 0 := by
      rw [sub_mul, mul_comm x, mul_comm y]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ h')
  charP := inferInstance

/-- Instance: `W(F_3) = Z_3` with `x ↦ x_0` is a Cohen ring of `F_3`.
Catalogue: nt-con-cohen-ring. -/
theorem wittVector_zmod_three_isCohenRing : IsCohenRing 3 (WittVector 3 (ZMod 3)) (ZMod 3) :=
  wittVector_isCohenRing 3 (ZMod 3)

/-- Non-instance: a field `E` of characteristic `p` is not a Cohen ring of itself (`p = 0` in
`E` is a zero divisor).
Catalogue: nt-con-cohen-ring. -/
theorem not_isCohenRing_self (E : Type*) [Field E] [CharP E p] : ¬ IsCohenRing p E E := by
  intro h
  have h01 : (0 : E) = 1 :=
    h.isSMulRegular (show (p : E) • (0 : E) = (p : E) • (1 : E) by simp [CharP.cast_eq_zero])
  exact zero_ne_one h01

/-- Characterisation, easiest item: in a Cohen ring `p` is not nilpotent, so `O` has
characteristic `0` and is not a ring of characteristic `p`.
Catalogue: nt-con-cohen-ring. -/
theorem IsCohenRing.natCast_pow_ne_zero {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    (h : IsCohenRing p O E) (n : ℕ) : (p : O) ^ n ≠ 0 := by
  intro h0
  have h01 : (1 : O) = 0 :=
    (IsSMulRegular.pow n h.isSMulRegular)
      (show (p : O) ^ n • (1 : O) = (p : O) ^ n • (0 : O) by simp [h0])
  have h10 : (1 : E) = 0 := by simpa using congrArg (algebraMap O E) h01
  exact one_ne_zero h10

/-- Characterisation: the index of a Cohen ring is a prime (the characteristic of the field `E`,
and not `0` since `p` is not a zero divisor in `O`). In particular `IsCohenRing 6 ℤ_[3] F_3` fails.
Catalogue: nt-con-cohen-ring. -/
theorem IsCohenRing.prime {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    (h : IsCohenRing p O E) : p.Prime := by
  have := h.charP
  rcases CharP.char_is_prime_or_zero E p with hp | rfl
  · exact hp
  · exact absurd (by simp) (h.natCast_pow_ne_zero 0 1)

end Cohen

section FrobeniusLift

/-- Agreement: the Witt vector Frobenius `W(R) → W(R)` is a Frobenius lift along `x ↦ x_0`, for
`R` of characteristic `p`.
Catalogue: nt-con-frobenius-lift. -/
theorem wittVector_frobenius_isFrobeniusLift [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] :
    (WittVector.frobenius : 𝕎 R →+* 𝕎 R).IsFrobeniusLift p R :=
  fun x => WittVector.coeff_frobenius_charP p x 0

/-- Non-instance: the identity of `F_p[T]` is not a Frobenius lift (`T ^ p ≠ T`).
Catalogue: nt-con-frobenius-lift. -/
theorem not_id_isFrobeniusLift_polynomial [hp : Fact p.Prime] :
    ¬ (RingHom.id (Polynomial (ZMod p))).IsFrobeniusLift p (Polynomial (ZMod p)) := by
  intro h
  have h1 := congrArg Polynomial.natDegree (h Polynomial.X)
  simp only [RingHom.id_apply, Algebra.algebraMap_self, Polynomial.natDegree_X,
    Polynomial.natDegree_X_pow] at h1
  exact hp.out.one_lt.ne h1

end FrobeniusLift

section Lift

variable [Fact p.Prime] (E F : Type*) [Field E] [Field F] [CharP E p] [CharP F p] [Algebra E F]

/-- `W(E) → W(F)`. -/
local instance instAlgebraWittVectorMap : Algebra (𝕎 E) (𝕎 F) :=
  (WittVector.map (algebraMap E F)).toAlgebra

/-- `W(E) → F`, `x ↦ x_0`. -/
local instance instAlgebraWittVectorField : Algebra (𝕎 E) F :=
  ((algebraMap E F).comp WittVector.constantCoeff).toAlgebra

local instance instTowerWittVector : IsScalarTower (𝕎 E) (𝕎 F) F :=
  IsScalarTower.of_algebraMap_eq fun x => (WittVector.map_coeff (algebraMap E F) x 0).symm

local instance instTowerField : IsScalarTower (𝕎 E) E F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Test (perfect case): for `F/E` finite separable with `E`, `F` perfect, `W(F)` is the Cohen
ring lift of `F/E` over `W(E)`.
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem wittVector_isCohenRingLift [PerfectRing E p] [PerfectRing F p] [Module.Finite E F]
    [Algebra.IsSeparable E F] :
    IsCohenRingLift p (𝕎 E) E (𝕎 F) F :=
  ⟨wittVector_isCohenRing p E, wittVector_isCohenRing p F, inferInstance, inferInstance⟩

/-- Non-instance: the residue field `E` itself is not a Cohen ring lift of the trivial
extension `E/E` over `W(E)`.
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem not_isCohenRingLift_residueField : ¬ IsCohenRingLift p (𝕎 E) E E E :=
  fun h => not_isCohenRing_self p E h.isCohenRing

/-- Test (perfect case): the Witt vector Frobenius of `W(F)` is the Frobenius `ϕ_0` over the
Witt vector Frobenius of `W(E)`.
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem wittVector_frobenius_isFrobeniusLiftOver :
    RingHom.IsFrobeniusLiftOver p F (WittVector.frobenius : 𝕎 E →+* 𝕎 E)
      (WittVector.frobenius : 𝕎 F →+* 𝕎 F) where
  isFrobeniusLift := wittVector_frobenius_isFrobeniusLift p F
  comp_algebraMap := RingHom.ext fun x => WittVector.ext fun n => by
    simp [RingHom.algebraMap_toAlgebra, WittVector.coeff_frobenius_charP, WittVector.map_coeff]

end Lift

section LiftInstance

attribute [local instance] instAlgebraWittVectorMap instAlgebraWittVectorField
  instTowerWittVector instTowerField

/-- `F_9 = GaloisField 3 2` is a quadratic extension of `F_3`. -/
theorem galoisField_three_two_finrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
  GaloisField.finrank 3 (by norm_num)

/-- Instance: `W(F_9)` is the Cohen ring lift of the quadratic extension `F_9/F_3` over
`W(F_3) = Z_3` (the unramified quadratic extension of `Z_3`).
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem galoisField_isCohenRingLift :
    IsCohenRingLift 3 (WittVector 3 (ZMod 3)) (ZMod 3) (WittVector 3 (GaloisField 3 2))
      (GaloisField 3 2) :=
  wittVector_isCohenRingLift 3 (ZMod 3) (GaloisField 3 2)

/-- Instance: the Witt vector Frobenius of `W(F_9)` lies over that of `W(F_3) = Z_3` and induces
`λ ↦ λ ^ 3` on `F_9`.
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem galoisField_isFrobeniusLiftOver :
    RingHom.IsFrobeniusLiftOver 3 (GaloisField 3 2)
      (WittVector.frobenius : WittVector 3 (ZMod 3) →+* WittVector 3 (ZMod 3))
      (WittVector.frobenius :
        WittVector 3 (GaloisField 3 2) →+* WittVector 3 (GaloisField 3 2)) :=
  wittVector_frobenius_isFrobeniusLiftOver 3 (ZMod 3) (GaloisField 3 2)

end LiftInstance

/-- Characterisation: over the identity `O → O`, `ϕ_0` lies over `ϕ` exactly when `ϕ_0 = ϕ` and
`ϕ_0` is a Frobenius lift.
Catalogue: nt-con-cohen-ring-lift-of-a-finite-separable-extension. -/
theorem RingHom.isFrobeniusLiftOver_self_iff {O F : Type*} [CommRing O] [CommRing F]
    [Algebra O F] (φ φ' : O →+* O) :
    RingHom.IsFrobeniusLiftOver p F φ φ' ↔ φ'.IsFrobeniusLift p F ∧ φ' = φ := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Algebra.algebraMap_self, RingHom.comp_id, RingHom.id_comp] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, by simp [Algebra.algebraMap_self]⟩

section Twisted

/-- Characterisation: the defining relation `ϕ λ = σ(λ) ϕ` of the twisted polynomial ring.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem TwistedPolynomial.X_mul_C {R : Type*} [Ring R] (σ : R →+* R) (a : R) :
    TwistedPolynomial.X σ * TwistedPolynomial.C σ a =
      TwistedPolynomial.C σ (σ a) * TwistedPolynomial.X σ := by
  let _ := σ.iterateMulSemiringAction
  have h : (SkewPolynomial.X : SkewPolynomial R) * SkewPolynomial.C a =
      SkewPolynomial.C (σ a) * SkewPolynomial.X := by
    rw [SkewPolynomial.C_mul_X_eq_monomial, ← SkewPolynomial.monomial_zero_left,
      SkewPolynomial.X_mul_monomial]
    rfl
  exact h

/-- Agreement: the ring `E[ϕ]` of `Canon.Algebra.Lie.Restricted`,
`FrobeniusTwistedPolynomial E p`, is the type `TwistedPolynomial (frobenius E p)`.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_eq_twistedPolynomial (E : Type u) [CommRing E] [ExpChar E p] :
    FrobeniusTwistedPolynomial E p = TwistedPolynomial (frobenius E p) :=
  rfl

/-- Agreement: the ring structure of `FrobeniusTwistedPolynomial E p` is that of
`TwistedPolynomial (frobenius E p)` (both are Mathlib's skew product for the Frobenius action).
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_instRing_heq (E : Type u) [CommRing E] [ExpChar E p] :
    HEq (FrobeniusTwistedPolynomial.instRing E p)
      (inferInstance : Ring (TwistedPolynomial (frobenius E p))) :=
  HEq.rfl

/-- Agreement: the constants `FrobeniusTwistedPolynomial.C E p a` are `TwistedPolynomial.C`.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_C_eq (E : Type u) [CommRing E] [ExpChar E p] (a : E) :
    (FrobeniusTwistedPolynomial.C E p a : TwistedPolynomial (frobenius E p)) =
      TwistedPolynomial.C (frobenius E p) a :=
  rfl

/-- Agreement: the variable `FrobeniusTwistedPolynomial.t E p` is `TwistedPolynomial.X`.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_t_eq (E : Type u) [CommRing E] [ExpChar E p] :
    (FrobeniusTwistedPolynomial.t E p : TwistedPolynomial (frobenius E p)) =
      TwistedPolynomial.X (frobenius E p) :=
  rfl

/-- Characterisation in `E[ϕ]` for `E = F_p[T]`: `ϕ T = T ^ p ϕ`.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_X_mul_C_T [Fact p.Prime] :
    FrobeniusTwistedPolynomial.t (Polynomial (ZMod p)) p *
        FrobeniusTwistedPolynomial.C _ p Polynomial.X =
      FrobeniusTwistedPolynomial.C _ p (Polynomial.X ^ p) *
        FrobeniusTwistedPolynomial.t (Polynomial (ZMod p)) p := by
  have h := TwistedPolynomial.X_mul_C (frobenius (Polynomial (ZMod p)) p) Polynomial.X
  rw [frobenius_def] at h
  exact h

/-- Non-instance: `E[ϕ]` is not commutative for `E = F_p[T]`: `ϕ T ≠ T ϕ`.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_X_mul_C_T_ne [hp : Fact p.Prime] :
    FrobeniusTwistedPolynomial.t (Polynomial (ZMod p)) p *
        FrobeniusTwistedPolynomial.C _ p Polynomial.X ≠
      FrobeniusTwistedPolynomial.C _ p Polynomial.X *
        FrobeniusTwistedPolynomial.t (Polynomial (ZMod p)) p := by
  intro h0
  have h : TwistedPolynomial.X (frobenius (Polynomial (ZMod p)) p) *
        TwistedPolynomial.C _ Polynomial.X =
      TwistedPolynomial.C _ Polynomial.X * TwistedPolynomial.X _ := h0
  rw [TwistedPolynomial.X_mul_C, frobenius_def] at h
  let _ := (frobenius (Polynomial (ZMod p)) p).iterateMulSemiringAction
  have h' : (SkewPolynomial.C (Polynomial.X ^ p) * SkewPolynomial.X :
      SkewPolynomial (Polynomial (ZMod p))) = SkewPolynomial.C Polynomial.X * SkewPolynomial.X := h
  rw [SkewPolynomial.C_mul_X_eq_monomial, SkewPolynomial.C_mul_X_eq_monomial] at h'
  have h1 := congrArg Polynomial.natDegree (SkewPolynomial.monomial_injective 1 h')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h1
  exact hp.out.one_lt.ne' h1

/-- `E[ϕ]` is commutative for `E = F_p` (its Frobenius is the identity), so a
`ϕ`-module over `F_p` is an `F_p`-vector space with a linear endomorphism.
Catalogue: nt-con-skew-polynomial-ring. -/
theorem frobeniusTwistedPolynomial_zmod_mul_comm [Fact p.Prime]
    (a b : FrobeniusTwistedPolynomial (ZMod p) p) : a * b = b * a := by
  have key : ∀ σ : ZMod p →+* ZMod p, σ = RingHom.id _ → ∀ a b : TwistedPolynomial σ,
      a * b = b * a := by
    rintro σ rfl a b
    let _ := (RingHom.id (ZMod p)).iterateMulSemiringAction
    have : SMulCommClass (Multiplicative ℕ) (ZMod p) (ZMod p) :=
      ⟨fun g r s => by
        change (powersHom _ (RingHom.id (ZMod p)) g) (r * s) =
          r * (powersHom _ (RingHom.id (ZMod p)) g) s
        rw [RingHom.ext_zmod (powersHom _ (RingHom.id (ZMod p)) g) (RingHom.id _)]
        rfl⟩
    exact @mul_comm (SkewPolynomial (ZMod p)) _ a b
  exact key _ (ZMod.frobenius_zmod p) a b

end Twisted

section Twist

/-- Characterisation: the canonical map `ι : M → M_ϕ`, `x ↦ 1 ⊗ x` (the unit of extension and
restriction of scalars along `ϕ`), is `ϕ`-semilinear: `1 ⊗ μx = ϕ(μ) (1 ⊗ x)` in `M_ϕ`.
Catalogue: nt-con-frobenius-twist. -/
theorem ModuleCat.frobeniusTwist_one_tmul_smul {R : Type u} [CommRing R] (φ : R →+* R)
    (M : ModuleCat.{u} R) (μ : R) (x : M) :
    let ι : M → ModuleCat.frobeniusTwist φ M :=
      fun y => (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.app M y
    ι (μ • x) = φ μ • ι x :=
  map_smul ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.app M).hom μ x

/-- Characterisation: `R`-linear maps `M_ϕ → N` are the `ϕ`-semilinear maps `M → N`, through
`g ↦ (x ↦ g(1 ⊗ x))`, with `ι : x ↦ 1 ⊗ x` as above.
Catalogue: nt-con-frobenius-twist. -/
theorem ModuleCat.frobeniusTwist_homEquiv {R : Type u} [CommRing R] (φ : R →+* R)
    (M N : ModuleCat.{u} R) :
    let ι : M → ModuleCat.frobeniusTwist φ M :=
      fun y => (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.app M y
    ∃ e : (ModuleCat.frobeniusTwist φ M ⟶ N) ≃ (M →ₛₗ[φ] N), ∀ g x, e g x = g (ι x) := by
  intro ι
  exact ⟨((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv M N).trans
    { toFun := fun f => { toFun := f.hom, map_add' := f.hom.map_add, map_smul' := f.hom.map_smul }
      invFun := fun g => ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars φ).obj N)
        { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- Degenerate case: the twist along the identity is `M` itself, `M_id ≅ M`.
Catalogue: nt-con-frobenius-twist. -/
noncomputable def ModuleCat.frobeniusTwistIdIso {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    ModuleCat.frobeniusTwist (RingHom.id R) M ≅ M :=
  (ModuleCat.extendScalarsId R).app M

/-- Characterisation: for `E` a field of characteristic `p` and `M` a finite-dimensional
`E`-vector space, the Frobenius twist has the same dimension, `dim_E M_ϕ = dim_E M`.
Catalogue: nt-con-frobenius-twist, nt-not-frobenius-twist-base-change-along-frobenius. -/
theorem ModuleCat.finrank_frobeniusTwist_frobenius [Fact p.Prime] (E : Type u) [Field E]
    [CharP E p] (M : ModuleCat.{u} E) [FiniteDimensional E M] :
    Module.finrank E (ModuleCat.frobeniusTwist (frobenius E p) M) = Module.finrank E M := by
  let _ := (frobenius E p).toAlgebra
  exact Module.finrank_baseChange (R := E) (S := E) (M' := M)

end Twist

end
