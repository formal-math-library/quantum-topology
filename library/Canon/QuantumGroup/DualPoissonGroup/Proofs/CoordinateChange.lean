/-
The coordinates of the dual group as coordinates of the l-centre.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Coordinates
import Canon.Lemmas.QuantumGroup.DCK.PositiveCoordinates

/-!
# The coordinates of `G*` in `Z₀`

In the coordinates `(Y, c, X)` of `G*` and `(y, z, x)` of `Z₀` the isomorphism of the regular
functions with `Z₀` takes `c` to `z⁻¹`, the coordinates of `X` to the `y_r z ^ β_r` and those of
`Y` to the `x_r`.

## Main definitions

* `Uq.coordinateChange`: the automorphism of the Laurent polynomials.
* `Uq.twistedEmbed`, `Uq.posEmbed`: the two polynomial subalgebras.
* `Uq.pullDerivation`: a derivation of `Z₀` preserving one of them, on the polynomials.
* `Uq.pullLieHom`: a Lie algebra of such derivations.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} (C : CartanDatum I) (w : List I)

/-- The exponents in the coordinates of `Z₀` of a monomial in the coordinates of `G*`. -/
def coordinateExponent :
    ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃+
      (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) where
  toFun s := (s.2.2, posWeight C w s.2.2 - s.2.1, s.1)
  invFun s := (s.2.2, posWeight C w s.1 - s.2.1, s.1)
  left_inv s := by simp
  right_inv s := by simp
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, add_sub_add_comm]

/-- The change of coordinates. -/
def coordinateChange :
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  AddMonoidAlgebra.domCongr ℂ ℂ (coordinateExponent C w)

/-- The change of coordinates on monomials. -/
theorem coordinateChange_single (a : Fin w.length → ℕ) (μ : I →₀ ℤ) (b : Fin w.length → ℕ)
    (x : ℂ) :
    coordinateChange C w (AddMonoidAlgebra.single (a, μ, b) x) =
      AddMonoidAlgebra.single (b, posWeight C w b - μ, a) x :=
  AddMonoidAlgebra.domCongr_single _ _ _

/-- The polynomials in the `y_r z ^ β_r`. -/
def twistedEmbed : MvPolynomial (Fin w.length) ℂ →ₐ[ℂ]
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  aeval fun j => AddMonoidAlgebra.single (Pi.single j 1, C.wordRoot w j, 0) 1

/-- The polynomials in the `x_r`. -/
def posEmbed : MvPolynomial (Fin w.length) ℂ →ₐ[ℂ]
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  aeval fun j => AddMonoidAlgebra.single (0, 0, Pi.single j 1) 1

/-- `twistedEmbed` is the image of the coordinates of `X`. -/
theorem coordinateChange_inclPos (f : MvPolynomial (Fin w.length) ℂ) :
    coordinateChange C w (CartanDatum.inclPos I (Fin w.length) (Fin w.length) f) =
      twistedEmbed C w f := by
  refine DFunLike.congr_fun (algHom_ext (f := ((coordinateChange C w).toAlgHom.comp
    (CartanDatum.inclPos I (Fin w.length) (Fin w.length)))) (g := twistedEmbed C w) fun j => ?_) f
  simp [CartanDatum.inclPos, twistedEmbed, coordinateChange_single, posWeight_single]

/-- `posEmbed` is the image of the coordinates of `Y`. -/
theorem coordinateChange_inclNeg (f : MvPolynomial (Fin w.length) ℂ) :
    coordinateChange C w (CartanDatum.inclNeg I (Fin w.length) (Fin w.length) f) =
      posEmbed w f := by
  refine DFunLike.congr_fun (algHom_ext (f := ((coordinateChange C w).toAlgHom.comp
    (CartanDatum.inclNeg I (Fin w.length) (Fin w.length)))) (g := posEmbed w) fun j => ?_) f
  simp [CartanDatum.inclNeg, posEmbed, coordinateChange_single]

/-- A monomial under `twistedEmbed`. -/
theorem twistedEmbed_monomial (a : Fin w.length →₀ ℕ) (x : ℂ) :
    twistedEmbed C w (monomial a x) = AddMonoidAlgebra.single (⇑a, posWeight C w ⇑a, 0) x := by
  induction a using Finsupp.induction_linear generalizing x with
  | zero =>
    rw [monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [AddMonoidAlgebra.coe_algebraMap, Prod.zero_eq_mk]
  | add a b ha hb =>
    rw [← mul_one x, ← monomial_mul, map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]
    simp [Finsupp.coe_add]
  | single r n =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, twistedEmbed, aeval_X, AddMonoidAlgebra.single_pow, ← Algebra.smul_def,
      AddMonoidAlgebra.smul_single, one_pow, smul_eq_mul, mul_one, Prod.smul_mk, Prod.smul_mk,
      smul_zero, Finsupp.single_eq_pi_single, posWeight_single, ← Pi.single_smul, smul_eq_mul,
      mul_one]

/-- A monomial under `posEmbed`. -/
theorem posEmbed_monomial (a : Fin w.length →₀ ℕ) (x : ℂ) :
    posEmbed (I := I) w (monomial a x) = AddMonoidAlgebra.single (0, 0, ⇑a) x := by
  induction a using Finsupp.induction_linear generalizing x with
  | zero =>
    rw [monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [AddMonoidAlgebra.coe_algebraMap, Prod.zero_eq_mk]
  | add a b ha hb =>
    rw [← mul_one x, ← monomial_mul, map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]
    simp [Finsupp.coe_add]
  | single r n =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, posEmbed, aeval_X, AddMonoidAlgebra.single_pow, ← Algebra.smul_def,
      AddMonoidAlgebra.smul_single, one_pow, smul_eq_mul, mul_one, Prod.smul_mk, Prod.smul_mk,
      smul_zero, smul_zero, Finsupp.single_eq_pi_single, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The coefficients of a polynomial are read off its image. -/
theorem injective_of_monomial
    {P : MvPolynomial (Fin w.length) ℂ →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (g : (Fin w.length →₀ ℕ) → (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))
    (hg : Function.Injective g) (hP : ∀ a x, P (monomial a x) = AddMonoidAlgebra.single (g a) x) :
    Function.Injective P := by
  intro f f' h
  refine MvPolynomial.ext _ _ fun a => ?_
  have key : ∀ f, (P f).coeff (g a) = coeff a f := fun f => by
    induction f using MvPolynomial.induction_on' with
    | monomial b x =>
      classical
      rw [hP, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
      exact if_congr hg.eq_iff rfl rfl
    | add f f' hf hf' => simp [hf, hf']
  rw [← key, ← key, h]

/-- `twistedEmbed` is injective. -/
theorem twistedEmbed_injective : Function.Injective (twistedEmbed C w) :=
  injective_of_monomial w _
    (fun _ _ h => DFunLike.coe_injective (congrArg Prod.fst h)) (twistedEmbed_monomial C w)

/-- `posEmbed` is injective. -/
theorem posEmbed_injective : Function.Injective (posEmbed (I := I) w) :=
  injective_of_monomial w _
    (fun _ _ h => DFunLike.coe_injective (congrArg (fun s => s.2.2) h)) (posEmbed_monomial w)

/-- A monomial `y^a z^(wt a)` is in the image of `twistedEmbed`. -/
theorem single_mem_range_twistedEmbed (a : Fin w.length → ℕ) (x : ℂ) :
    AddMonoidAlgebra.single (a, posWeight C w a, 0) x ∈ (twistedEmbed C w).range :=
  ⟨monomial (Finsupp.equivFunOnFinite.symm a) x, by simp [twistedEmbed_monomial]⟩

/-- A monomial `x^a` is in the image of `posEmbed`. -/
theorem posMonomial_mem_range_posEmbed (a : Fin w.length → ℕ) :
    posMonomial ℂ w a ∈ (posEmbed (I := I) w).range :=
  ⟨monomial (Finsupp.equivFunOnFinite.symm a) 1, by simp [posEmbed_monomial, posMonomial]⟩

/-- `twistedEmbed` keeps the constant term. -/
theorem aug_twistedEmbed (f : MvPolynomial (Fin w.length) ℂ) :
    aug ℂ (Fin w.length) I (Fin w.length) (twistedEmbed C w f) = constantCoeff f := by
  refine DFunLike.congr_fun (algHom_ext (f := (aug ℂ (Fin w.length) I (Fin w.length)).comp
    (twistedEmbed C w)) (g := aeval fun _ => (0 : ℂ)) fun j => ?_) f |>.trans ?_
  · simp [twistedEmbed, aug_single]
  · simp

/-- `posEmbed` keeps the constant term. -/
theorem aug_posEmbed (f : MvPolynomial (Fin w.length) ℂ) :
    aug ℂ (Fin w.length) I (Fin w.length) (posEmbed w f) = constantCoeff f := by
  refine DFunLike.congr_fun (algHom_ext (f := (aug ℂ (Fin w.length) I (Fin w.length)).comp
    (posEmbed w)) (g := aeval fun _ => (0 : ℂ)) fun j => ?_) f |>.trans ?_
  · simp [posEmbed, aug_single]
  · simp

section Pull

variable {S : Type*} [CommRing S] [Algebra ℂ S] {σ : Type*} {P : MvPolynomial σ ℂ →ₐ[ℂ] S}

/-- A derivation of `S` preserving the injective image of polynomials, on the polynomials. -/
def pullDerivation (hP : Function.Injective P) (D : Derivation ℂ S S)
    (hD : ∀ j, D (P (X j)) ∈ P.range) : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  mkDerivation ℂ fun j => (AlgEquiv.ofInjective P hP).symm ⟨D (P (X j)), hD j⟩

/-- The derivation on the polynomials is intertwined with the one of `S`. -/
theorem apply_pullDerivation (hP : Function.Injective P) (D : Derivation ℂ S S)
    (hD : ∀ j, D (P (X j)) ∈ P.range) (f : MvPolynomial σ ℂ) :
    P (pullDerivation hP D hD f) = D (P f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [derivation_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Derivation.map_algebraMap]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    have h : P (pullDerivation hP D hD (X j)) = D (P (X j)) := by
      rw [pullDerivation, mkDerivation_X, ← AlgEquiv.ofInjective_apply P hP,
        AlgEquiv.apply_symm_apply]
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hf, h, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable {n : Type*} [LieRing n] [LieAlgebra ℂ n]

/-- A Lie algebra of derivations preserving the image, on the polynomials. -/
def pullLieHom (hP : Function.Injective P) (D : n →ₗ[ℂ] Derivation ℂ S S)
    (hlie : ∀ x y f, D ⁅x, y⁆ (P f) = D x (D y (P f)) - D y (D x (P f)))
    (hD : ∀ x j, D x (P (X j)) ∈ P.range) :
    n →ₗ⁅ℂ⁆ Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) where
  toFun x := pullDerivation hP (D x) (hD x)
  map_add' x y := Derivation.ext fun f => hP <| by
    simp [apply_pullDerivation]
  map_smul' c x := Derivation.ext fun f => hP <| by
    simp [apply_pullDerivation]
  map_lie' {x y} := Derivation.ext fun f => hP <| by
    simp [apply_pullDerivation, Derivation.commutator_apply, hlie]

/-- The Lie algebra on the polynomials is intertwined with that on `S`. -/
theorem apply_pullLieHom (hP : Function.Injective P) (D : n →ₗ[ℂ] Derivation ℂ S S)
    (hlie : ∀ x y f, D ⁅x, y⁆ (P f) = D x (D y (P f)) - D y (D x (P f)))
    (hD : ∀ x j, D x (P (X j)) ∈ P.range) (x : n) (f : MvPolynomial σ ℂ) :
    P (pullLieHom hP D hlie hD x f) = D x (P f) :=
  apply_pullDerivation hP (D x) (hD x) f

end Pull

end Uq

end QuantumGroup
