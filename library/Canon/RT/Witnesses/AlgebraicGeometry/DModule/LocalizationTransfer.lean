import Canon.AlgebraicGeometry.DModule.LocalizationTransfer
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Localization.Defs

noncomputable section

open MvPolynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.LocalizationTransfer

variable {R : Type} [CommRing R] {ι : Type} {A : Type} [Ring A] [Algebra R A]

/-- The presentation of `D(n)`: commuting `x_i`, commuting `d_i` and `[d_i, x_j] = δ_{ij}`. -/
def weylLift (x d : ι → A) (hx : ∀ i j, x i * x j = x j * x i)
    (hd : ∀ i j, d i * d j = d j * d i) (hdx : ∀ i j, i ≠ j → d i * x j = x j * d i)
    (hdxs : ∀ i, d i * x i = x i * d i + 1) : WeylAlgebra R ι →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim x d), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [hx i j, hd i j, hdx i j h, hdxs i]⟩

theorem weylLift_X (x d : ι → A) (hx hd hdx hdxs) (i : ι) :
    weylLift (R := R) x d hx hd hdx hdxs (WeylAlgebra.X i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem weylLift_D (x d : ι → A) (hx hd hdx hdxs) (i : ι) :
    weylLift (R := R) x d hx hd hdx hdxs (WeylAlgebra.D i) = d i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Partial derivatives commute. -/
theorem pderiv_comm (a b : ι) (f : MvPolynomial ι R) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) :=
  sub_eq_zero.1 <| by rw [← Derivation.commutator_apply, show ⁅pderiv a, pderiv b⁆ = 0 from
    derivation_ext fun c => by
      classical simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite,
        Derivation.map_one_eq_zero, map_zero, ite_self, sub_self, Derivation.coe_zero,
        Pi.zero_apply]]; rfl

variable (R ι)

/-- The action of `D(n)` on `R[X_i]`: `X_i` by multiplication, `∂_i` by `∂/∂X_i`. -/
def polyAction : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  weylLift (fun i => LinearMap.mulLeft R (MvPolynomial.X i)) (fun i => (pderiv i).toLinearMap)
    (fun _ _ => LinearMap.ext fun f => mul_left_comm _ _ f)
    (fun _ _ => LinearMap.ext (pderiv_comm _ _))
    (fun i j h => LinearMap.ext fun f => by
      classical simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, pderiv_X, ne_eq, h, not_false_eq_true,
        Pi.single_eq_of_ne', mul_zero, add_zero])
    (fun i => LinearMap.ext fun f => by
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, pderiv_X_self, mul_one, add_comm, LinearMap.add_apply,
        Module.End.one_apply])

/-- `R[X_i]` as a `D(n)`-module, `X_i` by multiplication and `∂_i` by `∂/∂X_i`. -/
instance polyModule : Module (WeylAlgebra R ι) (MvPolynomial ι R) :=
  Module.compHom _ (polyAction R ι).toRingHom

theorem X_smul (i : ι) (f : MvPolynomial ι R) :
    (WeylAlgebra.X i : WeylAlgebra R ι) • f = MvPolynomial.X i * f := by
  show polyAction R ι (WeylAlgebra.X i) f = _
  rw [polyAction, weylLift_X]; rfl

theorem D_smul (i : ι) (f : MvPolynomial ι R) :
    (WeylAlgebra.D i : WeylAlgebra R ι) • f = pderiv i f := by
  show polyAction R ι (WeylAlgebra.D i) f = _
  rw [polyAction, weylLift_D]; rfl

variable {R ι} (P : MvPolynomial ι R)

/-- The localization `𝒪_P`. -/
abbrev Loc : Type := Localization (Submonoid.powers P)

/-- `a ↦ a + (∂_i a) ε`, into the dual numbers over `𝒪_P`. -/
def dualHom (i : ι) : MvPolynomial ι R →+* TrivSqZeroExt (Loc P) (Loc P) where
  toFun a := .inl (algebraMap (MvPolynomial ι R) (Loc P) a) +
    .inr (algebraMap (MvPolynomial ι R) (Loc P) (pderiv i a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem dualHom_isUnit (i : ι) (s : Submonoid.powers P) : IsUnit (dualHom P i s) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.2 <| by
    simpa [dualHom] using IsLocalization.map_units (Loc P) s

/-- The extension of `a ↦ a + (∂_i a) ε` to `𝒪_P`. -/
def dualLift (i : ι) : Loc P →+* TrivSqZeroExt (Loc P) (Loc P) :=
  IsLocalization.lift (dualHom_isUnit P i)

/-- `∂_i` on `𝒪_P`. -/
def der (i : ι) (x : Loc P) : Loc P := (dualLift P i x).snd

theorem dualLift_fst (i : ι) (x : Loc P) : (dualLift P i x).fst = x := by
  have : (TrivSqZeroExt.fstHom (Loc P) (Loc P) (Loc P)).toRingHom.comp (dualLift P i) =
      RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers P) <| RingHom.ext fun a => by
      simp [dualLift, IsLocalization.lift_eq, dualHom]
  exact congr($this x)

theorem der_mul (i : ι) (x y : Loc P) : der P i (x * y) = x * der P i y + der P i x * y := by
  simp only [der, map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, smul_eq_mul,
    op_smul_eq_smul]
  ring

theorem der_add (i : ι) (x y : Loc P) : der P i (x + y) = der P i x + der P i y := by
  simp [der]

theorem der_algebraMap (i : ι) (a : MvPolynomial ι R) :
    der P i (algebraMap (MvPolynomial ι R) (Loc P) a) =
      algebraMap (MvPolynomial ι R) (Loc P) (pderiv i a) := by
  simp [der, dualLift, IsLocalization.lift_eq, dualHom]

/-- An additive map on `𝒪_P` obeying Leibniz and killing `R[X_i]` is zero. -/
theorem eq_zero_of_leibniz (δ : Loc P →+ Loc P) (hδ : ∀ x y, δ (x * y) = x * δ y + δ x * y)
    (h0 : ∀ a, δ (algebraMap (MvPolynomial ι R) (Loc P) a) = 0) (x : Loc P) : δ x = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) x
  have h := congr_arg δ (IsLocalization.mk'_spec (Loc P) a s)
  rw [hδ, h0, h0, mul_zero, zero_add] at h
  exact (IsLocalization.map_units (Loc P) s).mul_left_eq_zero.1 h

/-- `∂_i` on `𝒪_P`, as an `R`-linear map. -/
def derLin (i : ι) : Module.End R (Loc P) where
  toFun := der P i
  map_add' := der_add P i
  map_smul' r x := by
    rw [Algebra.smul_def, der_mul, IsScalarTower.algebraMap_apply R (MvPolynomial ι R),
      der_algebraMap, MvPolynomial.algebraMap_eq, pderiv_C, map_zero, zero_mul, add_zero,
      RingHom.id_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply R (MvPolynomial ι R),
      MvPolynomial.algebraMap_eq]

theorem der_comm (i j : ι) (x : Loc P) : der P i (der P j x) = der P j (der P i x) := by
  let δ : Loc P →+ Loc P :=
    { toFun := fun x => der P i (der P j x) - der P j (der P i x)
      map_zero' := by simp [der]
      map_add' := fun x y => by simp only [der_add]; ring }
  have := eq_zero_of_leibniz P δ (fun x y => by
      simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, der_mul, der_add]; ring)
    (fun a => by
      simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, der_algebraMap, pderiv_comm i j a,
        sub_self]) x
  exact sub_eq_zero.1 this

theorem der_X_mul (i j : ι) (x : Loc P) [DecidableEq ι] :
    der P i (algebraMap (MvPolynomial ι R) (Loc P) (MvPolynomial.X j) * x) =
      algebraMap (MvPolynomial ι R) (Loc P) (MvPolynomial.X j) * der P i x +
        if j = i then x else 0 := by
  rw [der_mul, der_algebraMap, pderiv_X]
  split_ifs with h
  · subst h; simp
  · simp [Ne.symm h]

/-- The action of `D(n)` on `𝒪_P` by `R`-linear maps. -/
def locAction : WeylAlgebra R ι →ₐ[R] Module.End R (Loc P) :=
  weylLift (fun i => LinearMap.mulLeft R (algebraMap (MvPolynomial ι R) (Loc P) (X i)))
    (derLin P)
    (fun _ _ => LinearMap.ext fun f => by
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]; exact mul_left_comm _ _ _)
    (fun i j => LinearMap.ext fun x => der_comm P i j x)
    (fun i j h => LinearMap.ext fun x => by
      classical
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
      rw [derLin, LinearMap.coe_mk, AddHom.coe_mk, der_X_mul, if_neg (Ne.symm h), add_zero])
    (fun i => LinearMap.ext fun x => by
      classical
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
        Module.End.one_apply]
      rw [derLin, LinearMap.coe_mk, AddHom.coe_mk, der_X_mul, if_pos rfl])

/-- Forgetting `R`-linearity. -/
def toAddEnd : Module.End R (Loc P) →+* AddMonoid.End (Loc P) where
  toFun f := f.toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mk_eq_mk' (m : MvPolynomial ι R) (s : Submonoid.powers P) :
    (LocalizedModule.mk m s : LocalizedModule (Submonoid.powers P) (MvPolynomial ι R)) =
      (IsLocalization.mk' (Loc P) m s : Loc P) :=
  Localization.mk_eq_mk'_apply m s

/-- The quotient rule on `𝒪_P`, cleared of denominators. -/
theorem der_mk'_mul (i : ι) (a : MvPolynomial ι R) (s : Submonoid.powers P) :
    der P i (IsLocalization.mk' (Loc P) a s) * algebraMap (MvPolynomial ι R) (Loc P) (s * s) =
      algebraMap (MvPolynomial ι R) (Loc P)
        (s * pderiv i a - pderiv i (s : MvPolynomial ι R) * a) := by
  have h := IsLocalization.mk'_spec (Loc P) a s
  have hd := congr_arg (der P i) h
  rw [der_mul, der_algebraMap, der_algebraMap] at hd
  rw [map_mul, map_sub, map_mul, map_mul]
  linear_combination (algebraMap (MvPolynomial ι R) (Loc P) s) * hd -
    (algebraMap (MvPolynomial ι R) (Loc P) (pderiv i (s : MvPolynomial ι R))) * h

/-- The `D(n)`-module `R[X_i]_P`: `X_i` by multiplication, `∂_i` by the quotient rule. -/
def localizationAction : WeylAlgebra.LocalizationAction (MvPolynomial ι R) P where
  X_smul i m := by rw [X_smul, smul_eq_mul]
  algebraMap_smul r m := by
    show polyAction R ι (algebraMap R _ r) m = _
    rw [AlgHom.commutes, Module.algebraMap_end_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  act := (toAddEnd P).comp (locAction P).toRingHom
  act_algebraMap r m s := by
    rw [mk_eq_mk', mk_eq_mk']
    show locAction P (algebraMap R _ r) (IsLocalization.mk' (Loc P) m s) = _
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R (MvPolynomial ι R) (Loc P),
      IsLocalization.mul_mk'_eq_mk'_of_mul, smul_eq_mul, MvPolynomial.algebraMap_eq]
  act_X i m s := by
    rw [mk_eq_mk', mk_eq_mk']
    show locAction P (WeylAlgebra.X i) _ = _
    rw [locAction, weylLift_X, LinearMap.mulLeft_apply, IsLocalization.mul_mk'_eq_mk'_of_mul,
      smul_eq_mul]
  act_D i m p := by
    rw [mk_eq_mk', mk_eq_mk', mk_eq_mk', D_smul, smul_eq_mul]
    show locAction P (WeylAlgebra.D i) _ = _
    rw [locAction, weylLift_D]
    show der P i _ = _
    have hu : IsUnit (algebraMap (MvPolynomial ι R) (Loc P) (P ^ (2 * p + 1))) :=
      IsLocalization.map_units (Loc P) (⟨P ^ (2 * p + 1), 2 * p + 1, rfl⟩ : Submonoid.powers P)
    refine hu.mul_left_inj.1 ?_
    have h1 := der_mk'_mul P i m ⟨P ^ p, p, rfl⟩
    have h2 := IsLocalization.mk'_spec (Loc P) (-(p : MvPolynomial ι R) * pderiv i P * m)
      (⟨P ^ (p + 1), p + 1, rfl⟩ : Submonoid.powers P)
    have h3 := IsLocalization.mk'_spec (Loc P) (pderiv i m)
      (⟨P ^ p, p, rfl⟩ : Submonoid.powers P)
    have h4 : P * pderiv i (P ^ p) = p * P ^ p * pderiv i P := by
      rw [Derivation.leibniz_pow]
      rcases p with _ | p
      · simp
      · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
        push_cast
        ring
    have h4' := congr_arg (algebraMap (MvPolynomial ι R) (Loc P)) h4
    simp only [map_mul, map_sub, map_pow, map_neg, map_natCast] at h1 h2 h3 h4' ⊢
    linear_combination algebraMap (MvPolynomial ι R) (Loc P) P * h1 -
      algebraMap (MvPolynomial ι R) (Loc P) P ^ p * h2 -
      algebraMap (MvPolynomial ι R) (Loc P) P ^ (p + 1) * h3 -
      algebraMap (MvPolynomial ι R) (Loc P) m * h4'

/-- The `D(1)`-module `ℚ[x]_x = ℚ[x, x⁻¹]`: the regular `D(1)`-module `𝒪 = ℚ[x]` localized at
`P = x`, `∂` acting by the quotient rule.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 35, prose.
Catalogue: rt-con-localization-d-module. -/
def laurentLocalizationAction :
    WeylAlgebra.LocalizationAction (MvPolynomial Unit ℚ) (X () : MvPolynomial Unit ℚ) :=
  localizationAction _

end RT.Witnesses.AlgebraicGeometry.DModule.LocalizationTransfer
