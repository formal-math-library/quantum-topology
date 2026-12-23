/-
Tests for divided differences on localisations of polynomial rings.
-/
import Canon.RingTheory.NilHecke.Localization
import Canon.RingTheory.NilHecke.Schubert.Word
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Demazure operators on localisations

The operator agrees with `MvPolynomial.demazure` on polynomials, is given by the formula
`∂ᵢ (p / m) = ∂ᵢ (p · sᵢ m) / (m · sᵢ m)` on fractions, kills exactly the fractions fixed by `sᵢ`,
squares to zero and satisfies the twisted Leibniz rule.  On Laurent polynomials in any number of
variables it sends `Xᵢ⁻¹` to `Xᵢ⁻¹ Xᵢ₊₁⁻¹` and `Xᵢ₊₁⁻¹` to `-Xᵢ⁻¹ Xᵢ₊₁⁻¹`.
-/

noncomputable section

open Equiv

namespace MvPolynomial

namespace DemazureLocalizationSanity

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (i : Fin n)
  {M : Submonoid (MvPolynomial (Fin (n + 1)) R)} {A : Type*} [CommRing A]
  [Algebra (MvPolynomial (Fin (n + 1)) R) A] [IsLocalization M A]
  (hM : ∀ p ∈ M, rename (Perm.coxeterGen n i) p ∈ M)

section

variable [Algebra R A] [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- The quotient is unique. -/
theorem eq_of_mul_eq (f g : A)
    (h : algebraMap (MvPolynomial (Fin (n + 1)) R) A (X i.succ - X i.castSucc) * g =
      f - localizationSwap i A hM f) :
    g = demazureLocalization i A hM f :=
  (existsUnique_mul_eq_sub_localizationSwap i A hM f).unique h
    (mul_demazureLocalization i A hM f)

/-- On polynomials it is the Demazure operator of polynomials. -/
theorem demazureLocalization_algebraMap (P : MvPolynomial (Fin (n + 1)) R) :
    demazureLocalization i A hM (algebraMap _ A P) = algebraMap _ A (demazure R i P) := by
  refine (eq_of_mul_eq i hM _ _ ?_).symm
  rw [localizationSwap_algebraMap, ← map_mul, ← map_sub]
  exact congrArg _ (Schubert.demazure_spec R n i P)

omit [IsDomain R] [Algebra R A] [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
/-- The exchange of variables on the localisation is an involution. -/
theorem localizationSwap_localizationSwap (f : A) :
    localizationSwap i A hM (localizationSwap i A hM f) = f := by
  have h : (localizationSwap i A hM).comp (localizationSwap i A hM) = RingHom.id A := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun p => ?_)
    simp only [RingHom.comp_apply, RingHom.id_apply, localizationSwap_algebraMap, rename_rename]
    rw [show (⇑(Perm.coxeterGen n i) ∘ ⇑(Perm.coxeterGen n i)) = id from
      funext fun x => swap_apply_self i.castSucc i.succ x, rename_id_apply]
  exact DFunLike.congr_fun h f

/-- The kernel consists of the elements fixed by the exchange of the two variables. -/
theorem demazureLocalization_eq_zero_iff (f : A) :
    demazureLocalization i A hM f = 0 ↔ localizationSwap i A hM f = f := by
  refine ⟨fun h => ?_, fun h => (eq_of_mul_eq i hM f 0 (by rw [h, sub_self, mul_zero])).symm⟩
  have h' := mul_demazureLocalization i A hM f
  rw [h, mul_zero] at h'
  exact (sub_eq_zero.1 h'.symm).symm

/-- The values are fixed by the exchange of the two variables. -/
theorem localizationSwap_demazureLocalization (f : A) :
    localizationSwap i A hM (demazureLocalization i A hM f) = demazureLocalization i A hM f := by
  refine eq_of_mul_eq i hM f _ ?_
  have h := congrArg (localizationSwap i A hM) (mul_demazureLocalization i A hM f)
  rw [map_mul, localizationSwap_algebraMap, map_sub (localizationSwap i A hM),
    localizationSwap_localizationSwap i hM f,
    map_sub (rename (R := R) _), rename_X, rename_X, Perm.coxeterGen, swap_apply_right,
    swap_apply_left,
    map_sub] at h
  rw [map_sub]
  linear_combination -h

/-- The square of the operator is zero. -/
theorem demazureLocalization_demazureLocalization (f : A) :
    demazureLocalization i A hM (demazureLocalization i A hM f) = 0 :=
  (demazureLocalization_eq_zero_iff i hM _).2 (localizationSwap_demazureLocalization i hM f)

/-- The twisted Leibniz rule. -/
theorem demazureLocalization_mul (f g : A) :
    demazureLocalization i A hM (f * g) =
      demazureLocalization i A hM f * g +
        localizationSwap i A hM f * demazureLocalization i A hM g := by
  refine (eq_of_mul_eq i hM _ _ ?_).symm
  rw [map_mul]
  linear_combination g * mul_demazureLocalization i A hM f +
    localizationSwap i A hM f * mul_demazureLocalization i A hM g

/-- The formula on fractions: if `f m = p` with `m ∈ M`, then `∂ᵢ f · m · sᵢ m = ∂ᵢ (p · sᵢ m)`. -/
theorem demazureLocalization_mul_of_mul_eq (f : A) (p m : MvPolynomial (Fin (n + 1)) R)
    (h : f * algebraMap _ A m = algebraMap _ A p) :
    demazureLocalization i A hM f * algebraMap _ A (m * rename (Perm.coxeterGen n i) m) =
      algebraMap _ A (demazure R i (p * rename (Perm.coxeterGen n i) m)) := by
  rw [← demazureLocalization_algebraMap i hM]
  have hfix : localizationSwap i A hM (algebraMap _ A (m * rename (Perm.coxeterGen n i) m)) =
      algebraMap _ A (m * rename (Perm.coxeterGen n i) m) := by
    rw [localizationSwap_algebraMap, map_mul (rename _), rename_rename,
      show (⇑(Perm.coxeterGen n i) ∘ ⇑(Perm.coxeterGen n i)) = id from
      funext fun x => swap_apply_self i.castSucc i.succ x, rename_id_apply, mul_comm]
  have h1 : f * algebraMap _ A (m * rename (Perm.coxeterGen n i) m) =
      algebraMap _ A (p * rename (Perm.coxeterGen n i) m) := by
    rw [map_mul, map_mul, ← mul_assoc, h]
  rw [← h1, demazureLocalization_mul, (demazureLocalization_eq_zero_iff i hM _).2 hfix, mul_zero,
    add_zero]

end

section Laurent

variable (R n) in
/-- The monomials with coefficient `1` in any number of variables, the denominators of Laurent
polynomials. -/
def monomials : Submonoid (MvPolynomial (Fin (n + 1)) R) :=
  Submonoid.closure (Set.range X)

omit [IsDomain R] in
/-- The monomials are stable under exchanging two neighbouring variables. -/
theorem rename_mem_monomials :
    ∀ p ∈ monomials R n, rename (Perm.coxeterGen n i) p ∈ monomials R n := by
  intro p hp
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [rename_X]
    exact Submonoid.subset_closure ⟨_, rfl⟩
  | one => rw [map_one]; exact (monomials R n).one_mem
  | mul x y _ _ hx hy => rw [map_mul]; exact (monomials R n).mul_mem hx hy

omit [IsDomain R] in
/-- The variables are invertible among Laurent polynomials. -/
theorem exists_laurent_inv (k : Fin (n + 1)) :
    ∃ y : Localization (monomials R n),
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X k) * y = 1 :=
  (IsLocalization.map_units (Localization (monomials R n))
    (⟨X k, Submonoid.subset_closure ⟨k, rfl⟩⟩ : monomials R n)).exists_right_inv

/-- Value. On Laurent polynomials, `∂ᵢ Xᵢ⁻¹ = Xᵢ⁻¹ Xᵢ₊₁⁻¹`. -/
theorem laurent_inv_X_castSucc (y : Localization (monomials R n))
    (hy : algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X i.castSucc) * y = 1) :
    algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X i.castSucc * X i.succ) *
      demazureLocalization i (Localization (monomials R n)) (rename_mem_monomials (R := R) i) y
      = 1 := by
  have h := demazureLocalization_mul_of_mul_eq i (rename_mem_monomials (R := R) i) y 1
    (X i.castSucc)
    (by rw [mul_comm, hy, map_one])
  rw [one_mul, rename_X, show Perm.coxeterGen n i i.castSucc = i.succ from swap_apply_left _ _,
    show demazure R i (X i.succ) = 1 from Schubert.demazure_unique R n i _ 1 (by
      rw [rename_X, show Perm.coxeterGen n i i.succ = i.castSucc from swap_apply_right _ _,
        mul_one]), map_one] at h
  rwa [mul_comm]

/-- Value. On Laurent polynomials, `∂ᵢ Xᵢ₊₁⁻¹ = -Xᵢ⁻¹ Xᵢ₊₁⁻¹`. -/
theorem laurent_inv_X_succ (y : Localization (monomials R n))
    (hy : algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X i.succ) * y = 1) :
    algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X i.castSucc * X i.succ) *
      demazureLocalization i (Localization (monomials R n)) (rename_mem_monomials (R := R) i) y
      = -1 := by
  have h := demazureLocalization_mul_of_mul_eq i (rename_mem_monomials (R := R) i) y 1 (X i.succ)
    (by rw [mul_comm, hy, map_one])
  rw [one_mul, rename_X, show Perm.coxeterGen n i i.succ = i.castSucc from swap_apply_right _ _,
    show demazure R i (X i.castSucc) = -1 from Schubert.demazure_unique R n i _ (-1) (by
      rw [rename_X, show Perm.coxeterGen n i i.castSucc = i.succ from swap_apply_left _ _]; ring),
    map_neg, map_one,
    mul_comm (X i.succ : MvPolynomial (Fin (n + 1)) R)] at h
  rwa [mul_comm]

end Laurent

end DemazureLocalizationSanity

end MvPolynomial

end
