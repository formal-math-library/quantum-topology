import Canon.QHolonomic.QTorusAlgebra
import Canon.QHolonomic.QWeylAlgebra
import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QTorusSanity

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*}

/-- The generators of the q-torus algebra `T_r`: `gen (inl (inl i)) = Q_i`,
`gen (inl (inr i)) = E_i`, `gen (inr (inl i)) = Q_i⁻¹` and `gen (inr (inr i)) = E_i⁻¹`. -/
noncomputable def gen (g : (ι ⊕ ι) ⊕ (ι ⊕ ι)) : QTorusAlgebra R q ι :=
  RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R g)

/-- The algebra is the q-torus algebra `QHolonomic.QTorusAlgebra` at the parameter `(q : R)`, by
the isomorphism matching the generators. -/
theorem nonempty_algEquiv_qHolonomic :
    ∃ φ : QTorusAlgebra R q ι ≃ₐ[R] QHolonomic.QTorusAlgebra R (q : R) ι, ∀ g,
      φ (gen g) =
        RingQuot.mkAlgHom R (QHolonomic.QTorusAlgebra.Rel (q : R) ι) (FreeAlgebra.ι R g) := by
  have h₁ : ∀ ⦃x y⦄, QTorusAlgebra.Rel R q ι x y →
      RingQuot.mkAlgHom R (QHolonomic.QTorusAlgebra.Rel (q : R) ι) x =
        RingQuot.mkAlgHom R (QHolonomic.QTorusAlgebra.Rel (q : R) ι) y := by
    rintro x y (⟨a, b, h, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩)
    · refine RingQuot.mkAlgHom_rel R (.inl ⟨_, _, ?_, rfl, rfl⟩)
      cases h with
      | QQ i j => exact .inr (.inr (.inl ⟨i, j, rfl, rfl⟩))
      | EE i j => exact .inr (.inr (.inr ⟨i, j, rfl, rfl⟩))
      | QE i j h => exact .inr (.inl ⟨i, j, h, rfl, rfl⟩)
      | EQ i => exact .inl ⟨i, rfl, (Algebra.smul_def _ _).symm⟩
    · exact RingQuot.mkAlgHom_rel R (.inr (.inr ⟨g, rfl, rfl⟩))
    · exact RingQuot.mkAlgHom_rel R (.inr (.inl ⟨g, rfl, rfl⟩))
  have h₂ : ∀ ⦃x y⦄, QHolonomic.QTorusAlgebra.Rel (q : R) ι x y →
      RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) x =
        RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) y := by
    rintro x y (⟨a, b, h, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩)
    · refine RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.weyl ?_)
      rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
      · rw [Algebra.smul_def]
        exact .EQ i
      · exact .QE i j h
      · exact .QQ i j
      · exact .EE i j
    · exact RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_right g)
    · exact RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_left g)
  let f : QTorusAlgebra R q ι →ₐ[R] QHolonomic.QTorusAlgebra R (q : R) ι :=
    RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R _, h₁⟩
  let g : QHolonomic.QTorusAlgebra R (q : R) ι →ₐ[R] QTorusAlgebra R q ι :=
    RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R _, h₂⟩
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, fun x => RingQuot.liftAlgHom_mkAlgHom_apply _ _ h₁ _⟩
  · refine RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext fun x => ?_)
    exact (congrArg f (RingQuot.liftAlgHom_mkAlgHom_apply _ _ h₂ x)).trans
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ h₁ x)
  · refine RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext fun x => ?_)
    exact (congrArg g (RingQuot.liftAlgHom_mkAlgHom_apply _ _ h₁ x)).trans
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ h₂ x)

/-- The generators `Q_i⁻¹`, `E_i⁻¹` are two-sided inverses of `Q_i`, `E_i`. -/
theorem gen_mul_gen_inv (g : ι ⊕ ι) :
    (RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inl g)) *
        RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inr g)) = 1) ∧
      RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inr g)) *
        RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inl g)) = 1 := by
  constructor
  · rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_right g), map_one]
  · rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_left g), map_one]

/-- Every generator `Q_i`, `E_i` of `T_r` is invertible. -/
theorem isUnit_gen (g : ι ⊕ ι) : IsUnit (gen (.inl g) : QTorusAlgebra R q ι) :=
  ⟨⟨_, _, (gen_mul_gen_inv g).1, (gen_mul_gen_inv g).2⟩, rfl⟩

/-- The generators `Q_i`, `E_i` of `T_r` are the images of those of the q-Weyl algebra. -/
theorem toQTorus_Q_E (i : ι) :
    QWeylAlgebra.toQTorus (QWeylAlgebra.Q i) = (gen (.inl (.inl i)) : QTorusAlgebra R q ι) ∧
      QWeylAlgebra.toQTorus (QWeylAlgebra.E i) = (gen (.inl (.inr i)) : QTorusAlgebra R q ι) :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (by simp [gen]),
    (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (by simp [gen])⟩

/-- The relations `Q_i Q_j = Q_j Q_i` and `E_i E_j = E_j E_i` hold in `T_r`. -/
theorem gen_comm (i j : ι) :
    (gen (.inl (.inl i)) * gen (.inl (.inl j)) : QTorusAlgebra R q ι) =
        gen (.inl (.inl j)) * gen (.inl (.inl i)) ∧
      (gen (.inl (.inr i)) * gen (.inl (.inr j)) : QTorusAlgebra R q ι) =
        gen (.inl (.inr j)) * gen (.inl (.inr i)) := by
  have h₁ := RingQuot.mkAlgHom_rel R
    (QTorusAlgebra.Rel.weyl (QWeylAlgebra.Rel.QQ (R := R) (q := q) i j))
  have h₂ := RingQuot.mkAlgHom_rel R
    (QTorusAlgebra.Rel.weyl (QWeylAlgebra.Rel.EE (R := R) (q := q) i j))
  exact ⟨by simpa [gen] using h₁, by simpa [gen] using h₂⟩

/-- The relation `E_i Q_i = q Q_i E_i` holds in `T_r`. -/
theorem gen_E_mul_gen_Q (i : ι) :
    (gen (.inl (.inr i)) * gen (.inl (.inl i)) : QTorusAlgebra R q ι) =
      algebraMap R _ (q : R) * (gen (.inl (.inl i)) * gen (.inl (.inr i))) := by
  have h := RingQuot.mkAlgHom_rel R
    (QTorusAlgebra.Rel.weyl (QWeylAlgebra.Rel.EQ (R := R) (q := q) i))
  simpa [gen] using h

/-- The relation `Q_i E_j = E_j Q_i` for `i ≠ j` holds in `T_r`. -/
theorem gen_Q_mul_gen_E {i j : ι} (h : i ≠ j) :
    (gen (.inl (.inl i)) * gen (.inl (.inr j)) : QTorusAlgebra R q ι) =
      gen (.inl (.inr j)) * gen (.inl (.inl i)) := by
  have h := RingQuot.mkAlgHom_rel R
    (QTorusAlgebra.Rel.weyl (QWeylAlgebra.Rel.QE (R := R) (q := q) i j h))
  simpa [gen] using h

variable [DecidableEq ι] (M : Type*) [AddCommGroup M] [Module R M]

/-- The four families of operators: `q^{n_i}`, the shift `n_i ↦ n_i + 1`, and their inverses
`q^{-n_i}` and `n_i ↦ n_i - 1`. -/
theorem ops_apply (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    QTorusAlgebra.ops (q := q) M (.inl (.inl i)) f n = ((q ^ n i : Rˣ) : R) • f n ∧
      QTorusAlgebra.ops (q := q) M (.inl (.inr i)) f n = f (n + Pi.single i 1) ∧
      QTorusAlgebra.ops (q := q) M (.inr (.inl i)) f n = ((q ^ (-n i) : Rˣ) : R) • f n ∧
      QTorusAlgebra.ops (q := q) M (.inr (.inr i)) f n = f (n - Pi.single i 1) := by
  simp [QTorusAlgebra.ops, QWeylAlgebra.ops]

/-- A generator of `T_r` acts by the operator listed for it. -/
theorem act_gen (g : (ι ⊕ ι) ⊕ (ι ⊕ ι)) :
    QTorusAlgebra.act M (gen g : QTorusAlgebra R q ι) = QTorusAlgebra.ops (q := q) M g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

/-- The formula `(Q_i f)(n) = q^{n_i} f(n)`. -/
theorem act_Q_apply (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    QTorusAlgebra.act M (RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι)
      (FreeAlgebra.ι R (.inl (.inl i)))) f n = ((q ^ n i : Rˣ) : R) • f n := by
  rw [show RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inl (.inl i))) =
    gen (.inl (.inl i)) from rfl, act_gen]
  exact (ops_apply M i f n).1

/-- The formula `(E_i f)(n) = f(n_1, …, n_i + 1, …, n_r)`. -/
theorem act_E_apply (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    QTorusAlgebra.act M (RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι)
      (FreeAlgebra.ι R (.inl (.inr i)))) f n = f (n + Pi.single i 1) := by
  rw [show RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q ι) (FreeAlgebra.ι R (.inl (.inr i))) =
    gen (.inl (.inr i)) from rfl, act_gen]
  exact (ops_apply M i f n).2.1

/-- The inverses act by `(Q_i⁻¹ f)(n) = q^{-n_i} f(n)` and
`(E_i⁻¹ f)(n) = f(n_1, …, n_i - 1, …, n_r)`. -/
theorem act_inv_apply (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    QTorusAlgebra.act M (gen (.inr (.inl i)) : QTorusAlgebra R q ι) f n =
        ((q ^ (-n i) : Rˣ) : R) • f n ∧
      QTorusAlgebra.act M (gen (.inr (.inr i)) : QTorusAlgebra R q ι) f n =
        f (n - Pi.single i 1) := by
  rw [act_gen, act_gen]
  exact ⟨(ops_apply M i f n).2.2.1, (ops_apply M i f n).2.2.2⟩

/-- The q-Weyl algebra acts on functions on `ℤ^r` through `T_r`, by the same formulas
`(Q_i f)(n) = q^{n_i} f(n)` and `(E_i f)(n) = f(n_1, …, n_i + 1, …, n_r)`. -/
theorem actInt_Q_E_apply (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    QWeylAlgebra.actInt (q := q) M (QWeylAlgebra.Q i) f n = ((q ^ n i : Rˣ) : R) • f n ∧
      QWeylAlgebra.actInt (q := q) M (QWeylAlgebra.E i) f n = f (n + Pi.single i 1) := by
  constructor
  · rw [QWeylAlgebra.actInt, AlgHom.comp_apply, (toQTorus_Q_E i).1]
    exact act_Q_apply M i f n
  · rw [QWeylAlgebra.actInt, AlgHom.comp_apply, (toQTorus_Q_E i).2]
    exact act_E_apply M i f n

/-- Restricting a function on `ℤ^r` to `ℕ^r` carries the action of the q-Weyl algebra through
`T_r` to its action on functions on `ℕ^r`. -/
theorem actInt_restrict (x : QWeylAlgebra R q ι) (f : (ι → ℤ) → M) :
    (fun n : ι → ℕ ↦ QWeylAlgebra.actInt M x f fun j ↦ (n j : ℤ)) =
      QWeylAlgebra.actNat M x fun m ↦ f fun j ↦ (m j : ℤ) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction a using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    funext n
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    funext n
    rcases g with i | i
    · have h := (actInt_Q_E_apply (q := q) M i f fun j ↦ (n j : ℤ)).1
      rw [QWeylAlgebra.Q] at h
      rw [h]
      simp [QWeylAlgebra.actOn, QWeylAlgebra.ops]
    · have h := (actInt_Q_E_apply (q := q) M i f fun j ↦ (n j : ℤ)).2
      rw [QWeylAlgebra.E] at h
      rw [h]
      simp only [QWeylAlgebra.actOn, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
        QWeylAlgebra.ops, LinearMap.funLeft_apply]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
  | add a b ha hb =>
    funext n
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [← ha, ← hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    rw [← hb, ← ha]

/-- The action of `T_r` does not make sense for functions on `ℕ^r`: no action of `T_r` on them
restricts to the action of the q-Weyl algebra, because the shift `E_i` kills a nonzero function
(one supported where `n_i = 0`). -/
theorem not_exists_act_nat [Nontrivial M] (i : ι) :
    ¬ ∃ ρ : QTorusAlgebra R q ι →ₐ[R] Module.End R ((ι → ℕ) → M),
      ρ.comp QWeylAlgebra.toQTorus = QWeylAlgebra.actNat M := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hE : ρ (gen (.inl (.inr i))) = QWeylAlgebra.actNat (q := q) M (QWeylAlgebra.E i) := by
    rw [← hρ, AlgHom.comp_apply, (toQTorus_Q_E i).2]
  have h1 : ρ (gen (.inr (.inr i))) * ρ (gen (.inl (.inr i))) = 1 := by
    rw [← map_mul]
    exact (congrArg ρ (gen_mul_gen_inv (.inr i)).2).trans (map_one ρ)
  have h0 : QWeylAlgebra.actNat (q := q) M (QWeylAlgebra.E i)
      (fun n : ι → ℕ ↦ if n i = 0 then m else 0) = 0 := by
    funext n
    simp [QWeylAlgebra.actOn, QWeylAlgebra.ops, QWeylAlgebra.E]
  have h2 := LinearMap.congr_fun h1 (fun n : ι → ℕ ↦ if n i = 0 then m else 0)
  rw [Module.End.mul_apply, hE, h0, map_zero, Module.End.one_apply] at h2
  exact hm (by simpa using (congrFun h2 0).symm)

/-- `T_r` is not commutative: when `q ≠ 1`, the generators `E_i` and `Q_i` do not commute. -/
theorem gen_E_mul_gen_Q_ne (hq : (q : R) ≠ 1) (i : ι) :
    (gen (.inl (.inr i)) * gen (.inl (.inl i)) : QTorusAlgebra R q ι) ≠
      gen (.inl (.inl i)) * gen (.inl (.inr i)) := by
  intro h
  have h' := congrFun (LinearMap.congr_fun (congrArg (QTorusAlgebra.act R) h)
    (fun _ ↦ (1 : R))) 0
  simp only [map_mul, act_gen, Module.End.mul_apply] at h'
  rw [(ops_apply R i _ _).2.1, (ops_apply R i _ _).1, (ops_apply R i _ _).1,
    (ops_apply R i _ _).2.1] at h'
  simp at h'
  exact hq (by rw [h', Units.val_one])

/-- The variable `q` of the Laurent polynomial ring `ℤ[q, q⁻¹]`, as a unit. -/
noncomputable def laurentQ : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero,
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero⟩

/-- Over the Laurent polynomial ring `ℤ[q, q⁻¹]` with `r` variables, `Q_i` multiplies a function
on `ℤ^r` at the point `n` by the monomial `q^{n_i}`, and `E_i` shifts the `i`-th argument. -/
theorem laurent_act_apply (r : ℕ) (i : Fin r) (f : (Fin r → ℤ) → LaurentPolynomial ℤ)
    (n : Fin r → ℤ) :
    QTorusAlgebra.act (q := laurentQ) (LaurentPolynomial ℤ) (gen (.inl (.inl i))) f n =
        LaurentPolynomial.T (n i) * f n ∧
      QTorusAlgebra.act (q := laurentQ) (LaurentPolynomial ℤ) (gen (.inl (.inr i))) f n =
        f (n + Pi.single i 1) := by
  have hT : ∀ k : ℤ, ((laurentQ ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      simp [laurentQ]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      simp [laurentQ]
  rw [act_gen, act_gen, (ops_apply _ i f n).1, (ops_apply _ i f n).2.1, hT]
  exact ⟨rfl, rfl⟩

/-- Computed values: for `q = 2` over `ℚ`, in one variable, the operators of `Q` and `Q⁻¹` send
the constant function `1` on `ℤ` to `n ↦ 2 ^ n` and `n ↦ 2 ^ (-n)`, with the values `8` and
`1 / 8` at `n = 3`. -/
theorem ops_two_const_one_apply_three :
    QTorusAlgebra.ops (q := Units.mk0 (2 : ℚ) two_ne_zero) (ι := Unit) ℚ (.inl (.inl ()))
        (fun _ => 1) (fun _ => 3) = 8 ∧
      QTorusAlgebra.ops (q := Units.mk0 (2 : ℚ) two_ne_zero) (ι := Unit) ℚ (.inr (.inl ()))
        (fun _ => 1) (fun _ => 3) = 1 / 8 := by
  have h := ops_apply (q := Units.mk0 (2 : ℚ) two_ne_zero) ℚ () (fun _ => 1) (fun _ => 3)
  rw [h.1, h.2.2.1]
  norm_num [zpow_neg]

/-- Computed values of the action: for `q = 2` over `ℚ`, in one variable, `Q` sends the constant
function `1` on `ℤ` to `n ↦ 2 ^ n`, with the values `8` at `n = 3` and `1 / 2` at `n = -1`. -/
theorem act_Q_two_const_one_apply :
    QTorusAlgebra.act ℚ (RingQuot.mkAlgHom ℚ
        (QTorusAlgebra.Rel ℚ (Units.mk0 (2 : ℚ) two_ne_zero) Unit)
        (FreeAlgebra.ι ℚ (.inl (.inl ())))) (fun _ => 1) (fun _ => 3) = 8 ∧
      QTorusAlgebra.act ℚ (RingQuot.mkAlgHom ℚ
        (QTorusAlgebra.Rel ℚ (Units.mk0 (2 : ℚ) two_ne_zero) Unit)
        (FreeAlgebra.ι ℚ (.inl (.inl ())))) (fun _ => 1) (fun _ => -1) = 1 / 2 := by
  rw [act_Q_apply, act_Q_apply]
  norm_num [zpow_neg]

end QTorusSanity

namespace QWeylSanity

open QWeylAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*}

/-! ### The relations `(Rel_q)` in the q-Weyl algebra -/

/-- The relation `Q_i Q_j = Q_j Q_i`. -/
theorem Q_mul_Q (i j : ι) : (Q i * Q j : QWeylAlgebra R q ι) = Q j * Q i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (Rel.QQ i j))).trans (map_mul _ _ _)

/-- The relation `E_i E_j = E_j E_i`. -/
theorem E_mul_E (i j : ι) : (E i * E j : QWeylAlgebra R q ι) = E j * E i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (Rel.EE i j))).trans (map_mul _ _ _)

/-- The relation `Q_i E_j = E_j Q_i` for `i ≠ j`. -/
theorem Q_mul_E {i j : ι} (h : i ≠ j) : (Q i * E j : QWeylAlgebra R q ι) = E j * Q i :=
  ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (Rel.QE i j h))).trans (map_mul _ _ _)

/-- The relation `E_i Q_i = q Q_i E_i`. -/
theorem E_mul_Q (i : ι) :
    (E i * Q i : QWeylAlgebra R q ι) = algebraMap R _ (q : R) * (Q i * E i) := by
  refine ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (Rel.EQ i))).trans ?_
  rw [map_mul, map_mul, AlgHom.commutes]
  rfl

/-- The presentation: for elements `a i`, `b i` of an algebra `B` satisfying `(Rel_q)` there is
exactly one algebra map from the q-Weyl algebra to `B` with `Q_i ↦ a i` and `E_i ↦ b i`. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (a b : ι → B)
    (haa : ∀ i j, a i * a j = a j * a i) (hbb : ∀ i j, b i * b j = b j * b i)
    (hab : ∀ i j, i ≠ j → a i * b j = b j * a i)
    (hba : ∀ i, b i * a i = algebraMap R B q * (a i * b i)) :
    ∃! φ : QWeylAlgebra R q ι →ₐ[R] B, (∀ i, φ (Q i) = a i) ∧ ∀ i, φ (E i) = b i := by
  have key : ∀ ⦃x y⦄, Rel R q ι x y →
      FreeAlgebra.lift R (Sum.elim a b) x = FreeAlgebra.lift R (Sum.elim a b) y := by
    intro x y h
    induction h with
    | QQ i j => simpa using haa i j
    | EE i j => simpa using hbb i j
    | QE i j h => simpa using hab i j h
    | EQ i => simpa using hba i
  have h1 : ∀ i, RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim a b), key⟩ (Q i) = a i :=
    fun i => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
  have h2 : ∀ i, RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim a b), key⟩ (E i) = b i :=
    fun i => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
  refine ⟨_, ⟨h1, h2⟩, fun ψ hψ =>
    RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))⟩
  rcases g with i | i
  · exact (hψ.1 i).trans (h1 i).symm
  · exact (hψ.2 i).trans (h2 i).symm

/-! ### The operators on discrete functions -/

section Operators

variable [DecidableEq ι] (M : Type*) [AddCommGroup M] [Module R M]

/-- The operators attached to the generators, for a character `χ` of an additive monoid `Z`:
the left generator `i` multiplies a function at `n` by `χ (n i)`, the right generator `i` raises
the `i`-th argument by one. -/
theorem ops_apply {Z : Type*} [AddCommMonoid Z] [One Z] (χ : Multiplicative Z →* Rˣ) (i : ι)
    (f : (ι → Z) → M) (n : ι → Z) :
    ops M χ (.inl i) f n = ((χ (Multiplicative.ofAdd (n i)) : Rˣ) : R) • f n ∧
      ops M χ (.inr i) f n = f (n + Pi.single i 1) :=
  ⟨rfl, rfl⟩

/-- A generator of the q-Weyl algebra acts by the operator attached to it. -/
theorem actOn_gen {Z : Type*} [AddCommMonoid Z] [One Z] (χ : Multiplicative Z →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (i : ι) :
    actOn M χ hχ (Q i) = ops M χ (.inl i) ∧ actOn M χ hχ (E i) = ops M χ (.inr i) :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..),
    (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)⟩

/-- The formula `(Q_i f)(n) = q^{n_i} f(n)` for functions on `ℕ^r`. -/
theorem actNat_Q_apply (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    actNat (q := q) M (Q i) f n = ((q ^ n i : Rˣ) : R) • f n := by
  rw [actNat, (actOn_gen M _ _ i).1]
  rfl

/-- The formula `(E_i f)(n) = f(n_1, …, n_i + 1, …, n_r)` for functions on `ℕ^r`. -/
theorem actNat_E_apply (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    actNat (q := q) M (E i) f n = f (n + Pi.single i 1) := by
  rw [actNat, (actOn_gen M _ _ i).2]
  rfl

/-- The two sides of `E_i Q_i = q Q_i E_i` on a function: both send `f` to
`n ↦ q^{n_i + 1} f(n_1, …, n_i + 1, …, n_r)`. -/
theorem actNat_E_mul_Q_apply (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    actNat (q := q) M (E i * Q i) f n = ((q ^ (n i + 1) : Rˣ) : R) • f (n + Pi.single i 1) := by
  rw [map_mul, Module.End.mul_apply, actNat_E_apply, actNat_Q_apply]
  simp

/-- The source's case: over the Laurent polynomial ring `ℤ[q, q⁻¹]`, with `r` variables, `Q_i`
multiplies a function `ℕ^r → ℤ[q, q⁻¹]` at the point `n` by the monomial `q^{n_i}`, and `E_i`
raises the `i`-th argument by one. -/
theorem laurent_actNat_apply (r : ℕ) (i : Fin r) (f : (Fin r → ℕ) → LaurentPolynomial ℤ)
    (n : Fin r → ℕ) :
    actNat (q := QTorusSanity.laurentQ) (LaurentPolynomial ℤ) (Q i) f n =
        LaurentPolynomial.T (n i) * f n ∧
      actNat (q := QTorusSanity.laurentQ) (LaurentPolynomial ℤ) (E i) f n =
        f (n + Pi.single i 1) := by
  refine ⟨?_, actNat_E_apply _ i f n⟩
  rw [actNat_Q_apply, Units.val_pow_eq_pow_val, smul_eq_mul]
  simp [QTorusSanity.laurentQ]

/-- Computed values: for `q = 2` over `ℚ`, in one variable, `Q` sends the constant function `1`
on `ℕ` to `n ↦ 2 ^ n`, with the values `8` at `n = 3` and `1` at `n = 0`. -/
theorem actNat_Q_two_const_one_apply :
    actNat (q := Units.mk0 (2 : ℚ) two_ne_zero) (ι := Unit) ℚ (Q ()) (fun _ => 1) (fun _ => 3) =
        8 ∧
      actNat (q := Units.mk0 (2 : ℚ) two_ne_zero) (ι := Unit) ℚ (Q ()) (fun _ => 1)
        (fun _ => 0) = 1 := by
  rw [actNat_Q_apply, actNat_Q_apply]
  norm_num

/-- The q-Weyl algebra is not commutative: for `q ≠ 1` the generators `E_i` and `Q_i` do not
commute, as their actions on the constant function `1` differ at `n = 0`. -/
theorem E_mul_Q_ne (hq : (q : R) ≠ 1) (i : ι) :
    (E i * Q i : QWeylAlgebra R q ι) ≠ Q i * E i := by
  intro h
  have h' := congrFun (LinearMap.congr_fun (congrArg (actNat (q := q) R) h)
    (fun _ ↦ (1 : R))) 0
  rw [actNat_E_mul_Q_apply, map_mul, Module.End.mul_apply, actNat_Q_apply, actNat_E_apply] at h'
  simp at h'
  exact hq (by rw [h', Units.val_one])

/-- The generators `Q_i` and `E_i` are not zero when the ring of scalars is not. -/
theorem Q_ne_zero_and_E_ne_zero [Nontrivial R] (i : ι) :
    (Q i : QWeylAlgebra R q ι) ≠ 0 ∧ (E i : QWeylAlgebra R q ι) ≠ 0 := by
  constructor <;> intro h
  · have h' := congrFun (LinearMap.congr_fun (congrArg (actNat (q := q) R) h)
      (fun _ ↦ (1 : R))) 0
    rw [actNat_Q_apply] at h'
    simp at h'
  · have h' := congrFun (LinearMap.congr_fun (congrArg (actNat (q := q) R) h)
      (fun _ ↦ (1 : R))) 0
    rw [actNat_E_apply] at h'
    simp at h'

/-- The shift `E_i` kills a nonzero function on `ℕ^r`, the function that is `m ≠ 0` where
`n_i = 0` and zero elsewhere; so `E_i` does not act invertibly. -/
theorem actNat_E_apply_eq_zero (i : ι) (m : M) :
    actNat (q := q) M (E i) (fun n : ι → ℕ ↦ if n i = 0 then m else 0) = 0 := by
  funext n
  rw [actNat_E_apply]
  simp

end Operators

/-! ### Faithfulness of the action in one variable -/

section Faithful

/-- Moving `E_i` past a power of `Q_i`: `E_i Q_i^a = q^a Q_i^a E_i`. -/
theorem E_mul_pow_Q (i : ι) (a : ℕ) :
    (E i * Q i ^ a : QWeylAlgebra R q ι) = ((q : R) ^ a) • (Q i ^ a * E i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, E_mul_Q,
      ← Algebra.smul_def, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

/-- In one variable the ordered monomials `Q^a E^b` span the q-Weyl algebra, over every
commutative ring and for every unit `q`. -/
theorem span_monomial_eq_top [Unique ι] :
    Submodule.span R (Set.range fun x : ℕ × ℕ =>
      (Q default ^ x.1 * E default ^ x.2 : QWeylAlgebra R q ι)) = ⊤ := by
  set S := Submodule.span R (Set.range fun x : ℕ × ℕ =>
    (Q default ^ x.1 * E default ^ x.2 : QWeylAlgebra R q ι)) with hS
  have hQ : ∀ s ∈ S, Q default * s ∈ S := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact Submodule.subset_span ⟨(a + 1, b), by simp only [pow_succ', mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  have hE : ∀ s ∈ S, E default * s ∈ S := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      rw [← mul_assoc, E_mul_pow_Q, smul_mul_assoc, mul_assoc, ← pow_succ']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b + 1), rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  have hmul : ∀ y : FreeAlgebra R (ι ⊕ ι), ∀ s ∈ S,
      RingQuot.mkAlgHom R (Rel R q ι) y * s ∈ S := by
    intro y
    refine FreeAlgebra.induction R _ ?_ ?_ ?_ ?_ y
    · intro r s hs
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hs
    · rintro (i | i) s hs
      · rw [Subsingleton.elim i default]; exact hQ s hs
      · rw [Subsingleton.elim i default]; exact hE s hs
    · intro x y hx hy s hs
      rw [map_mul, mul_assoc]
      exact hx _ (hy s hs)
    · intro x y hx hy s hs
      rw [map_add, add_mul]
      exact add_mem (hx s hs) (hy s hs)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R q ι) x
  have h1 : (1 : QWeylAlgebra R q ι) ∈ S := Submodule.subset_span ⟨(0, 0), by simp⟩
  simpa using hmul y 1 h1

variable [DecidableEq ι] (M : Type*) [AddCommGroup M] [Module R M]

/-- The ordered monomial `Q_i^a E_i^b` sends `f` to `n ↦ q^{a n_i} f(n_1, …, n_i + b, …, n_r)`. -/
theorem actNat_monomial_apply (i : ι) (a b : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    actNat (q := q) M (Q i ^ a * E i ^ b) f n =
      ((q ^ (a * n i) : Rˣ) : R) • f (n + Pi.single i b) := by
  have hE : ∀ (b : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ),
      actNat (q := q) M (E i ^ b) f n = f (n + Pi.single i b) := by
    intro b
    induction b with
    | zero => intro f n; simp
    | succ b ih =>
      intro f n
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, actNat_E_apply, add_assoc,
        ← Pi.single_add]
  have hQ : ∀ (a : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ),
      actNat (q := q) M (Q i ^ a) f n = ((q ^ (a * n i) : Rˣ) : R) • f n := by
    intro a
    induction a with
    | zero => intro f n; simp
    | succ a ih =>
      intro f n
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, actNat_Q_apply, smul_smul,
        ← Units.val_mul, ← pow_add, add_mul, one_mul]
  rw [map_mul, Module.End.mul_apply, hQ, hE]

/-- Faithfulness in one variable, the last sentence of the source: over an integral domain and
for `q` of infinite order, the algebra map from the q-Weyl algebra to the endomorphisms of the
functions `ℕ → R` is injective, so the algebra is the algebra of operators generated by `Q` and
`E`. An element `∑ c_{a,b} Q^a E^b` acting as zero has, for each `b`, the polynomial
`∑_a c_{a,b} x^a` vanishing at all the powers of `q`. -/
theorem actNat_injective [Unique ι] [IsDomain R] (hq : ¬ IsOfFinOrder q) :
    Function.Injective (actNat (q := q) (ι := ι) R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x ∈ Submodule.span R (Set.range fun y : ℕ × ℕ =>
      (Q default ^ y.1 * E default ^ y.2 : QWeylAlgebra R q ι)) := by
    rw [span_monomial_eq_top]; trivial
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx'
  suffices h : c = 0 by rw [h]; simp
  ext ⟨a₀, b₀⟩
  let P : Polynomial R :=
    ∑ y ∈ c.support, if y.2 = b₀ then Polynomial.C (c y) * Polynomial.X ^ y.1 else 0
  have hP : ∀ k : ℕ, P.eval ((q : R) ^ k) = 0 := by
    intro k
    have h := congrFun (LinearMap.congr_fun hx (Pi.single (fun _ => k + b₀) 1)) (fun _ => k)
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, actNat_monomial_apply, LinearMap.zero_apply,
      Pi.zero_apply] at h
    rw [← h]
    simp only [P, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ((fun _ : ι => k) + Pi.single default y.2 : ι → ℕ) = fun _ => k + y.2 := by
      funext u
      rw [Subsingleton.elim u default, Pi.add_apply, Pi.single_eq_same]
    rw [h1]
    by_cases hy : y.2 = b₀
    · rw [if_pos hy, hy, Pi.single_eq_same, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Units.val_pow_eq_pow_val, smul_eq_mul,
        smul_eq_mul, mul_one, ← pow_mul, mul_comm k]
    · have h2 : (fun _ : ι => k + y.2) ≠ fun _ => k + b₀ := fun h2 =>
        hy (Nat.add_left_cancel (congrFun h2 default))
      rw [if_neg hy, Pi.single_eq_of_ne h2, smul_zero, smul_zero, Polynomial.eval_zero]
  have hinj : Function.Injective fun k : ℕ => (q : R) ^ k := by
    intro k l hkl
    have : q ^ k = q ^ l := Units.ext (by simpa using hkl)
    exact (injective_pow_iff_not_isOfFinOrder.2 hq) this
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    (Set.infinite_of_injective_forall_mem hinj fun k => hP k)
  have hc : P.coeff a₀ = c (a₀, b₀) := by
    simp only [P, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (a₀, b₀)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      by_cases hb : b = b₀
      · have ha : a ≠ a₀ := fun ha => hab (by rw [ha, hb])
        simp [hb, Polynomial.coeff_X_pow, ha.symm]
      · simp [hb]
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  rw [← hc, hP0]
  simp

/-- In one variable the image of the action is the algebra of operators generated by the
operators of `Q` and `E`; with `actNat_injective` this identifies the q-Weyl algebra with that
algebra of operators, as the source says. -/
theorem range_actNat_eq_adjoin [Unique ι] :
    (actNat (q := q) (ι := ι) M).range =
      Algebra.adjoin R {actNat (q := q) (ι := ι) M (Q default), actNat (q := q) M (E default)} := by
  have hQ : actNat (q := q) M (Q default) ∈
      Algebra.adjoin R {actNat (q := q) (ι := ι) M (Q default), actNat (q := q) M (E default)} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hE : actNat (q := q) M (E default) ∈
      Algebra.adjoin R {actNat (q := q) (ι := ι) M (Q default), actNat (q := q) M (E default)} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ x : QWeylAlgebra R q ι, actNat (q := q) M x ∈
      Algebra.adjoin R {actNat (q := q) (ι := ι) M (Q default), actNat (q := q) M (E default)} := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range fun y : ℕ × ℕ =>
        (Q default ^ y.1 * E default ^ y.2 : QWeylAlgebra R q ι)) := by
      rw [span_monomial_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      change actNat (q := q) M (Q default ^ a * E default ^ b) ∈ _
      rw [map_mul, map_pow, map_pow]
      exact mul_mem (pow_mem hQ a) (pow_mem hE b)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    exact key x
  · intro y hy
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact ⟨Q default, rfl⟩
    · rw [Set.mem_singleton_iff.1 hy]
      exact ⟨E default, rfl⟩

/-- The source's case: over `ℤ[q, q⁻¹]`, with `q` the variable, the q-Weyl algebra in one
variable acts faithfully on the functions `ℕ → ℤ[q, q⁻¹]`. -/
theorem laurent_actNat_injective (q : (LaurentPolynomial ℤ)ˣ)
    (hq : (q : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    Function.Injective fun x : QWeylAlgebra (LaurentPolynomial ℤ) q Unit =>
      actNat (LaurentPolynomial ℤ) x := by
  refine actNat_injective fun h => ?_
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, Units.val_one, hq, LaurentPolynomial.T_pow] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h3
  have h4 : (n : ℤ) * 1 = 0 := WithBot.coe_injective h3
  omega

/-- The hypothesis on `q` cannot be dropped: when `q ^ N = 1` with `N > 0` the operator of
`Q_i ^ N` is the identity, so the nonzero element `Q_i ^ N - 1` acts as zero. Over an integral
domain the action in one variable is therefore faithful exactly when `q` is not a root of
unity. -/
theorem exists_ne_zero_actNat_eq_zero [Nontrivial R] (i : ι) (hq : IsOfFinOrder q) :
    ∃ x : QWeylAlgebra R q ι, x ≠ 0 ∧ actNat R x = 0 := by
  obtain ⟨N, hN, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hq
  refine ⟨Q i ^ N - 1, fun h0 => ?_, ?_⟩
  · obtain ⟨φ, ⟨hφQ, -⟩, -⟩ := existsUnique_algHom (R := R) (q := q) (ι := ι) (B := R)
      (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp) (by simp)
    have h2 := congrArg φ h0
    rw [map_sub, map_pow, hφQ, map_one, map_zero, zero_pow hN.ne', zero_sub, neg_eq_zero] at h2
    exact one_ne_zero h2
  · ext f n
    have h2 := actNat_monomial_apply (q := q) R i N 0 f n
    rw [pow_zero, mul_one, Pi.single_zero, add_zero, pow_mul, h1, one_pow, Units.val_one,
      one_smul] at h2
    rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, h2]
    simp

end Faithful

end QWeylSanity

namespace HomologicalDimensionSanity

open QWeylAlgebra Polynomial

variable {K : Type*} [Field K] {p : Kˣ} {ι : Type*}

/-! ### The filtration by total degree -/

/-- The step `F_0` is the line of the constants. -/
theorem degFiltration_zero : degFiltration (p := p) (ι := ι) 0 = 1 :=
  pow_zero _

/-- The constant `1` lies in every step. -/
theorem one_mem_degFiltration (m : ℕ) : (1 : QWeylAlgebra K p ι) ∈ degFiltration m := by
  have h : (1 : QWeylAlgebra K p ι) ∈
      (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) : Submodule K (QWeylAlgebra K p ι)) :=
    Submodule.mem_sup_left (Submodule.one_le.1 le_rfl)
  have h' := Submodule.pow_mem_pow _ h m
  rw [one_pow] at h'
  exact h'

/-- The steps increase with `m`. -/
theorem degFiltration_mono {m n : ℕ} (h : m ≤ n) :
    degFiltration (p := p) (ι := ι) m ≤ degFiltration n :=
  pow_le_pow_right' le_sup_left h

/-- A product of at most `m` generators lies in `F_m`. -/
theorem prod_mem_degFiltration (l : List (ι ⊕ ι)) {m : ℕ} (h : l.length ≤ m) :
    ((l.map (Sum.elim Q E)).prod : QWeylAlgebra K p ι) ∈ degFiltration m := by
  refine degFiltration_mono h ?_
  clear h
  induction l with
  | nil => exact one_mem_degFiltration 0
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, degFiltration, pow_succ']
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.subset_span ?_)) ih
    rcases g with i | i
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

/-- The step `F_m` is spanned by the products of at most `m` of the generators `Q_i`, `E_i`: the
noncommutative polynomials of total degree at most `m`. -/
theorem degFiltration_eq_span (m : ℕ) :
    degFiltration (p := p) (ι := ι) m = Submodule.span K
      {x | ∃ l : List (ι ⊕ ι), l.length ≤ m ∧ x = (l.map (Sum.elim Q E)).prod} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction m with
    | zero =>
      rw [degFiltration_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
    | succ m ih =>
      have hS : (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) :
          Submodule K (QWeylAlgebra K p ι)) =
          Submodule.span K ({1} ∪ (Set.range Q ∪ Set.range E)) := by
        simp only [Submodule.span_union, Submodule.one_eq_span]
      unfold degFiltration at ih ⊢
      rw [pow_succ]
      refine (mul_le_mul' ih hS.le).trans ?_
      rw [Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨l, hl, rfl⟩, y, hy, rfl⟩
      rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨l, hl.trans (Nat.le_succ m), mul_one _⟩
      · exact ⟨l ++ [Sum.inl i], by simpa using hl, by simp⟩
      · exact ⟨l ++ [Sum.inr i], by simpa using hl, by simp⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact prod_mem_degFiltration l hl

/-! ### One variable: ordered monomials -/

/-- In one variable `E Q^a = p^a Q^a E`. -/
theorem E_mul_Q_pow (a : ℕ) :
    (E 0 * Q 0 ^ a : QWeylAlgebra K p (Fin 1)) = ((p : K) ^ a) • (Q 0 ^ a * E 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, QWeylSanity.E_mul_Q,
      ← Algebra.smul_def, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

/-- In one variable every product of `n` generators is a scalar multiple of an ordered monomial
`Q^a E^b` with `a + b = n`. -/
theorem exists_prod_eq_smul_monomial (l : List (Fin 1 ⊕ Fin 1)) :
    ∃ (c : K) (a b : ℕ), a + b = l.length ∧
      ((l.map (Sum.elim Q E)).prod : QWeylAlgebra K p (Fin 1)) = c • (Q 0 ^ a * E 0 ^ b) := by
  induction l with
  | nil => exact ⟨1, 0, 0, rfl, by simp⟩
  | cons g l ih =>
    obtain ⟨c, a, b, hab, h⟩ := ih
    rcases g with i | i
    · refine ⟨c, a + 1, b, by rw [List.length_cons, ← hab]; omega, ?_⟩
      rw [List.map_cons, List.prod_cons, h, Sum.elim_inl, Subsingleton.elim i 0, mul_smul_comm,
        ← mul_assoc, ← pow_succ']
    · refine ⟨c * (p : K) ^ a, a, b + 1, by rw [List.length_cons, ← hab]; omega, ?_⟩
      rw [List.map_cons, List.prod_cons, h, Sum.elim_inr, Subsingleton.elim i 0, mul_smul_comm,
        ← mul_assoc, E_mul_Q_pow, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']

/-- In one variable `F_m` is spanned by the ordered monomials `Q^a E^b` with `a + b ≤ m`. -/
theorem degFiltration_eq_span_monomial (m : ℕ) :
    degFiltration (p := p) (ι := Fin 1) m = Submodule.span K
      ((fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1))) ''
        {x | x.1 + x.2 ≤ m}) := by
  rw [degFiltration_eq_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨c, a, b, hab, h⟩ := exists_prod_eq_smul_monomial (p := p) l
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), by simpa [hab] using hl, rfl⟩)
  · rintro _ ⟨⟨a, b⟩, hx, rfl⟩
    exact ⟨List.replicate a (Sum.inl 0) ++ List.replicate b (Sum.inr 0), by simpa using hx,
      by simp⟩

/-- The algebra map out of the q-Weyl algebra in one variable with `Q ↦ a` and `E ↦ b`, for
elements with `b a = p a b`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra K B] (a b : B)
    (h : b * a = algebraMap K B p * (a * b)) : QWeylAlgebra K p (Fin 1) →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim (fun _ => a) (fun _ => b)), fun _ _ r => by
    induction r with
    | QQ i j => simp
    | EE i j => simp
    | QE i j hij => exact absurd (Subsingleton.elim i j) hij
    | EQ i => simpa using h⟩

/-- The map `lift a b h` sends the ordered monomial `Q^x E^y` to `a^x b^y`. -/
theorem lift_monomial {B : Type*} [Ring B] [Algebra K B] (a b : B)
    (h : b * a = algebraMap K B p * (a * b)) (x y : ℕ) :
    lift a b h (Q 0 ^ x * E 0 ^ y) = a ^ x * b ^ y := by
  simp [lift, Q, E]

/-! ### Three modules of the q-Weyl algebra in one variable -/

/-- The operator `e_{a,b} ↦ e_{a+1,b}` on the space with basis `e_{a,b}`: multiplication by `Q`
on the left in the basis `Q^a E^b`. -/
noncomputable def regQ : Module.End K ((ℕ × ℕ) →₀ K) :=
  Finsupp.linearCombination K fun x => Finsupp.single (x.1 + 1, x.2) 1

/-- The operator `e_{a,b} ↦ p^a e_{a,b+1}`: multiplication by `E` on the left in the basis
`Q^a E^b`. -/
noncomputable def regE (p : Kˣ) : Module.End K ((ℕ × ℕ) →₀ K) :=
  Finsupp.linearCombination K fun x => ((p : K) ^ x.1) • Finsupp.single (x.1, x.2 + 1) 1

/-- The two operators on the space with basis `e_{a,b}` satisfy the relation `E Q = p Q E`. -/
theorem regE_mul_regQ (p : Kˣ) :
    regE p * regQ = algebraMap K (Module.End K ((ℕ × ℕ) →₀ K)) p * (regQ * regE p) := by
  refine Finsupp.lhom_ext fun x c => ?_
  simp [regQ, regE, Finsupp.smul_single, pow_succ, mul_comm, mul_left_comm]

/-- The operator of the monomial `Q^a E^b` sends the basis vector `e_{0,0}` to `e_{a,b}`. -/
theorem regQ_pow_mul_regE_pow_apply (p : Kˣ) (a b : ℕ) :
    (regQ ^ a * regE p ^ b : Module.End K ((ℕ × ℕ) →₀ K)) (Finsupp.single (0, 0) 1) =
      Finsupp.single (a, b) (1 : K) := by
  have hE : ∀ b, (regE p ^ b : Module.End K ((ℕ × ℕ) →₀ K)) (Finsupp.single (0, 0) 1) =
      Finsupp.single (0, b) (1 : K) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [regE]
  have hQ : ∀ a b, (regQ ^ a : Module.End K ((ℕ × ℕ) →₀ K)) (Finsupp.single (0, b) 1) =
      Finsupp.single (a, b) (1 : K) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [regQ]
  rw [Module.End.mul_apply, hE, hQ]

/-- The ordered monomials `Q^a E^b` are linearly independent in the q-Weyl algebra in one
variable, for every unit `p`. -/
theorem linearIndependent_monomial :
    LinearIndependent K fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1)) := by
  refine LinearIndependent.of_comp ((LinearMap.applyₗ (Finsupp.single (0, 0) (1 : K))).comp
    (lift regQ (regE p) (regE_mul_regQ p)).toLinearMap) ?_
  have h : ((LinearMap.applyₗ (Finsupp.single (0, 0) (1 : K))).comp
      (lift regQ (regE p) (regE_mul_regQ p)).toLinearMap ∘
      fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1))) =
      fun x => Finsupp.single x 1 := by
    funext x
    simp only [Function.comp_apply, LinearMap.coe_comp, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, lift_monomial]
    exact regQ_pow_mul_regE_pow_apply p x.1 x.2
  rw [h]
  exact Finsupp.linearIndependent_single_one K (ℕ × ℕ)

/-- The operator `e_a ↦ e_{a+1}`: multiplication by `Q` on the module `A_1 / A_1 (E - 1)` in the
basis `Q^a`. -/
noncomputable def shiftQ : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a => Finsupp.single (a + 1) 1

/-- The operator `e_a ↦ p^a e_a`: multiplication by `E` on the module `A_1 / A_1 (E - 1)` in the
basis `Q^a`. -/
noncomputable def scaleE (p : Kˣ) : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a => ((p : K) ^ a) • Finsupp.single a 1

/-- The two operators on the space with basis `e_a` satisfy the relation `E Q = p Q E`. -/
theorem scaleE_mul_shiftQ (p : Kˣ) :
    scaleE p * shiftQ = algebraMap K (Module.End K (ℕ →₀ K)) p * (shiftQ * scaleE p) := by
  refine Finsupp.lhom_ext fun x c => ?_
  simp [shiftQ, scaleE, Finsupp.smul_single, pow_succ, mul_comm, mul_left_comm]

/-- The operator of `Q^a` sends the basis vector `e_0` to `e_a`. -/
theorem shiftQ_pow_apply (a : ℕ) :
    (shiftQ ^ a : Module.End K (ℕ →₀ K)) (Finsupp.single 0 1) = Finsupp.single a (1 : K) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [shiftQ]

/-- The operator of `E` fixes the basis vector `e_0`: the relation `E f = f` of a constant
function. -/
theorem scaleE_apply_single_zero (p : Kˣ) :
    scaleE p (Finsupp.single 0 1) = Finsupp.single 0 (1 : K) := by
  simp [scaleE]

/-- The character of the q-Weyl algebra in one variable with `Q ↦ 1` and `E ↦ 0`: the action on
the line spanned by the delta function at `0`. -/
noncomputable def deltaChar : QWeylAlgebra K p (Fin 1) →ₐ[K] K :=
  lift 1 0 (by simp)

/-! ### Hilbert functions -/

/-- The dimension of the image in `A / I` of a subspace spanned by a set `G`: if the classes of
the elements of `G` lie in the span of the classes of finitely many elements `x j` of the
subspace, and a linear map that kills `I` sends the `x j` to linearly independent vectors, then
the dimension is the number of the `x j`. -/
theorem finrank_map_mkQ_span {J : Type*} [Fintype J] {V : Type*} [AddCommGroup V] [Module K V]
    (I : Ideal (QWeylAlgebra K p ι)) (φ : QWeylAlgebra K p ι →ₗ[K] V) (hφ : ∀ y ∈ I, φ y = 0)
    (x : J → QWeylAlgebra K p ι) (hx : LinearIndependent K (φ ∘ x))
    (G : Set (QWeylAlgebra K p ι)) (hxG : ∀ j, x j ∈ Submodule.span K G)
    (hG : ∀ y ∈ G, (I.restrictScalars K).mkQ y ∈
      Submodule.span K (Set.range ((I.restrictScalars K).mkQ ∘ x))) :
    Module.finrank K ((Submodule.span K G).map (I.restrictScalars K).mkQ) = Fintype.card J := by
  have hspan : (Submodule.span K G).map (I.restrictScalars K).mkQ =
      Submodule.span K (Set.range ((I.restrictScalars K).mkQ ∘ x)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact hG y hy
    · rintro _ ⟨j, rfl⟩
      exact Submodule.mem_map_of_mem (hxG j)
  rw [hspan]
  exact finrank_span_eq_card
    (LinearIndependent.of_comp ((I.restrictScalars K).liftQ φ fun y hy => hφ y hy) hx)

/-- The Hilbert function of the q-Weyl algebra in one variable: the dimension of `F_m` (the
image of `F_m` in `A_1 / 0`) is the number `(m + 1) (m + 2) / 2` of monomials `Q^a E^b` with
`a + b ≤ m`. -/
theorem two_mul_finrank_map_mkQ_bot (m : ℕ) :
    2 * Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map
      ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ) = (m + 1) * (m + 2) := by
  rw [degFiltration_eq_span_monomial]
  rw [finrank_map_mkQ_span (J := Σ k : Fin (m + 1), Fin (k + 1)) ⊥ LinearMap.id
    (fun y hy => by simpa using hy) (fun j => Q 0 ^ (j.2 : ℕ) * E 0 ^ ((j.1 : ℕ) - (j.2 : ℕ)))]
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) (m + 1)]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  · have h : ((LinearMap.id : QWeylAlgebra K p (Fin 1) →ₗ[K] QWeylAlgebra K p (Fin 1)) ∘
        fun j : Σ k : Fin (m + 1), Fin (k + 1) =>
        (Q 0 ^ (j.2 : ℕ) * E 0 ^ ((j.1 : ℕ) - (j.2 : ℕ)) : QWeylAlgebra K p (Fin 1))) =
        (fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1))) ∘
          fun j : Σ k : Fin (m + 1), Fin (k + 1) => ((j.2 : ℕ), (j.1 : ℕ) - (j.2 : ℕ)) := rfl
    rw [h]
    refine linearIndependent_monomial.comp _ ?_
    rintro ⟨k, a⟩ ⟨k', a'⟩ h
    simp only [Prod.mk.injEq] at h
    have ha := a.2
    have ha' := a'.2
    have hk : k = k' := Fin.ext (by omega)
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.1))
  · rintro ⟨k, a⟩
    have ha := a.2
    have hk := k.2
    exact Submodule.subset_span ⟨((a : ℕ), (k : ℕ) - (a : ℕ)),
      show (a : ℕ) + ((k : ℕ) - (a : ℕ)) ≤ m by omega, rfl⟩
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    have hab' : a + b ≤ m := hab
    refine Submodule.subset_span ⟨⟨⟨a + b, by omega⟩, ⟨a, by simp⟩⟩, ?_⟩
    simp

/-- Every `E^b - 1` lies in the left ideal generated by `E - 1`. -/
theorem E_pow_sub_one_mem (b : ℕ) :
    (E 0 ^ b - 1 : QWeylAlgebra K p (Fin 1)) ∈ Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))} := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : (E 0 ^ (b + 1) - 1 : QWeylAlgebra K p (Fin 1)) = E 0 ^ b * (E 0 - 1) + (E 0 ^ b - 1) := by
      rw [pow_succ, mul_sub, mul_one]; abel
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ih

/-- Every `Q^a - 1` lies in the left ideal generated by `Q - 1` and `E`. -/
theorem Q_pow_sub_one_mem (a : ℕ) :
    (Q 0 ^ a - 1 : QWeylAlgebra K p (Fin 1)) ∈
      Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0} := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : (Q 0 ^ (a + 1) - 1 : QWeylAlgebra K p (Fin 1)) = Q 0 ^ a * (Q 0 - 1) + (Q 0 ^ a - 1) := by
      rw [pow_succ, mul_sub, mul_one]; abel
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))) ih

/-- The Hilbert function of `A_1 / A_1 (E - 1)`, the module with one generator `f` and the
relation `E f = f` of a constant function: the image of `F_m` has the basis `Q^a`, `a ≤ m`, of
`m + 1` elements. -/
theorem finrank_map_mkQ_span_E_sub_one (m : ℕ) :
    Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map
      ((Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))}).restrictScalars K).mkQ) = m + 1 := by
  rw [degFiltration_eq_span_monomial]
  rw [finrank_map_mkQ_span (J := Fin (m + 1)) _
    ((LinearMap.applyₗ (Finsupp.single 0 (1 : K))).comp
      (lift shiftQ (scaleE p) (scaleE_mul_shiftQ p)).toLinearMap) ?_ (fun j => Q 0 ^ (j : ℕ))]
  · exact Fintype.card_fin _
  · have h : (((LinearMap.applyₗ (Finsupp.single 0 (1 : K))).comp
        (lift shiftQ (scaleE p) (scaleE_mul_shiftQ p)).toLinearMap) ∘
        fun j : Fin (m + 1) => (Q 0 ^ (j : ℕ) : QWeylAlgebra K p (Fin 1))) =
        (fun a : ℕ => Finsupp.single a (1 : K)) ∘ fun j : Fin (m + 1) => (j : ℕ) := by
      funext j
      have := lift_monomial shiftQ (scaleE p) (scaleE_mul_shiftQ p) (j : ℕ) 0
      simp only [pow_zero, mul_one] at this
      simp only [Function.comp_apply, LinearMap.coe_comp, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply, this]
      exact shiftQ_pow_apply _
    rw [h]
    exact (Finsupp.linearIndependent_single_one K ℕ).comp _ Fin.val_injective
  · intro j
    exact Submodule.subset_span ⟨((j : ℕ), 0), show (j : ℕ) + 0 ≤ m by omega, by simp⟩
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    have hab' : a + b ≤ m := hab
    have h : ((Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))}).restrictScalars K).mkQ
        (Q 0 ^ a * E 0 ^ b) =
        ((Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))}).restrictScalars K).mkQ (Q 0 ^ a) := by
      refine (Submodule.Quotient.eq _).2 ?_
      have h' : (Q 0 ^ a * E 0 ^ b - Q 0 ^ a : QWeylAlgebra K p (Fin 1)) =
          Q 0 ^ a * (E 0 ^ b - 1) := by rw [mul_sub, mul_one]
      rw [h']
      exact Ideal.mul_mem_left _ _ (E_pow_sub_one_mem b)
    rw [h]
    exact Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, map_mul, map_sub, map_one, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply]
    have hE : lift shiftQ (scaleE p) (scaleE_mul_shiftQ p) (E 0) = scaleE p := by
      have := lift_monomial shiftQ (scaleE p) (scaleE_mul_shiftQ p) 0 1
      simpa using this
    rw [hE, scaleE_apply_single_zero, sub_self]

/-- The Hilbert function of `A_1 / (A_1 (Q - 1) + A_1 E)`, the module generated by the delta
function at `0`: the image of every `F_m` is the line spanned by the class of `1`. -/
theorem finrank_map_mkQ_span_Q_sub_one_E (m : ℕ) :
    Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map
      ((Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0}).restrictScalars K).mkQ) = 1 := by
  rw [degFiltration_eq_span_monomial]
  rw [finrank_map_mkQ_span (J := Unit) _ (deltaChar (p := p)).toLinearMap ?_ (fun _ => 1)]
  · exact Fintype.card_unit
  · refine linearIndependent_unique_iff.2 ?_
    simp
  · intro j
    exact Submodule.subset_span ⟨(0, 0), show 0 + 0 ≤ m by omega, by simp⟩
  · rintro _ ⟨⟨a, b⟩, -, rfl⟩
    rcases b with _ | b
    · have h : ((Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0}).restrictScalars K).mkQ
          (Q 0 ^ a * E 0 ^ 0) =
          ((Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0}).restrictScalars K).mkQ 1 := by
        refine (Submodule.Quotient.eq _).2 ?_
        rw [pow_zero, mul_one]
        exact Q_pow_sub_one_mem a
      rw [h]
      exact Submodule.subset_span ⟨(), rfl⟩
    · have h : ((Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0}).restrictScalars K).mkQ
          (Q 0 ^ a * E 0 ^ (b + 1)) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        rw [pow_succ, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
      rw [h]
      exact Submodule.zero_mem _
  · intro y hy
    have hle : Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0} ≤
        RingHom.ker (deltaChar (p := p)).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | rfl)
      · have := lift_monomial (p := p) (1 : K) 0 (by simp) 1 0
        simp only [pow_one, pow_zero, mul_one] at this
        simp [deltaChar, this]
      · have := lift_monomial (p := p) (1 : K) 0 (by simp) 0 1
        simp only [pow_one, pow_zero, one_mul] at this
        simp [deltaChar, this]
    exact hle hy

/-! ### The homological dimension -/

/-- The Hilbert polynomial is unique, so the infimum in the definition is a value: if a
polynomial `P` gives the dimension of the image of `F_m` in `A_r / I` for all large `m`, then
`d(A_r / I)` is the degree of `P`. -/
theorem homologicalDimension_eq_degree [Finite ι] (I : Ideal (QWeylAlgebra K p ι)) (P : ℚ[X])
    (hP : ∀ᶠ m in Filter.atTop, (Module.finrank K
      ((degFiltration m).map (I.restrictScalars K).mkQ) : ℚ) = P.eval (m : ℚ)) :
    homologicalDimension I = P.degree.map ((↑) : ℕ → ℕ∞) := by
  refine le_antisymm (iInf₂_le P hP) (le_iInf₂ fun P' hP' => ?_)
  have h : P' = P := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hP.and hP')
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.Infinite.mono (s := (fun m : ℕ => (m : ℚ)) '' Set.Ici N) ?_
        ((Set.Ici_infinite N).image Nat.cast_injective.injOn))
    rintro _ ⟨m, hm, rfl⟩
    exact (hN m hm).2.symm.trans (hN m hm).1
  rw [h]

/-- The zero module `A_r / A_r` has dimension `⊥`, the degree of the zero polynomial. -/
theorem homologicalDimension_top [Finite ι] :
    homologicalDimension (⊤ : Ideal (QWeylAlgebra K p ι)) = ⊥ := by
  rw [homologicalDimension_eq_degree ⊤ 0 (Filter.Eventually.of_forall fun m => ?_)]
  · simp
  · have h0 : (degFiltration m).map ((⊤ : Ideal (QWeylAlgebra K p ι)).restrictScalars K).mkQ = ⊥ :=
      eq_bot_iff.2 (by
        rintro _ ⟨x, -, rfl⟩
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        trivial)
    rw [h0, finrank_bot, Nat.cast_zero, Polynomial.eval_zero]

/-- The q-Weyl algebra in one variable, as a module over itself, has dimension `2 = 2 r`: its
Hilbert polynomial is `(m + 1) (m + 2) / 2`. -/
theorem homologicalDimension_bot :
    homologicalDimension (⊥ : Ideal (QWeylAlgebra K p (Fin 1))) = 2 := by
  rw [homologicalDimension_eq_degree ⊥ (C (1 / 2) * X ^ 2 + C (3 / 2) * X + C 1)
    (Filter.Eventually.of_forall fun m => ?_)]
  · rw [Polynomial.degree_quadratic (by norm_num)]
    rfl
  · have h := two_mul_finrank_map_mkQ_bot (p := p) m
    have h' : (2 : ℚ) * (Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map
        ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ) : ℚ) =
        ((m : ℚ) + 1) * ((m : ℚ) + 2) := by exact_mod_cast h
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith

/-- The module `A_1 / A_1 (E - 1)`, with one generator `f` and the relation `E f = f` of a
constant function, has dimension `1 = r`: its Hilbert polynomial is `m + 1`.  For `p` not a root
of unity it is the module generated by the constant function `1` on `ℕ`
(`recursionIdealNat_const`). -/
theorem homologicalDimension_span_E_sub_one :
    homologicalDimension (Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))}) = 1 := by
  rw [homologicalDimension_eq_degree _ (X + C 1) (Filter.Eventually.of_forall fun m => ?_)]
  · rw [Polynomial.degree_X_add_C]
    rfl
  · rw [finrank_map_mkQ_span_E_sub_one]
    simp

/-- The module `A_1 / (A_1 (Q - 1) + A_1 E)` generated by the delta function at `0` is a line
and has dimension `0`: its Hilbert polynomial is the constant `1`. -/
theorem homologicalDimension_span_Q_sub_one_E :
    homologicalDimension (Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0}) = 0 := by
  rw [homologicalDimension_eq_degree _ 1 (Filter.Eventually.of_forall fun m => ?_)]
  · rw [Polynomial.degree_one]
    rfl
  · rw [finrank_map_mkQ_span_Q_sub_one_E]
    simp

/-- The augmentation of the q-Weyl algebra: the algebra map to `K` that kills every `Q_i` and
`E_i`. -/
noncomputable def augmentation : QWeylAlgebra K p ι →ₐ[K] K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun _ => 0, fun _ _ r => by induction r <;> simp⟩

/-- With no variables, `r = 0`, the q-Weyl algebra is the line of the constants, every `F_m` is
that line, and `d(A_0) = 0`. -/
theorem homologicalDimension_bot_of_isEmpty [IsEmpty ι] :
    homologicalDimension (⊥ : Ideal (QWeylAlgebra K p ι)) = 0 := by
  rw [homologicalDimension_eq_degree _ 1 (Filter.Eventually.of_forall fun m => ?_)]
  · rw [Polynomial.degree_one]
    rfl
  · have hF : degFiltration (p := p) (ι := ι) m = 1 := by
      simp [degFiltration, Set.range_eq_empty]
    have hinj : Function.Injective
        ((⊥ : Ideal (QWeylAlgebra K p ι)).restrictScalars K).mkQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; rfl
    have h1 : (1 : QWeylAlgebra K p ι) ≠ 0 := fun h => by
      have := congrArg (augmentation (p := p) (ι := ι)) h
      simp at this
    rw [hF, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm,
      Submodule.one_eq_span, finrank_span_singleton h1]
    simp

/-- In one variable the monomial `Q^a E^b` lies in `F_m` exactly when its total degree `a + b`
is at most `m`. -/
theorem monomial_mem_degFiltration_iff (a b m : ℕ) :
    (Q 0 ^ a * E 0 ^ b : QWeylAlgebra K p (Fin 1)) ∈ degFiltration m ↔ a + b ≤ m := by
  rw [degFiltration_eq_span_monomial]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨(a, b), h, rfl⟩⟩
  by_contra hab
  exact linearIndependent_monomial.notMem_span_image (x := (a, b)) hab h

/-! ### The default value, the zero module, and the module of the delta function -/

/-- The default value: for an ideal `I` such that no polynomial gives the dimensions of the images
of the `F_m` in `A_r / I` for all large `m`, the value is `⊤`. -/
theorem homologicalDimension_eq_top [Finite ι] (I : Ideal (QWeylAlgebra K p ι))
    (h : ∀ P : ℚ[X], ¬ ∀ᶠ m in Filter.atTop, (Module.finrank K
      ((degFiltration m).map (I.restrictScalars K).mkQ) : ℚ) = P.eval (m : ℚ)) :
    homologicalDimension I = ⊤ :=
  iInf₂_eq_top.2 fun P hP => absurd hP (h P)

/-- Every `F_m` is finite-dimensional when there are finitely many variables. -/
theorem fg_degFiltration [Finite ι] (m : ℕ) : (degFiltration (p := p) (ι := ι) m).FG := by
  refine Submodule.FG.pow (Submodule.FG.sup ?_ ?_) m
  · rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton 1
  · exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

/-- The dimension is `⊥` only for the zero module: `d(A_r / I) = ⊥` exactly when `I = A_r`. -/
theorem homologicalDimension_eq_bot_iff [Finite ι] (I : Ideal (QWeylAlgebra K p ι)) :
    homologicalDimension I = ⊥ ↔ I = ⊤ := by
  refine ⟨fun h => ?_, fun h => h ▸ homologicalDimension_top⟩
  by_contra hI
  have h0 : (0 : WithBot ℕ∞) ≤ homologicalDimension I := by
    refine le_iInf₂ fun P hP => ?_
    rcases hd : P.degree with _ | n
    · exfalso
      rw [Polynomial.degree_eq_bot.1 hd] at hP
      obtain ⟨m, hm⟩ := hP.exists
      rw [Polynomial.eval_zero, Nat.cast_eq_zero] at hm
      have : Module.Finite K ((degFiltration m).map (I.restrictScalars K).mkQ) :=
        Module.Finite.iff_fg.2 ((fg_degFiltration m).map _)
      have hbot := Submodule.finrank_eq_zero.1 hm
      have h1 : (I.restrictScalars K).mkQ 1 ∈
          (degFiltration m).map (I.restrictScalars K).mkQ :=
        Submodule.mem_map_of_mem (one_mem_degFiltration m)
      rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact hI ((Ideal.eq_top_iff_one I).2 h1)
    · exact WithBot.coe_le_coe.2 zero_le
  rw [h] at h0
  exact not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) h0

/-- The q-Weyl algebra is generated, as an algebra, by the `Q_i` and the `E_i`. -/
theorem adjoin_Q_E :
    Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι) ∪ Set.range E) = ⊤ := by
  have h : Set.range (Q : ι → QWeylAlgebra K p ι) ∪ Set.range E =
      RingQuot.mkAlgHom K (Rel K p ι) '' Set.range (FreeAlgebra.ι K) := by
    ext x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, ⟨Sum.inl i, rfl⟩, rfl⟩
      · exact ⟨_, ⟨Sum.inr i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      rcases g with i | i
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  rw [h, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective K _

/-- The values of the character of the delta function on the generators. -/
theorem deltaChar_Q_E :
    deltaChar (p := p) (Q 0) = 1 ∧ deltaChar (p := p) (E 0) = 0 := by
  have h1 := lift_monomial (p := p) (1 : K) 0 (by simp) 1 0
  have h2 := lift_monomial (p := p) (1 : K) 0 (by simp) 0 1
  simp only [pow_one, pow_zero, mul_one, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Every element of the q-Weyl algebra in one variable is congruent to a constant, its value
under the character of the delta function, modulo the left ideal generated by `Q - 1` and `E`. -/
theorem sub_deltaChar_mem (y : QWeylAlgebra K p (Fin 1)) :
    y - algebraMap K _ (deltaChar y) ∈
      Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0} := by
  have hy : y ∈ Algebra.adjoin K
      (Set.range (Q : Fin 1 → QWeylAlgebra K p (Fin 1)) ∪ Set.range E) := by
    rw [adjoin_Q_E]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Subsingleton.elim i 0, deltaChar_Q_E.1, map_one]
      exact Ideal.subset_span (Or.inl rfl)
    · rw [Subsingleton.elim i 0, deltaChar_Q_E.2, map_zero, sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
  | algebraMap r => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h : x * y - algebraMap K _ (deltaChar (x * y)) =
        x * (y - algebraMap K _ (deltaChar y)) +
          algebraMap K _ (deltaChar y) * (x - algebraMap K _ (deltaChar x)) := by
      rw [map_mul, map_mul, mul_sub, mul_sub, Algebra.commutes (deltaChar y) x,
        Algebra.commutes (deltaChar y) (algebraMap K _ (deltaChar x))]
      abel
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx)

/-- The recursion ideal of the delta function at `0` on `ℕ` is the left ideal generated by
`Q - 1` and `E`, for every unit `p`. -/
theorem recursionIdealNat_delta :
    (recursionIdealNat (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) :
      Ideal (QWeylAlgebra K p (Fin 1))) = Ideal.span {Q 0 - 1, E 0} := by
  have hle : Ideal.span {(Q 0 - 1 : QWeylAlgebra K p (Fin 1)), E 0} ≤
      recursionIdealNat (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) := by
    refine Ideal.span_le.2 ?_
    rintro _ (rfl | rfl)
    · show actNat K (Q 0 - 1) (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) = 0
      funext n
      rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, QWeylSanity.actNat_Q_apply]
      by_cases hn : n 0 = 0 <;> simp [hn]
    · show actNat K (E 0) (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) = 0
      funext n
      rw [QWeylSanity.actNat_E_apply]
      simp
  refine le_antisymm (fun y hy => ?_) hle
  have h1 := hle (sub_deltaChar_mem y)
  have h2 : actNat K (algebraMap K (QWeylAlgebra K p (Fin 1)) (deltaChar y))
      (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) = 0 := by
    have h3 := Ideal.sub_mem _ hy h1
    rw [sub_sub_cancel] at h3
    exact h3
  have h4 : deltaChar y = 0 := by
    have h5 := congrFun h2 0
    rw [AlgHom.commutes] at h5
    simpa using h5
  have h6 := sub_deltaChar_mem y
  rwa [h4, map_zero, sub_zero] at h6

/-- The module `A_1 f` generated by the delta function `f` at `0` on `ℕ` has dimension `0`. -/
theorem homologicalDimension_recursionIdealNat_delta :
    homologicalDimension (recursionIdealNat (fun n : Fin 1 → ℕ => if n 0 = 0 then (1 : K) else 0) :
      Ideal (QWeylAlgebra K p (Fin 1))) = 0 := by
  rw [recursionIdealNat_delta, homologicalDimension_span_Q_sub_one_E]

/-! ### The module of a constant function -/

/-- In one variable `E` moves past a polynomial in `Q`: `E g(Q) = f(Q) E` for some polynomial
`f` (namely `f(X) = g(p X)`). -/
theorem exists_E_mul_aeval_Q (g : K[X]) :
    ∃ f : K[X], (E 0 * aeval (Q 0) g : QWeylAlgebra K p (Fin 1)) = aeval (Q 0) f * E 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨f₁, h₁⟩ := h₁
    obtain ⟨f₂, h₂⟩ := h₂
    exact ⟨f₁ + f₂, by rw [map_add, map_add, mul_add, add_mul, h₁, h₂]⟩
  | monomial a c =>
    refine ⟨monomial a (c * (p : K) ^ a), ?_⟩
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes c (E 0), mul_assoc,
      E_mul_Q_pow, Algebra.smul_def]
    simp only [map_mul, map_pow, mul_assoc]

/-- Every element of the q-Weyl algebra in one variable is congruent to a polynomial in `Q`
modulo the left ideal generated by `E - 1`. -/
theorem exists_sub_aeval_Q_mem (y : QWeylAlgebra K p (Fin 1)) :
    ∃ f : K[X], y - aeval (Q 0) f ∈ Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))} := by
  have key : ∀ g : K[X], ∃ f : K[X],
      y * aeval (Q 0) g - aeval (Q 0) f ∈ Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))} := by
    have hy : y ∈ Algebra.adjoin K
        (Set.range (Q : Fin 1 → QWeylAlgebra K p (Fin 1)) ∪ Set.range E) := by
      rw [adjoin_Q_E]
      trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      intro g
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨X * g, ?_⟩
        rw [Subsingleton.elim i 0, map_mul, aeval_X, sub_self]
        exact Ideal.zero_mem _
      · obtain ⟨f, hf⟩ := exists_E_mul_aeval_Q (p := p) g
        refine ⟨f, ?_⟩
        have h : (E 0 * aeval (Q 0) g - aeval (Q 0) f : QWeylAlgebra K p (Fin 1)) =
            aeval (Q 0) f * (E 0 - 1) := by rw [hf, mul_sub, mul_one]
        rw [Subsingleton.elim i 0, h]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    | algebraMap r =>
      intro g
      refine ⟨C r * g, ?_⟩
      rw [map_mul, aeval_C, sub_self]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      intro g
      obtain ⟨f₁, h₁⟩ := hx g
      obtain ⟨f₂, h₂⟩ := hy g
      refine ⟨f₁ + f₂, ?_⟩
      rw [add_mul, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ h₁ h₂
    | mul x y _ _ hx hy =>
      intro g
      obtain ⟨f₁, h₁⟩ := hy g
      obtain ⟨f₂, h₂⟩ := hx f₁
      refine ⟨f₂, ?_⟩
      have h : x * y * aeval (Q 0) g - aeval (Q 0) f₂ =
          x * (y * aeval (Q 0) g - aeval (Q 0) f₁) + (x * aeval (Q 0) f₁ - aeval (Q 0) f₂) := by
        rw [mul_sub, mul_assoc]
        abel
      rw [h]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) h₂
  obtain ⟨f, hf⟩ := key 1
  exact ⟨f, by simpa using hf⟩

/-- A polynomial in `Q` acts on the constant function `1` on `ℕ` by its values at the powers of
`p`: `(f(Q) 1)(n) = f(p^n)`. -/
theorem actNat_aeval_Q_const (f : K[X]) (n : Fin 1 → ℕ) :
    actNat (q := p) K (aeval (Q 0) f) (fun _ => (1 : K)) n = f.eval ((p : K) ^ n 0) := by
  have hQ : ∀ (a : ℕ) (g : (Fin 1 → ℕ) → K) (n : Fin 1 → ℕ),
      actNat (q := p) K (Q 0 ^ a) g n = ((p : K) ^ n 0) ^ a * g n := by
    intro a
    induction a with
    | zero => intro g n; simp
    | succ a ih =>
      intro g n
      rw [pow_succ', map_mul, Module.End.mul_apply, QWeylSanity.actNat_Q_apply, ih, pow_succ',
        smul_eq_mul, Units.val_pow_eq_pow_val, mul_assoc]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, h₁, h₂, eval_add]
  | monomial a c =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, Pi.smul_apply, hQ,
      eval_monomial, smul_eq_mul, mul_one]

/-- For `p` not a root of unity, the recursion ideal of the constant function `1` on `ℕ` is the
left ideal generated by `E - 1`. -/
theorem recursionIdealNat_const (hp : ¬ IsOfFinOrder p) :
    (recursionIdealNat (fun _ : Fin 1 → ℕ => (1 : K)) : Ideal (QWeylAlgebra K p (Fin 1))) =
      Ideal.span {E 0 - 1} := by
  have hle : Ideal.span {(E 0 - 1 : QWeylAlgebra K p (Fin 1))} ≤
      recursionIdealNat (fun _ : Fin 1 → ℕ => (1 : K)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    show actNat K (E 0 - 1) (fun _ : Fin 1 → ℕ => (1 : K)) = 0
    funext n
    rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, QWeylSanity.actNat_E_apply]
    simp
  refine le_antisymm (fun y hy => ?_) hle
  obtain ⟨f, hf⟩ := exists_sub_aeval_Q_mem y
  have h1 : actNat (q := p) K (aeval (Q 0) f) (fun _ : Fin 1 → ℕ => (1 : K)) = 0 := by
    have h2 := Ideal.sub_mem _ hy (hle hf)
    rw [sub_sub_cancel] at h2
    exact h2
  have h3 : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f ?_
    refine Set.Infinite.mono (s := Set.range fun k : ℕ => (p : K) ^ k) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have h4 := congrFun h1 (fun _ => k)
      rw [actNat_aeval_Q_const] at h4
      exact h4
    · refine Set.infinite_range_of_injective fun a b hab => ?_
      have hab' : p ^ a = p ^ b := Units.ext (by simpa using hab)
      exact (injective_pow_iff_not_isOfFinOrder.2 hp) hab'
  rwa [h3, map_zero, sub_zero] at hf

/-- For `p` not a root of unity, the module `A_1 f` generated by the constant function `f = 1`
on `ℕ` has dimension `1 = r`: a constant function is q-holonomic. -/
theorem homologicalDimension_recursionIdealNat_const (hp : ¬ IsOfFinOrder p) :
    homologicalDimension (recursionIdealNat (fun _ : Fin 1 → ℕ => (1 : K)) :
      Ideal (QWeylAlgebra K p (Fin 1))) = 1 := by
  rw [recursionIdealNat_const hp, homologicalDimension_span_E_sub_one]

end HomologicalDimensionSanity

namespace HomologicalDimensionSanity

open QWeylAlgebra QWeylSanity Polynomial nonZeroDivisors TensorProduct

section BaseChange

variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K] (u : Rˣ) (ι : Type*)

/-- The extension of scalars `A_r(R) → A_r(K)`, sending generators to generators. -/
def extendScalars : QWeylAlgebra R u ι →ₐ[R]
    QWeylAlgebra K (Units.map (algebraMap R K : R →* K) u) ι :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim Q E), fun _ _ h => by
    cases h with
    | QQ i j => simp [Q_mul_Q i j]
    | EE i j => simp [E_mul_E i j]
    | QE i j h => simp [Q_mul_E h]
    | EQ i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, AlgHom.commutes]
      rw [E_mul_Q, IsScalarTower.algebraMap_apply R K]
      rfl⟩

theorem extendScalars_Q (i : ι) : extendScalars K u ι (Q i) = Q i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

theorem extendScalars_E (i : ι) : extendScalars K u ι (E i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

/-- The `q`-Weyl algebra over `K` is the extension of scalars of the one over `R`. -/
theorem isBaseChange_extendScalars :
    IsBaseChange K (extendScalars K u ι).toLinearMap := by
  let φ : K ⊗[R] QWeylAlgebra R u ι →ₐ[K] QWeylAlgebra K (Units.map (algebraMap R K : R →* K) u) ι :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) (extendScalars K u ι)
      fun a b => Algebra.commutes a _
  let ψ₀ : QWeylAlgebra R u ι →ₐ[R] K ⊗[R] QWeylAlgebra R u ι :=
    Algebra.TensorProduct.includeRight
  obtain ⟨ψ, ⟨hQ, hE⟩, -⟩ := existsUnique_algHom (R := K) (q := Units.map (algebraMap R K : R →* K) u) (ι := ι)
    (B := K ⊗[R] QWeylAlgebra R u ι) (fun i => ψ₀ (Q i)) (fun i => ψ₀ (E i))
    (fun i j => by simp only [← map_mul, Q_mul_Q])
    (fun i j => by simp only [← map_mul, E_mul_E])
    (fun i j h => by simp only [← map_mul, Q_mul_E h])
    (fun i => by
      rw [← map_mul, E_mul_Q, map_mul, AlgHom.commutes, map_mul,
        IsScalarTower.algebraMap_apply R K]
      rfl)
  have h₁ : φ.comp ψ = AlgHom.id K _ := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · change φ (ψ (Q i)) = Q i
      rw [hQ]
      exact (Algebra.TensorProduct.lift_tmul ..).trans (by simp [extendScalars_Q])
    · change φ (ψ (E i)) = E i
      rw [hE]
      exact (Algebra.TensorProduct.lift_tmul ..).trans (by simp [extendScalars_E])
  have h₂ : ψ.comp φ = AlgHom.id K _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · change ψ (φ ((1 : K) ⊗ₜ Q i)) = (1 : K) ⊗ₜ Q i
      exact (congrArg ψ (Algebra.TensorProduct.lift_tmul ..)).trans (by simp [extendScalars_Q, hQ, ψ₀])
    · change ψ (φ ((1 : K) ⊗ₜ E i)) = (1 : K) ⊗ₜ E i
      exact (congrArg ψ (Algebra.TensorProduct.lift_tmul ..)).trans (by simp [extendScalars_E, hE, ψ₀])
  exact IsBaseChange.of_equiv (AlgEquiv.ofAlgHom φ ψ h₁ h₂).toLinearEquiv fun x => by
    change φ ((1 : K) ⊗ₜ x) = extendScalars K u ι x
    exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId K _) (extendScalars K u ι)
      (fun a b => Algebra.commutes a _) 1 x).trans (by simp)

variable [IsFractionRing R K]

/-- The source's notion: for a left ideal `I` of the `q`-Weyl algebra over a domain `R` such as
`ℤ[q^{±1}]`, the filtration step of the ideal that it generates over the fraction field `K` has
the dimension over `K` of `F_m / (F_m ∩ I)`, which is its rank over `R`. -/
theorem finrank_map_mkQ_extendScalars (I : Ideal (QWeylAlgebra R u ι)) (m : ℕ) :
    Module.finrank K
        ((degFiltration m).map
          ((I.map (extendScalars K u ι)).restrictScalars K).mkQ) =
      Module.finrank R
        (((1 ⊔ Submodule.span R (Set.range Q ∪ Set.range E) :
            Submodule R (QWeylAlgebra R u ι)) ^ m).map (I.restrictScalars R).mkQ) := by
  let f := (extendScalars K u ι).toLinearMap
  have : IsLocalizedModule R⁰ f :=
    (isLocalizedModule_iff_isBaseChange R⁰ K f).2 (isBaseChange_extendScalars K u ι)
  let J := I.restrictScalars R
  have hI : J.localized' K R⁰ f = (I.map (extendScalars K u ι)).restrictScalars K := by
    refine le_antisymm ?_ fun x hx => ?_
    · rw [Submodule.localized'_eq_span, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact Ideal.mem_map_of_mem _ ha
    · induction hx using Submodule.span_induction with
      | mem a ha => exact J.localized'_eq_span K R⁰ f ▸ Submodule.subset_span ha
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul r a _ ha =>
        obtain ⟨b, hb, s, rfl⟩ := (Submodule.mem_localized' _ _ _ _ _).1 ha
        obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective R⁰ f r
        refine (Submodule.mem_localized' _ _ _ _ _).2 ⟨c * b, I.mul_mem_left c hb, t * s, ?_⟩
        exact (IsLocalizedModule.mk'_mul_mk' (extendScalars K u ι) c b t s).symm
  let P := ((1 ⊔ Submodule.span R (Set.range Q ∪ Set.range E) :
    Submodule R (QWeylAlgebra R u ι)) ^ m)
  let g := J.toLocalizedQuotient' K R⁰ f
  have hP : Submodule.span K (f '' (P : Set _)) = degFiltration m := by
    have h1 : (1 : Submodule R (QWeylAlgebra R u ι)) ⊔ Submodule.span R (Set.range Q ∪ Set.range E) =
        Submodule.span R ({1} ∪ (Set.range Q ∪ Set.range E)) := by
      rw [Submodule.one_eq_span, Submodule.span_union {1}]
    have h2 : f '' ({1} ∪ (Set.range Q ∪ Set.range E)) =
        {1} ∪ (Set.range Q ∪ Set.range E) := by
      simp only [f, Set.image_union, Set.image_singleton, ← Set.range_comp,
        AlgHom.toLinearMap_apply, map_one, Function.comp_def, extendScalars_Q, extendScalars_E]
    unfold degFiltration
    simp only [P, h1]
    rw [Submodule.span_pow, ← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower]
    change Submodule.span K (extendScalars K u ι '' _) = _
    rw [Set.image_pow, show (extendScalars K u ι '' _) = _ from h2, Submodule.one_eq_span,
      ← Submodule.span_union, Submodule.span_pow]
  have hg : (P.map J.mkQ).localized' K R⁰ g =
      ((degFiltration m).map (J.localized' K R⁰ f).mkQ) := by
    rw [← hP, Submodule.localized'_eq_span (S := K) (p := R⁰) (f := g), Submodule.map_span,
      Submodule.map_coe,
      ← Set.image_comp, ← Set.image_comp]
    rfl
  rw [← hI, ← hg]
  rw [IsLocalization.finrank_eq K R⁰ le_rfl]
  exact IsLocalizedModule.finrank_eq R⁰ ((P.map J.mkQ).toLocalized' K R⁰ g) le_rfl

/-- The dimension of the module that a left ideal `I` over `R` defines is the degree in `m` of
the rank over `R` of `F_m / (F_m ∩ I)`, read over the fraction field. -/
theorem homologicalDimension_map_extendScalars [Finite ι] (I : Ideal (QWeylAlgebra R u ι))
    (P : ℚ[X]) (hP : ∀ᶠ m : ℕ in Filter.atTop, (Module.finrank R
      (((1 ⊔ Submodule.span R (Set.range Q ∪ Set.range E) :
        Submodule R (QWeylAlgebra R u ι)) ^ m).map (I.restrictScalars R).mkQ) : ℚ) =
          P.eval (m : ℚ)) :
    homologicalDimension (I.map (extendScalars K u ι)) = P.degree.map ((↑) : ℕ → ℕ∞) :=
  homologicalDimension_eq_degree _ P
    (hP.mono fun m h => by rw [finrank_map_mkQ_extendScalars, h])

end BaseChange

/-- Over `ℤ[q^{±1}]` with `q` any unit, such as `q = T 1`: the left ideal of `E - 1` gives over the fraction field
`ℚ(q)` a module of dimension `1`, and `F_m / (F_m ∩ I)` has rank `m + 1` over `ℤ[q^{±1}]`. -/
theorem laurent_homologicalDimension_span_E_sub_one
    (u : (LaurentPolynomial ℤ)ˣ)
    (m : ℕ) :
    homologicalDimension ((Ideal.span {(E 0 - 1 :
        QWeylAlgebra (LaurentPolynomial ℤ) u (Fin 1))}).map
          (extendScalars (FractionRing (LaurentPolynomial ℤ)) u (Fin 1))) = 1 ∧
      Module.finrank (LaurentPolynomial ℤ)
        (((1 ⊔ Submodule.span (LaurentPolynomial ℤ) (Set.range Q ∪ Set.range E) :
          Submodule (LaurentPolynomial ℤ) (QWeylAlgebra (LaurentPolynomial ℤ) u (Fin 1))) ^ m).map
          ((Ideal.span {(E 0 - 1 : QWeylAlgebra (LaurentPolynomial ℤ) u (Fin 1))}).restrictScalars
            (LaurentPolynomial ℤ)).mkQ) = m + 1 := by
  rw [← finrank_map_mkQ_extendScalars (FractionRing (LaurentPolynomial ℤ)), Ideal.map_span,
    Set.image_singleton, map_sub, extendScalars_E, map_one]
  exact ⟨homologicalDimension_span_E_sub_one, finrank_map_mkQ_span_E_sub_one m⟩

end HomologicalDimensionSanity

namespace QWeylSanity

open QWeylAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*}

/-! ### The classical limit, commutation of powers, and the algebra of `Canon.QHolonomic` -/

open IsMulCommutative in
/-- In the classical limit `q = 1` the presentation gives the polynomial ring in the `2r`
variables `Q_i`, `E_i`. -/
theorem nonempty_algEquiv_mvPolynomial :
    ∃ φ : QWeylAlgebra R 1 ι ≃ₐ[R] MvPolynomial (ι ⊕ ι) R,
      (∀ i, φ (Q i) = MvPolynomial.X (.inl i)) ∧ ∀ i, φ (E i) = MvPolynomial.X (.inr i) := by
  obtain ⟨f, ⟨hQ, hE⟩, -⟩ := existsUnique_algHom (R := R) (q := 1) (ι := ι)
    (B := MvPolynomial (ι ⊕ ι) R) (fun i => MvPolynomial.X (.inl i))
    (fun i => MvPolynomial.X (.inr i)) (fun i j => mul_comm _ _) (fun i j => mul_comm _ _)
    (fun i j _ => mul_comm _ _) (fun i => by simp [mul_comm])
  have hgen : ∀ x y : ι ⊕ ι,
      Commute (Sum.elim Q E x : QWeylAlgebra R 1 ι) (Sum.elim Q E y) := by
    classical
    rintro (i | i) (j | j)
    · exact Q_mul_Q i j
    · by_cases h : i = j
      · subst h
        change Q i * E i = E i * Q i
        rw [E_mul_Q]
        simp
      · exact Q_mul_E h
    · by_cases h : j = i
      · subst h
        change E j * Q j = Q j * E j
        rw [E_mul_Q]
        simp
      · exact (Q_mul_E h).symm
    · exact E_mul_E i j
  have hcomm : ∀ a ∈ Set.range (Sum.elim Q E : ι ⊕ ι → QWeylAlgebra R 1 ι),
      ∀ b ∈ Set.range (Sum.elim Q E : ι ⊕ ι → QWeylAlgebra R 1 ι), a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hgen x y
  have := Algebra.isMulCommutative_adjoin R hcomm
  let g : MvPolynomial (ι ⊕ ι) R →ₐ[R] QWeylAlgebra R 1 ι :=
    (Algebra.adjoin R (Set.range (Sum.elim Q E : ι ⊕ ι → QWeylAlgebra R 1 ι))).val.comp
      (MvPolynomial.aeval fun x =>
        (⟨Sum.elim Q E x, Algebra.subset_adjoin (Set.mem_range_self x)⟩ :
          Algebra.adjoin R (Set.range (Sum.elim Q E : ι ⊕ ι → QWeylAlgebra R 1 ι))))
  have hg : ∀ x, g (MvPolynomial.X x) = Sum.elim Q E x := fun x => by simp [g]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hQ, hE⟩
  · ext x : 1
    rcases x with i | i <;> simp [hg, hQ, hE]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · change g (f (Q i)) = Q i
      rw [hQ, hg]
      rfl
    · change g (f (E i)) = E i
      rw [hE, hg]
      rfl

/-- Powers of generators of one index `q`-commute with exponent the product of the powers,
`E_i^b Q_i^a = q^{ab} Q_i^a E_i^b`, and powers of generators of two indices commute. -/
theorem pow_E_mul_pow_Q [DecidableEq ι] (i j : ι) (a b : ℕ) :
    (E j ^ b * Q i ^ a : QWeylAlgebra R q ι) =
      ((q : R) ^ if i = j then a * b else 0) • (Q i ^ a * E j ^ b) := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, E_mul_pow_Q, smul_mul_assoc,
        smul_smul, ← pow_add, mul_assoc, ← pow_succ', Nat.mul_succ]
  · rw [if_neg h, pow_zero, one_smul]
    exact ((show Commute (Q i : QWeylAlgebra R q ι) (E j) from Q_mul_E h).pow_pow a b).eq.symm

/-- The algebra is the q-Weyl algebra `QHolonomic.QWeylAlgebra` at the parameter `(q : R)`, by
the isomorphism matching the generators. -/
theorem nonempty_algEquiv_qHolonomic :
    ∃ φ : QWeylAlgebra R q ι ≃ₐ[R] QHolonomic.QWeylAlgebra R (q : R) ι,
      (∀ i, φ (Q i) = QHolonomic.QWeylAlgebra.Q (q : R) i) ∧
        ∀ i, φ (E i) = QHolonomic.QWeylAlgebra.E (q : R) i := by
  let A := QHolonomic.QWeylAlgebra R (q : R) ι
  have hA : ∀ ⦃x y : FreeAlgebra R (ι ⊕ ι)⦄, QHolonomic.QWeylAlgebra.Rel (q : R) ι x y →
      RingQuot.mkAlgHom R (QHolonomic.QWeylAlgebra.Rel (q : R) ι) x =
        RingQuot.mkAlgHom R (QHolonomic.QWeylAlgebra.Rel (q : R) ι) y :=
    fun _ _ h => RingQuot.mkAlgHom_rel R h
  obtain ⟨f, ⟨hQ, hE⟩, -⟩ := existsUnique_algHom (R := R) (q := q) (ι := ι) (B := A)
    (QHolonomic.QWeylAlgebra.Q (q : R)) (QHolonomic.QWeylAlgebra.E (q : R))
    (fun i j => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inr (.inl ⟨i, j, rfl, rfl⟩))))).trans (map_mul _ _ _))
    (fun i j => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inr (.inr ⟨i, j, rfl, rfl⟩))))).trans (map_mul _ _ _))
    (fun i j h => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inl ⟨i, j, h, rfl, rfl⟩)))).trans (map_mul _ _ _))
    (fun i => by
      refine ((map_mul _ _ _).symm.trans (hA (.inl ⟨i, rfl, rfl⟩))).trans ?_
      rw [map_smul, map_mul, Algebra.smul_def]
      rfl)
  let g : A →ₐ[R] QWeylAlgebra R q ι := QHolonomic.QWeylAlgebra.lift (Sum.elim Q E) (by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩) <;>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [E_mul_Q, Algebra.smul_def]
    · exact Q_mul_E h
    · exact Q_mul_Q i j
    · exact E_mul_E i j)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hQ, hE⟩
  · refine QHolonomic.QWeylAlgebra.algHom_ext (fun i => ?_) fun i => ?_
    · simp [g, QHolonomic.QWeylAlgebra.lift_Q, hQ]
    · simp [g, QHolonomic.QWeylAlgebra.lift_E, hE]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · change g (f (Q i)) = Q i
      rw [hQ]
      exact QHolonomic.QWeylAlgebra.lift_Q ..
    · change g (f (E i)) = E i
      rw [hE]
      exact QHolonomic.QWeylAlgebra.lift_E ..

end QWeylSanity
