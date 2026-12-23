import Canon.Lemmas.Links3.QHolonomic.WeylFiltration
import Canon.Published3.QHolonomic.MonomialFiltration
import Canon.Published3.QHolonomic.WeylFiltration
import Canon.QHolonomic.Holonomic
import Canon.QHolonomic.LatticeRecursionIdeal
import Canon.QHolonomic.QTorusAlgebra
import Mathlib

/-!
# Tests for the monomials of the quantum Weyl algebra and the filtration of a discrete function

* The monomials act as the library's quantum Weyl algebra does: `Q i` and `E i` are the monomials
  with one exponent `1`, and two monomials are multiplied by the rule
  `Q ^ α E ^ β Q ^ α' E ^ β' = q ^ (α' ⬝ β) Q ^ (α + α') E ^ (β + β')`.
* The filtration starts with the span of `f`, increases, and a monomial of degree `k` raises its
  index by at most `k`. It consists of the values at `f` of the operators of bounded degree.
* The monomials of the `q`-Weyl algebra act as these operators.
* Over `ℚ` with `q = 2`: for the constant function the dimensions are `m + 1`, and for the
  function `n ↦ e_n` into the free module on `ℤ` they are `(m + 1) (m + 2) / 2`.
-/

namespace Published3.MonomialFiltrationTest

open QHolonomic

section Monomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

/-- The monomial with the exponents `0` is the identity. -/
theorem qWeylMonomial_zero_zero (q : Rˣ) :
    qWeylMonomial q 0 0 = (1 : Module.End R ((ι → ℤ) → V)) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  simp [qWeylMonomial_apply]

/-- The product of two monomials: moving `E ^ β` past `Q ^ α'` costs the factor
`q ^ (α'₁ β₁ + ⋯ + α'_r β_r)`. -/
theorem qWeylMonomial_mul (q : Rˣ) (α β α' β' : ι → ℤ) :
    (qWeylMonomial q α β * qWeylMonomial q α' β' : Module.End R ((ι → ℤ) → V)) =
      q ^ (∑ i, α' i * β i) • qWeylMonomial q (α + α') (β + β') := by
  refine LinearMap.ext fun f => funext fun n => ?_
  have h : ∑ i, α i * n i + ∑ i, α' i * (n i + β i) =
      ∑ i, α' i * β i + ∑ i, (α i + α' i) * n i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Module.End.mul_apply, qWeylMonomial_apply, qWeylMonomial_apply, LinearMap.smul_apply,
    Pi.smul_apply, qWeylMonomial_apply, smul_smul, smul_smul, ← zpow_add, ← zpow_add, add_assoc]
  simp only [Pi.add_apply, h]

variable [DecidableEq ι]

/-- The monomial with the exponents `e_i` and `0` is the action of the generator `Q i`. -/
theorem qWeylMonomial_single_zero (q : Rˣ) (i : ι) :
    qWeylMonomial q (Pi.single i 1) 0 = QTorusAlgebra.act q V (QTorusAlgebra.Q (q : R) i) := by
  have h1 : QTorusAlgebra.act q V (QTorusAlgebra.Q (q : R) i) =
      QTorusAlgebra.letterOp q V (Sum.inl (Sum.inl i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine LinearMap.ext fun f => funext fun n => ?_
  have h2 : ∑ j, (Pi.single i (1 : ℤ) : ι → ℤ) j * n j = 1 * n i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  rw [h1]
  change q ^ (∑ j, (Pi.single i (1 : ℤ) : ι → ℤ) j * n j) • f (n + 0) =
    ((q ^ (1 * n i) : Rˣ) : R) • f n
  rw [h2, add_zero, Units.smul_def]

/-- The monomial with the exponents `0` and `e_i` is the action of the generator `E i`. -/
theorem qWeylMonomial_zero_single (q : Rˣ) (i : ι) :
    qWeylMonomial q 0 (Pi.single i 1) = QTorusAlgebra.act q V (QTorusAlgebra.E (q : R) i) := by
  have h1 : QTorusAlgebra.act q V (QTorusAlgebra.E (q : R) i) =
      QTorusAlgebra.letterOp q V (Sum.inl (Sum.inr i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [h1]
  change q ^ (∑ j, (0 : ι → ℤ) j * n j) • f (n + Pi.single i 1) = f (n + Pi.single i 1)
  simp

end Monomial

section Filtration

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

/-- The step `F_0 f` is spanned by `f`. -/
theorem qWeylFiltration_zero (q : Rˣ) (f : (ι → ℤ) → V) :
    qWeylFiltration q f 0 = Submodule.span R {f} := by
  rw [qWeylFiltration]
  congr 1
  ext g
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, β, h, rfl⟩
    have hα : ∀ i, α i = 0 := fun i =>
      (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ : ∀ i, β i = 0 := fun i =>
      (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    funext n
    rw [qWeylMonomial_apply]
    simp only [hα, hβ, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zpow_zero, one_smul]
    exact congrArg f (add_zero n)
  · rintro rfl
    refine ⟨0, 0, by simp, funext fun n => ?_⟩
    rw [qWeylMonomial_apply]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zpow_zero, one_smul]
    exact congrArg g (add_zero n).symm

/-- The steps of the filtration increase. -/
theorem qWeylFiltration_mono (q : Rˣ) (f : (ι → ℤ) → V) : Monotone (qWeylFiltration q f) :=
  fun _ _ hm => Submodule.span_mono fun _ ⟨α, β, h, hg⟩ => ⟨α, β, h.trans hm, hg⟩

/-- A monomial of total degree at most `k` carries the step `F_m f` to the step `F_(k + m) f`. -/
theorem qWeylMonomial_mem (q : Rˣ) (f : (ι → ℤ) → V) {k m : ℕ} (α β : ι → ℕ)
    (h : ∑ i, α i + ∑ i, β i ≤ k) {g : (ι → ℤ) → V} (hg : g ∈ qWeylFiltration q f m) :
    qWeylMonomial q (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) g ∈
      qWeylFiltration q f (k + m) := by
  suffices hle : qWeylFiltration q f m ≤ (qWeylFiltration q f (k + m)).comap
      (qWeylMonomial q (fun i => (α i : ℤ)) (fun i => (β i : ℤ))) from hle hg
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α', β', h', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Module.End.mul_apply, qWeylMonomial_mul,
    LinearMap.smul_apply, Units.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨α + α', β + β', ?_, ?_⟩)
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  · congr 2

variable [DecidableEq ι]

/-- The value of an operator of the `q`-Weyl algebra at a function on `ℤ ^ r`. -/
noncomputable def evalAt (q : Rˣ) (f : (ι → ℤ) → V) :
    QWeylAlgebra R (q : R) ι →ₗ[R] ((ι → ℤ) → V) :=
  (LinearMap.applyₗ f).comp
    (QWeylAlgebra.latticeToEnd V q (zpowersHom Rˣ q) (by simp)).toLinearMap

/-- The generator `Q i` of the `q`-Weyl algebra acts as the monomial with exponents `e_i`, `0`. -/
theorem evalAt_Q_mul (q : Rˣ) (f : (ι → ℤ) → V) (i : ι) (P : QWeylAlgebra R (q : R) ι) :
    evalAt q f (QWeylAlgebra.Q (q : R) i * P) =
      qWeylMonomial q (Pi.single i 1) 0 (evalAt q f P) := by
  funext n
  have h : ∑ j, (Pi.single i (1 : ℤ) : ι → ℤ) j * n j = n i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]
  rw [qWeylMonomial_apply, h, add_zero]
  simp [evalAt, QWeylAlgebra.latticeToEnd, QWeylAlgebra.lift_Q, QWeylAlgebra.latticeMulOp,
    Units.smul_def]

/-- The generator `E i` of the `q`-Weyl algebra acts as the monomial with exponents `0`, `e_i`. -/
theorem evalAt_E_mul (q : Rˣ) (f : (ι → ℤ) → V) (i : ι) (P : QWeylAlgebra R (q : R) ι) :
    evalAt q f (QWeylAlgebra.E (q : R) i * P) =
      qWeylMonomial q 0 (Pi.single i 1) (evalAt q f P) := by
  funext n
  rw [qWeylMonomial_apply]
  simp [evalAt, QWeylAlgebra.latticeToEnd, QWeylAlgebra.lift_E, QWeylAlgebra.latticeShiftOp]

/-- The generators carry the values of operators of degree at most `m` to such values for
`m + 1`. -/
theorem mem_map_degreeLE_succ (q : Rˣ) (f : (ι → ℤ) → V) (m : ℕ) (x : ι ⊕ ι)
    {g : (ι → ℤ) → V} (hg : g ∈ (QWeylAlgebra.degreeLE (q : R) ι m).map (evalAt q f)) :
    qWeylMonomial q (Sum.elim (fun i => Pi.single i 1) 0 x)
      (Sum.elim 0 (fun i => Pi.single i 1) x) g ∈
      (QWeylAlgebra.degreeLE (q : R) ι (m + 1)).map (evalAt q f) := by
  suffices hle : (QWeylAlgebra.degreeLE (q : R) ι m).map (evalAt q f) ≤
      ((QWeylAlgebra.degreeLE (q : R) ι (m + 1)).map (evalAt q f)).comap
        (qWeylMonomial q (Sum.elim (fun i => Pi.single i 1) 0 x)
          (Sum.elim 0 (fun i => Pi.single i 1) x)) from hle hg
  rw [QWeylAlgebra.degreeLE, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨x :: l, by simpa using hl, rfl⟩, ?_⟩
  rw [List.map_cons, List.prod_cons]
  rcases x with i | i
  · exact evalAt_Q_mul q f i _
  · exact evalAt_E_mul q f i _

/-- The filtration agrees with the filtration of the `q`-Weyl algebra by total degree: `F_m f`
consists of the values at `f` of the operators of total degree at most `m`. -/
theorem qWeylFiltration_eq_map (q : Rˣ) (f : (ι → ℤ) → V) (m : ℕ) :
    qWeylFiltration q f m = (QWeylAlgebra.degreeLE (q : R) ι m).map (evalAt q f) := by
  have hone : evalAt q f 1 = f := by simp [evalAt]
  have hle : ∀ (α : ι → ℕ) (i : ι), α i ≠ 0 → ∃ α' : ι → ℕ, α = Pi.single i 1 + α' := by
    intro α i hi
    refine ⟨α - Pi.single i 1, (add_tsub_cancel_of_le fun j => ?_).symm⟩
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      exact Nat.one_le_iff_ne_zero.2 hi
    · rw [Pi.single_eq_of_ne hj]
      exact Nat.zero_le _
  have hcast : ∀ (α : ι → ℕ) (i : ι), (fun j => (((Pi.single i 1 + α : ι → ℕ) j : ℕ) : ℤ)) =
      Pi.single i 1 + fun j => (α j : ℤ) := by
    intro α i
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  have hsum : ∀ (α : ι → ℕ) (i : ι), ∑ j, (Pi.single i 1 + α : ι → ℕ) j = 1 + ∑ j, α j := by
    intro α i
    simp [Finset.sum_add_distrib]
  apply le_antisymm
  · suffices h : ∀ (k : ℕ) (α β : ι → ℕ), ∑ i, α i + ∑ i, β i = k →
        qWeylMonomial q (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) f ∈
          (QWeylAlgebra.degreeLE (q : R) ι k).map (evalAt q f) by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨α, β, hm, rfl⟩
      refine Submodule.map_mono (Submodule.span_mono ?_) (h _ α β rfl)
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨l, hl.trans hm, rfl⟩
    intro k
    induction k with
    | zero =>
      intro α β h
      have hα : (fun i => (α i : ℤ)) = 0 := funext fun i => Int.natCast_eq_zero.2
        (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, α i = 0) i (Finset.mem_univ i))
      have hβ : (fun i => (β i : ℤ)) = 0 := funext fun i => Int.natCast_eq_zero.2
        (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, β i = 0) i (Finset.mem_univ i))
      refine ⟨1, Submodule.subset_span ⟨[], le_rfl, rfl⟩, ?_⟩
      funext n
      rw [hone, hα, hβ, qWeylMonomial_apply]
      simp
    | succ k ih =>
      intro α β h
      by_cases hα : ∃ i, α i ≠ 0
      · obtain ⟨i, hi⟩ := hα
        obtain ⟨α', rfl⟩ := hle α i hi
        rw [hsum] at h
        have h1 := mem_map_degreeLE_succ q f k (Sum.inl i) (ih α' β (by omega))
        rw [← Module.End.mul_apply, Sum.elim_inl, Sum.elim_inl, qWeylMonomial_mul] at h1
        rw [hcast]
        simpa using h1
      · have hα0 : α = 0 := funext fun i => not_not.1 fun hi => hα ⟨i, hi⟩
        subst hα0
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show ∑ i, β i ≠ 0 by simp at h; omega)
        obtain ⟨β', rfl⟩ := hle β i hi
        rw [hsum] at h
        have h1 := mem_map_degreeLE_succ q f k (Sum.inr i) (ih 0 β' (by omega))
        rw [← Module.End.mul_apply, Sum.elim_inr, Sum.elim_inr, qWeylMonomial_mul] at h1
        rw [hcast]
        simpa using h1
  · rw [QWeylAlgebra.degreeLE, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine qWeylFiltration_mono q f hl ?_
    clear hl
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, hone, List.length_nil, qWeylFiltration_zero]
      exact Submodule.mem_span_singleton_self f
    | cons x l ih =>
      have hz : (fun i => ((0 : ι → ℕ) i : ℤ)) = 0 := rfl
      have hs : ∀ i : ι, (fun j => ((Pi.single i 1 : ι → ℕ) j : ℤ)) = Pi.single i 1 := by
        intro i
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj]
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      rcases x with i | i
      · have h1 := qWeylMonomial_mem q f (k := 1) (Pi.single i 1) 0 (by simp) ih
        rw [hs, hz] at h1
        rw [Sum.elim_inl, evalAt_Q_mul]
        exact h1
      · have h1 := qWeylMonomial_mem q f (k := 1) 0 (Pi.single i 1) (by simp) ih
        rw [hs, hz] at h1
        rw [Sum.elim_inr, evalAt_E_mul]
        exact h1

/-- The monomials `Q ^ a E ^ b` of the `q`-Weyl algebra with exponents in `ℕ ^ r` act on the
functions on `ℤ ^ r` as the operators `qWeylMonomial`. -/
theorem evalAt_monomial (q : Rˣ) (f : (ι → ℤ) → V) (a b : ι → ℕ) :
    evalAt q f (QWeyl.monomial (q : R) a b) =
      qWeylMonomial q (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) f := by
  have hind : ∀ p : (ι → ℕ) → Prop, p 0 → (∀ i a, p a → p (Pi.single i 1 + a)) → ∀ a, p a := by
    intro p h0 h1 a
    induction hk : ∑ i, a i generalizing a with
    | zero =>
      rwa [show a = 0 from funext fun i => Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ i)]
    | succ k ih =>
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, a i ≠ 0 by omega)
      have h2 : Pi.single i 1 + (a - Pi.single i 1) = a := add_tsub_cancel_of_le fun j => by
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same]
          exact Nat.one_le_iff_ne_zero.2 hi
        · rw [Pi.single_eq_of_ne hj]
          exact Nat.zero_le _
      have h3 : ∑ j, a j = 1 + ∑ j, (a - Pi.single i 1 : ι → ℕ) j := by
        conv_lhs => rw [← h2]
        simp [Finset.sum_add_distrib]
      rw [← h2]
      exact h1 i _ (ih _ (by omega))
  have hcast : ∀ (i : ι) (a : ι → ℕ), (fun j => (((Pi.single i 1 + a : ι → ℕ) j : ℕ) : ℤ)) =
      Pi.single i 1 + fun j => (a j : ℤ) := by
    intro i a
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  have hone : evalAt q f 1 = f := by simp [evalAt]
  have hz : (fun i => ((0 : ι → ℕ) i : ℤ)) = 0 := rfl
  rw [QWeyl.monomial]
  refine hind (fun a => evalAt q f (QWeyl.powQ (q : R) a * QWeyl.powE (q : R) b) =
    qWeylMonomial q (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) f) ?_ (fun i a ha => ?_) a
  · rw [QWeyl.powQ_zero, one_mul]
    refine hind (fun b => evalAt q f (QWeyl.powE (q : R) b) =
      qWeylMonomial q (fun i => ((0 : ι → ℕ) i : ℤ)) (fun i => (b i : ℤ)) f) ?_
      (fun i b hb => ?_) b
    · rw [QWeyl.powE_zero, hone, hz, qWeylMonomial_zero_zero, Module.End.one_apply]
    · rw [QWeyl.powE_add, QWeyl.powE_single, pow_one, evalAt_E_mul, hb, ← Module.End.mul_apply,
        qWeylMonomial_mul, hcast, hz]
      simp
  · rw [QWeyl.powQ_add, QWeyl.powQ_single, pow_one, mul_assoc, evalAt_Q_mul, ha,
      ← Module.End.mul_apply, qWeylMonomial_mul, hcast]
    simp

end Filtration

section Values

/-- The unit `2` of `ℚ`. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The functions `n ↦ 2 ^ (a n)` on `ℤ`, for `a` in `ℕ`, are linearly independent over `ℚ`. -/
theorem linearIndependent_two_zpow :
    LinearIndependent ℚ fun (a : ℕ) (n : Unit → ℤ) => ((two ^ ((a : ℤ) * n ()) : ℚˣ) : ℚ) := by
  let χ : ℕ → (Multiplicative (Unit → ℤ) →* ℚ) := fun a =>
    { toFun := fun n => ((two ^ ((a : ℤ) * n.toAdd ()) : ℚˣ) : ℚ)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, Pi.add_apply, mul_add, zpow_add, Units.val_mul] }
  have hχ : Function.Injective χ := by
    intro a b h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd fun _ => 1)
    have h2 : (2 : ℚ) ^ a = 2 ^ b := by simpa [χ] using h1
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast h2)
  exact (linearIndependent_monoidHom (Multiplicative (Unit → ℤ)) ℚ).comp χ hχ

/-- The function `n ↦ 1` on `ℤ`, over `ℚ` with `q = 2`: the step `F_m` has dimension `m + 1`, as
the functions `n ↦ 2 ^ (a n)`, `a ≤ m`, form a basis of it. -/
theorem finrank_qWeylFiltration_one (m : ℕ) :
    Module.finrank ℚ (qWeylFiltration two (fun _ : Unit → ℤ => (1 : ℚ)) m) = m + 1 := by
  have h : qWeylFiltration two (fun _ : Unit → ℤ => (1 : ℚ)) m = Submodule.span ℚ
      (Set.range fun (a : Fin (m + 1)) (n : Unit → ℤ) =>
        ((two ^ (((a : ℕ) : ℤ) * n ()) : ℚˣ) : ℚ)) := by
    rw [qWeylFiltration]
    congr 1
    ext g
    constructor
    · rintro ⟨α, β, hm, rfl⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at hm
      refine ⟨⟨α (), by have : α default = α () := rfl; omega⟩, ?_⟩
      funext n
      rw [qWeylMonomial_apply]
      simp [Units.smul_def]
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ => a, 0, by simpa using Nat.lt_succ_iff.1 a.2, ?_⟩
      funext n
      rw [qWeylMonomial_apply]
      simp [Units.smul_def]
  rw [h]
  exact (finrank_span_eq_card (linearIndependent_two_zpow.comp _ Fin.val_injective)).trans
    (Fintype.card_fin _)

/-- The functions `n ↦ 2 ^ (a n) e_(n + b)` on `ℤ` with values in the free module on `ℤ`, for `a`
and `b` in `ℕ`, are linearly independent over `ℚ`. -/
theorem linearIndependent_two_zpow_single :
    LinearIndependent ℚ fun (x : (_ : ℕ) × ℕ) (n : Unit → ℤ) =>
      (two ^ ((x.2 : ℤ) * n ()) : ℚˣ) • Finsupp.single (n () + (x.1 : ℤ)) (1 : ℚ) := by
  let Φ : ((Unit → ℤ) → (ℤ →₀ ℚ)) →ₗ[ℚ] (ℕ → (Unit → ℤ) → ℚ) :=
    { toFun := fun h b n => h n (n () + b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : ∀ h b n, Φ h b n = h n (n () + (b : ℤ)) := fun _ _ _ => rfl
  have h1 : LinearIndependent ℚ fun x : (_ : ℕ) × ℕ => (Pi.single x.1 fun n : Unit → ℤ =>
      ((two ^ ((x.2 : ℤ) * n ()) : ℚˣ) : ℚ) : ℕ → (Unit → ℤ) → ℚ) :=
    Pi.linearIndependent_single (fun (_ : ℕ) (a : ℕ) (n : Unit → ℤ) =>
      ((two ^ ((a : ℤ) * n ()) : ℚˣ) : ℚ)) fun _ => linearIndependent_two_zpow
  refine LinearIndependent.of_comp Φ ?_
  refine (congrArg (fun v => LinearIndependent ℚ v) ?_).mpr h1
  funext x b n
  rw [Function.comp_apply, hΦ]
  by_cases hb : b = x.1
  · subst hb
    simp [Units.smul_def]
  · simp [Units.smul_def, Ne.symm hb]

/-- The function `n ↦ e_n` on `ℤ` with values in the free module on `ℤ`, over `ℚ` with `q = 2`:
the step `F_m` has dimension `(m + 1) (m + 2) / 2`, the number of all monomials of degree at most
`m`. -/
theorem finrank_qWeylFiltration_single (m : ℕ) :
    Module.finrank ℚ (qWeylFiltration two
      (fun n : Unit → ℤ => Finsupp.single (n ()) (1 : ℚ)) m) = (m + 1) * (m + 2) / 2 := by
  let e : (b : Fin (m + 1)) × Fin (m + 1 - b) → (_ : ℕ) × ℕ := fun x => ⟨x.1, x.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ ⟨⟨b', hb'⟩, ⟨a', ha'⟩⟩ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have h : qWeylFiltration two (fun n : Unit → ℤ => Finsupp.single (n ()) (1 : ℚ)) m =
      Submodule.span ℚ (Set.range fun (x : (b : Fin (m + 1)) × Fin (m + 1 - b)) (n : Unit → ℤ) =>
        (two ^ (((e x).2 : ℤ) * n ()) : ℚˣ) • Finsupp.single (n () + ((e x).1 : ℤ)) (1 : ℚ)) := by
    rw [qWeylFiltration]
    congr 1
    ext g
    constructor
    · rintro ⟨α, β, hm, rfl⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at hm
      have hα : α default = α () := rfl
      have hβ : β default = β () := rfl
      refine ⟨⟨⟨β (), by omega⟩, ⟨α (), by simp only; omega⟩⟩, ?_⟩
      funext n
      rw [qWeylMonomial_apply]
      simp [e]
    · rintro ⟨⟨⟨b, hb⟩, ⟨a, ha⟩⟩, rfl⟩
      simp only at ha
      refine ⟨fun _ => a, fun _ => b, by simp; omega, ?_⟩
      funext n
      rw [qWeylMonomial_apply]
      simp [e]
  rw [h]
  refine (finrank_span_eq_card (linearIndependent_two_zpow_single.comp e he)).trans ?_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun b => m + 1 - b) (m + 1),
    ← Finset.sum_range_reflect (fun b => m + 1 - b) (m + 1)]
  have h1 : ∑ j ∈ Finset.range (m + 1), (m + 1 - (m + 1 - 1 - j)) =
      ∑ j ∈ Finset.range (m + 1), (j + 1) :=
    Finset.sum_congr rfl fun j hj => by have := Finset.mem_range.1 hj; omega
  have h2 := Finset.sum_range_succ' (fun i => i) (m + 1)
  rw [Finset.sum_range_id] at h2
  rw [h1]
  simp only [add_zero] at h2
  rw [← h2, mul_comm]
  rfl

end Values

end Published3.MonomialFiltrationTest
