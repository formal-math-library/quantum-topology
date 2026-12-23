import Canon.QHolonomic.QTorusAlgebra
import Canon.QHolonomic.RecursionIdeal
import Canon.Lemmas.QHolonomic.Relations
import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the `q`-torus algebra and its action on functions on `ℤ^r`

The relations of the generators of `QHolonomic.QTorusAlgebra`, the values of the action
`QHolonomic.QTorusAlgebra.act` on the generators and their inverses, the failure of
commutativity, the source's setting `ℤ[q, q⁻¹]`, and the agreement with the older presentation
`QTorusAlgebra` of the library.
-/

namespace QHolonomic

namespace QTorusAlgebraSanity

open QHolonomic.QTorusAlgebra LaurentPolynomial

section Relations

variable {R : Type*} [CommRing R] {ι : Type*}

/-- `E i * Q i = q • (Q i * E i)` in the `q`-torus algebra. -/
theorem E_mul_Q (q : R) (i : ι) : E q i * Q q i = q • (Q q i * E q i) := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι)
    (Or.inl ⟨_, _, Or.inl ⟨i, rfl, rfl⟩, rfl, rfl⟩)
  simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- `Q i` commutes with `E j` for `i ≠ j`. -/
theorem Q_mul_E (q : R) {i j : ι} (hij : i ≠ j) : Q q i * E q j = E q j * Q q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι)
    (Or.inl ⟨_, _, Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩), rfl, rfl⟩)
  simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- The generators `Q i` commute with each other. -/
theorem Q_mul_Q (q : R) (i j : ι) : Q q i * Q q j = Q q j * Q q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι)
    (Or.inl ⟨_, _, Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)), rfl, rfl⟩)
  simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- The generators `E i` commute with each other. -/
theorem E_mul_E (q : R) (i j : ι) : E q i * E q j = E q j * E q i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι)
    (Or.inl ⟨_, _, Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)), rfl, rfl⟩)
  simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- `Qinv i` is a right inverse of `Q i`. -/
theorem Q_mul_Qinv (q : R) (i : ι) : Q q i * Qinv q i = 1 := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inl ⟨Sum.inl i, rfl, rfl⟩))
  rw [map_mul, map_one] at h
  exact h

/-- `Qinv i` is a left inverse of `Q i`. -/
theorem Qinv_mul_Q (q : R) (i : ι) : Qinv q i * Q q i = 1 := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inr ⟨Sum.inl i, rfl, rfl⟩))
  rw [map_mul, map_one] at h
  exact h

/-- `Einv i` is a right inverse of `E i`. -/
theorem E_mul_Einv (q : R) (i : ι) : E q i * Einv q i = 1 := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inl ⟨Sum.inr i, rfl, rfl⟩))
  rw [map_mul, map_one] at h
  exact h

/-- `Einv i` is a left inverse of `E i`. -/
theorem Einv_mul_E (q : R) (i : ι) : Einv q i * E q i = 1 := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ι) (Or.inr (Or.inr ⟨Sum.inr i, rfl, rfl⟩))
  rw [map_mul, map_one] at h
  exact h

/-- The generator `Q i` is a unit of the `q`-torus algebra: it can be cancelled on the left and
on the right. -/
theorem isUnit_Q (q : R) (i : ι) : IsUnit (Q q i) :=
  ⟨⟨Q q i, Qinv q i, Q_mul_Qinv q i, Qinv_mul_Q q i⟩, rfl⟩

/-- The generator `E i` is a unit of the `q`-torus algebra. -/
theorem isUnit_E (q : R) (i : ι) : IsUnit (E q i) :=
  ⟨⟨E q i, Einv q i, E_mul_Einv q i, Einv_mul_E q i⟩, rfl⟩

/-- **An element `q` that is not a unit of `R`.**  With an index `i` the image of `q` is a unit
of the `q`-torus algebra, being `E i * Q i * (Einv i * Qinv i)`: for `q` not a unit of `R` the
algebra is one over the ring `R` with `q` inverted, and the source's `q` is a unit. -/
theorem isUnit_algebraMap (q : R) (i : ι) : IsUnit (algebraMap R (QTorusAlgebra R q ι) q) := by
  have h : E q i * Q q i * (Einv q i * Qinv q i) = algebraMap R (QTorusAlgebra R q ι) q := by
    rw [E_mul_Q, smul_mul_assoc, mul_assoc, ← mul_assoc (E q i), E_mul_Einv, one_mul, Q_mul_Qinv,
      Algebra.algebraMap_eq_smul_one]
  rw [← h]
  exact ((isUnit_E q i).mul (isUnit_Q q i)).mul
    (IsUnit.mul ⟨⟨Einv q i, E q i, Einv_mul_E q i, E_mul_Einv q i⟩, rfl⟩
      ⟨⟨Qinv q i, Q q i, Qinv_mul_Q q i, Q_mul_Qinv q i⟩, rfl⟩)

/-- The universal property of the `q`-torus algebra: families `fQ`, `fE` in an `R`-algebra `B`
that satisfy the relations of the `q`-Weyl algebra and have two-sided inverses `gQ`, `gE` are
the values on the generators of exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (q : R) (fQ fE gQ gE : ι → B)
    (hEQ : ∀ i, fE i * fQ i = q • (fQ i * fE i))
    (hQE : ∀ i j, i ≠ j → fQ i * fE j = fE j * fQ i)
    (hQQ : ∀ i j, fQ i * fQ j = fQ j * fQ i) (hEE : ∀ i j, fE i * fE j = fE j * fE i)
    (hQ1 : ∀ i, fQ i * gQ i = 1) (hQ2 : ∀ i, gQ i * fQ i = 1)
    (hE1 : ∀ i, fE i * gE i = 1) (hE2 : ∀ i, gE i * fE i = 1) :
    ∃! φ : QTorusAlgebra R q ι →ₐ[R] B, (∀ i, φ (Q q i) = fQ i) ∧ ∀ i, φ (E q i) = fE i := by
  have hv : ∀ ⦃x y : FreeAlgebra R ((ι ⊕ ι) ⊕ (ι ⊕ ι))⦄, Rel q ι x y →
      FreeAlgebra.lift R (Sum.elim (Sum.elim fQ fE) (Sum.elim gQ gE)) x =
        FreeAlgebra.lift R (Sum.elim (Sum.elim fQ fE) (Sum.elim gQ gE)) y := by
    intro x y h
    rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · rcases hab with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
      · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hEQ i
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hQE i j hij
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        exact hQQ i j
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hEE i j
    · rcases g with i | i
      · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hQ1 i
      · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hE1 i
    · rcases g with i | i
      · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hQ2 i
      · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hE2 i
  have key : ∀ φ : QTorusAlgebra R q ι →ₐ[R] B, (∀ i, φ (Q q i) = fQ i) →
      (∀ i, φ (E q i) = fE i) → (∀ i, φ (Qinv q i) = gQ i) ∧ ∀ i, φ (Einv q i) = gE i := by
    intro φ hQ hE
    refine ⟨fun i => ?_, fun i => ?_⟩
    · calc φ (Qinv q i) = φ (Qinv q i) * (fQ i * gQ i) := by rw [hQ1, mul_one]
        _ = φ (Qinv q i * Q q i) * gQ i := by rw [map_mul, hQ, mul_assoc]
        _ = gQ i := by rw [Qinv_mul_Q, map_one, one_mul]
    · calc φ (Einv q i) = φ (Einv q i) * (fE i * gE i) := by rw [hE1, mul_one]
        _ = φ (Einv q i * E q i) * gE i := by rw [map_mul, hE, mul_assoc]
        _ = gE i := by rw [Einv_mul_E, map_one, one_mul]
  obtain ⟨φ₀, hφ⟩ : ∃ φ₀ : QTorusAlgebra R q ι →ₐ[R] B, ∀ g : (ι ⊕ ι) ⊕ (ι ⊕ ι),
      φ₀ (RingQuot.mkAlgHom R (Rel q ι) (FreeAlgebra.ι R g)) =
        Sum.elim (Sum.elim fQ fE) (Sum.elim gQ gE) g :=
    ⟨RingQuot.liftAlgHom R ⟨_, hv⟩, fun g =>
      (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  refine ⟨φ₀, ⟨fun i => hφ (Sum.inl (Sum.inl i)), fun i => hφ (Sum.inl (Sum.inr i))⟩,
    fun ψ hψ => ?_⟩
  have h1 := key ψ hψ.1 hψ.2
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  rcases g with (i | i) | (i | i)
  · exact (hψ.1 i).trans (hφ (Sum.inl (Sum.inl i))).symm
  · exact (hψ.2 i).trans (hφ (Sum.inl (Sum.inr i))).symm
  · exact (h1.1 i).trans (hφ (Sum.inr (Sum.inl i))).symm
  · exact (h1.2 i).trans (hφ (Sum.inr (Sum.inr i))).symm

/-- With no indices (`r = 0`, outside the source's `r ≥ 1`) the `q`-torus algebra is the ground
ring: the structure map `R → QTorusAlgebra R q ι` is bijective for `ι` empty. -/
theorem algebraMap_bijective_of_isEmpty [IsEmpty ι] (q : R) :
    Function.Bijective (algebraMap R (QTorusAlgebra R q ι)) := by
  obtain ⟨φ, -, -⟩ := existsUnique_algHom (B := R) (ι := ι) q isEmptyElim isEmptyElim isEmptyElim
    isEmptyElim (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · have h2 := congrArg φ h
    rwa [AlgHom.commutes, AlgHom.commutes] at h2
  · obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel q ι) y
    induction x using FreeAlgebra.induction with
    | grade0 r => exact ⟨r, (AlgHom.commutes _ r).symm⟩
    | grade1 g => exact isEmptyElim g
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; exact (map_add _ x y).symm⟩
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb]; exact (map_mul _ x y).symm⟩

/-- The map from the `q`-Weyl algebra to the `q`-torus algebra that sends the generators `Q i`,
`E i` to the generators of the same name: the two algebras have the same relations. -/
noncomputable def ofWeyl (q : R) (ι : Type*) : QWeylAlgebra R q ι →ₐ[R] QTorusAlgebra R q ι :=
  QWeylAlgebra.lift (Sum.elim (Q q) (E q)) (by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      exact E_mul_Q q i
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      exact Q_mul_E q hij
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact Q_mul_Q q i j
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      exact E_mul_E q i j)

end Relations

section Action

/-- The action of the generator `Q i`: the value at `n` is multiplied by `q ^ n i`. -/
theorem act_Q_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (Q (q : R) i) f n = ((q ^ n i : Rˣ) : R) • f n := by
  have h : act q M (Q (q : R) i) = letterOp q M (Sum.inl (Sum.inl i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  rw [h]
  simp only [letterOp, scaleOp, LinearMap.coe_mk, AddHom.coe_mk, one_mul]

/-- The action of the generator `E i`: the `i`-th argument is shifted by one,
`(E i • f) n = f (n + e_i)`. -/
theorem act_E_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (E (q : R) i) f n = f (n + Pi.single i 1) := by
  have h : act q M (E (q : R) i) = letterOp q M (Sum.inl (Sum.inr i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  rw [h]
  rfl

/-- The action of the inverse of `Q i`: the value at `n` is multiplied by `q ^ (-n i)`. -/
theorem act_Qinv_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (Qinv (q : R) i) f n = ((q ^ (-n i) : Rˣ) : R) • f n := by
  have h : act q M (Qinv (q : R) i) = letterOp q M (Sum.inr (Sum.inl i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  rw [h]
  simp only [letterOp, scaleOp, LinearMap.coe_mk, AddHom.coe_mk, neg_mul, one_mul]

/-- The action of the inverse of `E i`: the `i`-th argument is shifted back by one. -/
theorem act_Einv_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (Einv (q : R) i) f n = f (n - Pi.single i 1) := by
  have h : act q M (Einv (q : R) i) = letterOp q M (Sum.inr (Sum.inr i)) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  rw [h]
  simp only [letterOp, shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_neg, sub_eq_add_neg]

/-- The operator of `E i * Q i`: `((E i * Q i) • f) n = q ^ (n i + 1) • f (n + e_i)`. -/
theorem act_E_mul_Q_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (E (q : R) i * Q (q : R) i) f n =
      ((q ^ (n i + 1) : Rˣ) : R) • f (n + Pi.single i 1) := by
  rw [map_mul, Module.End.mul_apply, act_E_apply, act_Q_apply, Pi.add_apply, Pi.single_eq_same]

/-- The operator of `Q i * E i`: `((Q i * E i) • f) n = q ^ n i • f (n + e_i)`. -/
theorem act_Q_mul_E_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ) :
    act q M (Q (q : R) i * E (q : R) i) f n = ((q ^ n i : Rˣ) : R) • f (n + Pi.single i 1) := by
  rw [map_mul, Module.End.mul_apply, act_Q_apply, act_E_apply]

/-- The normally ordered monomials act by
`((Q i ^ a * E i ^ b) • f) n = q ^ (a * n i) • f (n + b e_i)`. -/
theorem act_Q_pow_mul_E_pow_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] (i : ι) (a b : ℕ) (f : (ι → ℤ) → M)
    (n : ι → ℤ) :
    act q M (Q (q : R) i ^ a * E (q : R) i ^ b) f n =
      ((q ^ ((a : ℤ) * n i) : Rˣ) : R) • f (n + Pi.single i (b : ℤ)) := by
  have hE : ∀ (b : ℕ) (f : (ι → ℤ) → M) (n : ι → ℤ),
      act q M (E (q : R) i ^ b) f n = f (n + Pi.single i (b : ℤ)) := by
    intro b
    induction b with
    | zero => intro f n; simp
    | succ b ih =>
      intro f n
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, act_E_apply, add_assoc, ← Pi.single_add]
      push_cast
      rfl
  have hQ : ∀ (a : ℕ) (f : (ι → ℤ) → M) (n : ι → ℤ),
      act q M (Q (q : R) i ^ a) f n = ((q ^ ((a : ℤ) * n i) : Rˣ) : R) • f n := by
    intro a
    induction a with
    | zero => intro f n; simp
    | succ a ih =>
      intro f n
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, act_Q_apply, smul_smul, ← Units.val_mul,
        ← zpow_add]
      push_cast
      rw [add_one_mul]
  rw [map_mul, Module.End.mul_apply, hQ, hE]

/-- Something that fails: the algebra is not commutative.  For `q ≠ 1` the operators of
`E i * Q i` and `Q i * E i` on the functions with values in `R` differ, so that
`E i * Q i ≠ Q i * E i`. -/
theorem act_E_mul_Q_ne {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (hq : (q : R) ≠ 1) (i : ι) :
    act q R (E (q : R) i * Q (q : R) i) ≠ act q R (Q (q : R) i * E (q : R) i) ∧
      E (q : R) i * Q (q : R) i ≠ Q (q : R) i * E (q : R) i := by
  have h1 : act q R (E (q : R) i * Q (q : R) i) ≠ act q R (Q (q : R) i * E (q : R) i) := by
    intro h
    have h2 := congrFun (LinearMap.congr_fun h (fun _ => 1)) 0
    rw [act_E_mul_Q_apply, act_Q_mul_E_apply] at h2
    simp only [Pi.zero_apply, zero_add, zpow_one, zpow_zero, Units.val_one, smul_eq_mul,
      mul_one] at h2
    exact hq h2
  exact ⟨h1, fun h => h1 (by rw [h])⟩

/-- The ground ring embeds: for a unit `q` the structure map `R → QTorusAlgebra R q ι` is
injective, since a scalar `c` acts on the functions with values in `R` as the multiplication by
`c`.  In particular the algebra is not the zero ring unless `R` is. -/
theorem algebraMap_injective {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) :
    Function.Injective (algebraMap R (QTorusAlgebra R (q : R) ι)) := by
  intro a b h
  have h2 := congrArg (fun x => act q R x (fun _ => 1) 0) h
  simpa only [AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    mul_one] using h2

/-- The operators of `Q i` and of its inverse are inverse to each other, and so are those of
`E i` and of its inverse. -/
theorem act_inv {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i : ι) :
    act q M (Q (q : R) i) * act q M (Qinv (q : R) i) = 1 ∧
      act q M (Qinv (q : R) i) * act q M (Q (q : R) i) = 1 ∧
      act q M (E (q : R) i) * act q M (Einv (q : R) i) = 1 ∧
      act q M (Einv (q : R) i) * act q M (E (q : R) i) = 1 := by
  simp only [← map_mul, Q_mul_Qinv, Qinv_mul_Q, E_mul_Einv, Einv_mul_E, map_one, and_self]

/-- The relations of the `q`-torus algebra, and their image under the action: the generators
`Q i`, `E i` satisfy the relations of the `q`-Weyl algebra and have two-sided inverses, and the
operators of `E i` and `Q i` satisfy `E i ∘ Q i = q • (Q i ∘ E i)`. -/
theorem act_relations {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] (i j : ι) :
    (E (q : R) i * Q (q : R) i = (q : R) • (Q (q : R) i * E (q : R) i) ∧
      Q (q : R) i * Q (q : R) j = Q (q : R) j * Q (q : R) i ∧
      E (q : R) i * E (q : R) j = E (q : R) j * E (q : R) i ∧
      (i ≠ j → Q (q : R) i * E (q : R) j = E (q : R) j * Q (q : R) i) ∧
      Q (q : R) i * Qinv (q : R) i = 1 ∧ Qinv (q : R) i * Q (q : R) i = 1 ∧
      E (q : R) i * Einv (q : R) i = 1 ∧ Einv (q : R) i * E (q : R) i = 1) ∧
      act q M (E (q : R) i) * act q M (Q (q : R) i) =
        (q : R) • (act q M (Q (q : R) i) * act q M (E (q : R) i)) :=
  ⟨⟨E_mul_Q _ i, Q_mul_Q _ i j, E_mul_E _ i j, fun hij => Q_mul_E _ hij, Q_mul_Qinv _ i,
    Qinv_mul_Q _ i, E_mul_Einv _ i, Einv_mul_E _ i⟩, by
    rw [← map_mul, ← map_mul, ← map_smul, E_mul_Q]⟩

/-- The action is determined by the two formulas of the source: an algebra map from the
`q`-torus algebra to the operators on the functions on `ℤ^r` under which `Q i` multiplies the
value at `n` by `q ^ n i` and `E i` shifts the `i`-th argument by one is the action `act`. -/
theorem eq_act_of_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M]
    (φ : QTorusAlgebra R (q : R) ι →ₐ[R] Module.End R ((ι → ℤ) → M))
    (hQ : ∀ (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ),
      φ (Q (q : R) i) f n = ((q ^ n i : Rˣ) : R) • f n)
    (hE : ∀ (i : ι) (f : (ι → ℤ) → M) (n : ι → ℤ), φ (E (q : R) i) f n = f (n + Pi.single i 1)) :
    φ = act q M := by
  have h := existsUnique_algHom (B := Module.End R ((ι → ℤ) → M)) (q : R)
    (fun i => act q M (Q (q : R) i)) (fun i => act q M (E (q : R) i))
    (fun i => act q M (Qinv (q : R) i)) (fun i => act q M (Einv (q : R) i))
    (fun i => by rw [← map_mul, ← map_mul, ← map_smul, E_mul_Q])
    (fun i j hij => by rw [← map_mul, ← map_mul, Q_mul_E _ hij])
    (fun i j => by rw [← map_mul, ← map_mul, Q_mul_Q])
    (fun i j => by rw [← map_mul, ← map_mul, E_mul_E])
    (fun i => by rw [← map_mul, Q_mul_Qinv, map_one])
    (fun i => by rw [← map_mul, Qinv_mul_Q, map_one])
    (fun i => by rw [← map_mul, E_mul_Einv, map_one])
    (fun i => by rw [← map_mul, Einv_mul_E, map_one])
  refine h.unique ⟨fun i => ?_, fun i => ?_⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  · refine LinearMap.ext fun f => funext fun n => ?_
    rw [hQ, act_Q_apply]
  · refine LinearMap.ext fun f => funext fun n => ?_
    rw [hE, act_E_apply]

/-- The shift is needed in both directions: the value at the origin of `Einv i • f` is the
value of `f` at `-e_i`, a point outside `ℕ^r`. -/
theorem act_Einv_apply_zero {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] (i : ι) (f : (ι → ℤ) → M) :
    act q M (Einv (q : R) i) f 0 = f (-Pi.single i 1) := by
  rw [act_Einv_apply, zero_sub]

/-- The action does not pass to the functions on `ℕ^r`: there is a function on `ℤ^r` that
vanishes on `ℕ^r` while `Einv i • f` does not vanish at the origin, so the restriction of
`Einv i • f` to `ℕ^r` is not determined by the restriction of `f`. -/
theorem act_Einv_not_restrict {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] [Nontrivial M] (i : ι) :
    ∃ f : (ι → ℤ) → M, (∀ n : ι → ℕ, f (fun j => (n j : ℤ)) = 0) ∧
      act q M (Einv (q : R) i) f 0 ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨fun n => if n i < 0 then m else 0, fun n => if_neg (by simp), ?_⟩
  rw [act_Einv_apply_zero]
  simpa using hm

/-- The link with the `q`-Weyl algebra.  The `q`-Weyl algebra maps to the `q`-torus algebra,
generators to generators, and on its image the action restricts to the action
`QWeylAlgebra.toEnd` of the `q`-Weyl algebra on the functions on `ℕ^r`: restricting a function
on `ℤ^r` to `ℕ^r` commutes with the operators of the `q`-Weyl algebra. -/
theorem act_ofWeyl_restrict {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] (P : QWeylAlgebra R (q : R) ι)
    (f : (ι → ℤ) → M) (n : ι → ℕ) :
    act q M (ofWeyl (q : R) ι P) f (fun i => (n i : ℤ)) =
      QWeylAlgebra.toEnd M (q : R) P (fun m => f (fun i => (m i : ℤ))) n := by
  induction P using QWeylAlgebra.induction generalizing f n with
  | h_alg r => simp
  | hQ i =>
    rw [show ofWeyl (q : R) ι (QWeylAlgebra.Q (q : R) i) = Q (q : R) i from
      QWeylAlgebra.lift_Q _ _ i, act_Q_apply, QWeylAlgebra.toEnd, QWeylAlgebra.lift_Q]
    simp [QWeylAlgebra.mulOp]
  | hE i =>
    rw [show ofWeyl (q : R) ι (QWeylAlgebra.E (q : R) i) = E (q : R) i from
      QWeylAlgebra.lift_E _ _ i, act_E_apply, QWeylAlgebra.toEnd, QWeylAlgebra.lift_E]
    simp only [Sum.elim_inr, QWeylAlgebra.shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  | h_add x y hx hy => simp [hx, hy]
  | h_mul x y hx hy =>
    have hy' : (fun m : ι → ℕ => act q M (ofWeyl (q : R) ι y) f fun i => (m i : ℤ)) =
        QWeylAlgebra.toEnd M (q : R) y (fun m => f fun i => (m i : ℤ)) :=
      funext fun m => hy f m
    rw [map_mul, map_mul, Module.End.mul_apply, hx, map_mul, Module.End.mul_apply, hy']

end Action

section Laurent

/-- The variable `q` of the ring `ℤ[q, q⁻¹]` of Laurent polynomials, as a unit. -/
noncomputable def laurentUnit : ℤ[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- The powers of the variable of `ℤ[q, q⁻¹]`. -/
theorem laurentUnit_zpow (k : ℤ) : ((laurentUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T k := by
  have h : ∀ m : ℕ, ((laurentUnit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (m : ℤ) := fun m => by
    rw [Units.val_pow_eq_pow_val, show ((laurentUnit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 from rfl,
      T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← T_add, add_neg_cancel, T_zero]

/-- The source's setting: the `q`-torus algebra `T_r` over `ℤ[q, q⁻¹]`, `r ≥ 1`, acting on the
functions `ℤ^r → ℤ[q, q⁻¹]` by `(Q i • f) n = q ^ n i * f n` and `(E i • f) n = f (n + e_i)`. -/
theorem act_laurent_apply (r : ℕ) (i : Fin (r + 1)) (f : (Fin (r + 1) → ℤ) → ℤ[T;T⁻¹])
    (n : Fin (r + 1) → ℤ) :
    act laurentUnit ℤ[T;T⁻¹] (Q (laurentUnit : ℤ[T;T⁻¹]) i) f n = T (n i) * f n ∧
      act laurentUnit ℤ[T;T⁻¹] (E (laurentUnit : ℤ[T;T⁻¹]) i) f n = f (n + Pi.single i 1) := by
  refine ⟨?_, act_E_apply laurentUnit ℤ[T;T⁻¹] i f n⟩
  rw [act_Q_apply, laurentUnit_zpow, smul_eq_mul]

/-- A recursion in the source's setting: the function `n ↦ q ^ (n ^ 2)` of one variable is
annihilated by `E - q Q ^ 2`, since `q ^ ((n + 1) ^ 2) = q * (q ^ n) ^ 2 * q ^ (n ^ 2)`. -/
theorem act_laurent_gaussian :
    act laurentUnit ℤ[T;T⁻¹]
      (E (laurentUnit : ℤ[T;T⁻¹]) (0 : Fin 1) -
        (T 1 : ℤ[T;T⁻¹]) • Q (laurentUnit : ℤ[T;T⁻¹]) (0 : Fin 1) ^ 2)
      (fun n => T (n 0 ^ 2)) = 0 := by
  funext n
  have hQ := act_Q_pow_mul_E_pow_apply laurentUnit ℤ[T;T⁻¹] (0 : Fin 1) 2 0
    (fun n => T (n 0 ^ 2)) n
  rw [pow_zero, mul_one] at hQ
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    act_E_apply, hQ, laurentUnit_zpow]
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_zero, Pi.single_zero, add_zero,
    Nat.cast_ofNat, smul_eq_mul, Pi.zero_apply]
  rw [← T_add, ← T_add, sub_eq_zero]
  congr 1
  ring

end Laurent

section Link

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The map from the `q`-torus algebra to the older presentation `QTorusAlgebra` of the library,
which sends each generator to the generator of the same name. -/
noncomputable def toRoot (q : Rˣ) : QTorusAlgebra R (q : R) ι →ₐ[R] _root_.QTorusAlgebra R q ι :=
  RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (_root_.QTorusAlgebra.Rel R q ι), fun x y h => by
    rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · refine RingQuot.mkAlgHom_rel R (_root_.QTorusAlgebra.Rel.weyl ?_)
      rcases hab with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
      · rw [Algebra.smul_def]
        exact _root_.QWeylAlgebra.Rel.EQ i
      · exact _root_.QWeylAlgebra.Rel.QE i j hij
      · exact _root_.QWeylAlgebra.Rel.QQ i j
      · exact _root_.QWeylAlgebra.Rel.EE i j
    · exact RingQuot.mkAlgHom_rel R (_root_.QTorusAlgebra.Rel.inv_right g)
    · exact RingQuot.mkAlgHom_rel R (_root_.QTorusAlgebra.Rel.inv_left g)⟩

/-- The map from the older presentation `QTorusAlgebra` of the library to the `q`-torus
algebra, which sends each generator to the generator of the same name. -/
noncomputable def ofRoot (q : Rˣ) : _root_.QTorusAlgebra R q ι →ₐ[R] QTorusAlgebra R (q : R) ι :=
  RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (Rel (q : R) ι), fun x y h => by
    rcases h with ⟨a, b, h', rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · refine RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, ?_, rfl, rfl⟩)
      cases h' with
      | QQ i j => exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩))
      | EE i j => exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩))
      | QE i j hij => exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
      | EQ i => exact Or.inl ⟨i, rfl, (Algebra.smul_def _ _).symm⟩
    · exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inr ⟨g, rfl, rfl⟩))
    · exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨g, rfl, rfl⟩))⟩

/-- The action on the class of an element `x` of the free algebra is the value at `x` of the
algebra map that sends each letter to its operator. -/
theorem act_mkAlgHom [DecidableEq ι] (q : Rˣ) (M : Type*) [AddCommGroup M] [Module R M]
    (x : FreeAlgebra R ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    act q M (RingQuot.mkAlgHom R (Rel (q : R) ι) x) = FreeAlgebra.lift R (letterOp q M) x :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _

/-- The link with the older presentation: the two `q`-torus algebras are identified by a
bijective algebra map that respects the generators, and under it the action `act` is the action
`QTorusAlgebra.act` of the older presentation. -/
theorem act_eq_comp_toRoot [DecidableEq ι] (q : Rˣ) (M : Type*) [AddCommGroup M] [Module R M] :
    act q M = (_root_.QTorusAlgebra.act M).comp (toRoot (ι := ι) q) ∧
      Function.Bijective (toRoot (ι := ι) q) := by
  have hto : ∀ x : FreeAlgebra R ((ι ⊕ ι) ⊕ (ι ⊕ ι)),
      toRoot q (RingQuot.mkAlgHom R (Rel (q : R) ι) x) =
        RingQuot.mkAlgHom R (_root_.QTorusAlgebra.Rel R q ι) x :=
    fun x => RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
  have hof : ∀ x : FreeAlgebra R ((ι ⊕ ι) ⊕ (ι ⊕ ι)),
      ofRoot q (RingQuot.mkAlgHom R (_root_.QTorusAlgebra.Rel R q ι) x) =
        RingQuot.mkAlgHom R (Rel (q : R) ι) x :=
    fun x => RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
  have h1 : ∀ y : QTorusAlgebra R (q : R) ι, ofRoot q (toRoot q y) = y := fun y => by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel (q : R) ι) y
    exact (congrArg (ofRoot q) (hto x)).trans (hof x)
  have h2 : ∀ y : _root_.QTorusAlgebra R q ι, toRoot q (ofRoot q y) = y := fun y => by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (_root_.QTorusAlgebra.Rel R q ι) y
    exact (congrArg (toRoot q) (hof x)).trans (hto x)
  refine ⟨?_, Function.bijective_iff_has_inverse.2 ⟨ofRoot q, h1, h2⟩⟩
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel (q : R) ι) y
  have h3 : _root_.QTorusAlgebra.act M (RingQuot.mkAlgHom R (_root_.QTorusAlgebra.Rel R q ι) x) =
      FreeAlgebra.lift R (_root_.QTorusAlgebra.ops (q := q) M) x :=
    RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
  refine (act_mkAlgHom q M x).trans (Eq.trans ?_ (h3.symm.trans
    (congrArg (_root_.QTorusAlgebra.act M) (hto x)).symm))
  congr 2
  funext g
  rcases g with (i | i) | (i | i)
  · refine LinearMap.ext fun f => funext fun n => ?_
    simp [letterOp, scaleOp, _root_.QTorusAlgebra.ops, _root_.QWeylAlgebra.ops]
  · refine LinearMap.ext fun f => funext fun n => ?_
    simp [letterOp, shiftOp, _root_.QTorusAlgebra.ops, _root_.QWeylAlgebra.ops]
  · refine LinearMap.ext fun f => funext fun n => ?_
    simp [letterOp, scaleOp, _root_.QTorusAlgebra.ops]
  · refine LinearMap.ext fun f => funext fun n => ?_
    simp [letterOp, shiftOp, _root_.QTorusAlgebra.ops, sub_eq_add_neg, Pi.single_neg]

end Link

end QTorusAlgebraSanity

end QHolonomic
