import Canon.RingTheory.Frobenius.Super
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic

open AddMonoidAlgebra GradedAlgebra

namespace FrobeniusSuperSanity

variable {k : Type*} [Field k]

lemma zmod2_cases : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide

lemma h01 : (0 : ZMod 2) ≠ 1 := by decide

lemma h10 : (1 : ZMod 2) ≠ 0 := by decide

/-- `x = x₀ + x₁ e` in `k[ZMod 2]`. -/
lemma eq_single_add_single (x : k[ZMod 2]) :
    x = single 0 (x.coeff 0) + single 1 (x.coeff 1) := by
  rw [← coeff_inj]
  ext g
  rcases zmod2_cases g with rfl | rfl
  · simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, add_zero]
  · simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h10, zero_add]

lemma coeff_mul_eq (x y : k[ZMod 2]) (g : ZMod 2) :
    (x * y).coeff g = x.coeff g * y.coeff 0 + x.coeff (g + 1) * y.coeff 1 := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  conv_lhs => rw [eq_single_add_single y]
  simp only [mul_add, coeff_add, Finsupp.add_apply, coeff_mul_single_apply,
    neg_zero, add_zero, hneg]

lemma coeff_mul_one (x y : k[ZMod 2]) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 0 + x.coeff 0 * y.coeff 1 := by
  rw [coeff_mul_eq, show (1 + 1 : ZMod 2) = 0 by decide]

lemma coeff_mul_zero (x y : k[ZMod 2]) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 + x.coeff 1 * y.coeff 1 := by
  rw [coeff_mul_eq, zero_add]

lemma coeff_eq_zero_of_mem_grade {a : k[ZMod 2]} {i j : ZMod 2} (ha : a ∈ grade k i)
    (hij : j ≠ i) : a.coeff j = 0 := by
  by_contra h
  exact hij (Finset.mem_singleton.1 ((mem_grade_iff k i a).1 ha (Finsupp.mem_support_iff.2 h)))

variable (k) in
/-- The odd trace form `η(x, y) = (xy)₁` on `k[ZMod 2]`. -/
noncomputable def oddForm : LinearMap.BilinForm k k[ZMod 2] :=
  LinearMap.mk₂ k (fun x y => (x * y).coeff 1)
    (fun _ _ _ => by simp only [add_mul, coeff_add, Finsupp.add_apply])
    (fun _ _ _ => by simp only [smul_mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul])
    (fun _ _ _ => by simp only [mul_add, coeff_add, Finsupp.add_apply])
    (fun _ _ _ => by simp only [mul_smul_comm, coeff_smul, Finsupp.smul_apply, smul_eq_mul])

variable (k) in
/-- The even trace form `η(x, y) = (xy)₀` on `k[ZMod 2]`. -/
noncomputable def evenForm : LinearMap.BilinForm k k[ZMod 2] :=
  LinearMap.mk₂ k (fun x y => (x * y).coeff 0)
    (fun _ _ _ => by simp only [add_mul, coeff_add, Finsupp.add_apply])
    (fun _ _ _ => by simp only [smul_mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul])
    (fun _ _ _ => by simp only [mul_add, coeff_add, Finsupp.add_apply])
    (fun _ _ _ => by simp only [mul_smul_comm, coeff_smul, Finsupp.smul_apply, smul_eq_mul])

lemma oddForm_apply (x y : k[ZMod 2]) :
    oddForm k x y = x.coeff 1 * y.coeff 0 + x.coeff 0 * y.coeff 1 := coeff_mul_one x y

lemma evenForm_apply (x y : k[ZMod 2]) :
    evenForm k x y = x.coeff 0 * y.coeff 0 + x.coeff 1 * y.coeff 1 := coeff_mul_zero x y

lemma oddForm_symm (x y : k[ZMod 2]) : oddForm k x y = oddForm k y x := by
  simp only [oddForm_apply]; ring

lemma evenForm_symm (x y : k[ZMod 2]) : evenForm k x y = evenForm k y x := by
  simp only [evenForm_apply]; ring

lemma oddForm_nondegenerate : (oddForm k).Nondegenerate := by
  have key : ∀ x : k[ZMod 2], (∀ y, oddForm k x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx (single 0 1)
    have h1 := hx (single 1 1)
    simp only [oddForm_apply, coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h10,
      Finsupp.single_eq_of_ne h01, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rw [eq_single_add_single x, h0, h1, single_zero, single_zero, add_zero]
  exact ⟨key, fun y hy => key y fun x => by rw [oddForm_symm]; exact hy x⟩

lemma evenForm_nondegenerate : (evenForm k).Nondegenerate := by
  have key : ∀ x : k[ZMod 2], (∀ y, evenForm k x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx (single 0 1)
    have h1 := hx (single 1 1)
    simp only [evenForm_apply, coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h10,
      Finsupp.single_eq_of_ne h01, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rw [eq_single_add_single x, h0, h1, single_zero, single_zero, add_zero]
  exact ⟨key, fun y hy => key y fun x => by rw [evenForm_symm]; exact hy x⟩

lemma eq_zero_of_mem_of_ne {A : Type*} [Ring A] [Algebra k A] {𝒜 : ZMod 2 → Submodule k A}
    [GradedAlgebra 𝒜] (hA : ∀ a : A, a ∈ 𝒜 0) {i : ZMod 2} (hi : i ≠ 0) {a : A}
    (ha : a ∈ 𝒜 i) : a = 0 :=
  (DirectSum.decompose_of_mem_same 𝒜 ha).symm.trans
    (DirectSum.decompose_of_mem_ne 𝒜 (hA a) (Ne.symm hi))

/-- `k[ZMod 2]` with `e` odd and the odd trace form `η(x, y) = (xy)₁` is a symmetric
Frobenius superalgebra: an odd element pairs nondegenerately with an even one.
Catalogue: qt-def-symmetric-frobenius-superalgebra-not-necessarily-graded-comm. -/
theorem oddForm_isSymmetricFrobeniusSuperalgebra :
    IsSymmetricFrobeniusSuperalgebra (grade k : ZMod 2 → Submodule k k[ZMod 2]) (oddForm k) where
  finite := inferInstance
  nondegenerate := oddForm_nondegenerate
  invariant a b c := by simp only [oddForm, LinearMap.mk₂_apply, mul_assoc]
  gradedSymm i j a b ha hb := by
    rcases zmod2_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, oddForm_symm]
    rcases zmod2_cases j with rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, oddForm_symm]
    have ha0 : a.coeff 0 = 0 := coeff_eq_zero_of_mem_grade ha h01
    have hb0 : b.coeff 0 = 0 := coeff_eq_zero_of_mem_grade hb h01
    simp only [oddForm_apply, ha0, hb0, mul_zero, zero_mul, add_zero]

/-- Non-instance: if `2 ≠ 0` in `k`, `k[ZMod 2]` with `e` odd and the (symmetric) even trace form
is not a symmetric Frobenius superalgebra: `η(e, e) = 1` but graded symmetry forces
`η(e, e) = -η(e, e)`.
Catalogue: qt-def-symmetric-frobenius-superalgebra-not-necessarily-graded-comm. -/
theorem not_evenForm_isSymmetricFrobeniusSuperalgebra (h2 : (2 : k) ≠ 0) :
    ¬ IsSymmetricFrobeniusSuperalgebra (grade k : ZMod 2 → Submodule k k[ZMod 2])
      (evenForm k) := by
  intro h
  have := h.gradedSymm 1 1 (single 1 1) (single 1 1) (single_mem_grade 1 1)
    (single_mem_grade 1 1)
  have hv : (1 : ZMod 2).val * (1 : ZMod 2).val = 1 := rfl
  simp only [hv, pow_one, evenForm_apply, coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01, mul_zero, zero_add, mul_one] at this
  exact h2 (by linear_combination this)

/-- Non-instance: the zero form on a nonzero superalgebra is not a symmetric Frobenius form.
Catalogue: qt-def-symmetric-frobenius-superalgebra-not-necessarily-graded-comm. -/
theorem not_isSymmetricFrobeniusSuperalgebra_zero {A : Type*} [Ring A] [Algebra k A]
    [Nontrivial A] (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] :
    ¬ IsSymmetricFrobeniusSuperalgebra 𝒜 (0 : LinearMap.BilinForm k A) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (h.nondegenerate.1 x fun _ => rfl)

/-- Test (of `qt-def-frobenius-superalgebra`): a Frobenius superalgebra concentrated in even
degree, with even metric, is exactly an ordinary commutative Frobenius algebra: finite-dimensional,
commutative, with a nondegenerate, invariant, symmetric form.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem isFrobeniusSuperalgebra_zero_iff_of_even {A : Type*} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (hA : ∀ a : A, a ∈ 𝒜 0)
    (η : LinearMap.BilinForm k A) :
    IsFrobeniusSuperalgebra 𝒜 0 η ↔ Module.Finite k A ∧ η.Nondegenerate ∧
      (∀ a b c : A, η (a * b) c = η a (b * c)) ∧ (∀ a b : A, η a b = η b a) ∧
      ∀ a b : A, a * b = b * a := by
  constructor
  · intro h
    refine ⟨h.finite, h.nondegenerate, h.invariant, fun a b => ?_, fun a b => ?_⟩
    · simpa using h.gradedSymm 0 0 a b (hA a) (hA b)
    · simpa using h.supercomm 0 0 a b (hA a) (hA b)
  · rintro ⟨hfin, hnd, hinv, hsymm, hcomm⟩
    have key : ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j →
        (i = 0 ∧ j = 0) ∨ a = 0 ∨ b = 0 := by
      intro i j a b ha hb
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · exact Or.inl ⟨hi, hj⟩
        · exact Or.inr (Or.inr (eq_zero_of_mem_of_ne hA hj hb))
      · exact Or.inr (Or.inl (eq_zero_of_mem_of_ne hA hi ha))
    refine ⟨⟨hfin, hnd, hinv, fun i j a b ha hb => ?_⟩, ?_, fun i j a b ha hb hij => ?_⟩
    · rcases key i j a b ha hb with ⟨rfl, rfl⟩ | rfl | rfl
      · simp [hsymm a b]
      · simp
      · simp
    · intro i j a b ha hb
      rcases key i j a b ha hb with ⟨rfl, rfl⟩ | rfl | rfl
      · simp [hcomm a b]
      · simp
      · simp
    · rcases key i j a b ha hb with ⟨rfl, rfl⟩ | rfl | rfl
      · exact absurd (add_zero 0) hij
      · simp
      · simp

/-- The group algebra `k[ZMod 2]`, graded trivially (all even), with its even trace form
`η(x, y) = (xy)₀`, is a Frobenius superalgebra with metric of degree `0`.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem evenForm_isFrobeniusSuperalgebra_trivialGrading :
    IsFrobeniusSuperalgebra (gradeBy k ⇑(0 : ZMod 2 →+ ZMod 2)) 0 (evenForm k) :=
  (isFrobeniusSuperalgebra_zero_iff_of_even _
    (fun a => (mem_gradeBy_iff k _ 0 a).2 fun m _ => AddMonoidHom.zero_apply m) _).2
    ⟨inferInstance, evenForm_nondegenerate,
      fun a b c => by simp only [evenForm, LinearMap.mk₂_apply, mul_assoc], evenForm_symm,
      mul_comm⟩

/-- Degenerate case: a purely even superalgebra carries no Frobenius superalgebra structure with
an odd metric unless it is zero.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem subsingleton_of_isFrobeniusSuperalgebra_one_of_even {A : Type*} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (hA : ∀ a : A, a ∈ 𝒜 0)
    (η : LinearMap.BilinForm k A) (h : IsFrobeniusSuperalgebra 𝒜 1 η) : Subsingleton A :=
  subsingleton_of_forall_eq 0 fun a =>
    h.nondegenerate.1 a fun b => h.degree 0 0 a b (hA a) (hA b) (by decide)

/-- Non-instance: if `2 ≠ 0` in `k`, `k[ZMod 2]` with `e` odd is commutative but not
supercommutative (`e · e = 1 ≠ -e · e`), so with the odd trace form it is a symmetric Frobenius
superalgebra but not a Frobenius superalgebra, for either degree of the metric.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem not_oddForm_isFrobeniusSuperalgebra (h2 : (2 : k) ≠ 0) (n : ZMod 2) :
    ¬ IsFrobeniusSuperalgebra (grade k : ZMod 2 → Submodule k k[ZMod 2]) n (oddForm k) := by
  intro h
  have := congrArg (fun x : k[ZMod 2] => x.coeff 0)
    (h.supercomm 1 1 (single 1 1) (single 1 1) (single_mem_grade 1 1) (single_mem_grade 1 1))
  have hv : (1 : ZMod 2).val * (1 : ZMod 2).val = 1 := rfl
  simp only [hv, pow_one, neg_one_mul, coeff_neg, Finsupp.neg_apply, coeff_mul_zero,
    coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, mul_zero, zero_add,
    mul_one] at this
  exact h2 (by linear_combination this)

/-- `ε = 1` is allowed; every finite group with `ε = 1` is a finite supergroup (the
bosonic case, no emergent fermions).
Catalogue: qt-def-finite-supergroup. -/
theorem exists_finiteSupergroup_parity_one (G : Type) [Group G] [Finite G] :
    ∃ S : FiniteSupergroup.{0}, ∃ e : S.carrier ≃* G, e S.parity = 1 :=
  ⟨{ carrier := G, parity := 1, parity_mem_center := Subgroup.one_mem _,
      parity_sq := one_pow 2 }, MulEquiv.refl G, rfl⟩

/-- Witness (uncited): the fermion parity group `ℤ/2^F = (ZMod 2, ε)` with `ε` the generator, the
finite supergroup of a theory with fermions and no other symmetry (`Rep(ℤ/2, ε) = sVec`).
Catalogue: qt-def-finite-supergroup. -/
def fermionParity : FiniteSupergroup.{0} where
  carrier := Multiplicative (ZMod 2)
  parity := Multiplicative.ofAdd 1
  parity_mem_center := Subgroup.mem_center_iff.2 fun g => mul_comm g _
  parity_sq := by decide

/-- The parity of `fermionParity` is nontrivial: it is not the bosonic case `ε = 1`.
Catalogue: qt-def-finite-supergroup. -/
theorem fermionParity_parity_ne_one : fermionParity.parity ≠ 1 :=
  show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide

/-- Non-instance: a non-central involution, the transposition `(0 1)` of `S₃`, is not the parity
of any finite supergroup structure on `S₃`.
Catalogue: qt-def-finite-supergroup. -/
theorem not_exists_finiteSupergroup_transposition :
    ¬ ∃ S : FiniteSupergroup.{0}, ∃ e : S.carrier ≃* Equiv.Perm (Fin 3),
      e S.parity = Equiv.swap 0 1 := by
  rintro ⟨S, e, he⟩
  have hc := Subgroup.mem_center_iff.1 S.parity_mem_center (e.symm (Equiv.swap 1 2))
  have := congrArg e hc
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, he] at this
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) this) (by decide)

/-- Non-instance: a central element of order `3` (a generator of `ℤ/3`) is not a parity.
Catalogue: qt-def-finite-supergroup. -/
theorem not_exists_finiteSupergroup_order_three :
    ¬ ∃ S : FiniteSupergroup.{0}, ∃ e : S.carrier ≃* Multiplicative (ZMod 3),
      e S.parity = Multiplicative.ofAdd 1 := by
  rintro ⟨S, e, he⟩
  have := congrArg e S.parity_sq
  rw [map_pow, he, map_one e, ← ofAdd_nsmul, ofAdd_eq_one] at this
  exact absurd this (by decide)

/-- Non-instance: the infinite group `ℤ` underlies no finite supergroup.
Catalogue: qt-def-finite-supergroup. -/
theorem not_exists_finiteSupergroup_int :
    ¬ ∃ S : FiniteSupergroup.{0}, Nonempty (S.carrier ≃* Multiplicative ℤ) := by
  rintro ⟨S, ⟨e⟩⟩
  have : Finite ℤ := Finite.of_equiv _ (e.toEquiv.trans Multiplicative.toAdd)
  exact not_finite ℤ

namespace ExteriorOne

open TrivSqZeroExt DualNumber

variable (k) in
/-- The even part `k ⊆ k[θ]/θ²`: elements with vanishing `θ`-coefficient. -/
def evenPart : Submodule k (DualNumber k) where
  carrier := {x | x.snd = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all

variable (k) in
/-- The odd part `kθ ⊆ k[θ]/θ²`: elements with vanishing constant term. -/
def oddPart : Submodule k (DualNumber k) where
  carrier := {x | x.fst = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all

variable (k) in
/-- The `ZMod 2`-grading of `Λ[θ] = k[θ]/θ²` with `θ` odd. -/
def dualGrade : ZMod 2 → Submodule k (DualNumber k) := fun i =>
  if i = 0 then evenPart k else oddPart k

lemma mem_dualGrade_zero {x : DualNumber k} : x ∈ dualGrade k 0 ↔ x.snd = 0 := by
  rw [dualGrade, if_pos rfl]; rfl

lemma mem_dualGrade_one {x : DualNumber k} : x ∈ dualGrade k 1 ↔ x.fst = 0 := by
  rw [dualGrade, if_neg h10]; rfl

/-- `dualGrade` is multiplicative: `θ` is odd and `θ² = 0`. -/
instance gradedMonoid_dualGrade : SetLike.GradedMonoid (dualGrade k) where
  one_mem := mem_dualGrade_zero.2 snd_one
  mul_mem i j a b ha hb := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · rw [mem_dualGrade_zero] at ha hb
      rw [add_zero, mem_dualGrade_zero]; simp [ha, hb]
    · rw [mem_dualGrade_zero] at ha; rw [mem_dualGrade_one] at hb
      rw [zero_add, mem_dualGrade_one]; simp [hb]
    · rw [mem_dualGrade_one] at ha; rw [mem_dualGrade_zero] at hb
      rw [add_zero, mem_dualGrade_one]; simp [ha]
    · rw [mem_dualGrade_one] at ha hb
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, mem_dualGrade_zero]; simp [ha, hb]

/-- `Λ[θ]` is a `ZMod 2`-graded algebra under `dualGrade`: `A = A₀ ⊕ A₁` internally. -/
noncomputable instance gradedAlgebra_dualGrade : GradedAlgebra (dualGrade k) :=
  DirectSum.IsInternal.gradedAlgebra (R := k) (M := dualGrade k)
    ((DirectSum.isInternal_submodule_iff_isCompl _ h01
      (Set.eq_univ_of_forall fun i => by
        rcases zmod2_cases i with rfl | rfl
        exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl]).symm).2
      ⟨Submodule.disjoint_def.2 fun x h0 h1 =>
          TrivSqZeroExt.ext (mem_dualGrade_one.1 h1) (mem_dualGrade_zero.1 h0),
        Submodule.codisjoint_iff_exists_add_eq.2 fun x =>
          ⟨inl x.fst, inr x.snd, mem_dualGrade_zero.2 rfl, mem_dualGrade_one.2 rfl,
            inl_fst_add_inr_snd_eq x⟩⟩)

variable (k) in
/-- The Poincaré pairing `η(x, y) = (xy)_θ` on `H*(S¹; k) = k[θ]/θ²`. -/
def dualForm : LinearMap.BilinForm k (DualNumber k) :=
  (LinearMap.mul k (DualNumber k)).compr₂ (sndHom k k)

lemma dualForm_apply (x y : DualNumber k) :
    dualForm k x y = x.fst * y.snd + x.snd * y.fst := by
  simp [dualForm, mul_comm]

lemma dualForm_symm (x y : DualNumber k) : dualForm k x y = dualForm k y x := by
  simp only [dualForm_apply]; ring

lemma dualForm_nondegenerate : (dualForm k).Nondegenerate := by
  have key : ∀ x : DualNumber k, (∀ y, dualForm k x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx 1
    have h1 := hx ε
    simp only [dualForm_apply, fst_one, snd_one, fst_eps, snd_eps, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1
    exact TrivSqZeroExt.ext h1 h0
  exact ⟨key, fun y hy => key y fun x => by rw [dualForm_symm]; exact hy x⟩

end ExteriorOne

open ExteriorOne TrivSqZeroExt in
/-- `Λ[θ] = H*(S¹; k)` with `θ` odd and the Poincaré pairing `η(1, θ) = 1` is a Frobenius
superalgebra (bulk algebra) with metric of degree `1`; its odd part `kθ` is nonzero.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem dualForm_isFrobeniusSuperalgebra_prepWitness :
    IsFrobeniusSuperalgebra (dualGrade k) 1 (dualForm k) where
  finite := inferInstanceAs (Module.Finite k (k × k))
  nondegenerate := dualForm_nondegenerate
  invariant a b c := by
    simp only [dualForm, LinearMap.compr₂_apply, LinearMap.mul_apply', mul_assoc]
  gradedSymm i j a b ha hb := by
    rcases zmod2_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, dualForm_symm]
    rcases zmod2_cases j with rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, dualForm_symm]
    rw [mem_dualGrade_one] at ha hb
    simp [dualForm_apply, ha, hb]
  supercomm i j a b ha hb := by
    rcases zmod2_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, mul_comm]
    rcases zmod2_cases j with rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, mul_comm]
    rw [mem_dualGrade_one] at ha hb
    have h0 : ∀ x y : DualNumber k, x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy =>
      TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
    rw [h0 a b ha hb, h0 b a hb ha, mul_zero]
  degree i j a b ha hb hij := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · rw [mem_dualGrade_zero] at ha hb; simp [dualForm_apply, ha, hb]
    · exact absurd (zero_add 1) hij
    · exact absurd (add_zero 1) hij
    · rw [mem_dualGrade_one] at ha hb; simp [dualForm_apply, ha, hb]

open ExteriorOne in
/-- Witness (uncited): the complex exterior algebra on one odd generator, `Λ[θ] = H*(S¹; ℂ)`,
with its Poincaré pairing `η(1, θ) = 1`, is a Frobenius superalgebra (bulk algebra, Lazaroiu
Definition 5.1) with metric of degree `1`; its odd part `ℂθ` is nonzero and `η` pairs it with the
even part.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
theorem exteriorOne_prepWitness : IsFrobeniusSuperalgebra (dualGrade ℂ) 1 (dualForm ℂ) :=
  dualForm_isFrobeniusSuperalgebra_prepWitness

/-- Witness (uncited): the Clifford algebra `Cl₁ = k[ZMod 2]` (`e` odd, `e² = 1`) with the odd
trace form `η(x, y) = (xy)₁` is a symmetric Frobenius superalgebra (boundary algebra, Lazaroiu
Definition 5.2); it is two-dimensional with nonzero odd part `ke`, and not supercommutative
(`not_oddForm_isFrobeniusSuperalgebra`). A short name for
`oddForm_isSymmetricFrobeniusSuperalgebra`.
Catalogue: qt-def-symmetric-frobenius-superalgebra-not-necessarily-graded-comm. -/
theorem cliffordOne_isSFS :
    IsSymmetricFrobeniusSuperalgebra (grade k : ZMod 2 → Submodule k k[ZMod 2]) (oddForm k) :=
  oddForm_isSymmetricFrobeniusSuperalgebra

end FrobeniusSuperSanity
