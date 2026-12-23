/-
Tests for the weight lattice of a Cartan datum inside the real span of the simple roots.
-/
import Canon.RootSystem.RealWeightLattice
import Canon.RootSystem.Basic
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the weight lattice in the real span of the simple roots

The form is symmetric with `(α_i, α_j) = d i * a i j`, and `(β, α_j) = d j * ⟨β, α_j^∨⟩`, where
`⟨β, α_j^∨⟩ = ∑ k, a j k * β k`; so `ϖ` is an `i`-th fundamental weight, that is
`(ϖ, α_j) = δ_ij d i` for all `j`, exactly when `⟨ϖ, α_j^∨⟩ = δ_ij`.  When the Cartan matrix is
invertible, as in finite type, each fundamental weight exists and is unique, the weight lattice
is the set of the combinations `∑ i, n i • ϖ_i` with `n : I → ℤ`, each element being such a
combination for one `n` only, and it is the set of the elements of `ℝΠ` whose pairings with all
simple coroots are integers; it contains the root lattice and depends on the Cartan matrix
alone.  On the weight lattice the form is the one whose numerator is
`CartanDatum.scaledWeightForm`, in the coordinates on the fundamental weights, and against the
root lattice it is `CartanDatum.form`.

Types `A₁`, `A₂`, `B₂`, `G₂`: the fundamental weights `α/2`; `(2α_1 + α_2)/3` and
`(α_1 + 2α_2)/3`; `α_1 + α_2/2` and `α_1 + α_2`; in type `G₂` the weight lattice is the root
lattice.  The elements `α/3` of type `A₁`, `α_1/2` and `α_1/3` of type `A₂` and
`(α_1 + α_2)/2` of type `B₂` are not weights.  In the affine type `A₁⁽¹⁾` no fundamental weight
exists and the group generated is zero.
-/

namespace QuantumGroup

namespace CartanDatum

open Matrix

namespace RealWeightLatticeSanity

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### The form -/

/-- Value: `(α_i, α_j) = d i * a i j`. -/
theorem realForm_single_single (i j : I) :
    C.realForm (Pi.single i 1) (Pi.single j 1) = (C.d i : ℝ) * (C.cartan i j : ℝ) := by
  unfold realForm
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, Pi.single_eq_same, one_mul, mul_one]

/-- Value: `(α_i, α_i) = 2 * d i`, so that `d i` is half the square length of `α_i`. -/
theorem realForm_single_self (i : I) :
    C.realForm (Pi.single i 1) (Pi.single i 1) = 2 * (C.d i : ℝ) := by
  rw [realForm_single_single, C.cartan_diag]
  push_cast
  ring

omit [DecidableEq I] in
/-- Property: the form is symmetric. -/
theorem realForm_comm (β γ : I → ℝ) : C.realForm β γ = C.realForm γ β := by
  unfold realForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (C.d j : ℝ) * (C.cartan j i : ℝ) = (C.d i : ℝ) * (C.cartan i j : ℝ) := by
    exact_mod_cast C.symm j i
  rw [h]
  ring

/-- Property: the pairing with a simple root is `(β, α_j) = d j * ⟨β, α_j^∨⟩`, where
`⟨β, α_j^∨⟩ = ∑ k, a j k * β k`. -/
theorem realForm_single_right (β : I → ℝ) (j : I) :
    C.realForm β (Pi.single j 1) = (C.d j : ℝ) * ∑ k, (C.cartan j k : ℝ) * β k := by
  unfold realForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
  have h : (C.d i : ℝ) * (C.cartan i j : ℝ) = (C.d j : ℝ) * (C.cartan j i : ℝ) := by
    exact_mod_cast C.symm i j
  rw [h]
  ring

omit [DecidableEq I] in
/-- Property: the form in terms of the pairings with the simple coroots:
`(β, γ) = ∑ i, β i * d i * ⟨γ, α_i^∨⟩`. -/
theorem realForm_eq_sum_coroot (β γ : I → ℝ) :
    C.realForm β γ = ∑ i, β i * (C.d i : ℝ) * ∑ k, (C.cartan i k : ℝ) * γ k := by
  unfold realForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Fundamental weights -/

/-- Property: `ϖ` is an `i`-th fundamental weight exactly when its pairings with the simple
coroots are `⟨ϖ, α_j^∨⟩ = δ_ij`. -/
theorem fundamental_iff_coroot (i : I) (ϖ : I → ℝ) :
    (∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0) ↔
      ∀ j, ∑ k, (C.cartan j k : ℝ) * ϖ k = if i = j then 1 else 0 := by
  refine forall_congr' fun j => ?_
  rw [realForm_single_right]
  have hd : (C.d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact ⟨fun h => mul_left_cancel₀ hd (by rw [h, mul_one]), fun h => by rw [h, mul_one]⟩
  · rw [if_neg h, if_neg h]
    exact ⟨fun h' => (mul_eq_zero.mp h').resolve_left hd, fun h' => by rw [h', mul_zero]⟩

/-- Property: an element of `ℝΠ` is determined by its pairings with the simple coroots when
the Cartan matrix is invertible. -/
theorem eq_of_coroot_eq (hdet : C.cartan.det ≠ 0) {x y : I → ℝ}
    (h : ∀ j, ∑ k, (C.cartan j k : ℝ) * x k = ∑ k, (C.cartan j k : ℝ) * y k) : x = y := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  exact Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetA)) (funext h)

/-- Property: when the Cartan matrix is invertible, for each `i` there is exactly one `i`-th
fundamental weight. -/
theorem existsUnique_fundamental (hdet : C.cartan.det ≠ 0) (i : I) :
    ∃! ϖ : I → ℝ, ∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hunit : IsUnit (C.cartan.map (Int.cast : ℤ → ℝ)).det := isUnit_iff_ne_zero.mpr hdetA
  have hex : ∀ j, C.realForm ((C.cartan.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ Pi.single i 1)
      (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 := by
    rw [fundamental_iff_coroot]
    intro j
    have h := congrFun (Matrix.mulVec_mulVec (Pi.single i (1 : ℝ))
      (C.cartan.map (Int.cast : ℤ → ℝ)) (C.cartan.map (Int.cast : ℤ → ℝ))⁻¹) j
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, Pi.single_apply] at h
    have h' : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp only [eq_comm]
    rw [← h']
    exact h
  refine ⟨_, hex, fun ϖ hϖ => eq_of_coroot_eq C hdet fun j => ?_⟩
  rw [(fundamental_iff_coroot C i ϖ).mp hϖ j, (fundamental_iff_coroot C i _).mp hex j]

/-- Property: in finite type, the case of the semisimple Lie algebras, each fundamental weight
exists and is unique. -/
theorem existsUnique_fundamental_of_isFiniteType (hC : C.IsFiniteType) (i : I) :
    ∃! ϖ : I → ℝ, ∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 :=
  existsUnique_fundamental C hC.det_cartan_pos.ne' i

/-- Property: the pairings of a combination `∑ i, n i • ϖ_i` of fundamental weights with the
simple coroots are its coefficients. -/
theorem coroot_sum_zsmul {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0)
    (n : I → ℤ) (j : I) : ∑ k, (C.cartan j k : ℝ) * (∑ i, n i • ϖ i) k = n j := by
  have h1 : ∀ k, (∑ i, n i • ϖ i) k = ∑ i, (n i : ℝ) * ϖ i k := fun k => by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, zsmul_eq_mul]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ k, (C.cartan j k : ℝ) * ((n i : ℝ) * ϖ i k) =
      (n i : ℝ) * if i = j then 1 else 0 := fun i => by
    rw [← (fundamental_iff_coroot C i (ϖ i)).mp (hϖ i) j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### The weight lattice -/

/-- Property: a fundamental weight is a weight. -/
theorem mem_realWeightLattice_of_fundamental {i : I} {ϖ : I → ℝ}
    (hϖ : ∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0) :
    ϖ ∈ C.realWeightLattice :=
  AddSubgroup.subset_closure ⟨i, hϖ⟩

/-- Property: the integer combinations of fundamental weights are weights. -/
theorem sum_zsmul_mem_realWeightLattice {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0) (n : I → ℤ) :
    ∑ i, n i • ϖ i ∈ C.realWeightLattice :=
  C.realWeightLattice.sum_mem fun i _ =>
    C.realWeightLattice.zsmul_mem (mem_realWeightLattice_of_fundamental C (hϖ i)) _

/-- Property: the weights have integer pairings with the simple coroots. -/
theorem exists_int_of_mem_realWeightLattice {lam : I → ℝ} (h : lam ∈ C.realWeightLattice)
    (j : I) : ∃ n : ℤ, ∑ k, (C.cartan j k : ℝ) * lam k = n := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi⟩ := hx
    rw [(fundamental_iff_coroot C i x).mp hi j]
    exact ⟨if i = j then 1 else 0, by split_ifs <;> simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hm, hn, Int.cast_add]⟩
  | neg x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨-m, by simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hm, Int.cast_neg]⟩

/-- Property: the weight lattice is `ℤ ϖ_1 + ⋯ + ℤ ϖ_ℓ`: for fundamental weights `ϖ_i` and an
invertible Cartan matrix, the weights are the combinations `∑ i, n i • ϖ_i` with integers
`n i`, and different integer vectors `n` give different weights. -/
theorem realWeightLattice_eq_range (hdet : C.cartan.det ≠ 0) {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0) :
    (C.realWeightLattice : Set (I → ℝ)) = Set.range (fun n : I → ℤ => ∑ i, n i • ϖ i) ∧
      Function.Injective fun n : I → ℤ => ∑ i, n i • ϖ i := by
  refine ⟨Set.Subset.antisymm (fun lam hlam => ?_) ?_, fun m n hmn => funext fun j => ?_⟩
  · choose n hn using exists_int_of_mem_realWeightLattice C hlam
    exact ⟨n, eq_of_coroot_eq C hdet fun j => by rw [coroot_sum_zsmul C hϖ, hn]⟩
  · rintro _ ⟨n, rfl⟩
    exact sum_zsmul_mem_realWeightLattice C hϖ n
  · have h := coroot_sum_zsmul C hϖ m j
    rw [show (∑ i, m i • ϖ i) = ∑ i, n i • ϖ i from hmn, coroot_sum_zsmul C hϖ n j] at h
    exact_mod_cast h.symm

/-- Property: when the Cartan matrix is invertible, the weight lattice is the set of the
elements of `ℝΠ` whose pairings `⟨λ, α_j^∨⟩` with all the simple coroots are integers. -/
theorem mem_realWeightLattice_iff (hdet : C.cartan.det ≠ 0) (lam : I → ℝ) :
    lam ∈ C.realWeightLattice ↔ ∀ j, ∃ n : ℤ, ∑ k, (C.cartan j k : ℝ) * lam k = n := by
  refine ⟨fun h j => exists_int_of_mem_realWeightLattice C h j, fun h => ?_⟩
  choose n hn using h
  choose ϖ hϖ _ using fun i => existsUnique_fundamental C hdet i
  have heq : lam = ∑ i, n i • ϖ i :=
    eq_of_coroot_eq C hdet fun j => by rw [coroot_sum_zsmul C hϖ, hn]
  rw [heq]
  exact sum_zsmul_mem_realWeightLattice C hϖ n

/-- Property: the weight lattice contains the root lattice `ℤΠ`, the vectors with integer
coefficients on the simple roots. -/
theorem intCast_mem_realWeightLattice (hdet : C.cartan.det ≠ 0) (β : I → ℤ) :
    (fun i => (β i : ℝ)) ∈ C.realWeightLattice :=
  (mem_realWeightLattice_iff C hdet _).mpr fun j =>
    ⟨∑ k, C.cartan j k * β k, by push_cast; rfl⟩

/-- Property: the weight lattice depends on the Cartan matrix only, not on the symmetrizers,
that is, not on the scale of the form: the normalisation of the form plays no role. -/
theorem realWeightLattice_eq_of_cartan_eq {C C' : CartanDatum I} (h : C.cartan = C'.cartan) :
    C.realWeightLattice = C'.realWeightLattice := by
  unfold realWeightLattice
  congr 1
  ext ϖ
  exact exists_congr fun i => by rw [fundamental_iff_coroot, fundamental_iff_coroot, h]

/-! ### Links with the integer forms of a Cartan datum -/

/-- Link: the form between a weight `∑ i, x i • ϖ_i` and an element `β` of the root lattice is
`CartanDatum.form β x = ∑ i, β i * d i * x i`, the pairing of `Canon.RootSystem.Basic` in which
a weight is the vector `x` of its coordinates on the fundamental weights. -/
theorem realForm_sum_zsmul_intCast {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0)
    (x β : I → ℤ) : C.realForm (fun i => (β i : ℝ)) (∑ i, x i • ϖ i) = C.form β x := by
  rw [realForm_eq_sum_coroot]
  simp only [coroot_sum_zsmul C hϖ, form]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Link: on the weight lattice the form is the one with numerator
`CartanDatum.scaledWeightForm`: for weights `u = ∑ i, x i • ϖ_i` and `w = ∑ i, y i • ϖ_i`,
`(u, w)` times the determinant of the Cartan matrix is `scaledWeightForm x y`. -/
theorem realForm_sum_zsmul_mul_index {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0)
    (x y : I → ℤ) :
    C.realForm (∑ i, x i • ϖ i) (∑ i, y i • ϖ i) * (C.index : ℝ) = C.scaledWeightForm x y := by
  set u := ∑ i, x i • ϖ i with hu
  set w := ∑ i, y i • ϖ i with hw
  have hadj : ∀ i m, ∑ j, (C.cartan.adjugate i j : ℝ) * (C.cartan j m : ℝ) =
      if i = m then (C.cartan.det : ℝ) else 0 := by
    intro i m
    have h := congrFun (congrFun (Matrix.adjugate_mul C.cartan) i) m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
    exact_mod_cast h
  have hy : ∀ j, (y j : ℝ) = ∑ m, (C.cartan j m : ℝ) * w m := fun j =>
    (coroot_sum_zsmul C hϖ y j).symm
  have hx : ∀ i, (x i : ℝ) = ∑ k, (C.cartan i k : ℝ) * u k := fun i =>
    (coroot_sum_zsmul C hϖ x i).symm
  have hkey : ∀ i, ∑ j, (C.cartan.adjugate i j : ℝ) * (y j : ℝ) = (C.cartan.det : ℝ) * w i := by
    intro i
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ j, (C.cartan.adjugate i j : ℝ) * ((C.cartan j m : ℝ) * w m) =
        (if i = m then (C.cartan.det : ℝ) else 0) * w m := fun m => by
      rw [← hadj i m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hcast : (C.scaledWeightForm x y : ℝ) =
      ∑ i, ∑ j, (x i : ℝ) * ((C.d i : ℝ) * (C.cartan.adjugate i j : ℝ)) * (y j : ℝ) := by
    rw [scaledWeightForm_eq_sum]
    push_cast
    rfl
  rw [hcast, realForm_comm, realForm_eq_sum_coroot, index, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (x i : ℝ) * ((C.d i : ℝ) * (C.cartan.adjugate i j : ℝ)) * (y j : ℝ) =
      (x i : ℝ) * (C.d i : ℝ) * ∑ j, (C.cartan.adjugate i j : ℝ) * (y j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hkey, hx i]
  ring

end General

/-! ### Type `A₁` -/

/-- Example: in type `A₁` the fundamental weight is `α / 2`: `(α / 2, α) = 1 = d`. -/
theorem typeA1_fundamental :
    ∀ j, (typeA 1).realForm ![1 / 2] (Pi.single j 1) = if (0 : Fin 1) = j then
      ((typeA 1).d 0 : ℝ) else 0 := by
  rw [fundamental_iff_coroot]
  intro j
  fin_cases j
  have h : (typeA 1).cartan 0 0 = 2 := (typeA 1).cartan_diag 0
  simp [h]

/-- Example: in type `A₁` the elements `α / 2` and `α` are weights, `α / 3` is not. -/
theorem typeA1_mem_realWeightLattice :
    (![1 / 2] : Fin 1 → ℝ) ∈ (typeA 1).realWeightLattice ∧
      (![1] : Fin 1 → ℝ) ∈ (typeA 1).realWeightLattice ∧
      (![1 / 3] : Fin 1 → ℝ) ∉ (typeA 1).realWeightLattice := by
  have h : (typeA 1).cartan 0 0 = 2 := (typeA 1).cartan_diag 0
  have hdet : (typeA 1).cartan.det ≠ 0 := by
    rw [Matrix.det_unique]
    change (typeA 1).cartan 0 0 ≠ 0
    rw [h]
    decide
  refine ⟨mem_realWeightLattice_of_fundamental _ typeA1_fundamental, ?_, fun hmem => ?_⟩
  · rw [mem_realWeightLattice_iff _ hdet]
    intro j
    fin_cases j
    exact ⟨2, by simp [h]⟩
  · obtain ⟨n, hn⟩ := (mem_realWeightLattice_iff _ hdet _).mp hmem 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, h, Int.cast_ofNat,
      Matrix.cons_val_fin_one, Finset.sum_singleton] at hn
    have h3 : (3 * n : ℝ) = 2 := by rw [← hn]; norm_num
    have h4 : 3 * n = 2 := by exact_mod_cast h3
    omega

/-! ### Type `A₂` -/

/-- The Cartan matrix of type `A₂`. -/
theorem typeA2_cartan : (typeA 2).cartan = !![2, -1; -1, 2] := by decide

/-- Example: in type `A₂` the fundamental weights are `(2α_1 + α_2)/3` and
`(α_1 + 2α_2)/3`. -/
theorem typeA2_fundamental :
    (∀ j, (typeA 2).realForm ![2 / 3, 1 / 3] (Pi.single j 1) =
        if (0 : Fin 2) = j then ((typeA 2).d 0 : ℝ) else 0) ∧
      ∀ j, (typeA 2).realForm ![1 / 3, 2 / 3] (Pi.single j 1) =
        if (1 : Fin 2) = j then ((typeA 2).d 1 : ℝ) else 0 := by
  refine ⟨?_, ?_⟩ <;> rw [fundamental_iff_coroot] <;> intro j <;> fin_cases j <;>
    simp [typeA2_cartan, Fin.sum_univ_two] <;> norm_num

/-- Example and non-example: in type `A₂` the element `(2α_1 + α_2)/3` is a weight, and the
elements `α_1 / 2` and `α_1 / 3` are not. -/
theorem typeA2_mem_realWeightLattice :
    (![2 / 3, 1 / 3] : Fin 2 → ℝ) ∈ (typeA 2).realWeightLattice ∧
      (![1 / 2, 0] : Fin 2 → ℝ) ∉ (typeA 2).realWeightLattice ∧
      (![1 / 3, 0] : Fin 2 → ℝ) ∉ (typeA 2).realWeightLattice := by
  have hdet : (typeA 2).cartan.det ≠ 0 := by
    rw [typeA2_cartan]
    decide
  refine ⟨mem_realWeightLattice_of_fundamental _ typeA2_fundamental.1, fun hmem => ?_,
    fun hmem => ?_⟩
  · obtain ⟨n, hn⟩ := (mem_realWeightLattice_iff _ hdet _).mp hmem 1
    simp [typeA2_cartan, Fin.sum_univ_two] at hn
    have h3 : (2 * n : ℝ) = -1 := by rw [← hn]; norm_num
    have h4 : 2 * n = -1 := by exact_mod_cast h3
    omega
  · obtain ⟨n, hn⟩ := (mem_realWeightLattice_iff _ hdet _).mp hmem 1
    simp [typeA2_cartan, Fin.sum_univ_two] at hn
    have h3 : (3 * n : ℝ) = -1 := by rw [← hn]; norm_num
    have h4 : 3 * n = -1 := by exact_mod_cast h3
    omega

/-! ### Type `B₂` -/

/-- The Cartan matrix of type `B₂`, with the first simple root short. -/
theorem typeB2_cartan : typeB2.cartan = !![2, -2; -1, 2] := by decide

/-- Value: in type `B₂`, with `α_1` short, `α_2` long and `d = (1, 2)`, the element
`α_1 + α_2` has `(α_1 + α_2, α_2) = 2` and `(α_1 + α_2, α_1) = 0`, the element `α_1 + α_2 / 2`
has `(α_1 + α_2 / 2, α_1) = 1` and `(α_1 + α_2 / 2, α_2) = 0`, and `(α_1, α_2) = -2`: these two
elements are the fundamental weights `ϖ_2` and `ϖ_1`. -/
theorem typeB2_realForm :
    typeB2.realForm ![1, 1] (Pi.single 1 1) = 2 ∧ typeB2.realForm ![1, 1] (Pi.single 0 1) = 0 ∧
      typeB2.realForm ![1, 1 / 2] (Pi.single 0 1) = 1 ∧
      typeB2.realForm ![1, 1 / 2] (Pi.single 1 1) = 0 ∧
      typeB2.realForm (Pi.single 0 1) (Pi.single 1 1) = -2 := by
  have hd : typeB2.d = ![1, 2] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [realForm_single_right] <;>
    simp [typeB2_cartan, hd, Fin.sum_univ_two] <;> norm_num

/-- Example: in type `B₂` the elements `α_1 + α_2 / 2` and `α_1 + α_2` are weights. -/
theorem typeB2_mem_realWeightLattice :
    (![1, 1 / 2] : Fin 2 → ℝ) ∈ typeB2.realWeightLattice ∧
      (![1, 1] : Fin 2 → ℝ) ∈ typeB2.realWeightLattice := by
  have hd : typeB2.d = ![1, 2] := rfl
  obtain ⟨h1, h2, h3, h4, -⟩ := typeB2_realForm
  refine ⟨mem_realWeightLattice_of_fundamental _ (i := 0) fun j => ?_,
    mem_realWeightLattice_of_fundamental _ (i := 1) fun j => ?_⟩
  · fin_cases j
    · simpa [hd] using h3
    · simpa using h4
  · fin_cases j
    · simpa using h2
    · simpa [hd] using h1

/-- Non-example: in type `B₂` the element `(α_1 + α_2) / 2`, half the second fundamental
weight, is not a weight. -/
theorem typeB2_not_mem_realWeightLattice :
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉ typeB2.realWeightLattice := by
  have hdet : typeB2.cartan.det ≠ 0 := by
    rw [typeB2_cartan]
    decide
  intro hmem
  obtain ⟨n, hn⟩ := (mem_realWeightLattice_iff _ hdet _).mp hmem 1
  simp [typeB2_cartan, Fin.sum_univ_two] at hn
  have h3 : (2 * n : ℝ) = 1 := by rw [← hn]; norm_num
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

/-! ### Type `G₂` -/

/-- The Cartan matrix of type `G₂`, with the first simple root short. -/
theorem typeG2_cartan : typeG2.cartan = !![2, -3; -1, 2] := by decide

/-- Value: in type `G₂` the weight lattice is the root lattice: an element of `ℝΠ` is a weight
exactly when its two coefficients on the simple roots are integers. -/
theorem typeG2_mem_realWeightLattice_iff (lam : Fin 2 → ℝ) :
    lam ∈ typeG2.realWeightLattice ↔ ∃ β : Fin 2 → ℤ, lam = fun i => (β i : ℝ) := by
  have hdet : typeG2.cartan.det ≠ 0 := by
    rw [typeG2_cartan]
    decide
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (mem_realWeightLattice_iff _ hdet _).mp h 0
    obtain ⟨n, hn⟩ := (mem_realWeightLattice_iff _ hdet _).mp h 1
    simp [typeG2_cartan, Fin.sum_univ_two] at hm hn
    refine ⟨![2 * m + 3 * n, m + 2 * n], funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      push_cast
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      linarith
  · rintro ⟨β, rfl⟩
    exact intCast_mem_realWeightLattice _ hdet β

/-! ### Outside finite type -/

/-- Non-example: in the affine type `A₁⁽¹⁾`, whose Cartan matrix is singular and which is not
the datum of a simple Lie algebra, no element satisfies the conditions of a fundamental weight,
and the group generated is zero. -/
theorem affineA1_realWeightLattice_eq_bot : affineA1.realWeightLattice = ⊥ := by
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  have hnone : ∀ (i : Fin 2) (ϖ : Fin 2 → ℝ), ¬ ∀ j, affineA1.realForm ϖ (Pi.single j 1) =
      if i = j then (affineA1.d i : ℝ) else 0 := by
    intro i ϖ
    rw [fundamental_iff_coroot]
    intro h
    have h0 := h 0
    have h1 := h 1
    simp [hc, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> simp at h0 h1 <;> linarith
  refine (AddSubgroup.closure_eq_bot_iff).mpr fun ϖ hϖ => ?_
  obtain ⟨i, hi⟩ := hϖ
  exact absurd hi (hnone i ϖ)

end RealWeightLatticeSanity

end CartanDatum

end QuantumGroup
