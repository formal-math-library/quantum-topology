import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Published.RootSystem.EulerForm
import Canon.Published3.Coxeter.EulerForm
import Canon.Published3.Coxeter.Root

/-!
# Tests for the Euler form of a Coxeter element

* The Euler form is one half of the invariant form, and the Coxeter element `c` turns it into minus
  its transpose.
* The roots `β_s = s₁ ⋯ s_(i-1) e_(s_i)` are the positive roots that `c⁻¹` makes negative, and
  `E (β_s, x)` is the coordinate of `x` at `s`.
* For a Weyl group it is the Euler form of the Cartan datum, up to the lengths of the simple roots.
* Type `A₂`, for both orders of the simple reflections.
-/

namespace Published3.Coxeter.EulerFormSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {l : List B}

/-! ### The Euler form -/

/-- The Euler form on two simple roots. -/
theorem eulerForm_single (l : List B) (s t : B) :
    eulerForm M l (Pi.single s 1) (Pi.single t 1) = eulerMatrix M l s t := by
  simp [eulerForm]

/-- A simple root has the value `1` with itself. -/
theorem eulerForm_single_self (l : List B) (s : B) :
    eulerForm M l (Pi.single s 1) (Pi.single s 1) = 1 := by
  simp [eulerForm_single, eulerMatrix]

/-- The upper triangular half of the invariant form is the transpose of the Euler form. -/
theorem eulerForm_eq_flip (l : List B) : eulerForm M l = (GarsideBaxter.eulerForm M l).flip := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ B) fun s t => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply, eulerForm_single, LinearMap.BilinForm.flip_apply,
    GarsideBaxter.eulerForm_single]
  simp [eulerMatrix, GarsideBaxter.eulerMatrix, eq_comm, M.geometricCartanMatrix_comm t s]

/-- The invariant form is the sum of the Euler form and its transpose. -/
theorem eulerForm_add_flip (hl : ∀ s, s ∈ l) (x y : B → ℝ) :
    eulerForm M l x y + eulerForm M l y x = Matrix.toBilin' M.geometricCartanMatrix x y := by
  rw [eulerForm_eq_flip, add_comm]
  exact GarsideBaxter.eulerForm_add_flip M hl x y

/-- The value at two simple roots is `0` if the first comes first in the order. -/
theorem eulerForm_single_of_lt {s t : B} (h : l.idxOf s < l.idxOf t) :
    eulerForm M l (Pi.single s 1) (Pi.single t 1) = 0 := by
  have : s ≠ t := by rintro rfl; exact h.false
  simp [eulerForm_single, eulerMatrix, this, h.not_gt]

/-- The Coxeter element `c` turns the Euler form into minus its transpose: `E (c x, y) = -E (y, x)`.
-/
theorem eulerForm_coxeter (hl : l.Nodup) (hl' : ∀ s, s ∈ l) (x y : B → ℝ) :
    eulerForm M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l) x) y =
      -eulerForm M l y x := by
  rw [eulerForm_eq_flip]
  exact GarsideBaxter.eulerForm_coxeter_right M hl hl' y x

/-! ### The roots of a Coxeter element -/

/-- The first of these roots is a simple root. -/
theorem projectiveRoot_head (s : B) (l : List B) :
    projectiveRoot M (s :: l) s = Pi.single s 1 := by
  simp [projectiveRoot]

/-- These vectors are roots. -/
theorem projectiveRoot_mem_rootSystem (l : List B) (s : B) :
    projectiveRoot M l s ∈ rootSystem M := by
  refine ⟨M.toCoxeterSystem.wordProd (l.take (l.idxOf s)), s, ?_⟩
  unfold root projectiveRoot
  congr!

/-- The Euler form with the root at `s` gives the coordinate at `s`, which for a representation of a
quiver is the dimension of the space of maps from the projective representation at `s`. -/
theorem eulerForm_projectiveRoot (hl : l.Nodup) (hl' : ∀ s, s ∈ l) (x : B → ℝ) (s : B) :
    eulerForm M l (projectiveRoot M l s) x = x s := by
  rw [eulerForm_eq_flip]
  exact GarsideBaxter.eulerForm_projectiveRoot M hl hl' x s

/-- They are the positive roots that the inverse of the Coxeter element makes negative. -/
theorem exists_projectiveRoot_iff (hl : l.Nodup) (hl' : ∀ s, s ∈ l) {f : B → ℝ}
    (hf : f ∈ rootSystem M) :
    (∃ s, projectiveRoot M l s = f) ↔
      0 ≤ f ∧ M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ f ≤ 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨GarsideBaxter.projectiveRoot_nonneg M hl hl' s,
      GarsideBaxter.coxeter_inv_projectiveRoot_nonpos M hl hl' s⟩
  · rintro ⟨h, h'⟩
    obtain ⟨w, s, hw⟩ := hf
    have hr : GarsideBaxter.IsRoot M f := ⟨w, s, by rw [← hw]; unfold root; congr!⟩
    obtain ⟨t, ht⟩ := GarsideBaxter.exists_eq_projectiveRoot M hl hr h h'
    exact ⟨t, ht.symm⟩

/-! ### Weyl groups -/

/-- **Weyl groups.** Let `M` be the Coxeter matrix of a Cartan datum: `⟨e_s, e_t⟩` is the product of
the simple roots `α_s / √d_s` and `α_t / √d_t`, where `α_s` has the square length `2 d_s`. If the
simple reflections are taken in increasing order, then the two Euler forms agree. -/
theorem eulerForm_cartanDatum {I : Type*} [Fintype I] [LinearOrder I]
    (C : QuantumGroup.CartanDatum I) (M : CoxeterMatrix I)
    (h : ∀ s t, (C.pairing s t : ℝ) = √(C.d s) * √(C.d t) * M.geometricCartanMatrix s t)
    {l : List I} (hl : l.Pairwise (· < ·)) (hl' : ∀ s, s ∈ l) (x y : I → ℤ) :
    (Published.RootSystem.eulerForm C x y : ℝ) =
      eulerForm M l (fun s => √(C.d s) * x s) fun s => √(C.d s) * y s := by
  have hlt (s t : I) : l.idxOf s < l.idxOf t ↔ s < t := by
    constructor
    · intro h
      have := List.pairwise_iff_getElem.1 hl _ _ (List.idxOf_lt_length_iff.2 (hl' s))
        (List.idxOf_lt_length_iff.2 (hl' t)) h
      simpa using this
    · intro h
      by_contra h'
      obtain h' | h' := (not_lt.1 h').lt_or_eq
      · have := List.pairwise_iff_getElem.1 hl _ _ (List.idxOf_lt_length_iff.2 (hl' t))
          (List.idxOf_lt_length_iff.2 (hl' s)) h'
        simp only [List.getElem_idxOf] at this
        exact this.not_gt h
      · exact h.ne ((List.idxOf_inj (hl' t)).1 h').symm
  rw [Published.RootSystem.eulerForm, eulerForm, Matrix.toBilin'_apply, Matrix.toBilin'_apply,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Published.RootSystem.eulerMatrix, eulerMatrix, Matrix.of_apply, hlt]
  split_ifs with h1 h2
  · subst h1
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (C.d s))
    push_cast
    linear_combination -(x s : ℝ) * y s * this
  · push_cast
    rw [h]
    ring
  · simp

/-! ### Type `A` -/

/-- In type `A_n` the two matrices of the Euler form are equal. -/
theorem eulerMatrix_A (n : ℕ) : eulerMatrix (CoxeterMatrix.A n) (List.finRange n) =
    (Published.RootSystem.eulerMatrix (QuantumGroup.CartanDatum.typeA n)).map (↑) := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp [eulerMatrix, Published.RootSystem.eulerMatrix, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm]
  · by_cases h : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
    · simp [eulerMatrix, Published.RootSystem.eulerMatrix, QuantumGroup.CartanDatum.typeA,
        QuantumGroup.CartanDatum.ofSymm, QuantumGroup.CartanDatum.pairing, CartanMatrix.A,
        CoxeterMatrix.geometricCartanMatrix, CoxeterMatrix.A, hij, h, h.symm]
    · simp [eulerMatrix, Published.RootSystem.eulerMatrix, QuantumGroup.CartanDatum.typeA,
        QuantumGroup.CartanDatum.ofSymm, QuantumGroup.CartanDatum.pairing, CartanMatrix.A,
        CoxeterMatrix.geometricCartanMatrix, CoxeterMatrix.A, hij, h]
      exact fun _ => ⟨fun h' => h (.inr h'), fun h' => h (.inl h')⟩

/-- The matrix of the Euler form in type `A₂` is triangular, and the order of the two simple
reflections decides which of its halves is zero. -/
theorem eulerMatrix_A₂ :
    eulerMatrix (CoxeterMatrix.A 2) [0, 1] = !![1, 0; -1, 1] ∧
      eulerMatrix (CoxeterMatrix.A 2) [1, 0] = !![1, -1; 0, 1] := by
  have h0 : List.idxOf (0 : Fin 2) [0, 1] < List.idxOf 1 [0, 1] := by decide
  have h1 : List.idxOf (1 : Fin 2) [1, 0] < List.idxOf 0 [1, 0] := by decide
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [eulerMatrix, CoxeterMatrix.geometricCartanMatrix,
      CoxeterMatrix.A, Real.cos_pi_div_three, h0, h1, h0.le, h1.le]

/-- In type `A₂` the two roots are `e₀` and `e₀ + e₁` for the order `0, 1`. -/
theorem projectiveRoot_A₂ :
    projectiveRoot (CoxeterMatrix.A 2) [0, 1] 0 = ![1, 0] ∧
      projectiveRoot (CoxeterMatrix.A 2) [0, 1] 1 = ![1, 1] := by
  constructor
  · rw [projectiveRoot_head]
    ext i
    fin_cases i <;> simp
  · ext i
    simp only [projectiveRoot]
    rw [show List.take (List.idxOf (1 : Fin 2) [0, 1]) [(0 : Fin 2), 1] = [0] by decide,
      CoxeterSystem.wordProd_singleton, CoxeterMatrix.toCoxeterSystem_simple,
      CoxeterMatrix.titsRepresentation_simple_apply']
    fin_cases i
    · norm_num [CoxeterMatrix.geometricCartanMatrix, CoxeterMatrix.A, Real.cos_pi_div_three,
        Fin.sum_univ_two]
    · simp

end Published3.Coxeter.EulerFormSanity
