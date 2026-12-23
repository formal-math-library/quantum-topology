/-
Tests for the Cuntz isometries on infinite words.
-/
import Canon.Published2.CuntzWords
import Canon.Published2.CuntzFamily

/-!
# Tests for the Cuntz isometries on infinite words

* `S_i` sends the basis vector of the word `w` to that of `i w`, and `S_i*` sends that of `i w` back
  to that of `w` and those of all words with another first letter to `0`.
* The isometries satisfy the Cuntz relations: `S_i* S_j` is `1` for `i = j` and `0` otherwise, and
  `∑ S_i S_i* = 1` for a finite alphabet, so that they are a Cuntz family.
* For an alphabet with two letters no `S_i` is onto, and for an alphabet with one letter `S_i` is
  the identity.
-/

namespace Published2.CuntzWords.Sanity

open scoped lp InnerProductSpace

noncomputable section

variable {ι : Type*}

/-- The word `i w₀ w₁ …`. -/
def cons (i : ι) (w : ℕ → ι) (n : ℕ) : ι := n.casesOn i w

theorem cons_head_tail (w : ℕ → ι) : cons (w 0) (fun n => w (n + 1)) = w :=
  funext fun n => by cases n <;> rfl

open Classical in
/-- The basis vector of a word. -/
def basis (w : ℕ → ι) : ℓ²(ℕ → ι, ℂ) := lp.single 2 w (1 : ℂ)

theorem basis_apply_self (w : ℕ → ι) : basis w w = 1 := by
  classical exact lp.single_apply_self _ _ _

theorem basis_apply_ne {v w : ℕ → ι} (h : v ≠ w) : basis w v = 0 := by
  classical exact lp.single_apply_ne _ _ _ h

theorem inner_basis (w : ℕ → ι) (f : ℓ²(ℕ → ι, ℂ)) : ⟪basis w, f⟫_ℂ = f w := by
  classical
  simp [basis, lp.inner_single_left]

/-- `S_i` sends the basis vector of `w` to that of `i w`. -/
theorem prepend_basis (i : ι) (w : ℕ → ι) : prepend i (basis w) = basis (cons i w) := by
  classical
  refine lp.ext (funext fun v => ?_)
  change (if v 0 = i then basis w (fun n => v (n + 1)) else 0) = basis (cons i w) v
  by_cases hv : v = cons i w
  · subst hv
    rw [basis_apply_self]
    exact (if_pos rfl).trans (basis_apply_self w)
  · rw [basis_apply_ne hv]
    refine ite_eq_right_iff.2 fun h => basis_apply_ne fun h' => hv ?_
    rw [← cons_head_tail v, h, h']

/-- The adjoint reads the function at the longer word. -/
theorem strip_apply (i : ι) (f : ℓ²(ℕ → ι, ℂ)) (w : ℕ → ι) : strip i f w = f (cons i w) := by
  rw [← inner_basis w, strip, ContinuousLinearMap.adjoint_inner_right]
  exact (congrArg (⟪·, f⟫_ℂ) (prepend_basis i w)).trans (inner_basis _ f)

/-- `S_i*` removes the first letter `i`. -/
theorem strip_basis_cons (i : ι) (w : ℕ → ι) : strip i (basis (cons i w)) = basis w := by
  refine lp.ext (funext fun v => ?_)
  rw [strip_apply]
  by_cases h : v = w
  · rw [h, basis_apply_self, basis_apply_self]
  · rw [basis_apply_ne h, basis_apply_ne fun h' => h (funext fun n => congrFun h' (n + 1))]

/-- `S_i*` kills the words with another first letter. -/
theorem strip_basis_of_ne {i : ι} {w : ℕ → ι} (h : w 0 ≠ i) : strip i (basis w) = 0 := by
  refine lp.ext (funext fun v => ?_)
  rw [strip_apply, basis_apply_ne fun h' => h (congrFun h' 0).symm]
  rfl

/-- `S_i* S_i = 1`. -/
theorem strip_prepend_self (i : ι) (f : ℓ²(ℕ → ι, ℂ)) : strip i (prepend i f) = f := by
  refine lp.ext (funext fun v => ?_)
  rw [strip_apply]
  exact if_pos rfl

/-- `S_i* S_j = 0` for different letters. -/
theorem strip_prepend_of_ne {i j : ι} (h : i ≠ j) (f : ℓ²(ℕ → ι, ℂ)) : strip i (prepend j f) = 0 := by
  refine lp.ext (funext fun v => ?_)
  rw [strip_apply]
  exact if_neg h

/-- `∑ S_i S_i* = 1` for a finite alphabet. -/
theorem sum_prepend_strip [Fintype ι] (f : ℓ²(ℕ → ι, ℂ)) : ∑ i, prepend i (strip i f) = f := by
  classical
  refine lp.ext (funext fun v => ?_)
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single (v 0)]
  · change (if v 0 = v 0 then strip (v 0) f (fun n => v (n + 1)) else 0) = f v
    rw [if_pos rfl, strip_apply, cons_head_tail]
  · exact fun i _ hi => if_neg hi.symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For a finite alphabet the isometries are a Cuntz family of bounded operators. -/
theorem isCuntzFamily_prepend [Fintype ι] :
    IsCuntzFamily (A := ℓ²(ℕ → ι, ℂ) →L[ℂ] ℓ²(ℕ → ι, ℂ))
      fun i : ι => (prepend i).toContinuousLinearMap := by
  have hs (i : ι) : star (prepend i).toContinuousLinearMap = strip i :=
    ContinuousLinearMap.star_eq_adjoint _
  refine ⟨fun i => ?_, fun {i j} h => ?_, ?_⟩
  · rw [hs]
    refine ContinuousLinearMap.ext fun f => ?_
    rw [mul_apply_eq_comp, one_apply_eq_self]
    exact strip_prepend_self i f
  · rw [hs]
    refine ContinuousLinearMap.ext fun f => ?_
    rw [mul_apply_eq_comp]
    exact strip_prepend_of_ne h f
  · refine ContinuousLinearMap.ext fun f => ?_
    simp only [hs, sum_apply, mul_apply_eq_comp, one_apply_eq_self]
    exact sum_prepend_strip f

/-- With two letters no `S_i` is onto. -/
theorem not_surjective_prepend {i j : ι} (h : i ≠ j) : ¬ Function.Surjective (prepend i) := by
  intro hs
  obtain ⟨f, hf⟩ := hs (basis fun _ => j)
  have h1 : strip j (basis (cons j fun _ => j)) = 0 := by
    rw [show cons j (fun _ => j) = fun _ => j from cons_head_tail fun _ => j, ← hf,
      strip_prepend_of_ne h.symm]
  rw [strip_basis_cons] at h1
  have h2 : (1 : ℂ) = 0 := (basis_apply_self fun _ => j).symm.trans (by rw [h1]; rfl)
  exact one_ne_zero h2

/-- With one letter `S_i` is the identity. -/
theorem prepend_of_unique [Unique ι] (i : ι) (f : ℓ²(ℕ → ι, ℂ)) : prepend i f = f := by
  refine lp.ext (funext fun v => ?_)
  exact (if_pos (Subsingleton.elim _ _)).trans (congrArg f (Subsingleton.elim _ _))

end

end Published2.CuntzWords.Sanity
