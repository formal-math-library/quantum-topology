/-
The standard permutative representation of the Cuntz algebra on infinite words.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Cuntz isometries on infinite words

The infinite words in an alphabet `ι` are an orthonormal basis of the Hilbert space of square
summable functions of a word.  For each letter there is an isometry that prepends it to every word.
The ranges of these isometries are orthogonal to each other and, for a finite alphabet with `n`
letters, add up to the whole space, so that the isometries generate a copy of the Cuntz algebra
`O_n`, its standard permutative representation.

## Main definitions

* `Published2.CuntzWords.prepend i`: the isometry that prepends the letter `i`.
* `Published2.CuntzWords.strip i`: its adjoint, which removes a leading letter `i`.
-/

open scoped lp ENNReal

noncomputable section

namespace Published2.CuntzWords

variable {ι : Type*}

open Classical in
/-- Prepending a letter keeps the sum of the squares. -/
private theorem hasSum_prepend (i : ι) (f : ℓ²(ℕ → ι, ℂ)) :
    HasSum (fun w : ℕ → ι => ‖if w 0 = i then f (fun n => w (n + 1)) else 0‖ ^ (2 : ℝ≥0∞).toReal)
      (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
  let c : (ℕ → ι) → ℕ → ι := fun w n => n.casesOn i w
  have hc : Function.Injective c := fun _ _ h => funext fun n => congrFun h (n + 1)
  refine (hc.hasSum_iff fun w hw => ?_).1 ?_
  · have h0 : w 0 ≠ i := fun h => hw ⟨fun n => w (n + 1), funext fun n => by cases n <;> simp [c, h]⟩
    simp [h0]
  · convert lp.hasSum_norm (p := 2) (by norm_num) f using 2 with w
    simp [c]

open Classical in
/-- The *Cuntz isometry* `S_i` on infinite words: the isometry of the Hilbert space with orthonormal
basis the infinite words in the alphabet `ι` which prepends the letter `i` to every word.  On a
square summable function `f` of a word it is `(S_i f)(w) = f(w₁ w₂ …)` if `w₀ = i`, and `0` at the
words with another first letter.

See more: standard notion (Bratteli and Jorgensen, Iterated function systems and permutation representations of the Cuntz algebra)
Convention: the alphabet may be any type; for a finite one these are the generators of the Cuntz algebra in its standard permutative representation. -/
def prepend (i : ι) : ℓ²(ℕ → ι, ℂ) →ₗᵢ[ℂ] ℓ²(ℕ → ι, ℂ) where
  toFun f := ⟨fun w => if w 0 = i then f (fun n => w (n + 1)) else 0,
    memℓp_gen (hasSum_prepend i f).summable⟩
  map_add' f g := by
    refine lp.ext (funext fun w => ?_)
    change ite _ ((f + g : ℓ²(ℕ → ι, ℂ)) _) 0 = ite _ (f _) 0 + ite _ (g _) 0
    rw [lp.coeFn_add]
    split_ifs
    exacts [rfl, (add_zero 0).symm]
  map_smul' a f := by
    refine lp.ext (funext fun w => ?_)
    change ite _ ((a • f : ℓ²(ℕ → ι, ℂ)) _) 0 = a • ite _ (f _) 0
    rw [lp.coeFn_smul]
    split_ifs
    exacts [rfl, (smul_zero a).symm]
  norm_map' f := by
    let F : ℓ²(ℕ → ι, ℂ) := ⟨_, memℓp_gen (hasSum_prepend i f).summable⟩
    have h := (lp.hasSum_norm (p := 2) (by norm_num) F).unique (hasSum_prepend i f)
    exact (Real.rpow_left_inj (norm_nonneg F) (norm_nonneg f) (by norm_num)).1 h

/-- The *adjoint Cuntz isometry* `S_i*` on infinite words: the bounded operator which removes the
first letter of the words that begin with `i` and sends all other words to `0`.  It is defined as
the adjoint of `prepend i`.

See more: standard notion (Bratteli and Jorgensen, Iterated function systems and permutation representations of the Cuntz algebra) -/
def strip (i : ι) : ℓ²(ℕ → ι, ℂ) →L[ℂ] ℓ²(ℕ → ι, ℂ) :=
  (prepend i).toContinuousLinearMap.adjoint

end Published2.CuntzWords
