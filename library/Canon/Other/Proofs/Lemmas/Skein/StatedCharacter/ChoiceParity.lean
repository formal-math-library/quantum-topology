import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The parity of the choices that give a bijection

Given a map `a` of `P` and two maps of `X` into a set `ι`, choose for each element of `X` one of
its two images. Modulo two the number of choices that give a bijection of `P ⊕ X` with `ι` is the
determinant of the rows `δ (a p)` and `δ (b x false) + δ (b x true)`: it is one exactly when the
sets have one size and a function on `ι` that vanishes on `a` and has no jumps along `b` is zero.
-/

open Finset Function Matrix

namespace Canon.Skein.StatedCharacter

variable {P X ι : Type*} [Fintype P] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- The map of `P ⊕ X` into `ι` given by a choice of one of the two images of each element of
`X`. -/
def choiceMap (a : P → ι) (b : X → Bool → ι) (c : X → Bool) : P ⊕ X → ι :=
  Sum.elim a fun x => b x (c x)

omit [DecidableEq X] [Fintype ι] in
/-- A matrix over two elements with one entry one in each row has determinant one exactly when the
columns of these entries are all different. -/
lemma det_single_rows [Fintype ι] (φ : ι → ι) [Decidable (Bijective φ)] :
    (Matrix.of fun i => (Pi.single (φ i) 1 : ι → ZMod 2)).det =
      if Bijective φ then 1 else 0 := by
  split_ifs with h
  · have e : Matrix.of (fun i => (Pi.single (φ i) 1 : ι → ZMod 2)) =
        Equiv.Perm.permMatrix (ZMod 2) (Equiv.ofBijective φ h) := by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Pi.single_apply, eq_comm]
    rw [e, det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective φ h)) with s | s <;> simp [s]
  · have hi : ¬Injective φ := fun hi => h (Finite.injective_iff_bijective.1 hi)
    obtain ⟨i, j, e, hne⟩ := Function.not_injective_iff.1 hi
    exact Matrix.det_zero_of_row_eq hne (show (Pi.single (φ i) 1 : ι → ZMod 2) = _ by rw [e]; rfl)

open scoped Classical in
/-- The parity of the choices that give a bijection. -/
theorem sum_bijective_choices (a : P → ι) (b : X → Bool → ι) :
    (∑ c : X → Bool, if Bijective (choiceMap a b c) then (1 : ZMod 2) else 0) =
      if Fintype.card P + Fintype.card X = Fintype.card ι ∧
        ∀ f : ι → ZMod 2, (∀ p, f (a p) = 0) → (∀ x, f (b x false) + f (b x true) = 0) → f = 0
      then 1 else 0 := by
  by_cases hcard : Fintype.card P + Fintype.card X = Fintype.card ι
  swap
  · rw [if_neg fun h => hcard h.1, Finset.sum_eq_zero]
    exact fun c _ => if_neg fun h => hcard (by simpa using Fintype.card_of_bijective h)
  let e : ι ≃ P ⊕ X := Fintype.equivOfCardEq (by simpa using hcard.symm)
  -- the rows, and the terms into which each splits
  let row : P ⊕ X → Bool → ι → ZMod 2 := fun z j => Pi.single (Sum.elim a (b · j) z) 1
  let A : ι → Finset Bool := fun i => Sum.elim (fun _ => {false}) (fun _ => univ) (e i)
  let M : Matrix ι ι (ZMod 2) := Matrix.of fun i => ∑ j ∈ A i, row (e i) j
  have hM : M.det = ∑ c : X → Bool, if Bijective (choiceMap a b c) then (1 : ZMod 2) else 0 := by
    refine
      ((detRowAlternating : (ι → ZMod 2) [⋀^ι]→ₗ[ZMod 2] ZMod 2).toMultilinearMap.map_sum_finset
      (fun i j => row (e i) j) A).trans ?_
    refine Finset.sum_bij' (fun r _ x => r (e.symm (.inr x)))
      (fun c _ i => Sum.elim (fun _ => false) c (e i)) (fun _ _ => mem_univ _)
      (fun c _ => Fintype.mem_piFinset.2 fun i => ?_) (fun r hr => funext fun i => ?_)
      (fun c _ => funext fun x => by simp) fun r hr => ?_
    · simp only [A]; rcases e i with p | x <;> simp
    · have := Fintype.mem_piFinset.1 hr i
      obtain ⟨z, rfl⟩ := e.symm.surjective i
      rcases z with p | x <;> simp_all [A]
    · have hrow : (fun i => row (e i) (r i)) =
          fun i => Pi.single (choiceMap a b (fun x => r (e.symm (.inr x))) (e i)) 1 :=
        funext fun i => by
        obtain ⟨z, rfl⟩ := e.symm.surjective i
        rcases z with p | x <;> simp [row, choiceMap]
      show Matrix.det (Matrix.of fun i => row (e i) (r i)) = _
      rw [hrow]
      refine (det_single_rows fun i => choiceMap a b (fun x => r (e.symm (.inr x))) (e i)).trans ?_
      exact if_congr ⟨fun h => by simpa [comp_def] using h.comp e.symm.bijective,
        fun h => h.comp e.bijective⟩ rfl rfl
  rw [← hM]
  have hv : ∀ v : ι → ZMod 2, ∀ i, (M *ᵥ v) i =
      Sum.elim (fun p => v (a p)) (fun x => v (b x false) + v (b x true)) (e i) := by
    intro v i
    show (∑ j ∈ A i, row (e i) j) ⬝ᵥ v = _
    simp only [A, row]
    rcases e i with p | x <;> simp [add_comm]
  split_ifs with h
  · refine (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ fun h0 => ?_
    obtain ⟨v, hne, hz⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hne (h.2 v (fun p => ?_) fun x => ?_)
    · simpa [hv] using congrFun hz (e.symm (.inl p))
    · simpa [hv] using congrFun hz (e.symm (.inr x))
  · push Not at h
    obtain ⟨f, hp, hx, hne⟩ := h hcard
    refine exists_mulVec_eq_zero_iff.1 ⟨f, hne, funext fun i => ?_⟩
    rw [hv]
    rcases e i with p | x
    exacts [hp p, hx x]

end Canon.Skein.StatedCharacter
