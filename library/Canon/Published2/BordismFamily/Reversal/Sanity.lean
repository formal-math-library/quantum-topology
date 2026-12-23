/-
Tests for `Canon.Published2.BordismFamily.Reversal`.
-/
import Canon.Published2.BordismFamily.Reversal
import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Tests for the time reversal of families of embedded bordisms

* Reversing time in one direction twice changes nothing, and reversals in two directions commute.
* What comes in is exchanged with what goes out, in the reversed direction only, and the positions
  of the bordism in `ℝ^r` stay.
* The reversal is natural in the parameter of the family, and selecting intervals before it is
  selecting the opposite ones after it.
* The reversed cup is the cap: a bordism from the empty set to two points becomes one from two
  points to the empty set.
-/

namespace Published2.BordismFamily.ReversalSanity

open HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- Reversing time in a direction twice changes nothing. -/
theorem reverse_reverse (i : Fin d) (σ : PBordSimplex r n d k l) : reverse i (reverse i σ) = σ := by
  refine PBordSimplex.ext (funext fun j => ?_) (Set.ext fun x => ?_)
  · by_cases h : j = i
    · subst h
      exact IntSimplex.ext (funext fun a => by simp [reverse, reverseIntervals])
        (funext fun a => by simp [reverse, reverseIntervals])
    · simp [reverse, h]
  · simp [reverse]

/-- Reversals of time in two directions commute. -/
theorem reverse_comm (i j : Fin d) (σ : PBordSimplex r n d k l) :
    reverse i (reverse j σ) = reverse j (reverse i σ) := by
  by_cases h : i = j
  · rw [h]
  refine PBordSimplex.ext ?_ (Set.ext fun x => ?_)
  · simp only [reverse, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm (Ne.symm h) _ _ _
  · simp only [reverse, Set.mem_ofPred_eq, Function.update_of_ne h,
      Function.update_of_ne (Ne.symm h)]
    rw [Function.update_comm h]

/-- What comes in is exchanged with what goes out: at the times of the first interval the reversed
bordism has the positions that the bordism has at the times of the last interval, and so on. -/
theorem exists_mem_interval_iff (i : Fin d) (σ : PBordSimplex r n d k l) (a : Fin (k i + 1))
    (s : ExtSimplex l) (v : Fin r → ℝ) :
    (∃ t, (v, t, s) ∈ (reverse i σ).M ∧
        t i ∈ Set.Icc (((reverse i σ).I i).a a s) (((reverse i σ).I i).b a s)) ↔
      ∃ t, (v, t, s) ∈ σ.M ∧ t i ∈ Set.Icc ((σ.I i).a a.rev s) ((σ.I i).b a.rev s) := by
  constructor <;> rintro ⟨t, ht, h₁, h₂⟩ <;>
    refine ⟨Function.update t i (-t i), by simpa [reverse] using ht, ?_, ?_⟩ <;>
    simp only [reverse, reverseIntervals, Function.update_self] at h₁ h₂ ⊢ <;> linarith

/-- In the other directions the bordism may be cut at the same times as before. -/
theorem reverse_I_of_ne {i j : Fin d} (h : j ≠ i) (σ : PBordSimplex r n d k l) :
    (reverse i σ).I j = σ.I j :=
  Function.update_of_ne h _ _

/-- The reversal is natural in the parameter of the family: it is a map of simplicial sets. -/
theorem reverse_spatial (i : Fin d) (f : Fin (m + 1) → Fin (l + 1)) (σ : PBordSimplex r n d k l) :
    reverse i (σ.spatial f) = (reverse i σ).spatial f := by
  refine PBordSimplex.ext (funext fun j => ?_) rfl
  by_cases h : j = i
  · subst h
    simp only [reverse, PBordSimplex.spatial, Function.update_self]
    rfl
  · simp only [reverse, PBordSimplex.spatial, Function.update_of_ne h]

/-- The selection of the intervals opposite to those selected by `g`. -/
def opposite {p q : ℕ} (g : Fin (p + 1) →o Fin (q + 1)) : Fin (p + 1) →o Fin (q + 1) where
  toFun a := (g a.rev).rev
  monotone' _ _ h := Fin.rev_le_rev.2 (g.monotone (Fin.rev_le_rev.2 h))

/-- To select some intervals and then reverse time is to reverse time and then select the opposite
intervals: composites are reversed. -/
theorem reverse_reindex {k' : Fin d → ℕ} (i : Fin d) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (σ : PBordSimplex r n d k l) :
    reverse i (σ.reindex g) = (reverse i σ).reindex (Function.update g i (opposite (g i))) := by
  have hI : (reverse i (σ.reindex g)).I =
      ((reverse i σ).reindex (Function.update g i (opposite (g i)))).I := by
    funext j
    by_cases h : j = i
    · subst h
      simp only [reverse, PBordSimplex.reindex, Function.update_self]
      exact IntSimplex.ext
        (funext fun a => congrArg (fun b s => -(σ.I j).b b s) (Fin.rev_rev _).symm)
        (funext fun a => congrArg (fun b s => -(σ.I j).a b s) (Fin.rev_rev _).symm)
    · simp only [reverse, PBordSimplex.reindex, Function.update_of_ne h]
  have hbox (x : Total r d l) := mem_boxFamily_reverse i (σ.reindex g).I x.2
  refine PBordSimplex.ext hI (Set.ext fun x => and_congr_right fun _ => (hbox x).symm.trans ?_)
  exact iff_of_eq (congrArg (fun I => x.2 ∈ boxFamily I) hI)

/-- The cup, an arc from the empty set to two points, becomes the cap, an arc from two points to the
empty set. -/
theorem reverse_cup :
    (reverse 0 PBordSimplex.cup).M = {x | x.2.1 0 = -(1 / 2) - 2 * x.1 0 ^ 2 ∧ -1 < x.2.1 0} := by
  ext x
  simp only [reverse, PBordSimplex.cup_M, cupSet, Set.mem_ofPred_eq, Function.update_self]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end Published2.BordismFamily.ReversalSanity
