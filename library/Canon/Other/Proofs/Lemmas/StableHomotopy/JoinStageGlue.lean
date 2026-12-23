import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageThom

/-!
# The next stage of the join as lines

A point of the join of `L + 2` copies of `K` lies on a line from a point of the join of `L + 1`
copies to a point of the last copy; the point of the line is unique, and so is each end unless the
point is the other one.

## Main results

* `Canon.StableHomotopy.JoinStage.exists_joinLast_eq`
* `Canon.StableHomotopy.JoinStage.eq_of_joinLast_eq`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval

namespace JoinStage

variable {K : Type} {L : ℕ}

/-- The point at height `τ` of the line from a point of a stage to a point of the new copy. -/
def joinLast (x : JoinStage K L) (k : K) (τ : I) : JoinStage K (L + 1) :=
  ⟨Fin.snoc (fun i => Cone.scale (σ τ) (x.1 i)) (Cone.mk τ k), by
    simp [Fin.sum_univ_castSucc, ← Finset.mul_sum, x.2]⟩

theorem joinLast_last (x : JoinStage K L) (k : K) (τ : I) :
    (joinLast x k τ).1 (Fin.last (L + 1)) = Cone.mk τ k :=
  Fin.snoc_last (α := fun _ : Fin (L + 2) => Cone K) (Cone.mk τ k)
    fun i => Cone.scale (σ τ) (x.1 i)

theorem joinLast_castSucc (x : JoinStage K L) (k : K) (τ : I) (i : Fin (L + 1)) :
    (joinLast x k τ).1 i.castSucc = Cone.scale (σ τ) (x.1 i) :=
  Fin.snoc_castSucc (α := fun _ : Fin (L + 2) => Cone K) (Cone.mk τ k)
    (fun i => Cone.scale (σ τ) (x.1 i)) i

theorem height_joinLast_last (x : JoinStage K L) (k : K) (τ : I) :
    Cone.height ((joinLast x k τ).1 (Fin.last (L + 1))) = τ := by
  rw [joinLast_last, Cone.height_mk]

/-- Points of two lines agree only at one time, and then so do the ends they do not forget. -/
theorem eq_of_joinLast_eq {x x' : JoinStage K L} {k k' : K} {τ τ' : I}
    (h : joinLast x k τ = joinLast x' k' τ') :
    τ = τ' ∧ (τ ≠ 0 → k = k') ∧ (τ ≠ 1 → x = x') := by
  have hl := congrArg (fun y : JoinStage K (L + 1) => y.1 (Fin.last (L + 1))) h
  simp only [joinLast_last] at hl
  obtain ⟨rfl, hk⟩ := Cone.mk_eq_mk.1 hl
  refine ⟨rfl, fun h0 => hk.resolve_left h0, fun h1 => Subtype.ext (funext fun i => ?_)⟩
  have hi := congrArg (fun y : JoinStage K (L + 1) => y.1 i.castSucc) h
  simp only [joinLast_castSucc] at hi
  have hσ : (σ τ : ℝ) ≠ 0 := fun e => h1 (unitInterval.symm_eq_zero.1 (Subtype.ext e))
  revert hi
  induction x.1 i using Quotient.inductionOn with
  | _ a => induction x'.1 i using Quotient.inductionOn with
    | _ b =>
      intro hi
      obtain ⟨ht, hg⟩ := Cone.mk_eq_mk.1 hi
      have ht' : a.1 = b.1 := Subtype.ext (mul_left_cancel₀ hσ (by simpa using congrArg Subtype.val ht))
      exact Cone.mk_eq_mk.2 ⟨ht', hg.imp_left fun e =>
        Subtype.ext ((mul_eq_zero.1 (by simpa using congrArg Subtype.val e)).resolve_left hσ)⟩

/-- At height zero the end in the new copy is forgotten. -/
theorem joinLast_zero_eq (x : JoinStage K L) (k k' : K) : joinLast x k 0 = joinLast x k' 0 :=
  Subtype.ext (congrArg (Fin.snoc (α := fun _ : Fin (L + 2) => Cone K)
    fun i => Cone.scale (σ 0) (x.1 i)) (Cone.mk_zero k k'))

/-- At height one the end in the old copies is forgotten. -/
theorem joinLast_one_eq (x x' : JoinStage K L) (k : K) : joinLast x k 1 = joinLast x' k 1 := by
  have e : (fun i => Cone.scale (σ 1) (x.1 i)) = fun i => Cone.scale (σ 1) (x'.1 i) := by
    funext i
    induction x.1 i using Quotient.inductionOn with
    | _ a => induction x'.1 i using Quotient.inductionOn with
      | _ b => exact Cone.mk_eq_mk.2 ⟨by simp, Or.inl (by simp)⟩
  exact Subtype.ext
    (congrArg (fun f => Fin.snoc (α := fun _ : Fin (L + 2) => Cone K) f (Cone.mk 1 k)) e)

/-- Every point of the next stage lies on a line. -/
theorem exists_joinLast_eq [One K] (y : JoinStage K (L + 1)) :
    ∃ x k τ, joinLast x k τ = y := by
  obtain ⟨⟨τ, k⟩, hl⟩ := Quotient.exists_rep (y.1 (Fin.last (L + 1)))
  choose a ha using fun i : Fin (L + 1) => Quotient.exists_rep (y.1 i.castSucc)
  have hh : ∀ i, Cone.height (y.1 i.castSucc) = (a i).1 := fun i => by rw [← ha i]; rfl
  have hs : ∑ i, ((a i).1 : ℝ) + (τ : ℝ) = 1 := by
    have hy := y.2
    rw [Fin.sum_univ_castSucc, ← hl] at hy
    simp only [hh] at hy
    exact hy
  have hle : ∀ i, ((a i).1 : ℝ) ≤ σ τ := fun i => by
    have := Finset.single_le_sum (f := fun i => ((a i).1 : ℝ)) (fun i _ => (a i).1.2.1)
      (Finset.mem_univ i)
    rw [unitInterval.coe_symm_eq]
    linarith
  by_cases h1 : τ = 1
  · subst h1
    refine ⟨point, k, 1, Subtype.ext (funext fun j => ?_)⟩
    induction j using Fin.lastCases with
    | last => rw [joinLast_last, ← hl]; rfl
    | cast i =>
      rw [joinLast_castSucc, ← ha i]
      have h0 : (a i).1 = 0 := Subtype.ext
        (le_antisymm (by simpa using hle i) (a i).1.2.1)
      exact Cone.mk_eq_mk.2 ⟨by simp [h0], Or.inl (by simp)⟩
  · have hσ : (0 : ℝ) < σ τ := lt_of_le_of_ne (σ τ).2.1
      fun e => h1 (unitInterval.symm_eq_zero.1 (Subtype.ext e.symm))
    let s : Fin (L + 1) → I := fun i => ⟨(a i).1 / σ τ,
      div_nonneg (a i).1.2.1 hσ.le, (div_le_one hσ).2 (hle i)⟩
    have hs' : ∑ i, (Cone.height (Cone.mk (s i) (a i).2) : ℝ) = 1 := by
      simp only [Cone.height_mk, s, ← Finset.sum_div]
      rw [div_eq_one_iff_eq hσ.ne', unitInterval.coe_symm_eq]
      linarith
    refine ⟨⟨fun i => Cone.mk (s i) (a i).2, hs'⟩, k, τ, Subtype.ext (funext fun j => ?_)⟩
    induction j using Fin.lastCases with
    | last => rw [joinLast_last, ← hl]; rfl
    | cast i =>
      rw [joinLast_castSucc, ← ha i, Cone.scale_mk]
      exact Cone.mk_eq_mk.2 ⟨Subtype.ext (mul_div_cancel₀ _ hσ.ne'), Or.inr rfl⟩

/-- The lines depend continuously on their ends and the time. -/
theorem continuous_joinLast [TopologicalSpace K] :
    Continuous fun p : (JoinStage K L × K) × I => joinLast p.1.1 p.1.2 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  induction j using Fin.lastCases with
  | last =>
    exact (Cone.continuous_mk.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).congr
        fun p => (joinLast_last p.1.1 p.1.2 p.2).symm
  | cast i =>
    exact (Cone.continuous_scale.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))))).congr
        fun p => (joinLast_castSucc p.1.1 p.1.2 p.2 i).symm

end JoinStage

end StableHomotopy

end Canon

end
