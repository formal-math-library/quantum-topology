import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Isotopy

/-!
# Composition of isotopies in the three-sphere

The isotopy that does not move and the composite of two isotopies, one after the other.
-/

noncomputable section

open scoped ContDiff

namespace Canon.SphereIsotopy

variable {L₀ L₁ L₂ : SphereLink}

/-- The isotopy that does not move.

-/
protected def refl (L : SphereLink) : SphereIsotopy L L where
  curve i _ := L.curve i
  norm_curve i _ := L.norm_curve i
  smooth i := (L.smooth i).comp contDiff_snd
  periodic i _ := L.periodic i
  deriv_ne_zero i _ := L.deriv_ne_zero i
  eq_imp i j _ := L.eq_imp i j
  start_eq _ _ _ := rfl
  component := Equiv.refl _
  reparam _ := .id
  final_eq _ _ _ _ := rfl

/-- The composite of two isotopies: one and then the other, each at twice the speed.

-/
def trans (f : SphereIsotopy L₀ L₁) (g : SphereIsotopy L₁ L₂) : SphereIsotopy L₀ L₂ where
  curve i s t := if s ≤ 1 / 2 then f.curve i (2 * s) t
    else g.curve (f.component i) (2 * s - 1) ((f.reparam i).toFun t)
  norm_curve i s t := by
    split
    · exact f.norm_curve _ _ _
    · exact g.norm_curve _ _ _
  smooth i := by
    have h : Function.uncurry (fun s t => if s ≤ 1 / 2 then f.curve i (2 * s) t
        else g.curve (f.component i) (2 * s - 1) ((f.reparam i).toFun t)) = fun p : ℝ × ℝ =>
          f.curve i (2 * p.1) p.2 +
            g.curve (f.component i) (2 * p.1 - 1) ((f.reparam i).toFun p.2) -
          L₁.curve (f.component i) ((f.reparam i).toFun p.2) := by
      funext ⟨s, t⟩
      simp only [Function.uncurry_apply_pair]
      split_ifs with hs
      · rw [congrFun (g.start_eq (f.component i) (2 * s - 1) (by linarith)), add_sub_cancel_right]
      · rw [f.final_eq i (2 * s) t (by linarith), add_sub_cancel_left]
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (f.reparam i).toFun p.2 :=
      (f.reparam i).smooth.comp contDiff_snd
    rw [h]
    refine ContDiff.sub (ContDiff.add ?_ ?_) ((L₁.smooth _).comp hr)
    · exact (f.smooth i).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    · exact (g.smooth _).comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk hr)
  periodic i s t := by
    simp only [(f.reparam i).map_add_one]
    split
    · exact f.periodic i _ t
    · exact g.periodic _ _ _
  deriv_ne_zero i s t := by
    by_cases hs : s ≤ 1 / 2
    · simp only [if_pos hs]
      exact f.deriv_ne_zero i (2 * s) t
    · simp only [if_neg hs]
      have hg : Differentiable ℝ (g.curve (f.component i) (2 * s - 1)) :=
        ((g.smooth (f.component i)).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      rw [show (fun t => g.curve (f.component i) (2 * s - 1) ((f.reparam i).toFun t)) =
          g.curve (f.component i) (2 * s - 1) ∘ (f.reparam i).toFun from rfl,
        deriv.scomp t (hg _) ((f.reparam i).differentiable t)]
      exact smul_ne_zero ((f.reparam i).deriv_pos t).ne' (g.deriv_ne_zero _ _ _)
  eq_imp i j s t t' h := by
    by_cases hs : s ≤ 1 / 2
    · simp only [if_pos hs] at h
      exact f.eq_imp i j (2 * s) t t' h
    · simp only [if_neg hs] at h
      obtain ⟨hij, k, hk⟩ := g.eq_imp _ _ _ _ _ h
      obtain rfl := f.component.injective hij
      refine ⟨rfl, k, (f.reparam i).strictMono.injective (hk.trans ?_)⟩
      exact ((f.reparam i).map_add_int t k).symm
  start_eq i s hs := by
    funext t
    rw [if_pos (by linarith), f.start_eq i _ (by linarith)]
  component := f.component.trans g.component
  reparam i := (f.reparam i).trans (g.reparam (f.component i))
  final_eq i s t hs := by
    rw [if_neg (by linarith), g.final_eq _ _ _ (by linarith)]
    rfl

end Canon.SphereIsotopy
