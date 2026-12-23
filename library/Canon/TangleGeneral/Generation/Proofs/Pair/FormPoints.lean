import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Pair.FormCentre

/-!
# The horizontal points of a form of a pair

A horizontal point of a family with the form of a pair is a zero of the slope of the height.  It
is a marked maximum before the time of the least slope and a minimum after it, and at that time a
marked birth.  So such a family has framed heights, only extrema where the least slope does not
vanish, and no horizontal point where it is positive.

## Main results

* `TangleGeneral.Generation.PairArc.IsFormOf.hasPoints_framedPoint`: framed heights.
* `TangleGeneral.Generation.PairArc.IsFormOf.hasPoints_extremumPoint`: only extrema.
* `TangleGeneral.Generation.PairArc.IsFormOf.hasPoints_noPoint`: no horizontal point.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation.PairArc

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {A : PairArc k l} {σ : MarkedSimplex kk l}
  {c : ∀ i, Fin (kk i)}

namespace IsFormOf

variable (hA : A.IsFormOf σ c)
include hA

/-- The curve through a point at a time inside the box is a parameter of the member. -/
theorem isCurveAt {x : Total 0 (k + 1) l} {v : ℝ} (hv : v ∈ A.boxTimes σ x.2.2)
    (hx : A.path (v, x.2.2.1) = x.2.1) :
    IsCurveAt σ.M x (fun t ↦ A.path (v + t, x.2.2.1)) ∧
      deriv (fun t ↦ A.path (v + t, x.2.2.1)) 0 = A.velocity x.2.2 v := by
  have hd : deriv (fun t ↦ A.path (v + t, x.2.2.1)) 0 = A.velocity x.2.2 v := by
    rw [deriv_comp_const_add (fun u ↦ A.path (u, x.2.2.1)), add_zero]
    rfl
  refine ⟨⟨?_, by simp [hx], hd.symm ▸ A.velocity_ne_zero hv.1, ?_⟩, hd⟩
  · have hs := (A.contDiffOn_slice x.2.2).contDiffAt ((A.isOpen_times x.2.2).mem_nhds hv.1)
    exact ContDiffAt.comp (g := fun u ↦ A.path (u, x.2.2.1)) (f := fun t ↦ v + t) 0
      (by rwa [add_zero]) (contDiffAt_const.add contDiffAt_id)
  · have h : ∀ᶠ t in 𝓝 (0 : ℝ), v + t ∈ A.boxTimes σ x.2.2 :=
      (continuous_const.add continuous_id).continuousAt.eventually
        ((hA.isOpen_boxTimes x.2.2).mem_nhds (by simpa using hv))
    exact h.mono fun t ht ↦ (hA.carrier _).2 ⟨ht.2, v + t, ht.1, rfl⟩

/-- A horizontal point is at a zero of the slope, and the derivatives of the height and the label
in a parameter are those along the arc. -/
theorem exists_critical {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) (hh : IsHorizontal σ.M x) :
    ∃ v ∈ A.times x.2.2, deriv (A.height x.2.2) v = 0 ∧ ∃ γ, IsCurveAt σ.M x γ ∧
      0 < σ.markAt hx ⬝ᵥ deriv γ 0 ∧
      heightDeriv γ 2 = deriv (deriv (A.height x.2.2)) v ∧
      heightDeriv γ 3 = deriv (deriv (deriv (A.height x.2.2))) v := by
  obtain ⟨hbox, v, hv, hxv⟩ := (hA.carrier x).1 hx
  have hvb : v ∈ A.boxTimes σ x.2.2 :=
    ⟨hv, show (A.path (v, x.2.2.1), x.2.2) ∈ _ by rw [hxv]; exact hbox⟩
  obtain ⟨hγ, hd⟩ := hA.isCurveAt hvb hxv
  have hj : ∀ j, heightDeriv (fun t ↦ A.path (v + t, x.2.2.1)) j =
      iteratedDeriv j (A.height x.2.2) v := fun j ↦ by
    change iteratedDeriv j (fun t ↦ A.height x.2.2 (v + t)) 0 = _
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨v, hv, ?_, _, hγ, ?_, ?_, ?_⟩
  · have e := hh.deriv_height hγ
    rw [deriv_comp_const_add (fun u ↦ A.path (u, x.2.2.1) (Fin.last k)), add_zero] at e
    exact e
  · rw [hd]
    have e : x = ((0, A.path (v, x.2.2.1), x.2.2) : Total 0 (k + 1) l) :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext hxv.symm rfl)
    have h := hA.mark x.2.2 v hv (e ▸ hx)
    convert h using 3
  · rw [hj, iteratedDeriv_succ, iteratedDeriv_one]
  · rw [hj, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

/-- A horizontal point at a time which is not zero is an extremum. -/
theorem isMinimum_or_isMaximum {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    (hh : IsHorizontal σ.M x) (h : deriv (A.height x.2.2) 0 ≠ 0) :
    IsMinimum σ.M x ∨ IsMaximum σ.M x (σ.markAt hx) := by
  obtain ⟨v, hv, h₁, γ, hγ, hw, h₂, -⟩ := hA.exists_critical hx hh
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · exact Or.inr ⟨hh, γ, hγ, h₂ ▸ (hA.profile x.2.2).second_neg v hv hlt, hw.ne'⟩
  · exact absurd h₁ h
  · exact Or.inl ⟨hh, γ, hγ, h₂ ▸ (hA.profile x.2.2).second_pos v hv hgt⟩

/-- **The heights of a form of a pair are framed.** -/
theorem hasPoints_framedPoint : σ.HasPoints framedPoint := fun x hx hh ↦ by
  by_cases h : deriv (A.height x.2.2) 0 = 0
  · obtain ⟨v, hv, h₁, γ, hγ, hw, h₂, h₃⟩ := hA.exists_critical hx hh
    have hp := hA.profile x.2.2
    have hT := A.isOpen_times x.2.2
    obtain rfl : v = 0 := hp.eq_zero_of_deriv_eq_zero hT (A.ordConnected x.2.2)
      (A.zero_mem x.2.2) h hv h₁
    have hmin : IsLocalMin (deriv (A.height x.2.2)) 0 :=
      show ∀ᶠ u in 𝓝 (0 : ℝ), deriv (A.height x.2.2) 0 ≤ deriv (A.height x.2.2) u from
        eventually_of_mem (hT.mem_nhds hv) fun u hu ↦ by
          rcases eq_or_ne u 0 with rfl | hu0
          · exact le_rfl
          · exact (hp.deriv_zero_lt hT (A.ordConnected x.2.2) (A.zero_mem x.2.2) hu hu0).le
    exact Or.inr (Or.inr ⟨hh, γ, hγ, h₂.trans hmin.deriv_eq_zero,
      mul_pos (h₃ ▸ hp.third_pos) hw⟩)
  · exact (hA.isMinimum_or_isMaximum hx hh h).imp_right Or.inl

/-- **With nonzero least slopes there are only extrema.** -/
theorem hasPoints_extremumPoint (h : ∀ s : ExtSimplex l, deriv (A.height s) 0 ≠ 0) :
    σ.HasPoints extremumPoint := fun _ hx hh ↦ hA.isMinimum_or_isMaximum hx hh (h _)

/-- **With positive least slopes there is no horizontal point.** -/
theorem hasPoints_noPoint (h : ∀ s : ExtSimplex l, 0 < deriv (A.height s) 0) :
    σ.HasPoints noPoint := fun x hx hh ↦ by
  obtain ⟨v, hv, h₁, -⟩ := hA.exists_critical hx hh
  exact ((hA.profile x.2.2).deriv_pos_of_pos (A.isOpen_times x.2.2) (A.ordConnected x.2.2)
    (A.zero_mem x.2.2) (h x.2.2) hv).ne' h₁

end IsFormOf

end TangleGeneral.Generation.PairArc
