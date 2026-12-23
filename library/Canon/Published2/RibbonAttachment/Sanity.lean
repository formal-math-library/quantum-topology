import Canon.Published2.RibbonAttachment
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Tests for ribbons attached to coupons
-/

namespace Published2.RibbonAttachment.Sanity

open RibbonGraphB

/-- The unit square in the vertical plane of `ℝ³`, a coupon. -/
def square (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, 0, q.2)

/-- The vertical line that passes the point `(x, 0, h)` at time `t`, upwards with speed `1`. -/
def line (x h t s : ℝ) : ℝ × ℝ × ℝ :=
  (x, 0, h + (s - t))

theorem fderiv_square (q v : ℝ × ℝ) : fderiv ℝ square q v = (v.1, 0, v.2) := by
  have h : HasFDerivAt square ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const 0 q).prodMk hasFDerivAt_snd)
  rw [h.fderiv]
  rfl

theorem deriv_line (x h t s : ℝ) : deriv (line x h t) s = (0, 0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => h + (s - t)) 1 s :=
    ((hasDerivAt_id s).sub_const t).const_add h
  exact (HasDerivAt.prodMk (hasDerivAt_const s x)
    (HasDerivAt.prodMk (hasDerivAt_const s (0 : ℝ)) h1)).deriv

/-- What it means that a vertical ribbon in the plane of the square is attached to the square. -/
theorem isRibbonAttached_line_iff {x' x h t c : ℝ} {e top : Bool} :
    IsRibbonAttached (line x' h t) (fun _ => (0, c, 0)) square e top x ↔
      (x' = x ∧ h + (level e - t) = level top) ∧ e ≠ top ∧ c < 0 := by
  have h1 : det3 (fderiv ℝ square (x, level top) (1, 0)) (fderiv ℝ square (x, level top) (0, 1))
      (0, c, 0) = -c := by
    simp [fderiv_square, det3]
  rw [IsRibbonAttached, IsLegAt, deriv_line, h1]
  refine and_congr (by simp [line, square]) (and_congr ?_ (by simp))
  simp only [fderiv_square]
  constructor
  · rintro ⟨a, b, hb, h2⟩ rfl
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2
    cases e <;> simp [outward] at h3 <;> linarith
  · intro h2
    refine ⟨0, 1, one_pos, ?_⟩
    cases e <;> cases top <;> simp_all [outward]

/-- A vertical ribbon that starts at the top base of the square is attached to it. -/
theorem isRibbonAttached_top :
    IsRibbonAttached (line (1 / 2) 1 0) (fun _ => (0, -1, 0)) square false true (1 / 2) := by
  rw [isRibbonAttached_line_iff]
  simp [level]

/-- A vertical ribbon that ends at the bottom base of the square is attached to it. -/
theorem isRibbonAttached_bottom :
    IsRibbonAttached (line (1 / 2) 0 1) (fun _ => (0, -1, 0)) square true false (1 / 2) := by
  rw [isRibbonAttached_line_iff]
  simp [level]

/-- A ribbon that shows its back where the coupon shows its front is not attached. -/
theorem not_isRibbonAttached_back :
    ¬ IsRibbonAttached (line (1 / 2) 1 0) (fun _ => (0, 1, 0)) square false true (1 / 2) := by
  rw [isRibbonAttached_line_iff]
  norm_num

/-- A ribbon that ends at the top base from below, after running over the coupon, is not
attached. -/
theorem not_isRibbonAttached_inside :
    ¬ IsRibbonAttached (line (1 / 2) 1 1) (fun _ => (0, -1, 0)) square true true (1 / 2) := by
  rw [isRibbonAttached_line_iff]
  simp

/-- A ribbon away from the coupon is not attached. -/
theorem not_isRibbonAttached_away :
    ¬ IsRibbonAttached (line (1 / 2) 2 0) (fun _ => (0, -1, 0)) square false true (1 / 2) := by
  rw [isRibbonAttached_line_iff]
  norm_num [level]

/-- Running through the core of a ribbon backwards exchanges its two bases. -/
theorem isRibbonAttached_reverse {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {x : ℝ} (h : IsRibbonAttached γ ν κ e top x) :
    IsRibbonAttached (fun s => γ (1 - s)) (fun s => ν (1 - s)) κ (!e) top x := by
  have h1 : 1 - level (!e) = level e := by cases e <;> simp [level]
  have h2 : outward (!e) = -outward e := by cases e <;> simp [outward]
  rw [IsRibbonAttached, IsLegAt, h1, h2, deriv_comp_const_sub, h1, neg_neg, smul_neg, ← neg_smul]
  exact h

/-- In an embedded ribbon graph every ribbon that belongs to a base of a coupon is attached to
it. -/
theorem isRibbonAttached_of_mem_legs {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C] {A B : Boundary C}
    (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      IsRibbonAttached (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
  obtain ⟨xs, -, hxs, h⟩ := D.legs_attached c top
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hi' : i < xs.length := h.length_eq ▸ hi
  exact ⟨xs[i], hxs _ (List.getElem_mem hi'), h.get hi hi'⟩

/-- The notion is the one that embedded ribbon graphs use. -/
theorem isRibbonAttached_eq : IsRibbonAttached = IsLegAt := rfl

end Published2.RibbonAttachment.Sanity
