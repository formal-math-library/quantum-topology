import Canon.Bordism.Higher.Submanifold
import Canon.Published3.Knot.RegularLevel
import Canon.Published3.Manifold.DefiningFunction.Sanity

/-!
# Tests of the regular levels

* A level is regular if it contains no critical point of the function on the surface or on its
  boundary.
* A regular level cuts the surface in a curve and its boundary in points.
* The levels of a linear function on the unit ball are regular except for those which touch it.
* The level through the middle of a saddle is not regular.
-/

namespace Published3

open scoped ContDiff
open Set Metric
open Published3.DefiningFunctionSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {F C : Set E} {c : ℝ}

/-- Property. A level is regular if neither the surface nor its boundary has a critical point of the
function on it. -/
theorem isRegularLevel_iff_forall_not_isCriticalPointOn (hf : Differentiable ℝ f) :
    IsRegularLevel f F C c ↔
      ∀ x, f x = c → ¬ IsCriticalPointOn f F x ∧ ¬ IsCriticalPointOn f C x := by
  have key : ∀ S : Set E, (∀ x ∈ S, f x = c → ∃ v ∈ tangentConeAt ℝ S x, fderiv ℝ f x v ≠ 0) ↔
      ∀ x, f x = c → ¬ IsCriticalPointOn f S x := fun S => by
    simp only [IsCriticalPointOn, hf _, true_and, not_and, not_forall, exists_prop]
    exact forall_congr' fun x => imp.swap
  rw [IsRegularLevel, key, key]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩

/-- Property. A regular level of a linear function cuts the surface without its boundary in a
submanifold of one dimension less. -/
theorem isSubmanifold_inter [FiniteDimensional ℝ E] {d : ℕ} {p : E →L[ℝ] ℝ}
    (h : IsRegularLevel p F C c) (hC : IsClosed C) (hF : HigherBord.IsSubmanifold (d + 1) (F \ C)) :
    HigherBord.IsSubmanifold d ((F \ C) ∩ {x | p x = c}) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rintro x ⟨hx, hxc⟩
  obtain ⟨k, G, hk, hG⟩ := hF x hx
  obtain ⟨v, hv, hpv⟩ := h.1 x hx.1 hxc
  rw [p.fderiv] at hpv
  rw [← tangentConeAt_inter_nhds (hC.isOpen_compl.mem_nhds hx.2), ← sdiff_eq,
    hG.tangentConeAt_eq hx] at hv
  have hv : fderiv ℝ G x v = 0 := hv
  obtain ⟨hG1, hG2, U, hU, hxU, hGU⟩ := hG
  let H : E → Fin (k + 1) → ℝ := fun y => Fin.cons (p y - c) (G y)
  have hH : ContDiff ℝ ∞ H := contDiff_pi.2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact p.contDiff.sub contDiff_const
    · exact contDiff_pi.1 hG1 i
  have hd : ∀ e, fderiv ℝ H x e = Fin.cons (p e) (fderiv ℝ G x e) := fun e => by
    have h1 : ∀ {m} {H : E → Fin m → ℝ}, ContDiff ℝ ∞ H → ∀ i,
        fderiv ℝ H x e i = fderiv ℝ (fun y => H y i) x e := fun hH i => by
      rw [fderiv_pi fun i => (contDiff_pi.1 hH i).differentiable (by simp) x]
      rfl
    ext i
    rw [h1 hH]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [H, Fin.cons_zero, fderiv_sub_const, p.fderiv]
    · simp only [H, Fin.cons_succ, h1 hG1]
  refine ⟨k + 1, H, by omega, hH, fun w => ?_, U, hU, hxU, ?_⟩
  · obtain ⟨e, he⟩ := hG2 (Fin.tail w)
    refine ⟨e + ((w 0 - p e) / p v) • v, ?_⟩
    rw [hd, map_add, map_add, map_smul, map_smul, hv, smul_zero, add_zero, he, smul_eq_mul,
      div_mul_cancel₀ _ hpv, add_sub_cancel, Fin.cons_self_tail]
  · ext y
    have := Set.ext_iff.1 hGU y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq] at this ⊢
    rw [and_right_comm, this, show H y = 0 ↔ p y = c ∧ G y = 0 by
      rw [← sub_eq_zero (b := c), funext_iff, Fin.forall_fin_succ, funext_iff]
      rfl]
    tauto

/-- Property. A regular level of a linear function cuts the boundary of the surface in a submanifold
of one dimension less, a link in single points. -/
theorem isSubmanifold_boundary_inter [FiniteDimensional ℝ E] {d : ℕ} {p : E →L[ℝ] ℝ}
    (h : IsRegularLevel p F C c) (hC : HigherBord.IsSubmanifold (d + 1) C) :
    HigherBord.IsSubmanifold d (C ∩ {x | p x = c}) := by
  simpa using isSubmanifold_inter (F := C) (C := ∅) ⟨h.2, fun x hx => hx.elim⟩ isClosed_empty
    (by simpa using hC)

/-- Example. The levels of a linear function of norm one on the unit ball, with the unit sphere for
its boundary, are regular except for the two extreme ones, which touch the ball in a point. -/
theorem isRegularLevel_closedBall_iff {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    (c : ℝ) :
    IsRegularLevel (fun x => inner ℝ a x) (closedBall 0 1) (sphere 0 1) c ↔ c ≠ 1 ∧ c ≠ -1 := by
  have hf : Differentiable ℝ fun x => inner ℝ a x := (innerSL ℝ a).differentiable
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  rw [isRegularLevel_iff_forall_not_isCriticalPointOn hf]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (h a haa).2 ((isCriticalPointOn_sphere_iff ha a).2 (Or.inl rfl))
    · rintro rfl
      exact (h (-a) (by rw [inner_neg_right, haa])).2
        ((isCriticalPointOn_sphere_iff ha (-a)).2 (Or.inr rfl))
  · rintro ⟨h1, h2⟩ x hx
    refine ⟨fun h => h1 ?_, fun h => ?_⟩
    · have := h.2.2 (a - x) (mem_tangentConeAt_of_segment_subset
        ((convex_closedBall _ 1).segment_subset h.1 (by simp [ha])))
      rw [show fderiv ℝ (fun x => inner ℝ a x) x = innerSL ℝ a from (innerSL ℝ a).fderiv,
        innerSL_apply_apply, inner_sub_right, haa, hx] at this
      linarith
    · rcases (isCriticalPointOn_sphere_iff ha x).1 h with rfl | rfl
      · exact h1 (hx.symm.trans haa)
      · exact h2 (hx.symm.trans (by rw [inner_neg_right, haa]))

/-- Non-example. The level of the height through the middle of a saddle is not regular. -/
theorem not_isRegularLevel_saddle :
    ¬ IsRegularLevel (fun p : ℝ × ℝ × ℝ => p.2.2) {p | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2} ∅ 0 := fun h =>
  ((isRegularLevel_iff_forall_not_isCriticalPointOn (by fun_prop)).1 h 0 rfl).1
    isCriticalPointOn_saddle.1

end Published3
