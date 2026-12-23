import Canon.TangleGeneral.Generation.Proofs.Arc.ToMarked

/-!
# A framed arc is determined by its marked family

The height of a point determines its parameter up to a sign, and the unit normal there the sign.
So the marked family of a framed arc determines the arc, its vectors and its marks.

## Main results

* `TangleGeneral.Generation.FramedArc.toMarked_injective`.
-/

open Set Function HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Generation.FramedArc

variable {k l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}

/-- The sign of the last coordinate of the first vector is that of the parameter and the arc. -/
theorem last_lift_mul_pos (A : FramedArc K c up l) {v : ℝ} (hv : v ≠ 0) (s : ExtSimplex l) :
    0 < (A.arc.edge s - A.arc.centre s) * v *
      (A.lift ((v, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) := by
  have h : A.arc.velocity s v (Fin.last k) = ‖boxVector (A.arc.velocity s v)‖ *
      (A.lift ((v, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ u (Sum.inr (Fin.last k)))
      (A.lift_zero v s)
  have hn : 0 < ‖boxVector (A.arc.velocity s v)‖ := norm_pos_iff.2 fun e ↦
    A.arc.velocity_ne_zero _ _ (funext fun i ↦ congrArg (fun u ↦ u (Sum.inr i)) e)
  rw [A.arc.velocity_last] at h
  set D := A.arc.edge s - A.arc.centre s
  set p := (A.lift ((v, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr (Fin.last k))
  have hD : D ≠ 0 := sub_ne_zero.2 (A.arc.edge_ne_centre s)
  refine pos_of_mul_pos_right ?_ hn.le
  calc (0 : ℝ) < 2 * (D * v) ^ 2 / (1 + v ^ 2) ^ 2 :=
        div_pos (mul_pos two_pos (sq_pos_of_ne_zero (mul_ne_zero hD hv))) (by positivity)
    _ = D * v * (D * (2 * v / (1 + v ^ 2) ^ 2)) := by ring
    _ = ‖boxVector (A.arc.velocity s v)‖ * (D * v * p) := by rw [h]; ring

/-- **A framed arc is determined by its marked family.** -/
theorem toMarked_injective : Injective (toMarked : FramedArc K c up l → MarkedSimplex K l) := by
  intro A B h
  have hI : A.arc.I = B.arc.I := congrArg (fun σ : MarkedSimplex K l ↦ σ.I) h
  have hnormal : ∀ {σ : MarkedSimplex K l}, A.toMarked = σ → ∀ (p : MemberPoint σ.toTangSimplex)
      (q : MemberPoint A.toMarked.toTangSimplex), q.1 = p.1 →
      σ.mark p = A.toMarked.mark q ∧ ∀ t, tangentLift σ.toTangSimplex (p, t) =
        tangentLift A.toMarked.toTangSimplex (q, t) := by
    rintro σ rfl p q e
    obtain rfl : q = p := Subtype.ext e
    exact ⟨rfl, fun _ ↦ rfl⟩
  have hpoint : ∀ s v, ∃ w, A.arc.coord s v = B.arc.coord s w ∧
      A.mark (v, s) = B.mark (w, s) ∧ ∀ t, A.lift ((v, s), t) = B.lift ((w, s), t) := fun s v ↦ by
    have hx : ((0 : Fin 0 → ℝ), A.arc.coord s v, s) ∈ B.toMarked.M := by
      rw [← h, toMarked_M]
      exact ⟨v, rfl⟩
    rw [toMarked_M] at hx
    obtain ⟨w, hw⟩ := hx
    change B.arc.coord s w = A.arc.coord s v at hw
    obtain ⟨hm, hl⟩ := hnormal h (B.memberPoint w s) (A.memberPoint v s)
      (Prod.ext (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y)) hw.symm) rfl)
    refine ⟨w, hw.symm, ?_, fun t ↦ ?_⟩
    · rwa [mark_memberPoint, mark_memberPoint, eq_comm] at hm
    · have := hl t
      rwa [tangentLift_toMarked, tangentLift_toMarked, timeOf_memberPoint, timeOf_memberPoint,
        eq_comm] at this
  have hedge : ∀ s, A.arc.edge s = B.arc.edge s := fun s ↦ by rw [Arc.edge, Arc.edge, hI]
  have hcentre : ∀ s, A.arc.centre s = B.arc.centre s := fun s ↦ by
    obtain ⟨w, hw, -, hl⟩ := hpoint s 0
    obtain rfl : w = 0 := by
      by_contra hne
      have := B.last_lift_mul_pos hne s
      rw [← hl 0, A.lift_zero_last, mul_zero] at this
      exact lt_irrefl _ this
    have := congrFun hw (Fin.last k)
    simpa [A.arc.coord_last, B.arc.coord_last, profile] using this
  have hkey : ∀ s v, A.arc.coord s v = B.arc.coord s v ∧ A.mark (v, s) = B.mark (v, s) ∧
      ∀ t, A.lift ((v, s), t) = B.lift ((v, s), t) := fun s v ↦ by
    obtain ⟨w, hw, hm, hl⟩ := hpoint s v
    obtain rfl : w = v := by
      have hlast := congrFun hw (Fin.last k)
      rw [A.arc.coord_last, B.arc.coord_last, hcentre s, hedge s, add_right_inj] at hlast
      have hsq := sq_eq_of_profile_eq
        (mul_left_cancel₀ (sub_ne_zero.2 (B.arc.edge_ne_centre s)) hlast)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · exact e.symm
      · by_cases hw0 : w = 0
        · simp [e, hw0]
        · have h₁ := A.last_lift_mul_pos (v := v) (by rw [e]; exact neg_ne_zero.2 hw0) s
          have h₂ := B.last_lift_mul_pos hw0 s
          rw [hl 0, hcentre s, hedge s, e, mul_neg, neg_mul] at h₁
          linarith
    exact ⟨hw, hm, hl⟩
  refine FramedArc.ext (Arc.ext hI (funext fun s ↦ ?_) (funext fun s ↦ funext fun v ↦
    funext fun i ↦ ?_)) (fun q ↦ (hkey q.1.2 q.1.1).2.2 q.2) fun q ↦ (hkey q.2 q.1).2.1
  · have := hcentre s
    rw [Arc.centre, Arc.centre, hI] at this
    exact gapPoint_injective (B.arc.gap_lt _ s) this
  · have := congrFun (hkey s v).1 i.castSucc
    rw [Arc.coord_castSucc, Arc.coord_castSucc, hI] at this
    exact gapPoint_injective (B.arc.gap_lt _ s) this

end TangleGeneral.Generation.FramedArc
