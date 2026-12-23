import Canon.Published.Tangle.FramedIsotopy

/-!
# Tests for framed isotopies of tangles

Two framed tangles are isotopic exactly when a framed isotopy leads from one to the other. On a
strand the normal vector field can be turned aside smoothly; a family in which it jumps is no framed
isotopy, though the strand stays where it is.
-/

namespace Published.Tangle.FramedIsotopySanity

open scoped ContDiff

/-- Isotopy of framed tangles is the existence of a framed isotopy. -/
theorem isotopic_iff {X : TangleSkeleton} (L L' : FramedTangle X) :
    L.Isotopic L' ↔ ∃ H, IsFramedIsotopy H ∧ H 0 = L ∧ H 1 = L' := by
  constructor
  · rintro ⟨H, h0, h1, a, b, c, d⟩
    exact ⟨H, ⟨⟨a, b⟩, c, d⟩, h0, h1⟩
  · rintro ⟨H, ⟨⟨a, b⟩, c, d⟩, h0, h1⟩
    exact ⟨H, h0, h1, a, b, c, d⟩

/-- A framed isotopy moves the underlying tangles by an isotopy. -/
theorem equivalent_of_isFramedIsotopy {X : TangleSkeleton} {H : ℝ → FramedTangle X}
    (h : IsFramedIsotopy H) : (H 0).toTangle.Equivalent (H 1).toTangle :=
  ⟨fun u => (H u).toTangle, rfl, rfl, h.1.1, h.1.2⟩

/-- A framed isotopy can be run along a smooth change of the parameter, such as backwards. -/
theorem isFramedIsotopy_comp {X : TangleSkeleton} {H : ℝ → FramedTangle X}
    (h : IsFramedIsotopy H) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsFramedIsotopy fun u => H (φ u) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) := by fun_prop
  exact ⟨⟨fun i => (h.1.1 i).comp hp, fun j => (h.1.2 j).comp hp⟩,
    fun i => (h.2.1 i).comp hp, fun j => (h.2.2 j).comp hp⟩

/-- The strand from the bottom to the top with the normal vector field turned aside by `c`. -/
noncomputable def strand (c : ℝ) : FramedTangle (TangleSkeleton.twist 1) where
  toTangle := (FramedTangle.twist 1).toTangle
  circFrame i := i.elim0
  arcFrame _ s := !₂[c * (s * (1 - s)), 1, 0]
  circFrame_contDiff i := i.elim0
  arcFrame_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  circFrame_ne i := i.elim0
  arcFrame_ne k s _ a h := by
    have d := (PiLp.hasFDerivAt_apply 2 (FramedTangle.twistArc 1 k s) 2).comp_hasDerivAt s
      (((FramedTangle.twist 1).arc_contDiff k).differentiable
        (WithTop.coe_ne_zero.2 ENat.top_ne_zero) s).hasDerivAt
    have d2 : deriv (FramedTangle.twistArc 1 k) s 2 = 1 := ((hasDerivAt_id s).unique d).symm
    have h2 : (0 : ℝ) = a * deriv (FramedTangle.twistArc 1 k) s 2 := congrArg (· 2) h
    have h1 : (1 : ℝ) = a * deriv (FramedTangle.twistArc 1 k) s 1 := congrArg (· 1) h
    rw [d2, mul_one] at h2
    rw [← h2, zero_mul] at h1
    exact one_ne_zero h1
  arcFrame_end _ b := by
    cases b <;> simp

/-- Turning the normal vector field of the strand aside is a framed isotopy. -/
theorem isFramedIsotopy_strand : IsFramedIsotopy strand := by
  refine ⟨⟨fun i => i.elim0, fun j => ((FramedTangle.twist 1).arc_contDiff j).comp contDiff_snd⟩,
    fun i => i.elim0, fun j => ?_⟩
  change ContDiff ℝ ∞ fun p : ℝ × ℝ => !₂[p.1 * (p.2 * (1 - p.2)), 1, 0]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- The strand whose normal vector field is turned aside at once when `u` becomes positive. -/
noncomputable def jump (u : ℝ) : FramedTangle (TangleSkeleton.twist 1) :=
  strand (if 0 < u then 1 else 0)

/-- A family of framings that jumps is no framed isotopy, though the tangle does not move. -/
theorem not_isFramedIsotopy_jump : ¬ IsFramedIsotopy jump := by
  intro h
  have h1 : Continuous fun u : ℝ => (jump u).arcFrame (0 : Fin 1) (1 / 2) 0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp
      ((h.2.2 (0 : Fin 1)).continuous.comp (Continuous.prodMk_left (1 / 2 : ℝ)))
  have h2 : ∀ u : ℝ, (jump u).arcFrame (0 : Fin 1) (1 / 2) 0 = (if 0 < u then 1 else 0) / 4 := by
    intro u
    change (if 0 < u then (1 : ℝ) else 0) * (1 / 2 * (1 - 1 / 2)) = _
    ring
  have h3 : IsClosed (Set.Ioi (0 : ℝ)) := by
    have h4 := isClosed_singleton (x := (1 / 4 : ℝ)).preimage h1
    convert h4 using 1
    ext u
    rw [Set.mem_preimage, h2, Set.mem_singleton_iff, Set.mem_Ioi]
    by_cases hu : 0 < u <;> simp [hu]
  have h5 := h3.closure_eq
  rw [closure_Ioi] at h5
  exact lt_irrefl (0 : ℝ) (h5.subset Set.self_mem_Ici)

end Published.Tangle.FramedIsotopySanity
