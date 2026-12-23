import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingAnchors

/-!
# The pieces of a smoothing form a family of systems

For a crossing frame at all times with a cut and a shape whose two paths have no double point, the
pieces form a family of systems. At each time their points are those of the curves outside the
square of the window and those of the shape inside, and their double points are the crossings of
the curves other than the centre of the window.

## Main results

* `Canon.MarkedSurface.FrameCut.isSystem_pieces`;
* `Canon.MarkedSurface.FrameCut.image_pieces_inter`,
  `Canon.MarkedSurface.FrameCut.image_pieces_diff`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace FrameCut

open PieceData (endPlace endParam_mem_Icc)
open CutLayout (curveOf)

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}
  (C : FrameCut isArc k a ρ) {Φ : Fin n → ℝ → ℝ → S.carrier}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} {P : PairShape}

/-- An end without mate is an end of an arc, with the same parameter. -/
lemma param_of_mate_eq_none (s : ℝ) {e : CutPiece n × Bool}
    (h : (C.pieces Φ φ P).mate e = none) :
    ∃ o, e.1 = .inl o ∧ isArc (curveOf k o) = true ∧
      C.param s o (endParam e.2) = endParam e.2 := by
  obtain ⟨(o | m), b⟩ := e
  · refine ⟨o, rfl, ?_⟩
    cases b
    · rcases o with i | m
      · simp only [pieces_mate, CutLayout.cutMate] at h
        split_ifs at h with hi
        exact ⟨hi, by simp [endParam, CutLayout.start, C.base_eq s, (C.layout 0).base_eq_zero _ hi]⟩
      · simp [CutLayout.cutMate] at h
    · simp only [pieces_mate, CutLayout.cutMate] at h
      rcases hm : (C.layout 0).mark o with _ | m <;> rw [hm] at h
      · simp only [Option.elim_none] at h
        split_ifs at h with hi
        exact ⟨hi, by simp [endParam, C.layout_stop, hm, (C.layout 0).base_eq_zero _ hi]⟩
      · simp at h
  · simp [CutLayout.cutMate] at h

/-- An outer parameter at an end of an arc is an end without mate. -/
lemma eq_end_of_param (s : ℝ) {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool}
    (hA : isArc (curveOf k o) = true) (h : C.param s o t = endParam b) :
    (o = bif b then (C.layout 0).last (curveOf k o) else .inl (curveOf k o)) ∧ t = endParam b ∧
      (C.pieces Φ φ P).mate (.inl o, b) = none := by
  have hb := (C.layout 0).base_eq_zero _ hA
  cases b
  · obtain ⟨ho, rfl⟩ := C.eq_first_of_param s ht (o := o) (by rw [h, hb]; simp [endParam])
    refine ⟨ho, rfl, ?_⟩
    rw [ho]
    simp [CutLayout.cutMate, hA]
  · obtain ⟨hm, ho, rfl⟩ := C.eq_last_of_param s ht (o := o) (by rw [h, hb]; simp [endParam])
    exact ⟨ho, rfl, by simp [CutLayout.cutMate, hm, hA]⟩

variable (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => Φ i z.1 z.2) (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)
  (hF : IsCrossingFrame isArc Φ univ φ k a ρ) (hP : P.IsSimple)

include hT

/-- The velocity of an outer piece is a positive multiple of that of its curve. -/
lemma velocity_inl (s : ℝ) (o : Fin n ⊕ Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((C.pieces Φ φ P).stage s).velocity (.inl o, t) = deriv (C.param s o) t •
      curveVelocityWithin S (isArc (curveOf k o)) (Φ (curveOf k o) s) (C.param s o t) :=
  curveVelocityWithin_comp_domain
    (((hT s).contMDiffOn _ _ (C.param_mem_domain s o ht)).mdifferentiableWithinAt (by simp))
    (differentiableAt_of_deriv_ne_zero
      (C.deriv_slide_pos s o t).ne').hasDerivAt.hasDerivWithinAt
    ht fun _ hx => C.param_mem_domain s o hx

/-- At an end without mate the velocity into the piece is a positive multiple of that into its
arc. -/
lemma endVelocity_inl (s : ℝ) {o : Fin n ⊕ Fin 2} {b : Bool}
    (hA : isArc (curveOf k o) = true) (h : C.param s o (endParam b) = endParam b) :
    endVelocity S ((C.pieces Φ φ P).path s (.inl o)) b =
      deriv (C.param s o) (endParam b) • endVelocity S (Φ (curveOf k o) s) b := by
  have h' := C.velocity_inl (Φ := Φ) (φ := φ) (P := P) hT s o (endParam_mem_Icc b)
  rw [h, hA] at h'
  show (bif b then (-1 : ℝ) else 1) • _ = _
  rw [show curveVelocityWithin S true ((C.pieces Φ φ P).path s (.inl o)) (endParam b) = _ from h',
    endVelocity, smul_comm]

omit hT in
/-- An outer place with an unmarked point has an interior parameter. -/
lemma param_mem_innerDomain (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) (s : ℝ)
    {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : ((C.pieces Φ φ P).stage s).point (.inl o, t) ∉ S.marked) :
    C.param s o t ∈ innerDomain (isArc (curveOf k o)) :=
  (mem_innerDomain_or_eq_endParam (C.param_mem_domain s o ht)).resolve_right
    fun h => hm ((hT s).mem_marked_iff (C.param_mem_domain s o ht) |>.2 h)

omit hT in
/-- Two outer places with interior parameters that agree modulo one on one curve are the same. -/
lemma same_of_inner (s : ℝ) {o o' : Fin n ⊕ Fin 2} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hr : C.param s o t ∈ innerDomain (isArc (curveOf k o)))
    (hr' : C.param s o' t' ∈ innerDomain (isArc (curveOf k o')))
    (h : curveOf k o = curveOf k o' ∧ ∃ z : ℤ, C.param s o' t' = C.param s o t + z) :
    ((C.pieces Φ φ P).stage s).Same (.inl o, t) (.inl o', t') := by
  obtain ⟨hk, z, e⟩ := h
  refine C.same_of_param s ht ht' hk (fun hA => ?_) e
  rw [← hk, hA] at hr'
  rw [hA] at hr
  have h1 : (z : ℝ) < 1 := by linarith [hr.1, hr'.2]
  have h2 : (-1 : ℝ) < z := by linarith [hr.2, hr'.1]
  have h1' : z < 1 := by exact_mod_cast h1
  have h2' : -1 < z := by exact_mod_cast h2
  omega

include hF

lemma isRegularPath_pieces (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => Φ i z.1 z.2) (univ ×ˢ paramDomain (isArc i))) (s : ℝ)
    (x : CutPiece n) : IsRegularPath S ((C.pieces Φ φ P).path s x) := by
  rcases x with o | m
  · refine ⟨(C.contMDiffOn_pieces P hF hΦ (.inl o)).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun t ht => ⟨trivial, ht⟩, fun t ht => ?_⟩
    show ((C.pieces Φ φ P).stage s).velocity (.inl o, t) ≠ 0
    rw [C.velocity_inl hT s o ht]
    exact smul_ne_zero (C.deriv_slide_pos s o t).ne'
      ((hT s).2.2.1 _ _ (C.param_mem_domain s o ht))
  · exact isRegularPath_piecePath (hF.isPlanarWindow s trivial) m

include hP hΦ

/-- The pieces form a system at each time. -/
lemma isSystem_stage_pieces (s : ℝ) : ((C.pieces Φ φ P).stage s).IsSystem := by
  have hW := hF.isPlanarWindow s trivial
  refine ⟨C.isRegularPath_pieces hT hF hΦ s, ?_, ?_, fun e he hb => ?_, fun e e' h => ?_,
    fun e e' h => ?_, fun x y hx hy e hm hne => ?_,
    fun x y z hx hy hz hxy hyz hm => ?_, fun e e' he he' hne hee r hr => ?_⟩
  · rintro ⟨o | m, t⟩ ht
    · refine ((hT s).mem_marked_iff (C.param_mem_domain s o ht)).trans ⟨fun ⟨hA, b, hb⟩ => ?_, ?_⟩
      · obtain ⟨-, rfl, h⟩ := C.eq_end_of_param (Φ := Φ) (φ := φ) (P := P) s ht hA hb
        exact ⟨(.inl o, b), h, rfl⟩
      · rintro ⟨⟨x, b⟩, h, he⟩
        simp only [endPlace, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨o', ho, hA, hp⟩ := C.param_of_mate_eq_none (Φ := Φ) (φ := φ) (P := P) s h
        obtain rfl := Sum.inl.inj ho
        exact ⟨hA, b, hp⟩
    · refine ⟨fun h => absurd h (hW.2.2 _).2.1, ?_⟩
      rintro ⟨⟨x, b⟩, h, he⟩
      simp only [endPlace, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [PieceFamily.stage, CutLayout.cutMate] at h
  · rintro ⟨o | m, t⟩ ht hm
    · exact (hT s).isInteriorPoint (C.param_mem_innerDomain hT s ht hm)
    · exact (hW.2.2 _).1
  · obtain ⟨o, ho, hA, hp⟩ := C.param_of_mate_eq_none (Φ := Φ) (φ := φ) (P := P) s he
    obtain ⟨x, b⟩ := e
    obtain rfl : x = .inl o := ho
    show endVelocity S ((C.pieces Φ φ P).path s (.inl o)) b 0 ≠ 0
    rw [C.endVelocity_inl hT s hA hp, PiLp.smul_apply, smul_eq_mul]
    refine mul_ne_zero (C.deriv_slide_pos s o _).ne' (((hT s).2.2.2.1 _ hA b).2 ?_)
    rwa [← hp]
  · filter_upwards [((Continuous.prodMk_right s).tendsto _).eventually
      (C.smooth_end_pieces P hF hT hΦ h s)] with x hx
    exact hx.comp (f := fun t : ℝ => (s, t)) x (contMDiffAt_const.prodMk contMDiffAt_id)
  · obtain ⟨u, h1, h2, h3, h4⟩ := C.exists_germ_pieces P hF hT h
    exact ⟨u, h1, h2, h3, ((Continuous.prodMk_right s).tendsto _).eventually (h4 s)⟩
  · obtain ⟨o, o', ho, ho'⟩ := (C.same_or_outer hT hF hP s hx hy e).resolve_left hne
    obtain ⟨x, t⟩ := x; obtain ⟨y, t'⟩ := y
    obtain rfl : x = .inl o := ho
    obtain rfl : y = .inl o' := ho'
    have hr := C.param_mem_innerDomain hT s hx hm
    have hr' := C.param_mem_innerDomain hT s hy (e ▸ hm)
    have hli := (hT s).2.2.2.2.2.1 _ _ _ hr _ hr' e fun h => hne (C.same_of_inner s hx hy hr hr' h)
    rw [C.velocity_inl hT s o hx, C.velocity_inl hT s o' hy]
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro c d hcd
    rw [smul_smul, smul_smul] at hcd
    obtain ⟨h1, h2⟩ := hli _ _ hcd
    exact ⟨(mul_eq_zero.1 h1).resolve_right (C.deriv_slide_pos s o t).ne',
      (mul_eq_zero.1 h2).resolve_right (C.deriv_slide_pos s o' t').ne'⟩
  · by_contra hne
    simp only [not_or] at hne
    obtain ⟨o, o', ho, ho'⟩ := (C.same_or_outer hT hF hP s hx hy hxy).resolve_left hne.1
    obtain ⟨-, o'', -, ho''⟩ := (C.same_or_outer hT hF hP s hy hz hyz).resolve_left hne.2.1
    obtain ⟨x, t⟩ := x; obtain ⟨y, t'⟩ := y; obtain ⟨z, t''⟩ := z
    obtain rfl : x = .inl o := ho
    obtain rfl : y = .inl o' := ho'
    obtain rfl : z = .inl o'' := ho''
    have hr := C.param_mem_innerDomain hT s hx hm
    have hr' := C.param_mem_innerDomain hT s hy (hxy ▸ hm)
    have hr'' := C.param_mem_innerDomain hT s hz (hyz ▸ hxy ▸ hm)
    rcases (hT s).2.2.2.2.2.2.1 _ _ _ _ hr _ hr' _ hr'' hxy hyz with h | h | h
    exacts [hne.1 (C.same_of_inner s hx hy hr hr' h), hne.2.1 (C.same_of_inner s hy hz hr' hr'' h),
      hne.2.2 (C.same_of_inner s hx hz hr hr'' h)]
  · obtain ⟨o, ho, hA, hp⟩ := C.param_of_mate_eq_none (Φ := Φ) (φ := φ) (P := P) s he
    obtain ⟨o', ho', hA', hp'⟩ := C.param_of_mate_eq_none (Φ := Φ) (φ := φ) (P := P) s he'
    obtain ⟨x, b⟩ := e; obtain ⟨y, b'⟩ := e'
    obtain rfl : x = .inl o := ho
    obtain rfl : y = .inl o' := ho'
    show endVelocity S ((C.pieces Φ φ P).path s (.inl o)) b ≠
      r • endVelocity S ((C.pieces Φ φ P).path s (.inl o')) b'
    rw [C.endVelocity_inl hT s hA hp, C.endVelocity_inl hT s hA' hp', smul_smul]
    intro hv
    have hpos := C.deriv_slide_pos s o (endParam b)
    have hne' : ¬(curveOf k o = curveOf k o' ∧ b = b') := by
      rintro ⟨hk, rfl⟩
      have h1 := (C.eq_end_of_param (Φ := Φ) (φ := φ) (P := P) s (endParam_mem_Icc b) hA hp).1
      have h2 := (C.eq_end_of_param (Φ := Φ) (φ := φ) (P := P) s (endParam_mem_Icc b) hA' hp').1
      rw [← hk, ← h1] at h2
      exact hne (by rw [h2])
    refine (hT s).2.2.2.2.2.2.2 _ _ hA hA' b b' ?_ hne'
      ((deriv (C.param s o) (endParam b))⁻¹ * (r * deriv (C.param s o') (endParam b'))) ?_ ?_
    · rw [← hp, ← hp']; exact hee
    · exact mul_pos (inv_pos.2 hpos) (mul_pos hr (C.deriv_slide_pos s o' _))
    · rw [← smul_smul, ← hv]
      exact (inv_smul_smul₀ hpos.ne' _).symm

/-- The pieces form a family of systems. -/
theorem isSystem_pieces : (C.pieces Φ φ P).IsSystem :=
  ⟨C.isSystem_stage_pieces hΦ hT hF hP, C.contMDiffOn_pieces P hF hΦ,
    fun _ _ h => C.smooth_end_pieces P hF hT hΦ h, fun _ _ h => C.exists_germ_pieces P hF hT h⟩

omit hΦ hP

omit hT hF in
/-- An axis point of the square beyond the segment `(-1/2, 1/2)` lies on every shape. -/
lemma _root_.Canon.MarkedSurface.PairShape.axisPoint_mem (P : PairShape) (m : Fin 2) {p : ℝ}
    (h1 : 1 / 2 ≤ |p|) (h2 : |p| < 1) : axisPoint m p ∈ P.shape ∩ modelSquare := by
  rcases le_or_gt 0 p with h | h
  · have := P.axis_mem (axisEnd m true) (l := |p|) h1 h2
    rwa [smul_axisDirection, axisIndex_axisEnd, axisSign_axisEnd, abs_of_nonneg h, signOf,
      Bool.cond_true, one_mul] at this
  · have := P.axis_mem (axisEnd m false) (l := |p|) h1 h2
    rwa [smul_axisDirection, axisIndex_axisEnd, axisSign_axisEnd, abs_of_neg h, signOf,
      Bool.cond_false, neg_one_mul, neg_neg] at this

omit hT C in
/-- An axis parameter is a parameter of its curve. -/
lemma axis_mem_innerDomain (s : ℝ) (m : Fin 2) (p : ℝ) :
    a m s + ρ * Real.arctan p ∈ innerDomain (isArc (k m)) := by
  refine hF.mem_innerDomain s trivial m _ ?_
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hF.radius_pos, mul_comm 2 ρ,
    mul_lt_mul_iff_right₀ hF.radius_pos, abs_lt]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan p, Real.arctan_lt_pi_div_two p,
    Real.pi_le_four]

/-- In the square of the window the pieces are the shape. -/
theorem image_pieces_inter (s : ℝ) :
    ((C.pieces Φ φ P).stage s).image ∩ φ s '' modelSquare =
      φ s '' (P.shape ∩ modelSquare) := by
  have hW := hF.isPlanarWindow s trivial
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, v, hv, rfl⟩
    obtain ⟨o | m, hx⟩ := mem_iUnion.1 hx <;> obtain ⟨t, ht, e⟩ := hx
    · obtain ⟨m, p, z, -, -, -, rfl⟩ :=
        eq_axisPoint_of_mem hT hF s (C.param_mem_domain s o ht) e
      refine mem_image_of_mem _ (P.axisPoint_mem m ?_ ?_)
      · by_contra hp
        obtain ⟨b, hb, -⟩ := C.exitEnd_of_mem_window hT hF s ht e (by linarith [not_le.1 hp])
        rw [hb, abs_signOf_mul] at hp
        norm_num at hp
      · simpa [axisPoint] using hv m
    · obtain ⟨h1, h2⟩ := abs_le.1 (pieceParam_mem ht)
      exact ⟨_, P.piece_mem m _ ⟨by linarith, by linarith⟩, e⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, v, hv.2, rfl⟩
    obtain ⟨m, σ, hσ, rfl⟩ := P.exists_piece v hv
    rcases le_or_gt |σ| (19 / 20) with h | h
    · obtain ⟨t, ht, rfl⟩ := exists_pieceParam h
      exact mem_iUnion.2 ⟨.inr m, t, ht, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b, 1 / 2 ≤ signOf b * σ := by
        rcases lt_abs.1 h with h' | h'
        · exact ⟨true, by simp [signOf]; linarith⟩
        · exact ⟨false, by simp [signOf]; linarith⟩
      rw [P.piece_eq_axisPoint (m, b) hb]
      set m' := axisIndex (P.endAxis (m, b))
      set p := signOf (axisSign (P.endAxis (m, b))) * (signOf b * σ) with hp
      have habs : |p| = |σ| := by rw [hp, abs_signOf_mul, abs_signOf_mul]
      rw [hF.axis_eq s trivial]
      set r := a m' s + ρ * Real.arctan p
      obtain ⟨o, t, z, ht, hk, hz, e⟩ := C.exists_outer hT hF s
        (innerDomain_subset _ (axis_mem_innerDomain hF s m' p)) fun m'' q hq he => by
          rw [← hF.axis_eq s trivial, hW.2.1.eq_iff, axisPoint_eq_iff] at he
          rw [← he.1, habs] at hq
          linarith
      refine mem_iUnion.2 ⟨.inl o, t, ht, ?_⟩
      show Φ (curveOf k o) s (C.param s o t) = _
      rw [e, hk, (hT s).apply_add_int hz]

/-- Outside the square of the window the pieces are the curves. -/
theorem image_pieces_diff (s : ℝ) :
    ((C.pieces Φ φ P).stage s).image \ φ s '' modelSquare =
      (⋃ i, Φ i s '' paramDomain (isArc i)) \ φ s '' modelSquare := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hn⟩
    refine ⟨?_, hn⟩
    obtain ⟨o | m, hx⟩ := mem_iUnion.1 hx <;> obtain ⟨t, ht, rfl⟩ := hx
    · exact mem_iUnion.2 ⟨_, _, C.param_mem_domain s o ht, rfl⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (pieceParam_mem ht)
      exact absurd ⟨_, (P.piece_mem m _ ⟨by linarith, by linarith⟩).2, rfl⟩ hn
  · rintro x ⟨hx, hn⟩
    refine ⟨?_, hn⟩
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨o, t, z, ht, rfl, hz, e⟩ := C.exists_outer hT hF s hr fun m p hp he => by
      refine hn ⟨axisPoint m p, fun j => ?_, he.symm⟩
      rcases eq_or_ne j m with rfl | hj
      · rw [axisPoint_apply_self]; linarith
      · simp [axisPoint, hj]
    exact mem_iUnion.2 ⟨.inl o, t, ht,
      (congrArg (Φ (curveOf k o) s) e).trans ((hT s).apply_add_int hz r)⟩

include hP

end FrameCut

end Canon.MarkedSurface

end
