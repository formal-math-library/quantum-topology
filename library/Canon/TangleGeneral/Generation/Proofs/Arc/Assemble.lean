import Canon.TangleGeneral.Generation.Proofs.Arc.Smooth
import Canon.TangleGeneral.Generation.Proofs.Arc.ToMarked

/-!
# A centred arc is a framed arc

The coordinates in the gaps of the points of a centred arc with given parameters, the unit
normals there and the marks are a framed arc, and the family is the marked family of this arc.

## Main results

* `TangleGeneral.Generation.IsCentredArc.exists_toMarked_eq`.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- The coordinate of a point in a gap. -/
def gapCoord (a b x : ℝ) : ℝ :=
  unsquash ((x - (a + b) / 2) / ((b - a) / 2))

/-- A point of a gap is at half the width at most from the middle. -/
theorem sq_gapRatio_lt_one {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ((x - (a + b) / 2) / ((b - a) / 2)) ^ 2 < 1 := by
  rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos (by linarith [hx.1.trans hx.2] :
    0 < (b - a) / 2), div_lt_one (by linarith [hx.1.trans hx.2]), abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- The point with the coordinate of a point of a gap is the point. -/
theorem gapPoint_gapCoord {a b x : ℝ} (hx : x ∈ Ioo a b) : gapPoint a b (gapCoord a b x) = x := by
  rw [gapPoint, gapCoord, squash_unsquash (sq_gapRatio_lt_one hx),
    mul_div_cancel₀ _ (by linarith [hx.1.trans hx.2] : (b - a) / 2 ≠ 0)]
  ring

/-- The coordinates in gaps of a smooth family are smooth. -/
theorem isSmoothCurves_gapCoord {f : ExtSimplex l → ℝ → ℝ} (hf : IsSmoothCurves f)
    {a b : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a) (hb : ExtSimplex.IsSmooth b)
    (h : ∀ s v, f s v ∈ Ioo (a s) (b s)) :
    IsSmoothCurves fun s v ↦ gapCoord (a s) (b s) (f s v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨A, hA, hA'⟩ := ha
  obtain ⟨B, hB, hB'⟩ := hb
  refine ⟨fun q ↦ gapCoord (A (OpenCurve.simplexPoint q.1).1) (B (OpenCurve.simplexPoint q.1).1)
    (F ((OpenCurve.simplexPoint q.1).1, q.2)), ?_,
    fun s v ↦ by simp only [OpenCurve.simplexPoint_val, hA', hB', hF']⟩
  have hp : ContDiff ℝ ∞ fun q : (Fin (l + 1) → ℝ) × ℝ ↦ (OpenCurve.simplexPoint q.1).1 :=
    OpenCurve.contDiff_simplexPoint_val.comp contDiff_fst
  refine contDiffOn_unsquash.comp_contDiff (((hF.comp (hp.prodMk contDiff_snd)).sub
    (((hA.comp hp).add (hB.comp hp)).div_const 2)).div
      (((hB.comp hp).sub (hA.comp hp)).div_const 2) fun q ↦ ?_) fun q ↦ ?_
  · have := h (OpenCurve.simplexPoint q.1) 0
    rw [hA', hB']
    linarith [this.1.trans this.2]
  · have := h (OpenCurve.simplexPoint q.1) q.2
    simp only [mem_ofPred_eq, hA', hB', hF']
    exact sq_gapRatio_lt_one this

namespace IsCentredArc

variable {kk : Fin (k + 1) → ℕ} {σ : MarkedSimplex kk l} {c : ∀ i, Fin (kk i)}
  {z : ExtSimplex l → Fin (k + 1) → ℝ} (h : IsCentredArc σ c z) {up : Bool}
  (hnd : ∀ s γ, IsCurveAt σ.M ((0 : Fin 0 → ℝ), z s, s) γ →
    0 < sideSign up * heightDeriv γ 2)

include h hnd in
/-- The points are a smooth family of curves. -/
theorem isSmoothCurves_point : IsSmoothCurves h.point :=
  ⟨h.pointMap, h.contDiff_pointMap hnd, fun s v ↦ by
    rw [pointMap, OpenCurve.simplexPoint_val]⟩

include h hnd in
/-- **A centred arc is the marked family of a framed arc.** -/
theorem exists_toMarked_eq : ∃ A : FramedArc kk c up l, A.toMarked = σ := by
  have hgap : ∀ i s, (σ.I i).b (c i).castSucc s < (σ.I i).a (c i).succ s :=
    fun i s ↦ (h.mem_gap i s).1.trans (h.mem_gap i s).2
  obtain ⟨G, hG, hG'⟩ := h.isSmoothCurves_point hnd
  have hmem : ∀ s v (i : Fin k), h.point s v i.castSucc ∈
      Ioo ((σ.I i.castSucc).b (c i.castSucc).castSucc s)
        ((σ.I i.castSucc).a (c i.castSucc).succ s) :=
    fun s v i ↦ h.mem_gap_castSucc (h.memberAt s v) i
  let height s := gapCoord ((σ.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
    ((σ.I (Fin.last k)).a (c (Fin.last k)).succ s) (z s (Fin.last k))
  let pos s v (i : Fin k) := gapCoord ((σ.I i.castSucc).b (c i.castSucc).castSucc s)
    ((σ.I i.castSucc).a (c i.castSucc).succ s) (h.point s v i.castSucc)
  have hheight : ExtSimplex.IsSmooth height := by
    obtain ⟨H, hH, hH'⟩ := isSmoothCurves_gapCoord
      (f := fun s (_ : ℝ) ↦ z s (Fin.last k))
      ⟨fun q ↦ G (q.1, 0) (Fin.last k), (contDiff_apply ℝ ℝ _).comp
        (hG.comp (contDiff_fst.prodMk contDiff_const)), fun s v ↦ by
          simp only [hG', h.point_zero]⟩
      ((σ.I _).smooth_b _) ((σ.I _).smooth_a _) fun s _ ↦ h.mem_gap (Fin.last k) s
    exact ⟨fun q ↦ H (q, 0), hH.comp (contDiff_id.prodMk contDiff_const), fun s ↦ hH' s 0⟩
  have hpos : IsSmoothCurves pos := by
    choose H hH hH' using fun i : Fin k ↦ isSmoothCurves_gapCoord
      (f := fun s v ↦ h.point s v i.castSucc)
      ⟨fun q ↦ G q i.castSucc, (contDiff_apply ℝ ℝ _).comp hG,
        fun s v ↦ congrFun (hG' s v) _⟩
      ((σ.I i.castSucc).smooth_b (c i.castSucc).castSucc)
      ((σ.I i.castSucc).smooth_a (c i.castSucc).succ) fun s v ↦ hmem s v i
    exact ⟨fun q i ↦ H i q, contDiff_pi.2 hH, fun s v ↦ funext fun i ↦ hH' i s v⟩
  have hcs : ∀ s v (i : Fin k), gapPoint ((σ.I i.castSucc).b (c i.castSucc).castSucc s)
      ((σ.I i.castSucc).a (c i.castSucc).succ s) (pos s v i) = h.point s v i.castSucc :=
    fun s v i ↦ gapPoint_gapCoord (hmem s v i)
  have hlast := h.point_last hnd
  have hinj : ∀ s, Injective (h.point s) := fun s v w e ↦ by
    rw [← h.arcParam_memberAt s v, ← h.arcParam_memberAt s w]
    exact congrArg (arcParam σ z)
      (Subtype.ext (congrArg (fun y ↦ ((0 : Fin 0 → ℝ), y, s)) e))
  let B : Arc kk c up l :=
    { I := σ.I
      gap_lt := hgap
      height := height
      smooth_height := hheight
      pos := pos
      smooth_pos := hpos
      pos_ne := fun s v hv e ↦ hv (by
        have : v = -v := hinj s (funext fun i ↦ by
          induction i using Fin.lastCases with
          | last => simp [hlast, profile]
          | cast i => rw [← hcs s v i, e, hcs s (-v) i])
        linarith)
      deriv_pos_ne := fun s e ↦ (h.velocity_point hnd s 0).1 (funext fun i ↦ by
        have hd := hasDerivAt_pi.1
          (((h.contDiff_point hnd s).differentiable (by simp)) 0).hasDerivAt i
        refine hd.unique ?_
        induction i using Fin.lastCases with
        | last =>
          simp only [hlast]
          exact ((((hasDerivAt_profile 0).const_mul _).const_add _)).congr_deriv (by simp)
        | cast i =>
          simp only [← hcs]
          exact ((hasDerivAt_gapPoint _ _ _).comp 0 (hasDerivAt_pi.1
            ((hpos.contDiff s).differentiable (by simp) 0).hasDerivAt i)).congr_deriv
              (by simp [e])) }
  have hB : ∀ s v, B.coord s v = h.point s v := fun s v ↦ funext fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [B.coord_last, show B.centre s = z s (Fin.last k) from
        gapPoint_gapCoord (h.mem_gap (Fin.last k) s), hlast]
      rfl
    | cast i => rw [B.coord_castSucc]; exact hcs s v i
  let q : C(ℝ × ExtSimplex l, MemberPoint σ.toTangSimplex) :=
    ⟨fun p ↦ memberPoint σ (h.memberAt p.2 p.1), (continuous_memberPoint σ).comp
      (h.continuous_memberAt.comp continuous_swap)⟩
  let A : FramedArc kk c up l :=
    { arc := B
      lift := (tangentLift σ.toTangSimplex).comp (q.prodMap (.id _))
      lift_zero := fun v s ↦ by
        rw [Arc.velocity, show B.coord s = h.point s from funext (hB s)]
        exact (h.velocity_point hnd s v).2
      lift_one := fun v s ↦ tangentLift_one _ _
      mark := σ.mark.comp q }
  have hM : A.toMarked.M = σ.M := by
    ext x
    obtain ⟨x₀, y, s⟩ := x
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    rw [FramedArc.toMarked_M]
    refine ⟨?_, fun hx ↦ ⟨arcParam σ z ⟨_, hx⟩, (hB _ _).trans ?_⟩⟩
    · rintro ⟨v, hv⟩
      obtain rfl : B.coord s v = y := hv
      change ((0 : Fin 0 → ℝ), B.coord s v, s) ∈ σ.M
      rw [hB]
      exact h.point_mem s v
    · exact congrArg (fun x : σ.M ↦ x.1.2.1) (h.memberAt_arcParam ⟨_, hx⟩)
  have hq : ∀ (p : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l)
      (hp : p.1 ∈ fibre A.toMarked.M p.2), (q (A.timeOf ⟨p, hp⟩)).1 = p := by
    intro p hp
    set t := A.timeOf ⟨p, hp⟩
    have ht : B.coord p.2 t.1 = ((euclid 0 (k + 1)).symm p.1).2 :=
      A.coord_openCurve_coord (x := ((0 : Fin 0 → ℝ), ((euclid 0 (k + 1)).symm p.1).2, p.2)) (by
        rw [show (0 : Fin 0 → ℝ) = ((euclid 0 (k + 1)).symm p.1).1 from Subsingleton.elim _ _]
        exact hp)
    refine Prod.ext ?_ rfl
    change euclid 0 (k + 1) ((0 : Fin 0 → ℝ), h.point t.2 t.1) = p.1
    rw [← hB, show t.2 = p.2 from rfl, ht,
      show (0 : Fin 0 → ℝ) = ((euclid 0 (k + 1)).symm p.1).1 from Subsingleton.elim _ _,
      Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨A, MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl hM)
    fun s v hv hv' t ↦ ?_) fun p hp hp' ↦ ?_⟩
  · change framingPlanes A.toMarked.toTangSimplex (⟨(v, s), hv⟩, t) =
      framingPlanes σ.toTangSimplex (⟨(v, s), hv'⟩, t)
    rw [← orthHyperplane_tangentLift, ← orthHyperplane_tangentLift, A.tangentLift_toMarked]
    exact congrArg (fun w ↦ orthHyperplane (finrank_curveSpace 0 k)
      (tangentLift σ.toTangSimplex (w, t))) (Subtype.ext (hq (v, s) hv))
  · exact congrArg σ.mark (Subtype.ext (hq p hp))

end IsCentredArc

end TangleGeneral.Generation
