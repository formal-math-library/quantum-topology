import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleModel
import Canon.Other.Proofs.Lemmas.Skein.Stated.BoundaryOrderPath
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.Transport
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.Simple
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.IncreasingStates

/-!
# Embedded diagrams in an ideal triangle are determined by their ends

In an ideal triangle the arcs of an embedded diagram without loops and without arcs returning to
their edge are matched as the order of their ends along the edges says. So two such stated
diagrams are isotopic when their ends correspond on each edge with the same order, the same order
of heights and the same signs.

## Main results

* `Canon.Skein.StripModel.isIsotopic_of_endEquiv`: the model triangle.
* `Canon.Skein.StatedTangle.isIsotopic_of_endEquiv`: any ideal triangle.
-/

noncomputable section

open Complex Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace StripModel

open PlaneCurves

variable {T : Tangle (surface false).punctured}

/-- The place of an end is a point of the line in the half plane. -/
lemma ofReal_endPlace (p : T.End) :
    (endPlace T p : ℂ) = toHalfPlane (coordAt false (T.endPoint p).proj) := by
  refine Complex.ext rfl ?_
  rw [ofReal_im]
  exact ((im_eq_zero_iff_level (coordAt_mem _)).2
    (isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary p.1 p.2))).symm

lemma endPlace_mem (p : T.End) : (endPlace T p : ℂ) ∈ halfPlaneSet :=
  ofReal_endPlace p ▸ toHalfPlane_mem (coordAt_mem _)

lemma surfacePoint_endPlace (p : T.End) :
    surfacePoint (endPlace T p) = (T.endPoint p).proj.1 :=
  surfacePoint_eq (endPlace_mem p) (ofReal_endPlace p)

lemma endPlace_ne (p : T.End) : endPlace T p ≠ 0 ∧ endPlace T p ≠ -1 :=
  ⟨fun e => (endPlace_mem p).2.1 (by simp [e]), fun e => (endPlace_mem p).2.2 (by simp [e])⟩

/-- Ends lie on one edge exactly when their places lie on one side. -/
lemma sameBoundaryEdge_endPoint_iff {T' : Tangle (surface false).punctured} (p : T.End)
    (q : T'.End) : SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint q).proj.1 ↔
      halfPlaneSide (endPlace T p) = halfPlaneSide (endPlace T' q) :=
  sameBoundaryEdge_iff_halfPlaneSide (T.isTangleBand.end_boundary p.1 p.2)
    (T'.isTangleBand.end_boundary q.1 q.2)

/-- A linear motion between pairs of numbers in one order keeps them in this order. -/
private lemma interpolate_lt {a b a' b' w : ℝ} (h : a < b) (h' : a' < b') (h0 : 0 ≤ w)
    (h1 : w ≤ 1) : (1 - w) * a + w * a' < (1 - w) * b + w * b' := by
  rcases h0.eq_or_lt with rfl | hw
  · simpa using h
  · nlinarith [mul_pos hw (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 h).le]

/-- Stated embedded diagrams without loops in the model triangle, whose arcs lead between
different sides, are isotopic when their ends correspond side by side with the same places in
order, the same order of heights and the same signs. -/
theorem isIsotopic_of_endEquiv {α β : StatedTangle (surface false).punctured}
    (hα : α.IsEmbeddedDiagram) (hβ : β.IsEmbeddedDiagram) (hα0 : α.numLoops = 0)
    (hβ0 : β.numLoops = 0)
    (hαne : ∀ i, halfPlaneSide (endPlace α.toTangle (i, false)) ≠
      halfPlaneSide (endPlace α.toTangle (i, true)))
    (hβne : ∀ i, halfPlaneSide (endPlace β.toTangle (i, false)) ≠
      halfPlaneSide (endPlace β.toTangle (i, true)))
    (e : α.End ≃ β.End)
    (hside : ∀ p, halfPlaneSide (endPlace β.toTangle (e p)) =
      halfPlaneSide (endPlace α.toTangle p))
    (hplace : ∀ p q, halfPlaneSide (endPlace α.toTangle p) = halfPlaneSide (endPlace α.toTangle q) →
      endPlace α.toTangle p < endPlace α.toTangle q →
        endPlace β.toTangle (e p) < endPlace β.toTangle (e q))
    (habove : ∀ p q, α.IsAbove p q → β.IsAbove (e p) (e q))
    (hstate : ∀ p, β.state (e p) = α.state p) : α.IsIsotopic β := by
  set pl : α.End → ℝ := endPlace α.toTangle with hpl
  set pl' : β.End → ℝ := endPlace β.toTangle with hpl'
  have hinj : Function.Injective pl := endPlace_injective hα hα0
  -- the order along the whole line is kept
  have hmono : ∀ p q, pl p < pl q → pl' (e p) < pl' (e q) := fun p q h => by
    by_cases hs : halfPlaneSide (pl p) = halfPlaneSide (pl q)
    · exact hplace p q hs h
    · by_contra hc
      have h1 := monotone_halfPlaneSide (not_lt.1 hc)
      rw [hside, hside] at h1
      exact hs (le_antisymm (monotone_halfPlaneSide h.le) h1)
  have hiff : ∀ p q, pl' (e p) < pl' (e q) → pl p < pl q := fun p q h => by
    rcases lt_trichotomy (pl p) (pl q) with h' | h' | h'
    · exact h'
    · exact absurd (by rw [hinj h']) h.ne
    · exact absurd (hmono q p h') (lt_asymm h)
  -- both diagrams pair their ends alike
  have hpair : ∀ p : α.End, e (p.1, !p.2) = ((e p).1, !(e p).2) := by
    let _ : LinearOrder α.End := LinearOrder.lift' pl hinj
    have hM := isTriangleMatching_endPlace hα hα0 hαne
    have hMβ := isTriangleMatching_endPlace hβ hβ0 hβne
    have hM' : IsTriangleMatching (fun p : α.End => halfPlaneSide (pl p))
        fun p => e.symm ((e p).1, !(e p).2) := by
      refine ⟨fun p => ?_, fun p => ?_, fun p q h1 h2 => ?_⟩
      · simp
      · rw [← hside, ← hside p, Equiv.apply_symm_apply]
        exact @IsTriangleMatching.side_ne β.End (.lift' pl' (endPlace_injective hβ hβ0)) _ _ hMβ
          (e p)
      · change pl p < pl q at h1
        change pl q < pl (e.symm ((e p).1, !(e p).2)) at h2
        show pl p < pl (e.symm ((e q).1, !(e q).2)) ∧
          pl (e.symm ((e q).1, !(e q).2)) < pl (e.symm ((e p).1, !(e p).2))
        have h3 := hmono _ _ h2
        rw [Equiv.apply_symm_apply] at h3
        obtain ⟨h4, h5⟩ := @IsTriangleMatching.nested β.End (.lift' pl' (endPlace_injective hβ hβ0))
          _ _ hMβ (e p) (e q) (hmono _ _ h1) h3
        exact ⟨hiff _ _ (by rw [Equiv.apply_symm_apply]; exact h4),
          hiff _ _ (by simp only [Equiv.apply_symm_apply]; exact h5)⟩
    intro p
    have h := congrFun (hM.eq (fun a b hab => monotone_halfPlaneSide hab) hM') p
    exact e.eq_symm_apply.1 h
  set r : Fin α.numArcs → Bool := fun i => (e (i, false)).2
  set σ₀ : Fin α.numArcs → Fin β.numArcs := fun i => (e (i, false)).1
  have hkey : ∀ i b, e (i, b) = (σ₀ i, xor (r i) b) := fun i b => by
    cases b
    · simp [σ₀, r]
    · exact (hpair (i, false)).trans (by simp [σ₀, r])
  have hσ : Function.Bijective σ₀ := by
    refine ⟨fun i j h => ?_, fun k => ?_⟩
    · have h1 : e (i, xor (r i) (r j)) = e (j, false) := by
        rw [hkey, hkey, h]
        cases r i <;> cases r j <;> rfl
      exact congrArg Prod.fst (e.injective h1)
    · obtain ⟨⟨i, b⟩, hib⟩ := e.surjective (k, false)
      exact ⟨i, congrArg Prod.fst ((hkey i b).symm.trans hib)⟩
  set σ := Equiv.ofBijective σ₀ hσ
  -- both become semicircles
  obtain ⟨u, g, hd, hiso, hug⟩ := exists_halfPlaneBand hα hα0
  obtain ⟨u', g', hd', hiso', hug'⟩ := exists_halfPlaneBand hβ hβ0
  obtain ⟨hv, hv1⟩ := isIsotopic_of_reflTransGen hd hd.system.reflTransGen_semicircleArc
  obtain ⟨hv', hv1'⟩ := isIsotopic_of_reflTransGen hd' hd'.system.reflTransGen_semicircleArc
  refine ((hiso α.state).trans _ _ _ (hv1 α.state)).trans _ _ _
    (.trans _ _ _ ?_ ((hiso' β.state).trans _ _ _ (hv1' β.state)).symm)
  have hu : ∀ p : α.End, pl p = (u p.1 (endTime p.2)).re := fun p => by
    rw [(hug p.1 _ (endTime_mem p.2)).1]
    rfl
  have hu' : ∀ p : β.End, pl' p = (u' p.1 (endTime p.2)).re := fun p => by
    rw [(hug' p.1 _ (endTime_mem p.2)).1]
    rfl
  -- move the ends linearly
  let w : ℝ → ℝ := Real.smoothTransition
  have hw : ∀ s, w s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set P : ℝ → α.End → ℝ := fun s p => (1 - w s) * pl p + w s * pl' (e p)
  have hP : ∀ s p q, pl p < pl q → P s p < P s q := fun s p q h =>
    interpolate_lt h (hmono p q h) (hw s).1 (hw s).2
  have hPmem : ∀ s p, P s p ∈ uIcc (pl p) (pl' (e p)) := fun s p =>
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc (sub_nonneg.2 (hw s).2) (hw s).1
      (sub_add_cancel 1 (w s))
  have hPside : ∀ s p, halfPlaneSide (P s p) = halfPlaneSide (pl p) := fun s p =>
    halfPlaneSide_eq_of_mem_uIcc (hside p).symm (hPmem s p)
  set U : ℝ → Fin α.numArcs → ℝ → ℂ := fun s i =>
    semicircleArc (P s (i, false)) (P s (i, true)) with hUdef
  set H : ℝ → Fin α.numArcs → ℝ → ℝ := fun s i t =>
    (1 - w s) * g i t + w s * g' (σ i) (if r i then 1 - t else t) with hHdef
  have hflip : ∀ i, MapsTo (fun t : ℝ => if r i then 1 - t else t) (Icc 0 1) (Icc 0 1) :=
    fun i t ht => by
      show (if r i then 1 - t else t) ∈ _
      cases r i
      · exact ht
      · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hflipS : ∀ i, ContDiff ℝ ∞ fun t : ℝ => if r i then 1 - t else t := fun i => by
    cases r i
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hg' : ∀ i, ContDiffOn ℝ ∞ (fun t => g' (σ i) (if r i then 1 - t else t)) (Icc 0 1) :=
    fun i => (hd'.smooth (σ i)).comp (hflipS i).contDiffOn (hflip i)
  have hUe : ∀ s i b, U s i (endTime b) = (P s (i, b) : ℂ) := fun s i b => by
    cases b <;> simp [hUdef, endTime]
  have hHe : ∀ s i b, H s i (endTime b) =
      (1 - w s) * g i (endTime b) + w s * g' (σ i) (endTime (xor (r i) b)) := fun s i b => by
    simp only [hHdef]
    cases r i <;> cases b <;> simp [endTime]
  have hgh : ∀ p : α.End, g p.1 (endTime p.2) = (α.endPoint p).height := fun p =>
    (hug p.1 _ (endTime_mem p.2)).2
  have hgh' : ∀ p : β.End, g' p.1 (endTime p.2) = (β.endPoint p).height := fun p =>
    (hug' p.1 _ (endTime_mem p.2)).2
  have hdata : ∀ s, IsHalfPlaneData (U s) (H s) := fun s => by
    refine ⟨hd.system.semicircles_of_order fun p q h => hP s p q ?_, fun i b => ?_, fun i => ?_,
      fun i t ht => ?_, fun p q hpq hs => ?_⟩
    · rw [hu, hu]
      obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := q
      cases b <;> cases c <;> simpa [endTime] using h
    · rw [hUe, ofReal_re]
      exact halfPlaneSide_between (hside (i, b)).symm (endPlace_ne _) (endPlace_ne _) (hPmem s _)
    · exact (contDiffOn_const.mul (hd.smooth i)).add (contDiffOn_const.mul (hg' i))
    · exact convex_Ioo (0 : ℝ) 1 (hd.mem i ht) (hd'.mem (σ i) (hflip i ht))
        (sub_nonneg.2 (hw s).2) (hw s).1 (sub_add_cancel 1 (w s))
    · have key : ∀ p q : Fin α.numArcs × Bool,
          halfPlaneSide (pl p) = halfPlaneSide (pl q) →
          g p.1 (endTime p.2) < g q.1 (endTime q.2) →
            H s p.1 (endTime p.2) < H s q.1 (endTime q.2) := by
        intro p q hs' h
        obtain ⟨-, h'⟩ := habove p q ⟨(sameBoundaryEdge_endPoint_iff p q).2 hs', by
          rwa [hgh, hgh] at h⟩
        rw [← hgh', ← hgh', hkey p.1 p.2, hkey q.1 q.2] at h'
        rw [hHe, hHe]
        exact interpolate_lt h h' (hw s).1 (hw s).2
      rw [hUe, hUe, ofReal_re, ofReal_re, hPside, hPside] at hs
      rcases lt_or_gt_of_ne (hd.height_ne p q hpq (by rwa [← hu p, ← hu q])) with h | h
      exacts [(key p q hs h).ne, (key q p hs.symm h).ne']
  refine isIsotopic_of_bandFamily (α := ⟨hv.tangle, α.state⟩) (β := ⟨hv'.tangle, β.state⟩) rfl rfl
    σ r (fun s => halfPlaneBand (U s) (H s) fun _ _ => 1) (fun i => ?_)
    (fun s => (hdata s).isBand (fun _ => contDiffOn_const) fun _ _ _ => one_pos)
    (fun i t ht => ?_) (fun i t ht => ?_) fun i b => ?_
  · have hws : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hPs : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 p := fun p =>
      ((contDiff_const.sub hws).mul contDiff_const).add (hws.mul contDiff_const)
    have hU : ContDiff ℝ ∞ fun q : ℝ × ℝ => U q.1 i q.2 :=
      contDiff_semicircleArc_comp (hPs _) (hPs _) contDiff_snd fun q =>
        (hdata q.1).system.re_zero_ne_re_one i |> fun h e => h (by simp [hUdef, e])
    have hH : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => H q.1 i q.2) (univ ×ˢ Icc 0 1) :=
      ((contDiffOn_const.sub hws.contDiffOn).mul
        ((hd.smooth i).comp contDiff_snd.contDiffOn fun q hq => hq.2)).add
        (hws.contDiffOn.mul ((hg' i).comp contDiff_snd.contDiffOn fun q hq => hq.2))
    exact (contDiffOn_fromHalfPlane.comp (hU.contDiffOn.prodMk hH)
      fun q hq => ⟨(hdata q.1).mem_halfPlaneSet i hq.2, mem_univ _⟩).prodMk contDiffOn_const
  · refine Eq.trans ?_ (hv.frameCoord_arc i ht).symm
    have h0 := hu (i, false)
    have h1 := hu (i, true)
    simp only [endTime, cond_false, cond_true] at h0 h1
    simp [halfPlaneBand, hUdef, hHdef, P, w, h0, h1]
    rfl
  · refine Eq.trans ?_ (hv'.frameCoord_arc (σ i) (hflip i ht)).symm
    have h0 := hu' (σ i, false)
    have h1 := hu' (σ i, true)
    simp only [endTime, cond_false, cond_true] at h0 h1
    have e0 : e (i, false) = (σ i, r i) := by simpa [σ] using hkey i false
    have e1 : e (i, true) = (σ i, !r i) := by simpa [σ] using hkey i true
    cases hr : r i
    · rw [hr] at e0 e1
      simp [halfPlaneBand, hUdef, hHdef, P, w, hr, e0, e1, h0, h1]
    · rw [hr] at e0 e1
      simp [halfPlaneBand, hUdef, hHdef, P, w, hr, e0, e1, h0, h1,
        ← semicircleArc_swap (u' (σ i) 0).re (u' (σ i) 1).re]
  · exact (congrArg β.state (hkey i b)).symm.trans (hstate (i, b))

end StripModel

open StripModel PlaneCurves

namespace StatedTangle

variable {S : MarkedSurface}

private lemma sameBoundaryEdge_map_iff {F F' : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') {x y : F} :
    SameBoundaryEdge (ψ x) (ψ y) ↔ SameBoundaryEdge x y :=
  ⟨fun h => by simpa using h.map ψ.symm, fun h => h.map ψ⟩

/-- Two pairs of places in one order on one side give pairs of points in one order. -/
private lemma boundaryPrecedes_of_places
    (d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) (hS : S.IsPuncturedBordered)
    {a b a' b' : ℝ} (ha : a ≠ 0 ∧ a ≠ -1) (hb : b ≠ 0 ∧ b ≠ -1) (ha' : a' ≠ 0 ∧ a' ≠ -1)
    (hb' : b' ≠ 0 ∧ b' ≠ -1) (hab : halfPlaneSide a = halfPlaneSide b)
    (haa : halfPlaneSide a = halfPlaneSide a') (hbb : halfPlaneSide b = halfPlaneSide b')
    (hord : a < b ∧ a' < b' ∨ b < a ∧ b' < a')
    (h : S.BoundaryPrecedes (d (surfacePoint a)).1 (d (surfacePoint b)).1) :
    S.BoundaryPrecedes (d (surfacePoint a')).1 (d (surfacePoint b')).1 := by
  set L : ℝ → ℝ → ℝ → ℝ := fun x y s => (1 - s) * x + s * y with hL
  have hmem : ∀ {x y : ℝ}, ∀ s ∈ Icc (0 : ℝ) 1, L x y s ∈ uIcc x y := fun {x y} s hs =>
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hset : ∀ {x : ℝ}, x ≠ 0 ∧ x ≠ -1 → (x : ℂ) ∈ halfPlaneSet := fun {x} hx =>
    ⟨(ofReal_im x).ge, by simpa using hx.1,
      fun e => hx.2 (by simpa using congrArg Complex.re e)⟩
  have hbd : ∀ {x : ℝ}, x ≠ 0 ∧ x ≠ -1 → (𝓡∂ 2).IsBoundaryPoint (surfacePoint (x : ℂ)) :=
    fun hx => isBoundaryPoint_surfacePoint (hset hx) (ofReal_im _)
  have hedge : ∀ {x y : ℝ}, x ≠ 0 ∧ x ≠ -1 → y ≠ 0 ∧ y ≠ -1 →
      halfPlaneSide x = halfPlaneSide y →
        SameBoundaryEdge (d (surfacePoint (x : ℂ))) (d (surfacePoint (y : ℂ))) :=
    fun {x y} hx hy e => SameBoundaryEdge.map d <|
      (sameBoundaryEdge_iff_halfPlaneSide (q := (surfacePoint (x : ℂ), (0 : ℝ)))
        (q' := (surfacePoint (y : ℂ), (0 : ℝ))) (hbd hx) (hbd hy)).2 (by
          rwa [toHalfPlane_surfacePoint (hset hx), toHalfPlane_surfacePoint (hset hy)])
  have hγ : ∀ {x y : ℝ}, x ≠ 0 ∧ x ≠ -1 → y ≠ 0 ∧ y ≠ -1 → halfPlaneSide x = halfPlaneSide y →
      ContinuousOn (fun s => d (surfacePoint (L x y s : ℂ))) (Icc 0 1) := fun {x y} hx hy e =>
    d.continuous.comp_continuousOn <| continuousOn_surfacePoint.comp (by fun_prop)
      fun s hs => hset (halfPlaneSide_between e hx hy (hmem s hs))
  have hLne : ∀ {x y : ℝ}, x ≠ 0 ∧ x ≠ -1 → y ≠ 0 ∧ y ≠ -1 → halfPlaneSide x = halfPlaneSide y →
      ∀ s ∈ Icc (0 : ℝ) 1, L x y s ≠ 0 ∧ L x y s ≠ -1 := fun hx hy e s hs =>
    halfPlaneSide_between e hx hy (hmem s hs)
  have hend : ∀ x y : ℝ, L x y 0 = x ∧ L x y 1 = y := fun x y => by simp [hL]
  have := boundaryPrecedes_of_paths (hγ ha ha' haa) (hγ hb hb' hbb)
    (hS.2 _ (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      ((isBoundaryPoint_diffeomorph d _).2 (hbd (hLne ha ha' haa 0 (by simp))))))
    (fun s hs => ⟨hedge (hLne ha ha' haa 0 (by simp)) (hLne ha ha' haa s hs) ?_,
      hedge (hLne ha ha' haa 0 (by simp)) (hLne hb hb' hbb s hs) ?_⟩)
    (fun s hs e => ?_) (by rwa [(hend a a').1, (hend b b').1])
  · rwa [(hend a a').2, (hend b b').2] at this
  · rw [(hend a a').1, halfPlaneSide_eq_of_mem_uIcc haa (hmem s hs)]
  · rw [(hend a a').1, halfPlaneSide_eq_of_mem_uIcc hbb (hmem s hs), hab]
  · have e' := congrArg (fun z => toHalfPlane (coordAt false (z, (0 : ℝ)))) (d.injective e)
    simp only [toHalfPlane_surfacePoint (hset (hLne ha ha' haa s hs)),
      toHalfPlane_surfacePoint (hset (hLne hb hb' hbb s hs)), ofReal_inj] at e'
    have key : ∀ {p q p' q' : ℝ}, p < q → p' < q' → L p p' s ≠ L q q' s := fun h1 h2 =>
      (by rcases hs.1.eq_or_lt with r | r
          · simp [hL, ← r, h1.ne]
          · exact ne_of_lt (by
              simp only [hL]
              nlinarith [mul_pos r (sub_pos.2 h2),
                mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h1).le]))
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [key h1 h2 e', key h1 h2 e'.symm]

/-- Corresponding ends with the same order along the boundary have places in the same order in
the model. -/
private lemma endPlace_lt (d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured)
    (hbord : S.IsPuncturedBordered) {α β : StatedTangle S.punctured} (hβ : β.IsEmbeddedDiagram)
    (hβ0 : β.numLoops = 0) (e : α.End ≃ β.End)
    (hedge : ∀ p, SameBoundaryEdge (α.endPoint p).proj.1 (β.endPoint (e p)).proj.1)
    (hprec : ∀ p q, S.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1 →
      S.BoundaryPrecedes (β.endPoint (e p)).proj.1.1 (β.endPoint (e q)).proj.1.1) (p q : α.End) :
    halfPlaneSide (endPlace (α.map d.symm).toTangle p) =
        halfPlaneSide (endPlace (α.map d.symm).toTangle q) →
      endPlace (α.map d.symm).toTangle p < endPlace (α.map d.symm).toTangle q →
        endPlace (β.map d.symm).toTangle (e p) < endPlace (β.map d.symm).toTangle (e q) := by
  set ψ := d.symm
  set a : α.End → ℝ := endPlace (α.map ψ).toTangle
  set b : β.End → ℝ := endPlace (β.map ψ).toTangle
  have hd : ∀ p, d (surfacePoint (a p : ℂ)) = (α.endPoint p).proj.1 := fun p =>
    (congrArg d (surfacePoint_endPlace _)).trans (d.apply_symm_apply _)
  have hd' : ∀ p, d (surfacePoint (b p : ℂ)) = (β.endPoint p).proj.1 := fun p =>
    (congrArg d (surfacePoint_endPlace _)).trans (d.apply_symm_apply _)
  intro hs hlt
  have hab : ∀ p, halfPlaneSide (a p) = halfPlaneSide (b (e p)) := fun p =>
    (sameBoundaryEdge_endPoint_iff (T := (α.map ψ).toTangle) (T' := (β.map ψ).toTangle) p
      (e p)).1 ((hedge p).map ψ)
  have hinj : Function.Injective b :=
    endPlace_injective (Tangle.IsEmbeddedDiagram.map hβ ψ) hβ0
  by_contra hc
  have hgt : b (e q) < b (e p) := (not_lt.1 hc).lt_of_ne fun h =>
    hlt.ne (by rw [e.injective (hinj h)])
  have hne : (α.endPoint p).proj.1 ≠ (α.endPoint q).proj.1 := fun h => hlt.ne <| by
    have h' := congrArg (fun z => toHalfPlane (coordAt false (ψ z, (0 : ℝ)))) h
    have h2 : ∀ p, toHalfPlane (coordAt false (ψ (α.endPoint p).proj.1, (0 : ℝ))) = (a p : ℂ) :=
      fun p => (toHalfPlane_congr rfl).trans (ofReal_endPlace (T := (α.map ψ).toTangle) p).symm
    simpa [h2] using h'
  have hsame : SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1 :=
    (sameBoundaryEdge_map_iff ψ).1 ((sameBoundaryEdge_endPoint_iff (T := (α.map ψ).toTangle)
      (T' := (α.map ψ).toTangle) p q).2 hs)
  have hmk : HasMarkedCircle (β.endPoint (e p)).proj.1 :=
    hbord.2 _ (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (β.isTangleBand.end_boundary _ _))
  have hne' := endPlace_ne (T := (α.map ψ).toTangle)
  have hne'' := endPlace_ne (T := (β.map ψ).toTangle)
  rcases boundaryPrecedes_or hsame hne with h | h
  · have h' := boundaryPrecedes_of_places d hbord (hne' p) (hne' q) (hne'' (e q)) (hne'' (e p))
      hs (hs.trans (hab q)) (hs.symm.trans (hab p)) (.inl ⟨hlt, hgt⟩) (by rwa [hd, hd])
    rw [hd', hd'] at h'
    exact MarkedSurface.not_boundaryPrecedes_symm hmk (hprec p q h) h'
  · have h' := boundaryPrecedes_of_places d hbord (hne' q) (hne' p) (hne'' (e p)) (hne'' (e q))
      hs.symm (hs.symm.trans (hab p)) (hs.trans (hab q)) (.inr ⟨hlt, hgt⟩) (by rwa [hd, hd])
    rw [hd', hd'] at h'
    exact MarkedSurface.not_boundaryPrecedes_symm hmk h' (hprec q p h)

/-- Stated embedded diagrams without loops in an ideal triangle, whose arcs lead between
different edges, are isotopic when their ends correspond edge by edge with the same order along
the boundary, the same order of heights and the same signs. -/
theorem isIsotopic_of_endEquiv (hS : S.IsIdealTriangle) (T : IdealTriangulation S)
    {α β : StatedTangle S.punctured} (hα : α.IsEmbeddedDiagram) (hβ : β.IsEmbeddedDiagram)
    (hα0 : α.numLoops = 0) (hβ0 : β.numLoops = 0)
    (hαne : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1)
    (hβne : ∀ i, ¬SameBoundaryEdge (β.endPoint (i, false)).proj.1 (β.endPoint (i, true)).proj.1)
    (e : α.End ≃ β.End)
    (hedge : ∀ p, SameBoundaryEdge (α.endPoint p).proj.1 (β.endPoint (e p)).proj.1)
    (hprec : ∀ p q, S.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1 →
      S.BoundaryPrecedes (β.endPoint (e p)).proj.1.1 (β.endPoint (e q)).proj.1.1)
    (habove : ∀ p q, α.IsAbove p q → β.IsAbove (e p) (e q))
    (hstate : ∀ p, β.state (e p) = α.state p) : α.IsIsotopic β := by
  have hbord := hS.isPuncturedBordered T
  obtain ⟨(d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured), -⟩ :=
    hS.exists_diffeomorph_model T
  rw [← map_symm_map d α, ← map_symm_map d β]
  refine IsIsotopic.map d ?_
  have hne : ∀ {γ : StatedTangle S.punctured},
      (∀ i, ¬SameBoundaryEdge (γ.endPoint (i, false)).proj.1 (γ.endPoint (i, true)).proj.1) →
      ∀ i, halfPlaneSide (endPlace (γ.map d.symm).toTangle (i, false)) ≠
        halfPlaneSide (endPlace (γ.map d.symm).toTangle (i, true)) := fun {γ} h i hi => by
    refine h i ((sameBoundaryEdge_map_iff d.symm).1 ?_)
    exact (sameBoundaryEdge_endPoint_iff (T := (γ.map d.symm).toTangle)
      (T' := (γ.map d.symm).toTangle) (i, false) (i, true)).2 hi
  have hside : ∀ p : α.End, halfPlaneSide (endPlace (β.map d.symm).toTangle (e p)) =
      halfPlaneSide (endPlace (α.map d.symm).toTangle p) := fun p =>
    ((sameBoundaryEdge_endPoint_iff (T := (α.map d.symm).toTangle)
      (T' := (β.map d.symm).toTangle) p (e p)).1 ((hedge p).map d.symm)).symm
  have ha : ∀ p q : α.End, (α.map d.symm).IsAbove p q → (β.map d.symm).IsAbove (e p) (e q) :=
    fun p q h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := habove p q ⟨(sameBoundaryEdge_map_iff d.symm).1 h1, h2⟩
    exact ⟨h3.map d.symm, h4⟩
  exact StripModel.isIsotopic_of_endEquiv (α := α.map d.symm) (β := β.map d.symm)
    (Tangle.IsEmbeddedDiagram.map hα d.symm) (Tangle.IsEmbeddedDiagram.map hβ d.symm) hα0 hβ0
    (hne hαne) (hne hβne) e hside (endPlace_lt d hbord hβ hβ0 e hedge hprec) ha hstate

end StatedTangle

end Canon.Skein
