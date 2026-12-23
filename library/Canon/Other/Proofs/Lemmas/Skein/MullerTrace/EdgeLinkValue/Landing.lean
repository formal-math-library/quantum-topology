import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundarySide
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryTails
import Canon.Other.Proofs.Lemmas.Skein.Stated.BoundarySideOrder
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LandingEdge

/-!
# Slid ends land before the vertex that follows their side

The segment on which slid ends of a marked point land lies, with the piece up to the point, in
one boundary side. As the landing chart is positive and faces run along boundary sides in the
positive direction, this side ends at the point: the vertex there follows the side.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.tailPath`: the piece of the edge up to a marked point.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_side_tailPath`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

namespace ShiftBoxes

variable (B : ShiftBoxes S) (p : S.marked)

/-- The piece of the boundary from a marked point to beyond the landing interval, by its
coordinate. -/
def tailPath (y : ℝ) : S.carrier := (B.box p).point !₂[0, y]

lemma tailPath_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) :
    B.tailPath p y ∈ (B.box p).nbhd ∧ (B.box p).coord (B.tailPath p y) = !₂[0, y] :=
  (B.box p).point_mem ((B.box p).mem_image _ (by simp) fun i => by
    fin_cases i
    · simp
    · simpa [abs_of_nonneg hy.1] using hy.2)

lemma tailPath_zero : B.tailPath p 0 = p := by
  have h : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = (B.box p).coord p := by
    rw [(B.box p).coord_self]
    ext i
    fin_cases i <;> simp
  rw [tailPath, h, (B.box p).point_coord _ (B.box p).mem_nbhd]

lemma tailPath_mem_boundary {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) : B.tailPath p y ∈ S.boundary :=
  ((B.box p).coord_zero_iff _ (B.tailPath_mem p hy).1).1 (by simp [(B.tailPath_mem p hy).2])

lemma tailPath_notMem_marked {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 2) :
    B.tailPath p y ∉ S.marked := fun h => by
  obtain ⟨hn, hc⟩ := B.tailPath_mem p (Ioc_subset_Icc_self hy)
  rw [B.eq_of_mem p _ h hn, (B.box p).coord_self] at hc
  exact hy.1.ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc)

lemma tailPath_injOn : InjOn (B.tailPath p) (Icc 0 2) := fun y hy z hz e => by
  have h := (B.tailPath_mem p hy).2
  rw [e, (B.tailPath_mem p hz).2] at h
  simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h).symm

lemma continuousOn_tailPath : ContinuousOn (B.tailPath p) (Icc 0 2) := by
  refine (B.box p).contMDiffOn_point.continuousOn.comp ?_ fun y hy =>
    ⟨_, (B.tailPath_mem p hy).1, (B.tailPath_mem p hy).2⟩
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The piece of the boundary up to a marked point lies in a side that ends at the point. -/
theorem exists_side_tailPath (T : IdealTriangulation S) :
    ∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
      MapsTo (B.tailPath p) (Ioc 0 2) (T.edge (T.side s.1 s.2)).inner ∧
      T.IsTail (B.tailPath p) (𝓝[>] 0) s (s.2 + 1) := by
  set g := B.tailPath p
  have hgc : ContinuousOn g (Ioc 0 2) := (B.continuousOn_tailPath p).mono Ioc_subset_Icc_self
  obtain ⟨s, hsb, hs⟩ := T.exists_boundarySide
    ((nonempty_Ioc.2 two_pos).image g) (isPreconnected_Ioc.image g hgc)
    (by rintro _ ⟨y, hy, rfl⟩; exact B.tailPath_mem_boundary p (Ioc_subset_Icc_self hy))
    (by rintro _ ⟨y, hy, rfl⟩; exact B.tailPath_notMem_marked p hy)
  have hsub : MapsTo g (Ioc 0 2) (T.edge (T.side s.1 s.2)).inner := fun y hy => hs ⟨y, hy, rfl⟩
  have hmem : Ioc (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT two_pos
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (p : S.carrier)) := by
    rw [← B.tailPath_zero p]
    exact ((B.continuousOn_tailPath p) 0 ⟨le_rfl, two_pos.le⟩).tendsto.mono_left
      (le_of_eq_of_le (nhdsWithin_Ioc_eq_nhdsGT two_pos).symm
        (nhdsWithin_mono _ Ioc_subset_Icc_self))
  obtain ⟨n, hn, ht⟩ := IdealTriangulation.exists_isTail (T := T) (g := g) (h := s)
    (fun U hU => by
      obtain ⟨ε, hε, hεU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      exact ⟨Ioo 0 ε, Ioo_mem_nhdsGT hε, hεU, isPreconnected_Ioo⟩)
    hmem hgc hsub p.2 hlim
  refine ⟨s, hsb, hsub, ?_⟩
  rcases hn with rfl | rfl
  swap
  · exact ht
  exfalso
  -- in the landing chart the side is run against the coordinate
  obtain ⟨F, k, -, σ, hσm, hanti, hσ⟩ := T.exists_side_param_of_interval
    (isPositiveHalfPlaneChart_val (B.isPositiveHalfPlaneChart_edgeChart p)) ordConnected_univ
    isOpen_univ univ_nonempty (fun x _ => (B.edgeChart p (halfPlanePoint !₂[0, x, 0])).2)
  have hchart : ∀ x, (B.edgeChart p (halfPlanePoint !₂[0, x, 0])).1 = g (shiftAngle x) := by
    intro x
    show (B.box p).point _ = (B.box p).point _
    congr 1
    rw [val_halfPlanePoint (by simp)]
    ext i
    fin_cases i <;> simp [edgeSqueeze]
  have hy : ∀ x, shiftAngle x ∈ Ioc (0 : ℝ) 2 := fun x =>
    ⟨(shiftAngle_mem x).1, (shiftAngle_mem x).2.le.trans (by norm_num)⟩
  have hside : ∀ x, sidePath k (σ x) ∈ stdTriangleSide k := fun x =>
    sidePath_image k ▸ mem_image_of_mem _ (hσm (mem_univ x))
  obtain rfl : (F, k) = s := T.eq_of_isBoundarySide (h := s) (h' := (F, k)) hsb
    (hsub (hy 0)) (by rw [← hchart 0, ← hσ 0 (mem_univ 0)]
                      exact (T.face_side F k).mapsTo (hside 0))
  obtain ⟨y, ⟨z, hz, hzy, hzn⟩, hy0⟩ := ((ht (σ 1) (hσm (mem_univ 1)).1).and
    (Ioo_mem_nhdsGT (hy 0).1)).exists
  obtain ⟨r, hr, rfl⟩ := (sidePath_image k).superset hz
  rw [stdTriangleCoord_sidePath, if_pos rfl] at hzn
  have h10 : σ 1 < σ 0 := hanti (mem_univ 0) (mem_univ 1) one_pos
  have hIcc : Icc y (shiftAngle 0) ⊆ Ioc (0 : ℝ) 2 := fun u hu =>
    ⟨hy0.1.trans_le hu.1, hu.2.trans (hy 0).2⟩
  obtain ⟨u, hu, hue⟩ := IdealTriangulation.exists_eq_sidePath (T := T) (g := g) (h := (F, k))
    isPreconnected_Icc (hgc.mono hIcc) (hsub.mono_left hIcc) (left_mem_Icc.2 hy0.2.le)
    (right_mem_Icc.2 hy0.2.le) (Ioo_subset_Icc_self hr)
    (Ioo_subset_Icc_self (hσm (mem_univ 0))) hzy ((hσ 0 (mem_univ 0)).trans (hchart 0))
    (show r ≤ σ 1 by linarith) h10.le
  rw [hσ 1 (mem_univ 1), hchart] at hue
  have := B.tailPath_injOn p (Ioc_subset_Icc_self (hIcc hu)) (Ioc_subset_Icc_self (hy 1)) hue
  have h01 : shiftAngle 0 < shiftAngle 1 := shiftAngle_strictMono zero_lt_one
  linarith [hu.2]

end ShiftBoxes

end Canon.MarkedSurface

end
