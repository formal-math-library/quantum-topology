import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Box
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProfile

/-!
# The slide of a surface off its marked points

For boxes at the marked points, all on the boundary, the shear of each box is a self map of the
interior of the surface which is smooth, injective and keeps positive frames. Curves that reach a
marked point transversely are slid to reach the edge before it, against the induced orientation.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein.Shift

/-- Disjoint boxes at the marked points, each holding only its own marked point. -/
structure ShiftBoxes (S : MarkedSurface) where
  /-- The box at a marked point. -/
  box : ∀ p : S.marked, BoundaryBox S p
  disjoint : Pairwise fun p q => Disjoint (box p).nbhd (box q).nbhd
  eq_of_mem : ∀ p : S.marked, ∀ q ∈ S.marked, q ∈ (box p).nbhd → q = p

theorem exists_shiftBoxes {S : MarkedSurface} (hS : S.BoundaryMarked) : Nonempty (ShiftBoxes S) :=
  let ⟨B, hd, he⟩ := exists_boundaryBoxes hS
  ⟨⟨B, hd, he⟩⟩

namespace ShiftBoxes

variable {S : MarkedSurface} (B : ShiftBoxes S)

lemma mem_boundary (B : ShiftBoxes S) {p : S.carrier} (hp : p ∈ S.marked) : p ∈ S.boundary := by
  refine ((B.box ⟨p, hp⟩).coord_zero_iff p (B.box ⟨p, hp⟩).mem_nbhd).1 ?_
  rw [(B.box ⟨p, hp⟩).coord_self]
  rfl

lemma eq_of_mem_nbhd {p q : S.marked} {x : S.carrier} (hp : x ∈ (B.box p).nbhd)
    (hq : x ∈ (B.box q).nbhd) : p = q :=
  of_not_not fun h => Set.disjoint_left.1 (B.disjoint h) hp hq

open Classical in
/-- The slide: the shear in each box, away from the boundary. -/
def slide (x : S.carrier) : S.carrier :=
  if h : x ∉ S.boundary ∧ ∃ p, x ∈ (B.box p).nbhd then
    (B.box h.2.choose).point (shiftPlane ((B.box h.2.choose).coord x))
  else x

lemma slide_eq {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd) (hb : x ∉ S.boundary) :
    B.slide x = (B.box p).point (shiftPlane ((B.box p).coord x)) := by
  have h : x ∉ S.boundary ∧ ∃ p, x ∈ (B.box p).nbhd := ⟨hb, p, hx⟩
  rw [slide, dif_pos h, B.eq_of_mem_nbhd h.2.choose_spec hx]

lemma coord_pos {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd) (hb : x ∉ S.boundary) :
    0 < (B.box p).coord x 0 :=
  lt_of_le_of_ne ((B.box p).coord_nonneg x hx) fun h =>
    hb (((B.box p).coord_zero_iff x hx).1 h.symm)

lemma shiftPlane_mem_image {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd)
    (hb : x ∉ S.boundary) :
    shiftPlane ((B.box p).coord x) ∈ (B.box p).coord '' (B.box p).nbhd := by
  by_cases h : ∀ i, |(B.box p).coord x i| < 2
  · exact (B.box p).mem_image _ (B.coord_pos hx hb).le
      fun i => (shiftPlane_mem_square (B.coord_pos hx hb) h i).le
  · push Not at h
    rw [shiftPlane_eq_self h]
    exact mem_image_of_mem _ hx

lemma slide_mem {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd) (hb : x ∉ S.boundary) :
    B.slide x ∈ (B.box p).nbhd ∧ (B.box p).coord (B.slide x) = shiftPlane ((B.box p).coord x) := by
  rw [B.slide_eq hx hb]
  exact (B.box p).point_mem (B.shiftPlane_mem_image hx hb)

lemma slide_eq_self {x : S.carrier}
    (h : ∀ p, x ∈ (B.box p).nbhd → x ∉ S.boundary → ∃ i, 2 ≤ |(B.box p).coord x i|) :
    B.slide x = x := by
  by_cases h' : x ∉ S.boundary ∧ ∃ p, x ∈ (B.box p).nbhd
  · obtain ⟨hb, p, hx⟩ := h'
    rw [B.slide_eq hx hb, shiftPlane_eq_self (h p hx hb), (B.box p).point_coord x hx]
  · rw [slide, dif_neg h']

lemma slide_notMem_boundary {x : S.carrier} (hb : x ∉ S.boundary) : B.slide x ∉ S.boundary := by
  by_cases h : ∃ p, x ∈ (B.box p).nbhd
  · obtain ⟨p, hx⟩ := h
    obtain ⟨hs, hc⟩ := B.slide_mem hx hb
    intro hsb
    have h0 := ((B.box p).coord_zero_iff _ hs).2 hsb
    rw [hc, shiftPlane_zero] at h0
    exact (B.coord_pos hx hb).ne' h0
  · rwa [B.slide_eq_self fun p hx => absurd ⟨p, hx⟩ h]

lemma slide_notMem_marked {x : S.carrier} (hb : x ∉ S.boundary) : B.slide x ∉ S.marked :=
  fun h => B.slide_notMem_boundary hb (B.mem_boundary h)

theorem injOn_slide : InjOn B.slide S.boundaryᶜ := by
  intro x hx y hy e
  by_cases hX : ∃ p, x ∈ (B.box p).nbhd
  · obtain ⟨p, hxp⟩ := hX
    obtain ⟨hsx, hcx⟩ := B.slide_mem hxp hx
    by_cases hY : ∃ q, y ∈ (B.box q).nbhd
    · obtain ⟨q, hyq⟩ := hY
      obtain ⟨hsy, hcy⟩ := B.slide_mem hyq hy
      obtain rfl : p = q := B.eq_of_mem_nbhd hsx (e ▸ hsy)
      have h := injOn_shiftPlane (B.coord_pos hxp hx) (B.coord_pos hyq hy)
        (by rw [← hcx, ← hcy, e])
      rw [← (B.box p).point_coord x hxp, h, (B.box p).point_coord y hyq]
    · rw [B.slide_eq_self (x := y) fun q hq => absurd ⟨q, hq⟩ hY] at e
      exact absurd ⟨p, e ▸ hsx⟩ hY
  · rw [B.slide_eq_self (x := x) fun q hq => absurd ⟨q, hq⟩ hX] at e
    by_cases hY : ∃ q, y ∈ (B.box q).nbhd
    · obtain ⟨q, hyq⟩ := hY
      exact absurd ⟨q, e ▸ (B.slide_mem hyq hy).1⟩ hX
    · rwa [B.slide_eq_self (x := y) fun q hq => absurd ⟨q, hq⟩ hY] at e

/-- Away from the boundary every point is inside a box or fixed with a neighbourhood. -/
lemma exists_box_or_eventually_eq (x : S.carrier) :
    (∃ p, x ∈ (B.box p).nbhd) ∨ B.slide =ᶠ[𝓝 x] id := by
  set Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | 0 ≤ v 0} ∩ {v | ∀ i, |v i| ≤ 2}
  have hQ : IsCompact Q := by
    have he : {v : EuclideanSpace ℝ (Fin 2) | ∀ i, |v i| ≤ 2} =
        EuclideanSpace.equiv (Fin 2) ℝ ⁻¹' Set.univ.pi fun _ => Icc (-2) 2 := by
      ext v
      simp only [mem_setOf_eq, mem_preimage, Set.mem_univ_pi, mem_Icc, abs_le]
      rfl
    refine IsCompact.inter_left ?_ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
    rw [he]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : ∀ p, Q ⊆ (B.box p).coord '' (B.box p).nbhd := fun p v hv =>
    (B.box p).mem_image v hv.1 hv.2
  set K : Set S.carrier := ⋃ p, (B.box p).point '' Q
  have hK : IsClosed K := (isCompact_iUnion fun p => hQ.image_of_continuousOn
    ((B.box p).contMDiffOn_point.continuousOn.mono (hsub p))).isClosed
  by_cases hx : x ∈ K
  · obtain ⟨p, v, hv, rfl⟩ : ∃ p, ∃ v ∈ Q, (B.box p).point v = x := by
      simpa [K] using hx
    exact .inl ⟨p, ((B.box p).point_mem (hsub p hv)).1⟩
  · refine .inr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    refine B.slide_eq_self fun p hp _ => ?_
    by_contra h
    push Not at h
    exact hy (mem_iUnion.2 ⟨p, _, ⟨(B.box p).coord_nonneg y hp, fun i => (h i).le⟩,
      (B.box p).point_coord y hp⟩)

lemma isOpen_compl_boundary : IsOpen S.boundaryᶜ :=
  ((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).isOpen_compl

theorem contMDiffAt_slide {x : S.carrier} (hx : x ∉ S.boundary) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ B.slide x := by
  rcases B.exists_box_or_eventually_eq x with ⟨p, hp⟩ | h
  · have hO : IsOpen ((B.box p).nbhd ∩ S.boundaryᶜ) :=
      (B.box p).isOpen_nbhd.inter isOpen_compl_boundary
    have hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ (fun y => shiftPlane ((B.box p).coord y))
        ((B.box p).nbhd ∩ S.boundaryᶜ) :=
      contDiffOn_shiftPlane.contMDiffOn.comp
        ((B.box p).contMDiffOn_coord.mono inter_subset_left)
        fun y hy => B.coord_pos hy.1 hy.2
    refine (((B.box p).contMDiffOn_point.comp hc ?_).congr fun y hy =>
      B.slide_eq hy.1 hy.2).contMDiffAt (hO.mem_nhds ⟨hp, hx⟩)
    exact fun y hy => B.shiftPlane_mem_image hy.1 hy.2
  · exact contMDiffAt_id.congr_of_eventuallyEq h

/-- The slide keeps positive frames. -/
theorem isPositiveFrame_slide {x : S.carrier} (hx : x ∉ S.boundary)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (B.slide x) (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x v)
      (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x w) ↔ IsPositiveFrame x v w := by
  rcases B.exists_box_or_eventually_eq x with ⟨p, hp⟩ | h
  · obtain ⟨hs, hc⟩ := B.slide_mem hp hx
    have hcd : ∀ y ∈ (B.box p).nbhd,
        MDifferentiableAt (𝓡∂ 2) (𝓡 2) (B.box p).coord y := fun y hy =>
      ((B.box p).contMDiffOn_coord.contMDiffAt
        ((B.box p).isOpen_nbhd.mem_nhds hy)).mdifferentiableAt (by simp)
    have hsp : MDifferentiableAt (𝓡 2) (𝓡 2) shiftPlane ((B.box p).coord x) :=
      (contDiffOn_shiftPlane.contDiffAt ((isOpen_lt continuous_const
        (PiLp.continuous_apply 2 _ 0)).mem_nhds (B.coord_pos hp hx))).contMDiffAt.mdifferentiableAt
          (by simp)
    have e : (B.box p).coord ∘ B.slide =ᶠ[𝓝 x] shiftPlane ∘ (B.box p).coord := by
      filter_upwards [((B.box p).isOpen_nbhd.inter isOpen_compl_boundary).mem_nhds ⟨hp, hx⟩]
        with y hy using (B.slide_mem hy.1 hy.2).2
    have h1 : ∀ u, differential (𝓡∂ 2) (𝓡 2) (B.box p).coord (B.slide x)
        (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x u) = fderiv ℝ shiftPlane ((B.box p).coord x)
          (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord x u) := fun u => by
      have e1 : (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord (B.slide x)).comp
          (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x) =
          (fderiv ℝ shiftPlane ((B.box p).coord x)).comp
            (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord x) :=
        (mfderiv_comp x (hcd _ hs)
            ((B.contMDiffAt_slide hx).mdifferentiableAt (by simp))).symm.trans
          (e.mfderiv_eq.trans ((mfderiv_comp x hsp (hcd x hp)).trans
            (by rw [mfderiv_eq_fderiv]; rfl)))
      exact congrArg (fun L : _ →L[ℝ] _ => L u) e1
    obtain ⟨d, hd, hdet⟩ := exists_pos_fderiv_shiftPlane (B.coord_pos hp hx)
    rw [(B.box p).isPositiveFrame_iff _ hs, (B.box p).isPositiveFrame_iff _ hp, h1, h1, hdet,
      mul_pos_iff_of_pos_left hd]
  · rw [differential, h.mfderiv_eq, h.self_of_nhds, mfderiv_id]
    exact Iff.rfl

end ShiftBoxes

end Canon.MarkedSurface
