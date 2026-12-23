/-
Bands of the thickened closed disc, read in the coordinates of the plane.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.DiscArc.PlanarBand
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Surface.IdealTriangulation.Witnesses.Disc

/-!
# Bands of the thickened disc in plane coordinates

A band with two ends in the thickened closed disc `ClosedBall 2 × ℝ` is given by a map `g` of the
rectangle `[0, 1] × [-1, 1]` to the plane, with values in the closed unit disc, and a height
function `z`.  This file translates between the two descriptions, so that isotopies of such bands
can be built from formulas in the plane.

## Main definitions and statements

* `Skein.DiscArc.discBand g z`: the band of the thickened disc with coordinates `g` and height
  `z`.
* `Skein.DiscArc.isTangleParam_discBand`: a planar band of the open unit disc is a boundary tangle
  with one rectangle.
* `Skein.DiscArc.class_eq_of_isPlanarPath`: the two ends of a planar path are isotopic tangles.
* `Skein.DiscArc.isPlanarBand_of_isTangleParam`: conversely a boundary tangle of the disc with one
  rectangle is a planar band.
* `Skein.DiscArc.bandClass X ε₁ ε₂ g z`: the isotopy class of the band with coordinates `g` and
  height `z`, so that chains of planar paths compose by transitivity of equality.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Skein.DiscArc

/-- The point of the closed disc under a vector of the plane of norm at most one; the centre for
the other vectors. -/
def discPt (v : EuclideanSpace ℝ (Fin 2)) : ClosedBall 2 :=
  if h : ‖v‖ ≤ 1 then ClosedBall.mk v h else ClosedBall.mk 0 (by simp)

/-- The vector under the point `discPt v`, when `v` lies in the closed disc. -/
theorem discPt_val {v : EuclideanSpace ℝ (Fin 2)} (h : ‖v‖ ≤ 1) : (discPt v).val = v := by
  rw [discPt, dif_pos h, ClosedBall.val_mk]

/-- Every point of the closed disc is the point under its vector. -/
theorem discPt_val_self (x : ClosedBall 2) : discPt x.val = x :=
  ClosedBall.ext (discPt_val x.norm_val_le)

/-- The band of the thickened closed disc with coordinates `g` in the plane and height `z`. -/
def discBand (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ClosedBall 2 × ℝ :=
  (discPt (g p), z p)

variable {P Q : EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

/-- A planar band of the open unit disc stays in the closed unit disc. -/
theorem IsPlanarBand.norm_le (h : IsPlanarBand (Metric.ball 0 1) P Q g z) (hP : ‖P‖ = 1)
    (hQ : ‖Q‖ = 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) : ‖g p‖ ≤ 1 := by
  rcases hp.1.1.eq_or_lt with h0 | h0
  · have e : p = (0, p.2) := Prod.ext h0.symm rfl
    rw [e, h.start p.2 hp.2, hP]
  rcases hp.1.2.eq_or_lt with h1 | h1
  · have e : p = (1, p.2) := Prod.ext h1 rfl
    rw [e, h.finish p.2 hp.2, hQ]
  · have := h.mem p hp h0 h1
    rw [mem_ball_zero_iff] at this
    exact this.le

/-- A planar band of the open unit disc meets the unit circle exactly along its two ends. -/
theorem IsPlanarBand.norm_eq_one_iff (h : IsPlanarBand (Metric.ball 0 1) P Q g z) (hP : ‖P‖ = 1)
    (hQ : ‖Q‖ = 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) : ‖g p‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
  constructor
  · intro hn
    by_contra hne
    rw [not_or] at hne
    have := h.mem p hp (lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)) (lt_of_le_of_ne hp.1.2 hne.2)
    rw [mem_ball_zero_iff] at this
    exact this.ne hn
  · rintro (h0 | h1)
    · have e : p = (0, p.2) := Prod.ext h0 rfl
      rw [e, h.start p.2 hp.2, hP]
    · have e : p = (1, p.2) := Prod.ext h1 rfl
      rw [e, h.finish p.2 hp.2, hQ]

/-- The derivative within the rectangle of the plane coordinates of a smooth map into the
thickened disc is the image of its manifold derivative under the differential of the inclusion of
the disc into the plane. -/
theorem fderivWithin_val_fst {a : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => (a q).1.val) bandRect p v =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (a p).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v).1 := by
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (a p).1 :=
    (ClosedBall.contMDiff_val (a p).1).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (Prod.fst : ClosedBall 2 × ℝ → ClosedBall 2) (a p) := mdifferentiableAt_fst
  have hcomp : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) ∘ Prod.fst) (a p) :=
    hval.comp (a p) hfst
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p :=
    (ha p hp).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin p hcomp hda (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (fun q => (a q).1.val) bandRect p v = _ :=
    DFunLike.congr_fun h1 v
  rw [h2, mfderiv_comp (a p) hval hfst, mfderiv_fst]
  rfl

/-- The derivative within the rectangle of the height of a smooth map into the thickened disc is
the second component of its manifold derivative. -/
theorem fderivWithin_snd {a : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => (a q).2) bandRect p v =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v).2 := by
  have hsnd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : ClosedBall 2 × ℝ → ℝ) (a p) := mdifferentiableAt_snd
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p :=
    (ha p hp).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin p hsnd hda (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (fun q => (a q).2) bandRect p v = _ := DFunLike.congr_fun h1 v
  rw [h2, mfderiv_snd]
  rfl

/-- On the rectangle, the plane coordinates of the band of a planar band of the open unit disc
are the given ones. -/
theorem IsPlanarBand.discBand_fst_val (h : IsPlanarBand (Metric.ball 0 1) P Q g z)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (discBand g z p).1.val = g p :=
  discPt_val (h.norm_le hP hQ hp)

/-- The band of a planar band of the open unit disc is smooth on the rectangle. -/
theorem IsPlanarBand.contMDiffOn_discBand (h : IsPlanarBand (Metric.ball 0 1) P Q g z)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (discBand g z) bandRect := by
  refine ContMDiffOn.prodMk (ClosedBall.contMDiffOn_of_val (m := ⊤) ?_)
    h.contDiffOn_snd.contMDiffOn
  exact h.contDiffOn_fst.contMDiffOn.congr fun p hp => h.discBand_fst_val hP hQ hp

/-- **A planar band of the open unit disc is a boundary tangle.**  If its two end points lie in
the end locus `X` and, when they lie in one connected component of `X`, no height of the first
end is a height of the second, then the band of the thickened disc with the same coordinates is
a boundary tangle with one rectangle. -/
theorem isTangleParam_discBand {X : Set (ClosedBall 2)}
    (h : IsPlanarBand (Metric.ball 0 1) P Q g z) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    (hPX : discPt P ∈ X) (hQX : discPt Q ∈ X)
    (hord : connectedComponentIn X (discPt P) = connectedComponentIn X (discPt Q) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) :
    IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => discBand g z) := by
  have hsm := h.contMDiffOn_discBand hP hQ
  have hfst : ∀ p ∈ bandRect, (discBand g z p).1.val = g p := fun p hp =>
    h.discBand_fst_val hP hQ hp
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hstart : ∀ s ∈ Icc (-1 : ℝ) 1, discBand g z (0, s) = (discPt P, z (0, s)) := fun s hs => by
    rw [discBand, h.start s hs]
  have hfinish : ∀ s ∈ Icc (-1 : ℝ) 1, discBand g z (1, s) = (discPt Q, z (1, s)) :=
    fun s hs => by rw [discBand, h.finish s hs]
  have hbd : ∀ p ∈ bandRect, (discBand g z p ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (ClosedBall 2 × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    rw [ModelWithCorners.boundary_of_boundaryless_right, ← h.norm_eq_one_iff hP hQ hp,
      ← hfst p hp, ClosedBall.boundary_eq]
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, mem_univ _⟩⟩
  have hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => discBand g z) := by
    refine HalfPlaneBand.isBandSystem_single hsm (fun p hp v w hvw => ?_) (fun p hp q hq e => ?_)
      hbd
    · have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (discBand g z) bandRect p
          (v - w) = 0 := by
        rw [map_sub, hvw, sub_self]
      have h1 := fderivWithin_val_fst hsm hp (v - w)
      have h2 := fderivWithin_snd hsm hp (v - w)
      rw [hv] at h1 h2
      have e1 : fderivWithin ℝ g bandRect p (v - w) = 0 := by
        rw [← fderivWithin_congr (fun q hq => hfst q hq) (hfst p hp), h1]
        exact map_zero _
      have e2 : fderivWithin ℝ z bandRect p (v - w) = 0 := h2
      exact sub_eq_zero.1 (h.immersion p hp _ e1 e2)
    · refine h.injOn p hp q hq ?_ (congrArg Prod.snd e)
      rw [← hfst p hp, ← hfst q hq, e]
  refine ⟨hsys, ?_, ?_, ?_⟩
  · rintro j t (rfl | rfl) s hs
    · change (discBand g z (0, s)).1 ∈ X ∧ (discBand g z (0, s)).1 = (discBand g z (0, 0)).1
      rw [hstart s hs, hstart 0 hzero]
      exact ⟨hPX, rfl⟩
    · change (discBand g z (1, s)).1 ∈ X ∧ (discBand g z (1, s)).1 = (discBand g z (1, 0)).1
      rw [hfinish s hs, hfinish 0 hzero]
      exact ⟨hQX, rfl⟩
  · rintro j t (rfl | rfl)
    · exact h.strictMonoOn_start
    · exact h.strictMonoOn_finish
  · intro x hx y hy hxb hyb hcomp hxy
    rw [HalfPlaneBand.bandSystemSet_single] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    have hp' := (hbd p hp).1 hxb
    have hq' := (hbd q hq).1 hyb
    have ep : p = (p.1, p.2) := rfl
    have eq : q = (q.1, q.2) := rfl
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
    · rw [ep, eq, hp', hq'] at hxy ⊢
      rw [hstart _ hp.2, hstart _ hq.2] at hxy ⊢
      have := h.strictMonoOn_start.injOn hp.2 hq.2 hxy
      rw [this]
    · rw [ep, eq, hp', hq'] at hxy hcomp
      rw [hstart _ hp.2, hfinish _ hq.2] at hxy hcomp
      exact absurd hxy (hord hcomp _ hp.2 _ hq.2)
    · rw [ep, eq, hp', hq'] at hxy hcomp
      rw [hfinish _ hp.2, hstart _ hq.2] at hxy hcomp
      exact absurd hxy.symm (hord hcomp.symm _ hq.2 _ hp.2)
    · rw [ep, eq, hp', hq'] at hxy ⊢
      rw [hfinish _ hp.2, hfinish _ hq.2] at hxy ⊢
      have := h.strictMonoOn_finish.injOn hp.2 hq.2 hxy
      rw [this]

/-- **The two ends of a planar path are isotopic tangles.**  For a planar path of bands of the
open unit disc whose end points lie in the end locus `X`, the heights of the two ends staying
different when the end points lie in one connected component of `X`, the bands of the thickened
disc at the parameters `0` and `1` have the same isotopy class. -/
theorem class_eq_of_isPlanarPath {X : Set (ClosedBall 2)} {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    (h : IsPlanarPath (Metric.ball 0 1) P Q
      (connectedComponentIn X (discPt P) = connectedComponentIn X (discPt Q)) G Z)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPX : discPt P ∈ X) (hQX : discPt Q ∈ X)
    (h0 : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => discBand (G 0) (Z 0)))
    (h1 : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => discBand (G 1) (Z 1))) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle h0 ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) X L) =
      Quot.mk _ (arcTangle h1 ε₁ ε₂) := by
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => discBand (G (Real.smoothTransition u)) (Z (Real.smoothTransition u)),
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => ?_, ?_, ?_⟩
  · have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((univ : Set ℝ) ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun p hp => ⟨hρ p.1, hp.2⟩
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => G (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := h.contDiffOn_fst.comp hsm.contDiffOn hmap
    have hZ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Z (Real.smoothTransition p.1) p.2)
        ((univ : Set ℝ) ×ˢ bandRect) := h.contDiffOn_snd.comp hsm.contDiffOn hmap
    refine ContMDiffOn.prodMk (ClosedBall.contMDiffOn_of_val (m := ⊤) ?_) hZ.contMDiffOn
    exact hG.contMDiffOn.congr fun p hp =>
      (h.band _ (hρ p.1)).discBand_fst_val hP hQ hp.2
  · exact isTangleParam_discBand (h.band _ (hρ u)) hP hQ hPX hQX
      fun hc => h.ends hc _ (hρ u)
  · beta_reduce
    rw [Real.smoothTransition.zero]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one]
    rfl

/-- **A boundary tangle of the disc with one rectangle is a planar band.**  Its plane
coordinates and its height form a planar band of the open unit disc, between the points under
its two ends. -/
theorem isPlanarBand_of_isTangleParam {X : Set (ClosedBall 2)} {a : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    IsPlanarBand (Metric.ball 0 1) (a (0, 0)).1.val (a (1, 0)).1.val (fun p => (a p).1.val)
      (fun p => (a p).2) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect := ha.1.2.1 0
  refine ⟨?_, ?_, fun p hp q hq e1 e2 => ?_, fun p hp v h1 h2 => ?_, fun p hp h0 h1 => ?_,
    fun s hs => ?_, fun s hs => ?_, ha.2.2.1 0 0 (by simp), ha.2.2.1 0 1 (by simp)⟩
  · exact contMDiffOn_iff_contDiffOn.1
      (ClosedBall.contMDiff_val.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hsm))
  · exact contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hsm)
  · exact (ha.1.2.2.2.1 0 0 p hp q hq (Prod.ext (ClosedBall.ext e1) e2)).2
  · rw [fderivWithin_val_fst hsm hp] at h1
    rw [fderivWithin_snd hsm hp] at h2
    have h1' := ClosedBall.injective_mfderiv_val (a p).1 (h1.trans (map_zero _).symm)
    have hw : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p v = 0 :=
      Prod.ext h1' h2
    exact ha.1.2.2.1 0 p hp (hw.trans (map_zero _).symm)
  · have hb := ha.1.2.2.2.2.1 0 p hp
    rw [ModelWithCorners.boundary_of_boundaryless_right, ClosedBall.boundary_eq] at hb
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (a p).1.norm_val_le fun hn => ?_
    rcases hb.1 ⟨hn, mem_univ _⟩ with h | h
    · exact h0.ne' h
    · exact h1.ne h
  · exact congrArg ClosedBall.val (ha.2.1 0 0 (by simp) s hs).2
  · exact congrArg ClosedBall.val (ha.2.1 0 1 (by simp) s hs).2

/-- The band of the thickened disc with the coordinates and the height of a map into the
thickened disc is that map. -/
theorem discBand_val (a : ℝ × ℝ → ClosedBall 2 × ℝ) :
    discBand (fun p => (a p).1.val) (fun p => (a p).2) = a :=
  funext fun _ => Prod.ext (discPt_val_self _) rfl

/-- The two ends of a boundary tangle of the disc with one rectangle lie over points of the unit
circle. -/
theorem norm_val_end_of_isTangleParam {X : Set (ClosedBall 2)} {a : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    ‖(a (0, 0)).1.val‖ = 1 ∧ ‖(a (1, 0)).1.val‖ = 1 := by
  have h0 := (ha.1.2.2.2.2.1 0 (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩).2
    (Or.inl rfl)
  have h1 := (ha.1.2.2.2.2.1 0 (1, 0) ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩).2
    (Or.inr rfl)
  rw [ModelWithCorners.boundary_of_boundaryless_right, ClosedBall.boundary_eq] at h0 h1
  exact ⟨h0.1, h1.1⟩

/-! ### The class of a band -/

/-- The stated tangle with one rectangle depends on its parametrisation only through the values
on the rectangle. -/
theorem arcTangle_congr {X : Set (ClosedBall 2)} {L : Type*} {a a' : ℝ × ℝ → ClosedBall 2 × ℝ}
    (h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (h' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (haa' : EqOn a a' bandRect) (ε₁ ε₂ : L) : arcTangle h ε₁ ε₂ = arcTangle h' ε₁ ε₂ := by
  have hs : ∀ s ∈ Icc (-1 : ℝ) 1, a (0, s) = a' (0, s) ∧ a (1, s) = a' (1, s) := fun s hs =>
    ⟨haa' ⟨⟨le_rfl, zero_le_one⟩, hs⟩, haa' ⟨⟨zero_le_one, le_rfl⟩, hs⟩⟩
  refine Subtype.ext (Prod.ext ?_ (funext fun l => Set.ext fun p => ?_))
  · exact (arcTangle_bands h ε₁ ε₂).trans
      ((image_congr haa').trans (arcTangle_bands h' ε₁ ε₂).symm)
  · rw [mem_arcTangle_ends, mem_arcTangle_ends]
    constructor
    · rintro ⟨s, hs', e⟩
      exact ⟨s, hs', by rwa [← (hs s hs').1, ← (hs s hs').2]⟩
    · rintro ⟨s, hs', e⟩
      exact ⟨s, hs', by rwa [(hs s hs').1, (hs s hs').2]⟩

open Classical in
/-- The isotopy class of the band of the thickened disc with plane coordinates `g` and height
`z`, its two ends labelled `ε₁` and `ε₂`, when this band is a boundary tangle; `none` when it is
not. -/
def bandClass (X : Set (ClosedBall 2)) {L : Type*} (ε₁ ε₂ : L)
    (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) :
    Option (StatedTangle.Class (𝓡∂ 2) X L) :=
  if h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => discBand g z) then
    some (Quot.mk _ (arcTangle h ε₁ ε₂)) else none

/-- The class of the band with the coordinates and the height of a boundary tangle with one
rectangle is the class of that tangle. -/
theorem bandClass_of_isTangleParam {X : Set (ClosedBall 2)} {L : Type*}
    {a : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε₁ ε₂ : L) :
    bandClass X ε₁ ε₂ (fun p => (a p).1.val) (fun p => (a p).2) =
      some (Quot.mk _ (arcTangle ha ε₁ ε₂)) := by
  have key : ∀ (b : ℝ × ℝ → ClosedBall 2 × ℝ) (e : b = a)
      (hb : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b)),
      arcTangle hb ε₁ ε₂ = arcTangle ha ε₁ ε₂ := by
    rintro b rfl hb
    rfl
  have h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => discBand (fun p => (a p).1.val) (fun p => (a p).2)) := by
    rw [discBand_val]
    exact ha
  rw [bandClass, dif_pos h]
  exact congrArg some (congrArg (Quot.mk _) (key _ (discBand_val a) h))

/-- The class of a band depends on its coordinates and its height only through their values on
the rectangle. -/
theorem bandClass_congr {X : Set (ClosedBall 2)} {L : Type*} (ε₁ ε₂ : L)
    {g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : ℝ × ℝ → ℝ} (hg : EqOn g g' bandRect)
    (hz : EqOn z z' bandRect) : bandClass X ε₁ ε₂ g z = bandClass X ε₁ ε₂ g' z' := by
  have hb : EqOn (discBand g z) (discBand g' z') bandRect := fun p hp => by
    rw [discBand, discBand, hg hp, hz hp]
  by_cases h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => discBand g z)
  · have h' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => discBand g' z') := h.congr_arcs fun _ p hp => (hb hp).symm
    rw [bandClass, dif_pos h, bandClass, dif_pos h', arcTangle_congr h h' hb]
  · have h' : ¬ IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => discBand g' z') := fun h' => h (h'.congr_arcs fun _ p hp => hb hp)
    rw [bandClass, dif_neg h, bandClass, dif_neg h']

/-- **The two ends of a planar path have the same class.** -/
theorem bandClass_eq_of_isPlanarPath {X : Set (ClosedBall 2)} {L : Type*}
    {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ}
    (h : IsPlanarPath (Metric.ball 0 1) P Q
      (connectedComponentIn X (discPt P) = connectedComponentIn X (discPt Q)) G Z)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPX : discPt P ∈ X) (hQX : discPt Q ∈ X) (ε₁ ε₂ : L) :
    bandClass X ε₁ ε₂ (G 0) (Z 0) = bandClass X ε₁ ε₂ (G 1) (Z 1) := by
  have h0 := isTangleParam_discBand (h.band 0 ⟨le_rfl, zero_le_one⟩) hP hQ hPX hQX
    fun hc => h.ends hc 0 ⟨le_rfl, zero_le_one⟩
  have h1 := isTangleParam_discBand (h.band 1 ⟨zero_le_one, le_rfl⟩) hP hQ hPX hQX
    fun hc => h.ends hc 1 ⟨zero_le_one, le_rfl⟩
  rw [bandClass, dif_pos h0, bandClass, dif_pos h1,
    class_eq_of_isPlanarPath h hP hQ hPX hQX h0 h1]

end Skein.DiscArc
