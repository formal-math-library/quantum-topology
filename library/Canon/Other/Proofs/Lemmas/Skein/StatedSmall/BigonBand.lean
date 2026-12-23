import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Banded
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.HalfPlane

/-!
# Diagrams of the bigon as systems of arcs in the half plane

The coordinates of a diagram of the bigon whose ends on the right edge lie at positive places are
also coordinates of a diagram of the model triangle. So the systems of arcs in the half plane with
heights describe such diagrams, and families of such systems give isotopies in the bigon.

## Main results

* `Canon.Skein.Bigon.IsCoordBand.isIsotopic_of_family`: families of bands give isotopies.
* `Canon.Skein.StripModel.IsHalfPlaneData.isCoordBand`: systems of crossing arcs with heights give
  bands of the bigon.
* `Canon.Skein.StripModel.IsHalfPlaneData.isIsotopic_of_reflTransGen_bigon`: deforming the arcs with
  fixed ends gives an isotopy in the bigon.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Bigon.IsCoordBand

variable {n m n' m' : ℕ} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}
  {c' : Fin n' ⊕ Fin m' → ℝ → Spot × Spot}

private lemma exists_end_eq (h : IsCoordBand c) (h' : IsCoordBand c')
    (he : (⋃ k, c k '' dom k) ⊆ ⋃ k, c' k '' dom k) (p : Fin m × Bool) :
    ∃ q : Fin m' × Bool,
      (c' (.inr q.1) (endTime q.2)).1 = (c (.inr p.1) (endTime p.2)).1 := by
  obtain ⟨k, hk⟩ := mem_iUnion.1
    (he (mem_iUnion.2 ⟨.inr p.1, mem_image_of_mem _ (endTime_mem_dom p.1 p.2)⟩))
  obtain ⟨t, ht, e⟩ := hk
  obtain ⟨i, b, hj⟩ := h'.isEnd_of_mem (jetAt_mem c' ht)
    (show (c' k t).1.1 = 0 ∨ (c' k t).1.1 = 1 by rw [e]; exact h.ends p.1 p.2)
  exact ⟨(i, b), (show (jetAt c' k t).1 = (jetAt c' (.inr i) (endTime b)).1 by rw [hj]).symm.trans
    (show (c' k t).1 = _ by rw [e])⟩

/-- Bands with the same points and vectors give, with one sign on all ends, isotopic tangles. -/
theorem isIsotopic_of_image_eq (h : IsCoordBand c) (h' : IsCoordBand c') (ε : ℤˣ)
    (he : (⋃ k, c k '' dom k) = ⋃ k, c' k '' dom k) :
    (h.stated fun _ => ε).IsIsotopic (h'.stated fun _ => ε) := by
  refine isIsotopic_of_coord_eq ?_ ?_
  · exact h.coordSupport_tangle.trans (he.trans h'.coordSupport_tangle.symm)
  rw [coordEnds_stated, coordEnds_stated]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := exists_end_eq h h' he.le p
    exact ⟨q, Prod.ext hq rfl⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := exists_end_eq h' h he.ge p
    exact ⟨q, Prod.ext hq rfl⟩

/-- A smooth family of bands between two bands is an isotopy of their stated tangles. -/
theorem isIsotopic_of_family {c' : Fin n ⊕ Fin m → ℝ → Spot × Spot} (h : IsCoordBand c)
    (h' : IsCoordBand c') (F : ℝ → Fin n ⊕ Fin m → ℝ → Spot × Spot)
    (hF : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 k q.2) (univ ×ˢ dom k))
    (hB : ∀ s, IsCoordBand (F s)) (h0 : ∀ k, EqOn (F 0 k) (c k) (dom k))
    (h1 : ∀ k, EqOn (F 1 k) (c' k) (dom k)) (ε : ℤˣ) :
    (h.stated fun _ => ε).IsIsotopic (h'.stated fun _ => ε) := by
  refine .trans _ ((hB 0).stated fun _ => ε) _
    (isIsotopic_of_image_eq h (hB 0) ε (iUnion_congr fun k => ((h0 k).image_eq).symm)) <|
    .trans _ ((hB 1).stated fun _ => ε) _ ?_
      (isIsotopic_of_image_eq (hB 1) h' ε (iUnion_congr fun k => (h1 k).image_eq))
  exact .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i q => frameOf (F q.1 (.inl i) q.2), fun i q => frameOf (F q.1 (.inr i) q.2),
    fun i => contMDiffOn_univ.1 ((contMDiffOn_frameOf_comp (hF (.inl i))
      fun q hq => (hB q.1).mem_slab (.inl i) q.2 hq.2).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩),
    fun i => contMDiffOn_frameOf_comp (hF (.inr i))
      fun q hq => (hB q.1).mem_slab (.inr i) q.2 hq.2,
    fun s => (hB s).isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

end Bigon.IsCoordBand

namespace StripModel

open Bigon (Spot dom IsCoordBand)
open PlaneCurves

variable {n m : ℕ}

/-- A band of the triangle whose ends on the upper level lie at positive places is a band of the
bigon. -/
theorem IsBand.isCoordBand {c : Fin n ⊕ Fin m → ℝ → Spot × Spot} (h : IsBand false c)
    (hpos : ∀ i e, (c (.inr i) (endTime e)).1.1 = 1 → 0 < (c (.inr i) (endTime e)).1.2.1) :
    IsCoordBand c where
  smooth := h.smooth
  periodic := h.periodic
  mem_slab k t ht := (h.mem k t ht).1
  height := h.height
  loop_interior := h.loop_interior
  arc_interior := h.arc_interior
  ends := h.ends
  injective := h.injective
  independent := h.independent
  transverse := h.transverse
  vertical := h.vertical
  ends_ne p q hpq e := h.ends_ne p q hpq ⟨e, fun hx => by
    have h1 : (c (.inr p.1) (endTime p.2)).1.1 = 1 := hx.resolve_right fun h => by simp at h
    exact mul_pos (hpos p.1 p.2 h1) (hpos q.1 q.2 (e ▸ h1))⟩

/-- No end lies on the middle side, so that all ends on the upper level lie at positive places. -/
def IsOuter (u : Fin m → ℝ → ℂ) : Prop :=
  ∀ i e, 0 < (u i (endTime e)).re ∨ (u i (endTime e)).re < -1

namespace IsHalfPlaneData

variable {u : Fin m → ℝ → ℂ} {h : Fin m → ℝ → ℝ}

/-- A system of arcs with heights and without ends on the middle side gives, with any positive
lengths of the vertical vectors, a band of the bigon. -/
theorem isCoordBand (hd : IsHalfPlaneData u h) (hu : IsOuter u) {k : Fin m → ℝ → ℝ}
    (hk : ∀ i, ContDiffOn ℝ ∞ (k i) (Icc 0 1)) (hk0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < k i t) :
    IsCoordBand (halfPlaneBand u h k) := by
  refine (hd.isBand hk hk0).isCoordBand fun i e hx => ?_
  change (fromHalfPlane (u i (endTime e)) (h i (endTime e))).1 = 1 at hx
  obtain ⟨hm, hto⟩ := fromHalfPlane_spec (hd.mem_halfPlaneSet i (endTime_mem e))
    (h i (endTime e))
  have hre := congrArg Complex.re hto
  rw [toHalfPlane_re, hx, mul_one, Real.cos_pi, mul_neg_one] at hre
  refine (mul_pos_iff_of_pos_left Real.pi_pos).1 (Real.one_lt_exp_iff.1 ?_)
  show 1 < Real.exp (Real.pi * (fromHalfPlane (u i (endTime e)) (h i (endTime e))).2.1)
  rcases hu i e with hp | hp <;>
    linarith [Real.exp_pos (Real.pi * (fromHalfPlane (u i (endTime e)) (h i (endTime e))).2.1)]

/-- The tangle of the bigon of a system of arcs with heights, with one sign on all ends. -/
def bigonTangle (hd : IsHalfPlaneData u h) (hu : IsOuter u) (ε : ℤˣ) :
    StatedTangle bigon.punctured :=
  (hd.isCoordBand hu (k := fun _ _ => 1) (fun _ => contDiffOn_const) fun _ _ _ => one_pos).stated
    fun _ => ε

/-- A smooth family of systems with heights gives an isotopy in the bigon. -/
theorem isIsotopic_bigonTangle {u' : Fin m → ℝ → ℂ} {h' : Fin m → ℝ → ℝ}
    (hd : IsHalfPlaneData u h) (hu : IsOuter u) (hd' : IsHalfPlaneData u' h') (hu' : IsOuter u')
    (U : ℝ → Fin m → ℝ → ℂ) (H : ℝ → Fin m → ℝ → ℝ)
    (hU : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => U q.1 i q.2) (univ ×ˢ Icc 0 1))
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => H q.1 i q.2) (univ ×ˢ Icc 0 1))
    (hs : ∀ s, IsHalfPlaneData (U s) (H s)) (ho : ∀ s, IsOuter (U s))
    (hU0 : ∀ i, EqOn (U 0 i) (u i) (Icc 0 1)) (hU1 : ∀ i, EqOn (U 1 i) (u' i) (Icc 0 1))
    (hH0 : ∀ i, EqOn (H 0 i) (h i) (Icc 0 1)) (hH1 : ∀ i, EqOn (H 1 i) (h' i) (Icc 0 1))
    (ε : ℤˣ) : (hd.bigonTangle hu ε).IsIsotopic (hd'.bigonTangle hu' ε) := by
  refine IsCoordBand.isIsotopic_of_family _ _ (fun s => halfPlaneBand (U s) (H s) fun _ _ => 1)
    (fun k => ?_) (fun s => (hs s).isCoordBand (ho s) (fun _ => contDiffOn_const)
      fun _ _ _ => one_pos) (fun k => ?_) (fun k => ?_) ε
  · rcases k with i | i
    · exact i.elim0
    exact (contDiffOn_fromHalfPlane.comp ((hU i).prodMk (hH i))
      fun q hq => ⟨(hs q.1).mem_halfPlaneSet i hq.2, mem_univ _⟩).prodMk contDiffOn_const
  · rcases k with i | i
    · exact i.elim0
    exact fun t ht => by simp [halfPlaneBand, hU0 i ht, hH0 i ht]
  · rcases k with i | i
    · exact i.elim0
    exact fun t ht => by simp [halfPlaneBand, hU1 i ht, hH1 i ht]

/-- Deforming the arcs with fixed ends gives an isotopy in the bigon. -/
theorem isIsotopic_of_reflTransGen_bigon {v : Fin m → ℝ → ℂ} (hd : IsHalfPlaneData u h)
    (hu : IsOuter u) (huv : Relation.ReflTransGen ArcFamily u v) (ε : ℤˣ) :
    ∃ (hv : IsHalfPlaneData v h) (ho : IsOuter v),
      (hd.bigonTangle hu ε).IsIsotopic (hv.bigonTangle ho ε) := by
  induction huv with
  | refl => exact ⟨hd, hu, Relation.EqvGen.refl _⟩
  | @tail w v _ hwv ih =>
    obtain ⟨hw, hwo, hiso⟩ := ih
    obtain ⟨F, hF, hsys, hends, h0, h1⟩ := hwv
    have he : ∀ s i (e : Bool), F s i (endTime e) = w i (endTime e) := fun s i e => by
      cases e
      exacts [(hends s i).1, (hends s i).2]
    have hdata : ∀ s, IsHalfPlaneData (F s) h := fun s =>
      ⟨hsys s, fun i e => by rw [he]; exact hw.end_ne i e, hw.smooth, hw.mem,
        fun p q hpq e => hw.height_ne p q hpq (by rwa [he, he] at e)⟩
    have hout : ∀ s, IsOuter (F s) := fun s i e => by rw [he]; exact hwo i e
    obtain rfl := h1
    exact ⟨hdata 1, hout 1, hiso.trans _ _ _ (isIsotopic_bigonTangle hw hwo (hdata 1) (hout 1)
      F (fun _ => h) hF (fun i => (hw.smooth i).comp contDiff_snd.contDiffOn fun q hq => hq.2)
      hdata hout h0 (fun _ => eqOn_refl _ _) (fun _ => eqOn_refl _ _) (fun _ => eqOn_refl _ _) ε)⟩

end IsHalfPlaneData

end StripModel

end Canon.Skein

end
