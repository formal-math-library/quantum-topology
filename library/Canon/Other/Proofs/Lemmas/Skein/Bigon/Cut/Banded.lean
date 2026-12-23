import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Motion
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Banded tangles of the bigon

A stated tangle of the bigon is described up to isotopy by the coordinates of its framed points and
of its signed ends. It is banded if within a band around height `0` along the strip it consists of
finitely many vertical segments and its ends on the left edge are higher below the band than above.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

/-- The coordinates of the framed points of a tangle. -/
def coordSupport (T : Tangle bigon.punctured) : Set (Spot × Spot) := frameCoord '' T.support

/-- The coordinates of the signed ends of a stated tangle. -/
def coordEnds (T : StatedTangle bigon.punctured) : Set (Spot × ℤˣ) :=
  Prod.map spotOf id '' T.statedEnds

lemma coordEnds_eq (T : StatedTangle bigon.punctured) :
    coordEnds T = range fun p : T.End => ((frameCoord (T.endPoint p)).1, T.state p) := by
  rw [coordEnds, StatedTangle.statedEnds, ← range_comp]
  rfl

lemma coordSupport_eq (T : Tangle bigon.punctured) :
    coordSupport T = ⋃ k, tangleCoord T k '' dom k := by
  rw [iUnion_sum]
  simp only [coordSupport, Tangle.support, image_union, image_iUnion, ← range_comp, image_image,
    tangleCoord, dom, Sum.elim_inl, Sum.elim_inr, image_univ]
  rfl

lemma mem_slab_of_mem_coordSupport {T : Tangle bigon.punctured} {c : Spot × Spot}
    (hc : c ∈ coordSupport T) : c.1 ∈ slab := by
  obtain ⟨f, -, rfl⟩ := hc
  exact frameCoord_mem_slab f

/-- The framed points and signed ends in coordinates determine a stated tangle up to isotopy. -/
theorem isIsotopic_of_coord_eq {α β : StatedTangle bigon.punctured}
    (hS : coordSupport α.toTangle = coordSupport β.toTangle) (hE : coordEnds α = coordEnds β) :
    α.IsIsotopic β := by
  refine StatedTangle.isIsotopic_of_support_eq (frameCoord_injective.image_injective hS)
    fun p q e => ?_
  obtain ⟨q', hq'⟩ : ((frameCoord (α.endPoint p)).1, α.state p) ∈
      range fun r : β.End => ((frameCoord (β.endPoint r)).1, β.state r) := by
    rw [← coordEnds_eq, ← hE, coordEnds_eq]
    exact mem_range_self p
  simp only [Prod.mk.injEq, frameCoord_fst] at hq'
  obtain rfl := β.endPoint_injective ((spotOf_injective hq'.1).trans e)
  exact hq'.2

lemma mem_coordSupport_of_mem_jetSet {T : Tangle bigon.punctured} {j : Spot × Spot × Spot}
    (hj : j ∈ jetSet (tangleCoord T)) : (j.1, j.2.2) ∈ coordSupport T := by
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hj
  rw [coordSupport_eq]
  exact mem_iUnion.2 ⟨k, t, ht, rfl⟩

namespace IsCoordBand

variable {n m : ℕ} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

lemma coordSupport_tangle (h : IsCoordBand c) : coordSupport h.tangle = ⋃ k, c k '' dom k :=
  h.frameCoord_image_support

lemma coordEnds_stated (h : IsCoordBand c) (σ : Fin m × Bool → ℤˣ) :
    coordEnds (h.stated σ) = range fun p => ((c (.inr p.1) (endTime p.2)).1, σ p) := by
  refine (coordEnds_eq _).trans (congrArg range (funext fun p => ?_))
  have e := frameCoord_frameOf (c := c (.inr p.1) (endTime p.2))
    (h.mem_slab (.inr p.1) _ (endTime_mem p.2))
  refine Prod.ext ?_ rfl
  show (frameCoord (frameOf (c (.inr p.1) (endTime p.2)))).1 = _
  rw [e]

end IsCoordBand

namespace Motion

/-- The map on framed points at the end of a motion. -/
def final (M : Motion) (c : Spot × Spot) : Spot × Spot := (M.pos 1 c.1, M.vec 1 c)

/-- The tangle at the end of an admissible motion, with the numbering of the components kept. -/
def moved (M : Motion) (T : Tangle bigon.punctured)
    (hM : M.IsAdmissible (jetSet (tangleCoord T))) : Tangle bigon.punctured :=
  (hM.isCoordBand (isCoordBand_tangleCoord T) (right_mem_Icc.2 zero_le_one)).tangle

variable (M : Motion)

lemma coordSupport_moved (T : Tangle bigon.punctured)
    (hM : M.IsAdmissible (jetSet (tangleCoord T))) :
    coordSupport (M.moved T hM) = M.final '' coordSupport T := by
  refine (IsCoordBand.coordSupport_tangle _).trans ?_
  rw [coordSupport_eq, image_iUnion]
  simp only [image_image]
  rfl

lemma spotOf_endPoint_moved (T : Tangle bigon.punctured)
    (hM : M.IsAdmissible (jetSet (tangleCoord T))) (p : T.End) :
    spotOf ((M.moved T hM).endPoint p).proj = M.pos 1 (spotOf (T.endPoint p).proj) :=
  congrArg Prod.fst (frameCoord_frameOf
    ((hM.isCoordBand (isCoordBand_tangleCoord T) (right_mem_Icc.2 zero_le_one)).mem_slab
      (.inr p.1) _ (endTime_mem p.2)))

/-- An admissible motion carries a stated tangle to an isotopic one. -/
theorem isIsotopic_moved (T : StatedTangle bigon.punctured)
    (hM : M.IsAdmissible (jetSet (tangleCoord T.toTangle))) :
    T.IsIsotopic ⟨M.moved T.toTangle hM, T.state⟩ := by
  have h := isCoordBand_tangleCoord T.toTangle
  exact .trans _ _ _ (isIsotopic_of_coord_eq (β := h.stated T.state)
    ((coordSupport_eq _).trans h.coordSupport_tangle.symm)
    ((coordEnds_eq _).trans (h.coordEnds_stated _).symm)) (hM.isIsotopic h T.state)

/-- An admissible motion carries a stated tangle to an isotopic one, moving framed points and
signed ends. -/
theorem exists_isIsotopic (T : StatedTangle bigon.punctured)
    (hM : M.IsAdmissible (jetSet (tangleCoord T.toTangle))) :
    ∃ T' : StatedTangle bigon.punctured, T.IsIsotopic T' ∧
      coordSupport T'.toTangle = M.final '' coordSupport T.toTangle ∧
      coordEnds T' = Prod.map (M.pos 1) id '' coordEnds T := by
  refine ⟨_, M.isIsotopic_moved T hM, M.coordSupport_moved _ hM, ?_⟩
  rw [coordEnds_eq, coordEnds_eq, ← range_comp]
  exact congrArg range (funext fun p =>
    Prod.ext (M.spotOf_endPoint_moved T.toTangle hM p) rfl)

/-- The motion by a family of maps of coordinates and their differentials. -/
def ofPos (pos : ℝ → Spot → Spot) (hp : ContDiff ℝ ∞ fun q : ℝ × Spot => pos q.1 q.2)
    (h0 : ∀ p, pos 0 p = p) : Motion where
  pos := pos
  vec s q := fderiv ℝ (pos s) q.1 q.2
  pos_smooth := hp
  vec_smooth := by
    have h : ContDiff ℝ ∞ fun q : ℝ × Spot × Spot => fderiv ℝ (pos q.1) q.2.1 :=
      ContDiff.fderiv (f := fun (q : ℝ × Spot × Spot) p => pos q.1 p) (n := ∞)
        (hp.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
        (contDiff_fst.comp contDiff_snd) (by simp)
    exact h.clm_apply (contDiff_snd.comp contDiff_snd)
  pos_zero := h0
  vec_zero q := by
    rw [show pos 0 = id from funext h0, fderiv_id]
    rfl

variable {pos : ℝ → Spot → Spot} {hp : ContDiff ℝ ∞ fun q : ℝ × Spot => pos q.1 q.2}
  {h0 : ∀ p, pos 0 p = p} {n m : ℕ} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

/-- A motion by injective immersions that keep the two edges, the interior, the heights and their
order at the ends is admissible. -/
theorem isAdmissible_ofPos (h : IsCoordBand c)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (pos s) (Prod.fst '' jetSet c))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ jetSet c, Function.Injective (fderiv ℝ (pos s) j.1))
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Spot, p.1 = 0 ∨ p.1 = 1 → (pos s p).1 = p.1 ∧
      (∀ v, (fderiv ℝ (pos s) p v).1 = 0 → v.1 = 0) ∧
      ∀ a > (0 : ℝ), ∃ a' > (0 : ℝ), fderiv ℝ (pos s) p (0, 0, a) = (0, 0, a'))
    (hinner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ jetSet c, j.1.1 ∈ Ioo (0 : ℝ) 1 →
      (pos s j.1).1 ∈ Ioo (0 : ℝ) 1)
    (hheight : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ jetSet c, (pos s j.1).2.2 ∈ Ioo (0 : ℝ) 1)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ jetSet c, ∀ j' ∈ jetSet c, (j.1.1 = 0 ∨ j.1.1 = 1) →
      j.1.1 = j'.1.1 → j.1.2.2 ≠ j'.1.2.2 → (pos s j.1).2.2 ≠ (pos s j'.1).2.2) :
    (ofPos pos hp h0).IsAdmissible (jetSet c) where
  injOn := hinj
  height := hheight
  left s hs j _ hx := (hedge s hs j.1 (.inl hx)).1.trans hx
  right s hs j _ hx := (hedge s hs j.1 (.inr hx)).1.trans hx
  inner := hinner
  independent s hs j hj := by
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hj
    refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1
      (h.independent k t ht) a b (hder s hs _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩) ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact e
  transverse s hs j hj hx := by
    obtain ⟨i, b, rfl⟩ := h.isEnd_of_mem hj hx
    exact fun e => h.transverse i b ((hedge s hs _ hx).2.1 _ e)
  vertical s hs j hj hx := by
    obtain ⟨i, b, rfl⟩ := h.isEnd_of_mem hj hx
    obtain ⟨a, ha, e⟩ := h.vertical i b
    obtain ⟨a', ha', e'⟩ := (hedge s hs _ hx).2.2 a ha
    exact ⟨a', ha', (congrArg _ e).trans e'⟩
  ends_ne s hs j hj j' hj' hx he hne := by
    obtain ⟨i, b, rfl⟩ := h.isEnd_of_mem hj hx
    obtain ⟨i', b', rfl⟩ := h.isEnd_of_mem hj' (by rwa [← he])
    refine hends s hs _ hj _ hj' hx he (h.ends_ne (i, b) (i', b') (fun e => ?_) he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hne rfl

end Motion

/-- A stated tangle is banded over the abscissae `b` with half width `h` and height gap `r`: in the
band it is exactly the vertical segments over `b` at height `1/2`, below it there are ends only on
the left edge, of height at least `1/2 + r`, and above it those on the left edge have height at
most `1/2 - r`. -/
structure IsBanded (T : StatedTangle bigon.punctured) {n : ℕ} (b : Fin n → ℝ) (h r : ℝ) : Prop where
  width_pos : 0 < h
  gap : r ∈ Ioc (0 : ℝ) (1 / 2)
  strictMono : StrictMono b
  mem : ∀ i, b i ∈ Ioo (0 : ℝ) 1
  band : ∀ c ∈ coordSupport T.toTangle, |c.1.2.1| < h →
    ∃ i, c = ((b i, c.1.2.1, 1 / 2), (0, 0, 1))
  full : ∀ i y, |y| < h → ((b i, y, 1 / 2), (0, 0, 1)) ∈ coordSupport T.toTangle
  lower : ∀ e ∈ coordEnds T, e.1.2.1 < 0 → e.1.1 = 0 ∧ 1 / 2 + r ≤ e.1.2.2
  upper : ∀ e ∈ coordEnds T, 0 < e.1.2.1 → e.1.1 = 0 → e.1.2.2 ≤ 1 / 2 - r

/-- A part of a stated tangle in coordinates: framed points and signed ends. -/
abbrev Part : Type := Set (Spot × Spot) × Set (Spot × ℤˣ)

/-- The part of a stated tangle below a band. -/
def lowerPart (T : StatedTangle bigon.punctured) (h : ℝ) : Part :=
  ({c ∈ coordSupport T.toTangle | c.1.2.1 ≤ -h}, {e ∈ coordEnds T | e.1.2.1 < 0})

/-- The part of a stated tangle above a band. -/
def upperPart (T : StatedTangle bigon.punctured) (h : ℝ) : Part :=
  ({c ∈ coordSupport T.toTangle | h ≤ c.1.2.1}, {e ∈ coordEnds T | 0 < e.1.2.1})

/-- In the band a tangle runs along the segments. -/
lemma IsBanded.eq_of_mem_jetSet {T : StatedTangle bigon.punctured} {n : ℕ} {b : Fin n → ℝ} {h r : ℝ}
    (hT : IsBanded T b h r) {j : Spot × Spot × Spot} (hj : j ∈ jetSet (tangleCoord T.toTangle))
    (hy : |j.1.2.1| < h) :
    ∃ i, ∃ a : ℝ, a ≠ 0 ∧ j = ((b i, j.1.2.1, 1 / 2), (0, a, 0), (0, 0, 1)) := by
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hj
  set c := tangleCoord T.toTangle
  have hc := isCoordBand_tangleCoord T.toTangle
  have hb : ∀ u ∈ dom k, |(c k u).1.2.1| < h →
      ∃ i, c k u = ((b i, (c k u).1.2.1, 1 / 2), (0, 0, 1)) := fun u hu =>
    hT.band _ (by rw [coordSupport_eq]; exact mem_iUnion.2 ⟨k, u, hu, rfl⟩)
  obtain ⟨i, hi⟩ := hb t ht hy
  have hd := hc.hasDerivWithinAt_pos k ht
  set v := derivWithin (fun u => (c k u).1) (dom k) t
  have hcont : ContinuousWithinAt (fun u => (c k u).1) (dom k) t := hd.continuousWithinAt
  have hev : ∀ᶠ u in 𝓝[dom k] t, (c k u).1.1 = b i ∧ (c k u).1.2.2 = 1 / 2 := by
    have hopen : IsOpen (range b \ {b i})ᶜ := ((finite_range b).sdiff).isClosed.isOpen_compl
    have h1 : ∀ᶠ u in 𝓝[dom k] t, |(c k u).1.2.1| < h :=
      (hcont.snd.fst.abs).eventually (eventually_lt_nhds hy)
    have h2 : ∀ᶠ u in 𝓝[dom k] t, (c k u).1.1 ∈ (range b \ {b i})ᶜ :=
      hcont.fst.eventually (hopen.mem_nhds (fun h' => h'.2 (congrArg (fun z : Spot × Spot => z.1.1)
        hi : (c k t).1.1 = b i)))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with u hu hu' hud
    obtain ⟨l, hl⟩ := hb u hud hu
    rw [hl] at hu' ⊢
    exact ⟨by simpa using hu', rfl⟩
  have hz : ∀ (L : Spot →L[ℝ] ℝ) (a : ℝ), (∀ᶠ u in 𝓝[dom k] t, L (c k u).1 = a) → L v = 0 :=
    fun L a e => ((L.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin (uniqueDiffOn_dom k t ht))
      |>.symm.trans (((hasDerivWithinAt_const t (dom k) a).congr_of_eventuallyEq e
        (e.self_of_nhdsWithin ht)).derivWithin (uniqueDiffOn_dom k t ht))
  have v1 : v.1 = 0 := hz (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) _ (hev.mono fun _ h => h.1)
  have v3 : v.2.2 = 0 := hz ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) _ (hev.mono fun _ h => h.2)
  refine ⟨i, v.2.1, fun e => ?_, ?_⟩
  · have h0 := (hc.independent k t ht).ne_zero 0
    exact h0 (Prod.ext v1 (Prod.ext e v3))
  · show ((c k t).1, v, (c k t).2) = ((b i, (c k t).1.2.1, 1 / 2), (0, v.2.1, 0), (0, 0, 1))
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (c k t).1 = (b i, (c k t).1.2.1, 1 / 2)
      exact congrArg (fun z : Spot × Spot => z.1) hi
    · exact Prod.ext v1 (Prod.ext rfl v3)
    · show (c k t).2 = ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      exact congrArg (fun z : Spot × Spot => z.2) hi

end Canon.Skein.Bigon

end
