import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.FrameLayoutFacts
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeShapes

/-!
# The pieces of a mode of probes are apart

Pieces in different bands or sheets are apart by the properties of the charts; a piece in a band
and one in a sheet can only meet in the coordinates of a port, where the band and the sheet agree,
and there, as inside each band and each sheet, the layout keeps them apart.

## Main statements

* `Canon.Skein.ProbeMode.isLaidOut_layout`: the pieces of a mode make a layout.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low}
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (B : ProbeBoxes P κ Coupon)

namespace ProbeBoxes

/-- The side of the low or high pieces in a sheet. -/
def sideSet (v : Vertex) (l : Bool) : Set Space :=
  bif l then upperSide (P.degree v) else lowerSide (P.degree v)

/-- The coordinates in its band of a point near a port. -/
def zonePoint (s : Bool) (u Y : ℝ) : Space := !₂[u, portLevel s + Y, 0]

/-- An arc is on its side of its sheet or near its port. -/
theorem arc_mem (a : Edge × Bool) (l : Bool) {y : ℝ}
    (hy : y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) :
    (B.strand (.arc a l)).point y ∈ sideSet (P := P) (endPoint a) l ∨
      ∃ u Y : ℝ, |u| ≤ 1 / 8 ∧ |Y| ≤ 1 / 5 ∧ (bif l then u ≤ 0 else 0 < u) ∧
        (B.strand (.arc a l)).point y = !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0] := by
  have hp : ∀ (S : StepStrand κ), S.w y = 0 →
      S.point y = !₂[((P.index a : ℕ) : ℝ) + (S.x y - (P.index a : ℕ)),
        ((P.index a : ℕ) : ℝ) + (y - (P.index a : ℕ)), 0] := fun S hw => by
    ext i; fin_cases i <;> simp [StepStrand.point, hw]
  cases l
  · rcases highArc_side (P.index a) a.2 (B.highColour a.1) hy with h | ⟨hu, hpos, hY, hw⟩
    · exact .inl h
    · exact .inr ⟨_, _, hu, hY, sub_pos.2 hpos, hp _ hw⟩
  · rcases lowArc_side (P.index a) a.2 (B.lowColour a.1) hy with h | ⟨hu, hneg, hY, hw⟩
    · exact .inl h
    · exact .inr ⟨_, _, hu, hY, sub_nonpos.2 hneg, hp _ hw⟩

/-- The squares above and below the ports are on their sides. -/
theorem frame_mem (v : Vertex) (l : Bool) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.square (.frame v l)).map p ∈ sideSet (P := P) v l := by
  cases l
  exacts [highSquare_side _ _ ⟨p, hp⟩, lowSquare_side _ _ ⟨p, hp⟩]

/-- Ends at one vertex with one position are one. -/
lemma eq_of_index_eq {a b : Edge × Bool} (hv : endPoint a = endPoint b)
    (h : (P.index a : ℕ) = P.index b) : a = b := by
  have key : ∀ v (i : Fin (P.degree (endPoint a))) (j : Fin (P.degree v)),
      v = endPoint a → (i : ℕ) = j → (P.portAt (endPoint a) i).1 = (P.portAt v j).1 := by
    rintro v i j rfl hij
    rw [Fin.ext hij]
  rw [← P.portAt_index a, ← P.portAt_index b]
  exact key _ _ _ hv.symm h

/-- Different arcs of a sheet are apart. -/
theorem arc_point_ne (a b : Edge × Bool) (l l' : Bool) (hv : endPoint a = endPoint b)
    (h : (a, l) ≠ (b, l')) {y z : ℝ}
    (hy : y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi)
    (hz : z ∈ Icc (B.strand (.arc b l')).lo (B.strand (.arc b l')).hi) :
    (B.strand (.arc a l)).point y ≠ (B.strand (.arc b l')).point z := by
  have hlen : P.degree (endPoint a) = P.degree (endPoint b) := congrArg P.degree hv
  have key : ∀ {n : ℕ} (hn : P.degree (endPoint a) = n) (j : Fin n) (c : κ) (s : Bool),
      lowArc j s c = lowArc (j.cast hn.symm) s c ∧ highArc j s c = highArc (j.cast hn.symm) s c :=
    fun hn j c s => by subst hn; exact ⟨rfl, rfl⟩
  have hij : a ≠ b → P.index a ≠ (P.index b).cast hlen.symm := fun hab he =>
    hab (eq_of_index_eq hv (congrArg Fin.val he :))
  cases l <;> cases l' <;> simp only [ne_eq, Prod.mk.injEq, and_true, Bool.true_eq_false,
    Bool.false_eq_true, and_false, not_false_eq_true] at h <;>
    simp only [strand] at hy hz ⊢
  · rw [(key hlen (P.index b) _ _).2] at hz ⊢
    exact highArc_ne_highArc _ _ (hij h) _ _ _ _ _
  · rw [(key hlen (P.index b) _ _).1] at hz ⊢
    exact (lowArc_ne_highArc _ _ _ _ _ _ hz hy).symm
  · rw [(key hlen (P.index b) _ _).2] at hz ⊢
    exact lowArc_ne_highArc _ _ _ _ _ _ hy hz
  · rw [(key hlen (P.index b) _ _).1] at hz ⊢
    exact lowArc_ne_lowArc _ _ (hij h) _ _ _ _ _

/-- The inside of an arc misses the squares above and below the ports of its sheet. -/
theorem arc_ne_frame (a : Edge × Bool) (l l' : Bool) {y : ℝ}
    (hy : y ∈ Ioo (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.strand (.arc a l)).point y ≠ (B.square (.frame (endPoint a) l')).map p := by
  cases l <;> cases l'
  exacts [(highArc_ne_frame _ _ _ _ hy ⟨p, hp⟩).2, (highArc_ne_frame _ _ _ _ hy ⟨p, hp⟩).1,
    (lowArc_ne_frame _ _ _ _ hy ⟨p, hp⟩).2, (lowArc_ne_frame _ _ _ _ hy ⟨p, hp⟩).1]

/-- The two squares of a sheet are apart. -/
theorem frame_map_ne (v : Vertex) {l l' : Bool} (h : l ≠ l') {p q : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.square (.frame v l)).map p ≠ (B.square (.frame v l')).map q := by
  cases l <;> cases l'
  exacts [absurd rfl h, (lowSquare_ne_highSquare _ _ _ ⟨q, hq⟩ ⟨p, hp⟩).symm,
    lowSquare_ne_highSquare _ _ _ ⟨p, hp⟩ ⟨q, hq⟩, absurd rfl h]

/-- The coordinates of a point of an arc near its port in the band. -/
private lemma bandPoint_eq {S : StepStrand κ} (i : ℕ) (s : Bool) {y u Y : ℝ}
    (he : S.point y = !₂[(i : ℝ) + u, (i : ℝ) + Y, 0]) :
    ProbeLayout.bandPoint S i s y = zonePoint s u Y ∧ (|Y| ≤ 1 / 5 → |y - (i : ℕ)| ≤ 1 / 5) := by
  have hx : S.x y = i + u := congrArg (fun z : Space => z 0) he
  have ht : y = i + Y := congrArg (fun z : Space => z 1) he
  rw [show y - (i : ℝ) = Y by linarith]
  refine ⟨?_, fun h => h⟩
  rw [ProbeLayout.bandPoint, zonePoint, hx, show y - (i : ℝ) = Y by linarith, add_sub_cancel_left]

/-- Near its port an arc misses the strands of its band. -/
theorem arc_zone_ne_strand (a : Edge × Bool) (l : Bool) {y u Y : ℝ}
    (hy : y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) (hY : |Y| ≤ 1 / 5)
    (he : (B.strand (.arc a l)).point y = !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0]) :
    (∀ k, ∀ z ∈ Icc (B.strand (.loop a.1 k)).lo (B.strand (.loop a.1 k)).hi,
      (B.strand (.loop a.1 k)).point z ≠ zonePoint a.2 u Y) ∧
    ∀ s k, ∀ z ∈ Icc (B.strand (.cut (a.1, s) k)).lo (B.strand (.cut (a.1, s) k)).hi,
      (B.strand (.cut (a.1, s) k)).point z ≠ zonePoint a.2 u Y := by
  obtain ⟨h, hy'⟩ := bandPoint_eq (P.index a : ℕ) a.2 he
  rw [← h]
  cases l
  · exact ⟨fun k z hz => (highArc_ne_loopStrand _ _ _ _ _ _ k hy (hy' hY) hz).symm,
      fun s k z hz => (highArc_ne_cutStrand _ _ _ _ _ s k hy (hy' hY) hz).symm⟩
  · exact ⟨fun k z hz => (lowArc_ne_loopStrand _ _ _ _ _ _ k hy (hy' hY) hz).symm,
      fun s k z hz => (lowArc_ne_cutStrand _ _ _ _ _ s k hy (hy' hY) hz).symm⟩

/-- The squares at a port as the family of three. -/
lemma square_port_eq (a : Edge × Bool) :
    (∀ t : Bool, ∃ (k : Fin 3) (L : CouponLabel κ Coupon), k ≠ 2 ∧ (k = 0 ↔ t = true) ∧
      B.square (.port a t) = portSquare a.2 0 (portLevel a.2) k L) ∧
    ∃ L : CouponLabel κ Coupon, B.square (.close a) = portSquare a.2 0 (portLevel a.2) 2 L := by
  refine ⟨fun t => ?_, _, rfl⟩
  cases t
  · exact ⟨1, _, by decide, by decide, rfl⟩
  · exact ⟨0, _, by decide, by decide, rfl⟩

/-- Near its port the inside of an arc misses the squares of its band. -/
theorem arc_zone_ne_square (a : Edge × Bool) (l : Bool) {y u Y : ℝ}
    (hy : y ∈ Ioo (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) (hY : |Y| ≤ 1 / 5)
    (he : (B.strand (.arc a l)).point y = !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0])
    (c : ProbeSquare Vertex Edge) (hc : ∀ v l', c ≠ .frame v l') {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.square c).map p ≠ zonePoint a.2 u Y := by
  obtain ⟨h, hy'⟩ := bandPoint_eq (P.index a : ℕ) a.2 he
  rw [← h]
  have key : (∀ e (j : Fin 7), ProbeLayout.bandPoint (B.strand (.arc a l)) (P.index a : ℕ) a.2 y ≠
        (loopSquare (B.band e) j).map p) ∧
      ∀ (e : Edge) (s : Bool) (k : Fin 3) (L : CouponLabel κ Coupon),
        ProbeLayout.bandPoint (B.strand (.arc a l)) (P.index a : ℕ) a.2 y ≠
          (portSquare s 0 (portLevel s) k L).map p := by
    cases l
    · exact ⟨fun e j =>
          (highArc_ne_bandSquare _ _ _ (B.band e) j false 0 ⟨_, _, B.high (endPoint a)⟩
          hy (hy' hY) ⟨p, hp⟩).1,
        fun e s k L => (highArc_ne_bandSquare _ _ _ (B.band e) 0 s k L hy (hy' hY) ⟨p, hp⟩).2⟩
    · exact ⟨fun e j => (lowArc_ne_bandSquare _ _ _ (B.band e) j false 0 ⟨_, _, B.high (endPoint a)⟩
          hy (hy' hY) ⟨p, hp⟩).1,
        fun e s k L => (lowArc_ne_bandSquare _ _ _ (B.band e) 0 s k L hy (hy' hY) ⟨p, hp⟩).2⟩
  rcases c with ⟨v, l'⟩ | ⟨⟨e, s⟩, t⟩ | ⟨e, k⟩ | ⟨e, s⟩
  · exact absurd rfl (hc v l')
  · obtain ⟨k, L, -, -, h⟩ := (B.square_port_eq (e, s)).1 t
    rw [h]
    exact (key.2 e s k L).symm
  · exact (key.1 e k).symm
  · obtain ⟨L, h⟩ := (B.square_port_eq (e, s)).2
    rw [h]
    exact (key.2 e s 2 L).symm


/-- The strands drawn in bands lie in their rooms, near their middle lines. -/
lemma strand_mem_bandRoom {i : ProbeStrand Edge} (hi : ∀ a l, i ≠ .arc a l) {y : ℝ}
    (hy : y ∈ Icc (B.strand i).lo (B.strand i).hi) :
    (B.strand i).point y ∈ bandRoom ∧ |(B.strand i).point y 0| ≤ 1 / 16 := by
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
  · exact absurd rfl (hi a l)
  · exact ⟨(loopStrand_facts _ _ _ k hy).1, (loopStrand_facts _ _ _ k hy).2.1⟩
  · exact ⟨(cutStrand_facts a.2 _ _ k hy).1, (cutStrand_facts a.2 _ _ k hy).2.1⟩

/-- The squares drawn in bands lie in their rooms, near their middle lines. -/
lemma square_mem_bandRoom {c : ProbeSquare Vertex Edge} (hc : ∀ v l, c ≠ .frame v l) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.square c).map p ∈ bandRoom ∧ |(B.square c).map p 0| ≤ 1 / 16 := by
  rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e, k⟩ | a
  · exact absurd rfl (hc v l)
  · obtain ⟨k, L, -, -, h⟩ := (B.square_port_eq a).1 t
    rw [h]
    exact ⟨(portSquare_facts a.2 k L ⟨p, hp⟩).1, (portSquare_facts a.2 k L ⟨p, hp⟩).2.1⟩
  · exact ⟨(loopSquare_facts _ _ _ (B.band e) k ⟨p, hp⟩).1,
      (loopSquare_facts _ _ _ (B.band e) k ⟨p, hp⟩).2.1⟩
  · obtain ⟨L, h⟩ := (B.square_port_eq a).2
    rw [h]
    exact ⟨(portSquare_facts a.2 2 L ⟨p, hp⟩).1, (portSquare_facts a.2 2 L ⟨p, hp⟩).2.1⟩

end ProbeBoxes

namespace ProbeCharts

/-- Points of bands are apart unless they agree in one band. -/
lemma band_ne {e e' : Edge} {p p' : Space} (hp : p ∈ bandRoom) (hp' : p' ∈ bandRoom)
    (h : e = e' → p ≠ p') : P.band e p ≠ P.band e' p' := fun he =>
  h (P.band_inj hp hp' he).1 (P.band_inj hp hp' he).2

/-- Points of sheets are apart unless they agree in one sheet. -/
lemma sheet_ne {v v' : Vertex} {z z' : Space} (h : v = v' → z ≠ z') :
    P.sheet v z ≠ P.sheet v' z' := fun he =>
  h (P.sheet_inj he).1 (P.sheet_inj he).2

end ProbeCharts

namespace ProbeBoxes

/-- A point of an arc and a point near the middle line of a band are apart unless they agree in the
coordinates of the port of the arc. -/
lemma arc_ne_band (a : Edge × Bool) (l : Bool) {y : ℝ}
    (hy : y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) {e : Edge} {p : Space}
    (hp : p ∈ bandRoom ∧ |p 0| ≤ 1 / 16)
    (h : e = a.1 → ∀ u Y : ℝ, |u| ≤ 1 / 8 → |Y| ≤ 1 / 5 →
      (B.strand (.arc a l)).point y = !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0] →
      p ≠ zonePoint a.2 u Y) :
    P.sheet (endPoint a) ((B.strand (.arc a l)).point y) ≠ P.band e p := by
  rcases B.arc_mem a l hy with hs | ⟨u, Y, hu, hY, -, he⟩
  · refine (P.band_ne_sheet e _ p hp.1 hp.2 _ ?_).symm
    cases l
    exacts [mem_union_right _ hs, mem_union_left _ hs]
  · rw [he, ← P.band_port a hu hY]
    refine P.band_ne ⟨by simpa using hu, ?_, by simp⟩ hp.1 fun hae =>
      (h hae.symm u Y hu hY he).symm
    obtain ⟨hY1, hY2⟩ := abs_le.1 hY
    cases a.2 <;> simp [portLevel, abs_le] <;> constructor <;> linarith

/-- A square above or below the ports is apart from what lies near the middle line of a band. -/
lemma frame_ne_band (v : Vertex) (l : Bool) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) {e : Edge}
    {p : Space} (hp : p ∈ bandRoom ∧ |p 0| ≤ 1 / 16) :
    P.band e p ≠ P.sheet v ((B.square (.frame v l)).map q) := by
  refine P.band_ne_sheet e v p hp.1 hp.2 _ ?_
  cases l
  exacts [mem_union_right _ (B.frame_mem v false hq), mem_union_left _ (B.frame_mem v true hq)]

end ProbeBoxes

namespace ProbeMode

variable (m : ProbeMode endPoint)

/-- Strands of a mode are apart. -/
theorem strand_ne_strand {i j : ProbeStrand Edge} (hi : m.HasStrand i) (hj : m.HasStrand j)
    (hij : i ≠ j) {y z : ℝ} (hy : y ∈ Icc (B.strand i).lo (B.strand i).hi)
    (hz : z ∈ Icc (B.strand j).lo (B.strand j).hi) :
    P.strandChart i ((B.strand i).point y) ≠ P.strandChart j ((B.strand j).point z) := by
  have key : ∀ a l (j : ProbeStrand Edge), (∀ b l', j ≠ .arc b l') → ∀ y z : ℝ,
      y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi →
      z ∈ Icc (B.strand j).lo (B.strand j).hi →
      P.strandChart (.arc a l) ((B.strand (.arc a l)).point y) ≠
        P.strandChart j ((B.strand j).point z) := by
    intro a l j hj y z hy hz
    rcases j with ⟨b, l'⟩ | ⟨e, k⟩ | ⟨b, k⟩
    · exact absurd rfl (hj b l')
    · refine B.arc_ne_band a l hy (B.strand_mem_bandRoom hj hz) fun he u Y _ hY hp => ?_
      subst he
      exact (B.arc_zone_ne_strand a l hy hY hp).1 k z hz
    · obtain ⟨e, s⟩ := b
      refine B.arc_ne_band a l hy (B.strand_mem_bandRoom hj hz) fun he u Y _ hY hp => ?_
      subst he
      exact (B.arc_zone_ne_strand a l hy hY hp).2 s k z hz
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩ <;> rcases j with ⟨b, l'⟩ | ⟨e', k'⟩ | ⟨b, k'⟩
  · exact P.sheet_ne fun hv => B.arc_point_ne a b l l' hv (by simpa using hij) hy hz
  · exact key a l _ (by simp) y z hy hz
  · exact key a l _ (by simp) y z hy hz
  · exact (key b l' _ (by simp) z y hz hy).symm
  · refine P.band_ne (B.strand_mem_bandRoom (by simp) hy).1 (B.strand_mem_bandRoom (by simp) hz).1
      fun he => ?_
    subst he
    exact loopStrand_point_ne _ _ _ (by simpa using hij) hy hz
  · exact P.band_ne (B.strand_mem_bandRoom (by simp) hy).1
      (B.strand_mem_bandRoom (by simp) hz).1 fun he => absurd (he ▸ hj.1) hi
  · exact (key b l' _ (by simp) z y hz hy).symm
  · exact P.band_ne (B.strand_mem_bandRoom (by simp) hy).1
      (B.strand_mem_bandRoom (by simp) hz).1 fun he => absurd (he.symm ▸ hi.1) hj
  · obtain ⟨e, s⟩ := a
    obtain ⟨e', s'⟩ := b
    refine P.band_ne (B.strand_mem_bandRoom (by simp) hy).1 (B.strand_mem_bandRoom (by simp) hz).1
      fun he => ?_
    change e = e' at he
    subst he
    exact cutStrand_point_ne _ _ _ _ (by simpa using hij) hy hz

/-- Squares of a mode are apart. -/
theorem square_ne_square {c c' : ProbeSquare Vertex Edge} (hc : m.HasSquare c)
    (hc' : m.HasSquare c') (h : c ≠ c') {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    P.squareChart c ((B.square c).map p) ≠ P.squareChart c' ((B.square c').map q) := by
  rcases c with ⟨v, l⟩ | ⟨⟨e, s⟩, t⟩ | ⟨e, k⟩ | ⟨e, s⟩ <;>
    rcases c' with ⟨v', l'⟩ | ⟨⟨e', s'⟩, t'⟩ | ⟨e', k'⟩ | ⟨e', s'⟩
  case frame.frame =>
    exact P.sheet_ne fun hv => by
      subst hv
      exact B.frame_map_ne v (by simpa using h) hp hq
  case frame.port | frame.loop | frame.close =>
    exact (B.frame_ne_band v l hp (B.square_mem_bandRoom (by simp) hq)).symm
  case port.frame | loop.frame | close.frame =>
    exact B.frame_ne_band v' l' hq (B.square_mem_bandRoom (by simp) hp)
  all_goals
    refine P.band_ne (B.square_mem_bandRoom (by simp) hp).1 (B.square_mem_bandRoom (by simp) hq).1
      fun he => ?_
    try simp only at he
    subst he
  case port.port =>
    obtain ⟨k, L, -, hk, e₁⟩ := (B.square_port_eq (e, s)).1 t
    obtain ⟨k', L', -, hk', e₂⟩ := (B.square_port_eq (e, s')).1 t'
    rw [e₁, e₂]
    refine portSquare_map_ne (fun he => h ?_) L L' ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    rw [hk] at hk'
    cases t <;> cases t' <;> simp_all
  case port.loop =>
    obtain ⟨k, L, -, -, e₁⟩ := (B.square_port_eq (e, s)).1 t
    rw [e₁]
    exact (loopSquare_ne_portSquare (B.band e) k' s k L ⟨q, hq⟩ ⟨p, hp⟩).symm
  case port.close =>
    obtain ⟨k, L, hk, -, e₁⟩ := (B.square_port_eq (e, s)).1 t
    obtain ⟨L', e₂⟩ := (B.square_port_eq (e, s')).2
    rw [e₁, e₂]
    exact portSquare_map_ne (fun he => hk (Prod.ext_iff.1 he).2) L L' ⟨p, hp⟩ ⟨q, hq⟩
  case loop.port =>
    obtain ⟨k', L, -, -, e₂⟩ := (B.square_port_eq (e, s')).1 t'
    rw [e₂]
    exact loopSquare_ne_portSquare (B.band e) k s' k' L ⟨p, hp⟩ ⟨q, hq⟩
  case loop.loop =>
    exact loopSquare_map_ne _ _ _ (B.band e) (by simpa using h) ⟨p, hp⟩ ⟨q, hq⟩
  case loop.close => exact absurd hc'.1 hc
  case close.port =>
    obtain ⟨k', L', hk, -, e₂⟩ := (B.square_port_eq (e, s')).1 t'
    obtain ⟨L, e₁⟩ := (B.square_port_eq (e, s)).2
    rw [e₁, e₂]
    exact portSquare_map_ne (fun he => hk (Prod.ext_iff.1 he).2.symm) L L' ⟨p, hp⟩ ⟨q, hq⟩
  case close.loop => exact absurd hc.1 hc'
  case close.close =>
    obtain ⟨L, e₁⟩ := (B.square_port_eq (e, s)).2
    obtain ⟨L', e₂⟩ := (B.square_port_eq (e, s')).2
    rw [e₁, e₂]
    exact portSquare_map_ne (fun he => h (congrArg (fun b => ProbeSquare.close (e, b))
      (Prod.ext_iff.1 he).1)) L L' ⟨p, hp⟩ ⟨q, hq⟩

/-- The inside of a strand of a mode misses its squares. -/
theorem strand_ne_square {i : ProbeStrand Edge} {c : ProbeSquare Vertex Edge}
    (hi : m.HasStrand i) (hc : m.HasSquare c) {y : ℝ}
    (hy : y ∈ Ioo (B.strand i).lo (B.strand i).hi) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    P.strandChart i ((B.strand i).point y) ≠ P.squareChart c ((B.square c).map p) := by
  have hy' := Ioo_subset_Icc_self hy
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨⟨e, s⟩, k⟩
  · rcases c with ⟨v', l'⟩ | ⟨⟨e', s'⟩, t'⟩ | ⟨e', k'⟩ | ⟨e', s'⟩
    case frame =>
      exact P.sheet_ne fun hv => by
        subst hv
        exact B.arc_ne_frame a l l' hy hp
    all_goals
      exact B.arc_ne_band a l hy' (B.square_mem_bandRoom (by simp) hp) fun _ u Y _ hY he =>
        B.arc_zone_ne_square a l hy hY he _ (by simp) hp
  all_goals rcases c with ⟨v', l'⟩ | ⟨⟨e', s'⟩, t'⟩ | ⟨e', k'⟩ | ⟨e', s'⟩
  case loop.frame | cut.frame =>
    exact B.frame_ne_band v' l' hp (B.strand_mem_bandRoom (by simp) hy')
  all_goals
    refine P.band_ne (B.strand_mem_bandRoom (by simp) hy').1
      (B.square_mem_bandRoom (by simp) hp).1 fun he => ?_
    try simp only at he
    subst he
  case loop.port =>
    obtain ⟨k', L, hk, -, e₂⟩ := (B.square_port_eq (e, s')).1 t'
    rw [e₂]
    exact loopStrand_ne_portSquare _ _ _ k s' hk L hy ⟨p, hp⟩
  case loop.loop => exact loopStrand_ne_loopSquare _ _ _ (B.band e) k k' hy ⟨p, hp⟩
  case loop.close => exact absurd hc.1 hi
  case cut.port =>
    obtain ⟨k', L, -, -, e₂⟩ := (B.square_port_eq (e, s')).1 t'
    rw [e₂]
    exact cutStrand_ne_portSquare _ _ s s' k k' L hy ⟨p, hp⟩
  case cut.loop => exact absurd hi.1 hc
  case cut.close =>
    obtain ⟨L, e₂⟩ := (B.square_port_eq (e, s')).2
    rw [e₂]
    exact cutStrand_ne_portSquare _ _ s s' k 2 L hy ⟨p, hp⟩

/-- The places of a mode are used once. -/
theorem bijective_place : Bijective (m.place B) :=
  Skein.bijective_place (χ := fun i : {i // m.HasStrand i} => P.strandChart i.1)
    (S := fun i => B.strand i.1) (χ' := fun c : {c // m.HasSquare c} => P.squareChart c.1)
    (Q := fun c => B.square c.1)
    (fun i => by
      rcases i with ⟨⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩, hi⟩
      exacts [(P.isPositiveEmbedding_sheet _).1.injective,
          (P.isPositiveEmbedding_band _).1.injective,
        (P.isPositiveEmbedding_band _).1.injective])
    (fun q => by
      obtain ⟨h₁, h₂⟩ := B.exists_flat (q.1.1, q.2)
      have h := h₁ _ (CouponLabel.portPoint_mem _ (B.place (q.1.1, q.2)).2)
      rw [h₂] at h
      exact h.symm)
    (fun i j hij _ hy _ hz => m.strand_ne_strand B i.2 j.2 (fun e => hij (Subtype.ext e)) hy hz)
    (m.surjective_place B)

variable [Finite Vertex] [Finite Edge]

/-- The layout of the pieces of a mode. -/
def layout : StepLayout κ Coupon N :=
  .ofPlaces (fun i : {i // m.HasStrand i} => P.strandChart i.1) (fun i => B.strand i.1)
    (fun c : {c // m.HasSquare c} => P.squareChart c.1) (fun c => B.square c.1) (m.place B)
    (m.bijective_place B)

/-- The pieces of a mode make a layout. -/
theorem isLaidOut_layout : (m.layout B).IsLaidOut I := by
  have hchart : ∀ {f : Space → N}, IsPositiveEmbedding o f → ContMDiff (𝓡 3) I ∞ f ∧ Injective f ∧
      ∀ p, Injective (mfderiv (𝓡 3) I f p) :=
    fun h => ⟨h.2.1, h.1.injective, fun p => (h.bijective_mfderiv p).injective⟩
  refine StepLayout.isLaidOut_ofPlaces (m.bijective_place B) (fun i => ?_) (fun c => ?_)
    (fun i j hij _ hy _ hz => m.strand_ne_strand B i.2 j.2 (fun e => hij (Subtype.ext e)) hy hz)
    (fun c c' hc _ hp _ hq =>
      m.square_ne_square B c.2 c'.2 (fun e => hc (Subtype.ext e)) hp hq)
    (fun i _ hy c _ hp => m.strand_ne_square B i.2 c.2 hy hp) fun i s => ?_
  · rcases i with ⟨⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩, hi⟩
    exacts [hchart (P.isPositiveEmbedding_sheet _), hchart (P.isPositiveEmbedding_band _),
      hchart (P.isPositiveEmbedding_band _)]
  · rcases c with ⟨⟨v, l⟩ | ⟨a, t⟩ | ⟨e, k⟩ | a, hc⟩
    exacts [hchart (P.isPositiveEmbedding_sheet _), hchart (P.isPositiveEmbedding_band _),
      hchart (P.isPositiveEmbedding_band _), hchart (P.isPositiveEmbedding_band _)]
  · obtain ⟨h₁, h₂⟩ := B.exists_flat (i.1, s)
    exact ⟨B.isLeft_place (i.1, s), B.portEnd_place (i.1, s), _, _, _,
      (B.flatSquare (i.1, s)).width_pos, (B.flatSquare (i.1, s)).height_pos,
      eventually_nhdsWithin_of_forall h₁, h₂⟩

end ProbeMode

end Canon.Skein

end
