import Canon.Other.Proofs.Lemmas.Skein.Bigon.Chords
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Local configurations of two strands among bystanding chords

The two strands that are to be exchanged, or whatever replaces them, stay where either the height
lies between `1/4` and `3/4` left of `x = 3/4` or the position is `±1/4`. Chords that avoid this
zone can be added to any such configuration and do not take part in its isotopies. Support and
ends of these tangles are images of sets of coordinate triples, which is how they are compared
with the local models.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

open StripCurve

/-- The framed point with given coordinates, framed upwards with length `1/4`. -/
def frameAt (q : ℝ × ℝ × ℝ) : FramedPoint bigon.punctured := stripFrame q.1 q.2.1 q.2.2 (1 / 4)

/-- The point of the thickened bigon with given coordinates. -/
def pointAt (q : ℝ × ℝ × ℝ) : bigon.punctured × ℝ := (stripPoint q.1 q.2.1, q.2.2)

lemma quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- The coordinates of all points of the curves. -/
def coordSet {n m : ℕ} (loop : Fin n → StripCurve) (arc : Fin m → StripCurve) :
    Set (ℝ × ℝ × ℝ) :=
  (⋃ i, range (loop i).coord) ∪ ⋃ i, (arc i).coord '' Icc 0 1

/-- The coordinates of the ends with their signs. -/
def endSet {m : ℕ} (arc : Fin m → StripCurve) (ν μ : Fin m → ℤˣ) : Set ((ℝ × ℝ × ℝ) × ℤˣ) :=
  range fun p : Fin m × Bool => ((arc p.1).coord (endTime p.2), cond p.2 (μ p.1) (ν p.1))

namespace IsStripTangle

variable {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}

lemma support_stated (h : IsStripTangle loop arc) (ν μ : Fin m → ℤˣ) :
    (h.stated quarter_pos ν μ).support = frameAt '' coordSet loop arc := by
  simp only [coordSet, image_union, image_iUnion, ← range_comp, image_image]
  rfl

lemma statedEnds_stated (h : IsStripTangle loop arc) (ν μ : Fin m → ℤˣ) :
    (h.stated quarter_pos ν μ).statedEnds = Prod.map pointAt id '' endSet arc ν μ := by
  simp only [endSet, ← range_comp]
  rfl

lemma x_mem_of_mem_coordSet (h : IsStripTangle loop arc) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ coordSet loop arc) :
    q.1 ∈ Icc (0 : ℝ) 1 := by
  simp only [coordSet, mem_union, mem_iUnion] at hq
  rcases hq with ⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩
  exacts [Ioo_subset_Icc_self ((h.loops i).mem t).1, (h.arcs i).x_mem ht]

end IsStripTangle

/-! ### Columns -/

section Column

variable {π : EuclideanSpace ℝ (Fin 3) → bigon.punctured}
  {box : Set (EuclideanSpace ℝ (Fin 3))} {G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}
  {O : Set (ℝ × ℝ × ℝ)}

lemma agreesInColumn_of_coordSet {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
    (h : IsStripTangle loop arc) {ν μ : Fin m → ℤˣ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {E : Set ((ℝ × ℝ × ℝ) × ℤˣ)}
    (hG : ∀ p ∈ box, column π (1 / 2) (1 / 4) p = pointAt (G p)) (he : ∀ q ∈ e, q.1 ∈ box)
    (ht : coordSet loop arc = O ∪ G '' (S ∩ box))
    (hE : endSet arc ν μ = E ∪ (fun q => (G q.1, q.2)) '' e) :
    AgreesInColumn π box (1 / 2) (1 / 4) (frameAt '' O) (Prod.map pointAt id '' E) S e
      (h.stated quarter_pos ν μ) := by
  constructor
  · rw [h.support_stated, ht, image_union, image_image, columnPiece]
    congr 1
    refine image_congr fun p hp => ?_
    have hp' := hG p hp.2
    exact framedPoint_ext hp'.symm rfl
  · rw [h.statedEnds_stated, hE, image_union, image_image, columnEnds]
    congr 1
    exact image_congr fun q hq => Prod.ext (hG q.1 (he q hq)).symm rfl

lemma isColumn_of_coordSet (hG : ∀ p ∈ box, column π (1 / 2) (1 / 4) p = pointAt (G p))
    (hI : ∀ p ∈ box, (G p).1 ∈ Icc (0 : ℝ) 1) (hO : ∀ q ∈ O, q.1 ∈ Icc (0 : ℝ) 1)
    (hd : ∀ p ∈ box, G p ∉ O) : IsColumn π box (1 / 2) (1 / 4) (frameAt '' O) := by
  refine ⟨quarter_pos, by norm_num, by norm_num, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨p, hp, e⟩
  rw [hG p hp] at e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨h1, h2⟩ := stripPoint_inj (hI p hp) (hO q hq) e1
  exact hd p hp ((Prod.ext h1 (Prod.ext h2 e2) : G p = q) ▸ hq)

lemma isHeightGap_of_coordSet (y : ℝ) (hO : ∀ q ∈ O, q.1 ∈ Icc (0 : ℝ) 1)
    (hz : ∀ q ∈ O, q.1 = 0 → q.2.2 ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsHeightGap (stripPoint 0 y) (1 / 2) (1 / 4) (frameAt '' O) := by
  rintro _ ⟨q, hq, rfl⟩ hs
  have hb' : stripPoint q.1 q.2.1 ∈ (𝓡∂ 2).boundary bigon.punctured :=
    connectedComponentIn_subset _ _ hs
  have hb : q.1 = 0 ∨ q.1 = 1 := (isBoundaryPoint_stripPoint (hO q hq) _).1 hb'
  have h0 := eq_of_sameBoundaryEdge_stripPoint (.inl rfl) hb hs
  rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  exact hz q hq h0.symm

end Column

/-! ### Bystanders -/

/-- Where the local configurations may be, with right-hand heights `bl` at the lower and `bt` at
the upper position. -/
def InZone (bl bt : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  ((q.1 ≤ 3 / 4 ∧ q.2.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∨ |q.2.1| = 1 / 4) ∧
    (q.1 = 0 → q.2.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧ (q.1 = 1 → q.2.2 = bl ∨ q.2.2 = bt)

/-- Signed chords outside the zone. -/
structure Bystanders (k : ℕ) (bl bt : ℝ) where
  /-- The positions. -/
  y : Fin k → ℝ
  /-- The heights on the left. -/
  a : Fin k → ℝ
  /-- The heights on the right. -/
  b : Fin k → ℝ
  /-- The signs on the left. -/
  ν : Fin k → ℤˣ
  /-- The signs on the right. -/
  μ : Fin k → ℤˣ
  data : IsChordData y a b
  y_ne : ∀ i, |y i| ≠ 1 / 4
  a_ne : ∀ i, a i ∉ Ioo (1 / 4 : ℝ) (3 / 4)
  b_ne : ∀ i, b i ≠ bl ∧ b i ≠ bt

/-- A local configuration: curves that form a tangle and stay in the zone. -/
structure IsPairPart (bl bt : ℝ) {n m : ℕ} (loop : Fin n → StripCurve)
    (arc : Fin m → StripCurve) : Prop where
  isStripTangle : IsStripTangle loop arc
  loop_zone : ∀ i t, InZone bl bt ((loop i).coord t)
  arc_zone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, InZone bl bt ((arc i).coord t)

namespace Bystanders

variable {k : ℕ} {bl bt : ℝ} (K : Bystanders k bl bt)

/-- The curve of a bystander. -/
def curve (i : Fin k) : StripCurve := chordCurve lateRamp (K.y i) (K.a i) (K.b i)

lemma coord_curve_not_inZone (i : Fin k) {t : ℝ} : ¬InZone bl bt ((K.curve i).coord t) := by
  rintro ⟨h, -, -⟩
  rcases h with ⟨h1, h2⟩ | h
  · simp only [curve, coord, chordCurve, id_eq] at h1 h2
    rw [lateRamp_of_le h1] at h2
    exact K.a_ne i (by simpa using h2)
  · exact K.y_ne i h

/-- The arcs of a configuration followed by the bystanders. -/
def arcs {m : ℕ} (arc : Fin m → StripCurve) : Fin (m + k) → StripCurve := Fin.append arc K.curve

variable {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}

lemma areDisjoint_arc (h : IsPairPart bl bt loop arc) (i : Fin m) (j : Fin k) :
    AreDisjoint (arc i) (K.curve j) where
  coord_ne s hs t _ e := K.coord_curve_not_inZone j (e ▸ h.arc_zone i s hs)
  ends_ne c c' e := by
    obtain ⟨-, h0, h1⟩ := h.arc_zone i _ (endTime_mem c)
    cases c' <;>
      simp only [curve, chordCurve, endTime, cond_false, cond_true, id_eq, isProfile_lateRamp.zero,
        isProfile_lateRamp.one, zero_mul, one_mul, add_zero, add_sub_cancel] at e ⊢
    · exact fun hz => K.a_ne j (hz ▸ h0 e)
    · exact fun hz => (h1 e).elim (fun h' => (K.b_ne j).1 (hz.symm.trans h'))
        fun h' => (K.b_ne j).2 (hz.symm.trans h')

lemma isStripTangle_arcs (h : IsPairPart bl bt loop arc) :
    IsStripTangle loop (K.arcs arc) where
  loops := h.isStripTangle.loops
  arcs i := by
    induction i using Fin.addCases with
    | left i => simpa [Bystanders.arcs] using h.isStripTangle.arcs i
    | right i =>
      simpa [Bystanders.arcs, curve] using
        isArc_chordCurve isProfile_lateRamp (K.data.left_mem i) (K.data.right_mem i)
  loops_ne := h.isStripTangle.loops_ne
  loop_arc_ne i j s t ht := by
    induction j using Fin.addCases with
    | left j => simpa [Bystanders.arcs] using h.isStripTangle.loop_arc_ne i j s t ht
    | right j =>
      simp only [Bystanders.arcs, Fin.append_right]
      exact fun e => K.coord_curve_not_inZone j (e ▸ h.loop_zone i s)
  arcs_disjoint i j hij := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simpa [Bystanders.arcs] using h.isStripTangle.arcs_disjoint i j (by simpa using hij)
      | right j => simpa [Bystanders.arcs] using K.areDisjoint_arc h i j
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa [Bystanders.arcs] using (K.areDisjoint_arc h j i).symm
      | right j =>
        simpa [Bystanders.arcs, curve] using
          areDisjoint_chordCurve isProfile_lateRamp K.data
            (show i ≠ j from fun e => hij (by rw [e]))

/-- The stated tangle of a configuration and the bystanders. -/
def stated (h : IsPairPart bl bt loop arc) (ν μ : Fin m → ℤˣ) :
    StatedTangle bigon.punctured :=
  (K.isStripTangle_arcs h).stated quarter_pos (Fin.append ν K.ν) (Fin.append μ K.μ)

lemma coordSet_arcs : coordSet loop (K.arcs arc) =
    coordSet loop arc ∪ coordSet (fun i : Fin 0 => i.elim0) K.curve := by
  ext q
  simp only [coordSet, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or]
  rw [or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, by simpa [Bystanders.arcs] using hi⟩
    | right i => exact .inr ⟨i, by simpa [Bystanders.arcs] using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    exacts [⟨Fin.castAdd k i, by simpa [Bystanders.arcs] using hi⟩,
      ⟨Fin.natAdd m i, by simpa [Bystanders.arcs] using hi⟩]

lemma endSet_arcs (ν μ : Fin m → ℤˣ) :
    endSet (K.arcs arc) (Fin.append ν K.ν) (Fin.append μ K.μ) =
      endSet arc ν μ ∪ endSet K.curve K.ν K.μ := by
  ext q
  simp only [endSet, mem_union, mem_range, Prod.exists]
  constructor
  · rintro ⟨i, c, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, c, by simp [Bystanders.arcs]⟩
    | right i => exact .inr ⟨i, c, by simp [Bystanders.arcs]⟩
  · rintro (⟨i, c, rfl⟩ | ⟨i, c, rfl⟩)
    exacts [⟨Fin.castAdd k i, c, by simp [Bystanders.arcs]⟩,
      ⟨Fin.natAdd m i, c, by simp [Bystanders.arcs]⟩]

/-- The coordinates of the bystanders. -/
lemma mem_coordSet_curve {q : ℝ × ℝ × ℝ} (hq : q ∈ coordSet (fun i : Fin 0 => i.elim0) K.curve) :
    q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2.1| ≠ 1 / 4 ∧
      (q.1 ≤ 3 / 4 → q.2.2 ∉ Ioo (1 / 4 : ℝ) (3 / 4)) := by
  simp only [coordSet, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or] at hq
  obtain ⟨i, t, ht, rfl⟩ := hq
  refine ⟨ht, K.y_ne i, fun h => ?_⟩
  simp only [coord, curve, chordCurve, id_eq] at h ⊢
  rw [lateRamp_of_le h]
  simpa using K.a_ne i

/-- A linear family of configurations gives an isotopy next to the bystanders. -/
theorem isIsotopic {loop' : Fin n → StripCurve} {arc' : Fin m → StripCurve}
    (h : IsPairPart bl bt loop arc) (h' : IsPairPart bl bt loop' arc') (ν μ : Fin m → ℤˣ)
    (hmix : ∀ p ∈ Ioo (0 : ℝ) 1, IsPairPart bl bt
      (fun i => StripCurve.mix p (loop i) (loop' i)) fun i => StripCurve.mix p (arc i) (arc' i)) :
    (K.stated h ν μ).IsIsotopic (K.stated h' ν μ) := by
  refine (K.isStripTangle_arcs h).isIsotopic (K.isStripTangle_arcs h') quarter_pos quarter_pos _ _
    fun p hp => ?_
  convert K.isStripTangle_arcs (hmix p hp) using 1
  funext i
  induction i using Fin.addCases with
  | left i => simp [Bystanders.arcs]
  | right i =>
    simp only [Bystanders.arcs, Fin.append_right, curve]
    rw [mix_chordCurve]
    congr 1 <;> ring

end Bystanders

end Canon.Skein.Bigon

end
