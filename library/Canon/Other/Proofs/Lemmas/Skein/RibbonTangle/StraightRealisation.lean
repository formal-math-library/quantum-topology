import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Attainment
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# Tangles that show a word between straight lines

Straight spans between equal places show exactly the vertical lines through the places. Stacked
below and above a span of a word of slices they give a tangle that shows the word in the middle
and straight lines at the places below and above it, out to its free ends.

## Main results

* `Canon.Skein.RibbonLevel.exists_span_straight`
* `Canon.Skein.RibbonLevel.exists_straight_tangle_of_span`,
  `Canon.Skein.RibbonLevel.exists_straight_tangle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)
open RibbonTangle (Tangle)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Vertical lines through increasing places span a slab. -/
theorem exists_span_straight (s : List (TangleEnd κ)) {x : Fin s.length → ℝ} {a b : ℝ}
    (hab : a < b) (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s s x x a b ∧
      A.picture = (lineRibbons s x (Icc a b), ∅) := by
  have hhi : a + 3 * (b - a) / 4 < b := by linarith
  let S : Fin s.length → StepStrand κ := fun i => slabStrand (s.get i) hab hhi (x i) (x i) 0
  let Q : Fin 0 → FlatSquare κ Coupon := Fin.elim0
  have hSx : ∀ i, (S i).x = fun _ => x i := fun i => funext fun y => by simp [S, slabStrand, wall]
  have hSw : ∀ i, (S i).w = fun _ => 0 := fun i => funext fun y => by simp [S, slabStrand]
  have hpt : ∀ i y, (S i).point y = !₂[x i, y, 0] := fun i y => by
    simp [StepStrand.point, hSx, hSw]
  have hne : ∀ i j, i ≠ j → ∀ y, (S i).point y ≠ (S j).point y := fun i j hij y he =>
    hij (hx.injective (by simpa [hpt] using congrArg (fun z : Space => z 0) he))
  have hJ : (stepArrangement S Q).IsJoinable :=
    isJoinable_stepArrangement (fun i j hij y _ _ => hne i j hij y) (fun j => j.elim0)
      (fun _ _ _ j => j.elim0) (fun _ _ j => j.elim0) (fun q => q.1.elim0) fun _ _ c => c.elim0
  refine ⟨stepArrangement S Q,
    isSpan_stepArrangement hJ (fun i => ⟨le_rfl, le_rfl, fun y _ => ?_⟩) (fun c => c.elim0) id
      (fun j => isLineEnd_slabStrand_bottom) (fun i _ => ⟨i, rfl⟩) id
      (fun j => isLineEnd_slabStrand_top) (fun i _ => ⟨i, rfl⟩) fun i => ?_, ?_⟩
  · rw [hSx, hSw]
    exact ⟨hxm i, by simp⟩
  · have hend : ∀ d : Fin 2, (stepArrangement S Q).endPoint (i, d) ∉ {z | z 1 ∈ Ioo a b} := by
      intro d hm
      have hm' : (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b := hm
      obtain ⟨e0, e1⟩ := (S i).height_zero_one
      cases hup : (S i).up <;> fin_cases d <;> simp [e0, e1, hup] at hm' <;>
        simp [S, slabStrand] at hm'
    exact ⟨fun _ h => absurd h (hend 1), fun _ h => absurd h (hend 0)⟩
  rw [picture_stepArrangement]
  have hsl : ∀ i y, (S i).slope y = (EuclideanSpace.single 1 1 : Space) := fun i y => by
    simp only [StepStrand.slope, hSx, hSw, deriv_const]
    ext k; fin_cases k <;> simp
  have hfr : ∀ i, (S i).framing = lineFraming (s.get i).2 := fun i => by
    simp [StepStrand.framing, lineFraming, S, slabStrand]
  have hrate : ∀ i, (S i).rate = bif (s.get i).2 then b - a else -(b - a) := fun i => by
    simp [StepStrand.rate, S, slabStrand]
  refine Prod.ext (Set.ext fun d => ?_) (range_eq_empty _)
  rw [show d ∈ (stepPicture S Q).1 ↔ _ from mem_ribbons_stepPicture S Q]
  constructor
  · rintro ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨i, (S i).height t, (S i).bijOn_height.mapsTo ht, r * (b - a),
      mul_pos hr (sub_pos.2 hab), ?_⟩
    simp only [StepStrand.band, hpt, hfr, hsl, hrate, smul_smul]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    cases (s.get i).2 <;> simp
    ring
  · rintro ⟨i, y, hy, r, hr, rfl⟩
    obtain ⟨t, ht, he⟩ := (S i).bijOn_height.surjOn hy
    refine ⟨i, t, ht, r / (b - a), div_pos hr (sub_pos.2 hab), ?_⟩
    simp only [StepStrand.band, he, hpt, hfr, hsl, hrate, smul_smul]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    have := (sub_pos.2 hab).ne'
    cases (s.get i).2 <;> simp [div_mul_cancel₀ _ this]
    field_simp
    ring

/-- A span in the middle of a slab extends by vertical lines below and above it to a tangle with
free ends on the two faces of the slab, whose part in a shorter slab round the middle is of
arcs; it has the picture of a span between the faces. -/
theorem exists_straight_tangle_of_span {s t : List (TangleEnd κ)}
    {B : RibbonArrangement κ Coupon (𝓡 3) Space} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    {c k m m' : ℝ} (hB : IsSpan B s t x x' m m') (hkc : k ≤ c) (hkm : -k < m) (hmm : m < m')
    (hmk : m' < k) :
    ∃ G : Tangle κ Coupon,
      (∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ z 1 ∈ Icc (-c) c ∧ |z 2| < 1) ∧
      (∀ i b e, G.endpoint (i, b) = Sum.inr e →
        (G.edge i ((b : ℕ) : ℝ)).proj 1 ∉ Ioo (-c) c) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-c) m} =
        (lineRibbons s x (Icc (-c) m), ∅) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc m' c} =
        (lineRibbons t x' (Icc m' c), ∅) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc m m'} =
        B.picture.restrict {z | z 1 ∈ Icc m m'} ∧
      ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-k) k}).IsOfArcs ∧
      ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s t x x' (-c) c ∧
        A.picture = RibbonPicture.ofGraph G := by
  have key : ∀ c, -c < m → m' < c → ∃ G : Tangle κ Coupon,
      (∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ z 1 ∈ Icc (-c) c ∧ |z 2| < 1) ∧
      (∀ i b e, G.endpoint (i, b) = Sum.inr e →
        (G.edge i ((b : ℕ) : ℝ)).proj 1 ∉ Ioo (-c) c) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-c) m} =
        (lineRibbons s x (Icc (-c) m), ∅) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc m' c} =
        (lineRibbons t x' (Icc m' c), ∅) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc m m'} =
        B.picture.restrict {z | z 1 ∈ Icc m m'} ∧
      ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s t x x' (-c) c ∧
        A.picture = RibbonPicture.ofGraph G := by
    intro c hcm hmc
    obtain ⟨A, hA, hAp⟩ := exists_span_straight (Coupon := Coupon) s hcm hx hxm
    obtain ⟨C, hC, hCp⟩ := exists_span_straight (Coupon := Coupon) t hmc hx' hxm'
    have hAB := hA.sum hB hx.injective hcm hmm
    have hABC := hAB.sum hC hx'.injective (hcm.trans hmm) hmc
    obtain ⟨G, hG, hfree⟩ := hABC.joinable.exists_graph hABC.paired
    obtain ⟨h1, h2⟩ := hA.restrict_picture_sum hB
    obtain ⟨h3, h4⟩ := hAB.restrict_picture_sum hC
    have hsub : ∀ {a b : ℝ}, -c ≤ a → b ≤ m' →
        (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc a b} =
          (A.sum B).picture.restrict {z | z 1 ∈ Icc a b} := fun {a b} ha hb => by
      have hs : {z : Space | z 1 ∈ Icc a b} ⊆ {z | z 1 ∈ Icc (-c) m'} :=
        fun z hz => Icc_subset_Icc ha hb hz
      rw [hG, ← RibbonPicture.restrict_restrict _ hs, h3, RibbonPicture.restrict_restrict _ hs]
    refine ⟨G, fun z hz => hABC.points_mem (hG ▸ hz), fun i b e he => hfree i b e he, ?_, ?_, ?_,
      (A.sum B).sum C, hABC, hG.symm⟩
    · rw [hsub le_rfl hmm.le, h1,
        RibbonPicture.restrict_eq_self (U := {z : Space | z 1 ∈ Icc (-c) m})
          fun z hz => (hA.points_mem hz).2.1, hAp]
    · rw [hG, h4, RibbonPicture.restrict_eq_self (U := {z : Space | z 1 ∈ Icc m' c})
        fun z hz => (hC.points_mem hz).2.1, hCp]
    · rw [hsub hcm.le le_rfl, h2]
  obtain ⟨G, hbox, hfree, hlow, hhigh, hmid, hspan⟩ := key c (by linarith) (by linarith)
  obtain ⟨G₀, hbox₀, -, hlow₀, hhigh₀, hmid₀, -⟩ := key k hkm hmk
  refine ⟨G, hbox, hfree, hlow, hhigh, hmid, ?_, hspan⟩
  obtain ⟨n, b, y, hb, hu, hr⟩ := RibbonPicture.isOfArcs_ofGraph G₀
  refine ⟨n, b, y, hb, hu, Eq.trans (Set.ext fun p => ?_) hr⟩
  have hline : ∀ {l : List (TangleEnd κ)} {z : Fin l.length → ℝ} {J : Set ℝ},
      p ∈ lineRibbons l z J ↔ p ∈ lineRibbons l z univ ∧ p.framed.proj 1 ∈ J := fun {l z J} =>
    ⟨fun ⟨i, y, hy, r, hr, e⟩ =>
      ⟨⟨i, y, trivial, r, hr, e⟩, by rw [e]; simpa [RibbonPoint.framed] using hy⟩,
      fun ⟨⟨i, y, _, r, hr, e⟩, hJ⟩ =>
        ⟨i, y, by rw [e] at hJ; simpa [RibbonPoint.framed] using hJ, r, hr, e⟩⟩
  constructor
  · rintro ⟨hp, hk : p.framed.proj 1 ∈ Icc (-k) k⟩
    rcases le_or_gt (p.framed.proj 1) m with h | h
    · exact ((congrArg RibbonPicture.ribbons hlow₀).symm.subset (hline.2
        ⟨(hline.1 ((congrArg RibbonPicture.ribbons hlow).subset
          ⟨hp, le_trans (by linarith) hk.1, h⟩)).1, hk.1, h⟩)).1
    rcases le_or_gt m' (p.framed.proj 1) with h' | h'
    · exact ((congrArg RibbonPicture.ribbons hhigh₀).symm.subset (hline.2
        ⟨(hline.1 ((congrArg RibbonPicture.ribbons hhigh).subset
          ⟨hp, h', hk.2.trans hkc⟩)).1, h', hk.2⟩)).1
    · exact ((congrArg RibbonPicture.ribbons (hmid.trans hmid₀.symm)).subset
        ⟨hp, h.le, h'.le⟩).1
  · intro hp
    have hk : p.framed.proj 1 ∈ Icc (-k) k := (hbox₀ _ (.inl ⟨p, hp, rfl⟩)).2.1
    refine ⟨?_, hk⟩
    rcases le_or_gt (p.framed.proj 1) m with h | h
    · exact ((congrArg RibbonPicture.ribbons hlow).symm.subset (hline.2
        ⟨(hline.1 ((congrArg RibbonPicture.ribbons hlow₀).subset
          ⟨hp, hk.1, h⟩)).1, le_trans (by linarith) hk.1, h⟩)).1
    rcases le_or_gt m' (p.framed.proj 1) with h' | h'
    · exact ((congrArg RibbonPicture.ribbons hhigh).symm.subset (hline.2
        ⟨(hline.1 ((congrArg RibbonPicture.ribbons hhigh₀).subset
          ⟨hp, h', hk.2⟩)).1, h', hk.2.trans hkc⟩)).1
    · exact ((congrArg RibbonPicture.ribbons (hmid₀.trans hmid.symm)).subset
        ⟨hp, h.le, h'.le⟩).1

/-- A tangle shows the word of a diagram in the middle of a slab and vertical lines at given
places below and above it; its free ends are on the two faces of the slab, its part in a shorter
slab round the middle is of arcs, and it has the picture of a span between the faces. -/
theorem exists_straight_tangle {s t : List (TangleEnd κ)}
    (d : SlicedTangle κ Coupon s t) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    {c k m m' : ℝ} (hkc : k ≤ c) (hkm : -k < m) (hmm : m < m') (hmk : m' < k) :
    ∃ G : Tangle κ Coupon,
      (∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ z 1 ∈ Icc (-c) c ∧ |z 2| < 1) ∧
      (∀ i b e, G.endpoint (i, b) = Sum.inr e →
        (G.edge i ((b : ℕ) : ℝ)).proj 1 ∉ Ioo (-c) c) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-c) m} =
        (lineRibbons s x (Icc (-c) m), ∅) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc m' c} =
        (lineRibbons t x' (Icc m' c), ∅) ∧
      IsWordPicture (RibbonPicture.ofGraph G) d.slices s m m' ∧
      ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-k) k}).IsOfArcs ∧
      ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s t x x' (-c) c ∧
        A.picture = RibbonPicture.ofGraph G := by
  obtain ⟨B, hB, hBw⟩ := exists_span_word d.slices d.isPath hmm hx hx'
    (fun i => abs_lt.1 (hxm i)) fun i => abs_lt.1 (hxm' i)
  obtain ⟨G, hbox, hfree, hlow, hhigh, hmid, harcs⟩ :=
    exists_straight_tangle_of_span hx hxm hx' hxm' hB hkc hkm hmm hmk
  refine ⟨G, hbox, hfree, hlow, hhigh, ?_, harcs⟩
  rw [← isWordPicture_restrict_iff le_rfl le_rfl, hmid, isWordPicture_restrict_iff le_rfl le_rfl]
  exact hBw

end Canon.Skein.RibbonLevel

end
