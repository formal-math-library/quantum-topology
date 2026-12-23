import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BoxMoves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlaneMap
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# A window of levels inside a box

The levels within `w` of `l` cut a window out of the box, a smaller box with the same directions.
A link that holds in the box straight strands through the window, with flat pieces below and above
it and loops at levels, holds a looped row in the window; what replaces the row there is held in
the box between the flat pieces.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- The lines of the plane along the second axis at the positions `x`. -/
def rowLines {k : ℕ} (x : Fin k → ℝ) : Set (ℝ × ℝ) := {p | ∃ i, p.1 = x i}

/-- The straight segments at the positions `x` over the levels within `w` of `l`. -/
def windowLines {k : ℕ} (x : Fin k → ℝ) (l w : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ rowLines x | |p.2 - l| ≤ w}

/-- The plane carried onto itself so that the levels in `[-1, 1]` go to those within `w` of `l`. -/
def windowPlane (l w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, l + w * p.2)

/-- Space carried onto itself so that the box goes to the window within `w` of the level `l`. -/
def windowMap (l w : ℝ) : Space → Space := planeMap (0, l) 1 0 0 w

variable {k : ℕ} {x : Fin k → ℝ} {l w : ℝ} {S T : Set (ℝ × ℝ)}

/-- A looped row is the lift of its lines with the loops. -/
lemma loopedRow_eq (x : Fin k → ℝ) (τ : Finset ℝ) :
    loopedRow x τ = planarLift (rowLines x) ∪ ⋃ t ∈ τ, meridianAt t := by
  rw [loopedRow]
  congr 1
  ext q
  simp [lineSet, planarLift, rowLines, eq_comm]

/-- A change of levels moves flat points in the plane. -/
lemma levelMove_image_planarLift (ψ : ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    levelMove ψ '' planarLift S = planarLift ((fun p => (p.1, ψ p.2)) '' S) := by
  ext q
  constructor
  · rintro ⟨p, ⟨hS, h2, hv⟩, rfl⟩
    exact ⟨⟨_, hS, rfl⟩, h2, hv⟩
  · rintro ⟨⟨p, hp, e⟩, h2, hv⟩
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    simp only at e0 e1
    refine ⟨((!₂[p.1, p.2, 0] : Space), vertical), ⟨hp, rfl, rfl⟩, Prod.ext ?_ hv.symm⟩
    ext i
    fin_cases i <;> simp [levelMove, h2, e0, e1]

/-- Flat points of the box. -/
lemma inBox_planarLift (S : Set (ℝ × ℝ)) :
    inBox (planarLift S) = planarLift {p ∈ S | |p.1| < 1 ∧ |p.2| < 1} := by
  ext q
  constructor
  · rintro ⟨⟨hS, h2, hv⟩, hb⟩
    exact ⟨⟨hS, hb 0, hb 1⟩, h2, hv⟩
  · rintro ⟨⟨hS, h0, h1⟩, h2, hv⟩
    refine ⟨⟨hS, h2, hv⟩, fun i => ?_⟩
    fin_cases i
    exacts [h0, h1, show |q.1 2| < 1 by rw [h2]; norm_num]

/-- The framed points of the box in a union are those in its parts. -/
lemma inBox_union (P Q : Set (Space × Space)) : inBox (P ∪ Q) = inBox P ∪ inBox Q :=
  ext fun _ => or_and_right

/-- Flat pieces that agree in the box are held alike. -/
lemma inBox_planarLift_congr (h : ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → (p ∈ S ↔ p ∈ T)) :
    inBox (planarLift S) = inBox (planarLift T) := by
  rw [inBox_planarLift, inBox_planarLift]
  congr 1
  ext p
  exact ⟨fun hp => ⟨(h p hp.2.1 hp.2.2).1 hp.1, hp.2⟩, fun hp => ⟨(h p hp.2.1 hp.2.2).2 hp.1, hp.2⟩⟩

/-- The points of a window. -/
lemma mem_image_windowMap (hw : 0 < w) (hlw : |l| + w ≤ 1) {p : Space} :
    p ∈ windowMap l w '' modelBox ↔ p ∈ modelBox ∧ |p 1 - l| < w := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : |w * u 1| < w := by
      rw [abs_mul, abs_of_pos hw]; exact mul_lt_of_lt_one_right hw (hu 1)
    refine ⟨fun i => ?_, by simpa [windowMap] using h1⟩
    fin_cases i
    · simpa [windowMap] using hu 0
    · simp [windowMap]
      linarith [abs_add_le l (w * u 1)]
    · simpa [windowMap] using hu 2
  · rintro ⟨hp, hl⟩
    refine ⟨!₂[p 0, (p 1 - l) / w, p 2], fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using hp 0
      · simpa [abs_div, abs_of_pos hw, div_lt_one hw] using hl
      · simpa using hp 2
    · ext i
      fin_cases i <;> simp [windowMap]
      field_simp
      ring

/-- The window moves level framed points by changing their levels. -/
lemma chartPush_windowMap (hw : w ≠ 0) {Q : Set (Space × Space)}
    (hQ : ∀ q ∈ Q, q.2 1 = 0) :
    chartPush (windowMap l w) Q = levelMove (fun y => l + w * y) '' inBox Q := by
  refine image_congr fun q hq => Prod.ext ?_ ?_
  · ext i; fin_cases i <;> simp [windowMap, levelMove]
  · show fderiv ℝ (windowMap l w) q.1 q.2 = q.2
    rw [windowMap, planeMap_eq (by simpa using hw), fderiv_const_add,
      ContinuousLinearEquiv.fderiv]
    ext i
    fin_cases i <;> simp [planeLinear, hQ q hq.1]

/-- The loops are level framed points. -/
lemma level_of_mem_loopedRow {τ : Finset ℝ} {q : Space × Space} (h : q ∈ loopedRow x τ) :
    q.2 1 = 0 := by
  rcases h with ⟨-, -, hv⟩ | h
  · rw [hv]; simp [vertical]
  · obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 h
    exact (axisRadiusSq_of_mem_meridianAt ht).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L W : FramedLink I M} {Lo Up : Set (ℝ × ℝ)} {Sin Sout : Finset ℝ}
  {S' : Set (Space × Space)}

variable (I) in
/-- The framed points outside a window of a link that holds flat pieces below and above straight
strands, and loops at levels outside it. -/
def windowRest (φ : Space → M) (C : Set (TangentBundle I M)) (x : Fin k → ℝ) (l w : ℝ)
    (Lo Up : Set (ℝ × ℝ)) (Sout : Finset ℝ) : Set (TangentBundle I M) :=
  boxRest I φ (windowMap l w) C
    (planarLift (Lo ∪ windowLines x l w ∪ Up) ∪ ⋃ t ∈ Sout, meridianAt t)

/-- A link that holds straight strands with loops in a window, flat pieces below and above and
loops outside holds the looped row in the window. -/
lemma HoldsInBox.pullback_window (hφ : IsPositiveEmbedding o φ) (hw : 0 < w) (hlw : |l| + w ≤ 1)
    (hLo : ∀ p ∈ Lo, p.2 ≤ l - w) (hUp : ∀ p ∈ Up, l + w ≤ p.2)
    (hin : ∀ t ∈ Sin, |t| < 1) (hout : ∀ t ∈ Sout, w ≤ |t - l|)
    (h : HoldsInBox φ C (planarLift (Lo ∪ windowLines x l w ∪ Up) ∪
      ⋃ t ∈ Sout ∪ Sin.image (fun y => l + w * y), meridianAt t) L) :
    HoldsInBox (φ ∘ windowMap l w) (windowRest I φ C x l w Lo Up Sout) (loopedRow x Sin) L := by
  set Q₀ := planarLift (Lo ∪ windowLines x l w ∪ Up) ∪ ⋃ t ∈ Sout, meridianAt t
  set Q₁ := ⋃ t ∈ Sin.image (fun y => l + w * y), meridianAt t
  have hsplit : planarLift (Lo ∪ windowLines x l w ∪ Up) ∪
      ⋃ t ∈ Sout ∪ Sin.image (fun y => l + w * y), meridianAt t = Q₀ ∪ Q₁ := by
    rw [Finset.set_biUnion_union, ← union_assoc]
  rw [hsplit] at h
  have hmem : ∀ q : Space × Space, q.1 ∈ windowMap l w '' modelBox ↔
      q.1 ∈ modelBox ∧ |q.1 1 - l| < w := fun q => mem_image_windowMap hw hlw
  have hwin : ∀ t ∈ Sin, |(l + w * t) - l| < w := fun t ht => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw (hin t ht)
  have hrest : boxRest I φ (windowMap l w) C (Q₀ ∪ Q₁) = boxRest I φ (windowMap l w) C Q₀ := by
    refine congrArg (fun X => C ∪ framed I φ '' X) (ext fun q => ?_)
    constructor
    · rintro ⟨⟨hq | hq, hb⟩, hn⟩
      · exact ⟨⟨hq, hb⟩, hn⟩
      · simp only [Q₁, mem_iUnion, exists_prop, Finset.mem_image] at hq
        obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
        refine absurd ((hmem q).2 ⟨hb, ?_⟩) hn
        rw [(axisRadiusSq_of_mem_meridianAt hq).2.1]
        exact hwin t ht
    · exact fun hq => ⟨⟨.inl hq.1.1, hq.1.2⟩, hq.2⟩
  have hS : levelMove (fun y => l + w * y) '' inBox (loopedRow x Sin) =
      {q ∈ Q₀ ∪ Q₁ | q.1 ∈ windowMap l w '' modelBox} := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
      refine ⟨?_, (hmem _).2 ⟨fun i => ?_, ?_⟩⟩
      · rcases hp with ⟨hX, h2, hv⟩ | hp
        · refine .inl (.inl ⟨.inl (.inr ⟨?_, ?_⟩), h2, hv⟩)
          · obtain ⟨i, -, e⟩ := Finset.mem_image.1 hX
            exact ⟨i, e.symm⟩
          · show |l + w * p.1 1 - l| ≤ w
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
            exact mul_le_of_le_one_right hw.le (hb 1).le
        · obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 hp
          refine .inr (mem_iUnion₂.2 ⟨l + w * t, Finset.mem_image_of_mem _ ht, ?_⟩)
          exact levelMove_image_meridianAt (fun y => l + w * y) t ▸ mem_image_of_mem _ hp
      · have h1 : |w * p.1 1| < w := by
          rw [abs_mul, abs_of_pos hw]; exact mul_lt_of_lt_one_right hw (hb 1)
        fin_cases i
        · exact hb 0
        · show |l + w * p.1 1| < 1
          linarith [abs_add_le l (w * p.1 1)]
        · exact hb 2
      · show |l + w * p.1 1 - l| < w
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
        exact mul_lt_of_lt_one_right hw (hb 1)
    · rintro ⟨hq, hU⟩
      obtain ⟨hb, hl⟩ := (hmem q).1 hU
      obtain ⟨hl1, hl2⟩ := abs_lt.1 hl
      have hex : ∀ p : Space × Space, levelMove (fun y => l + w * y) p = q → p.1 ∈ modelBox := by
        rintro p rfl i
        fin_cases i
        · exact hb 0
        · have h1 : |w * p.1 1| < w := by simpa [levelMove] using hl
          rw [abs_mul, abs_of_pos hw] at h1
          exact lt_of_mul_lt_mul_left (by simpa using h1) hw.le
        · exact hb 2
      rcases hq with (⟨hS, h2, hv⟩ | hq) | hq
      · obtain ⟨i, hi⟩ : ∃ i, q.1 0 = x i := by
          rcases hS with (hS | hS) | hS
          · linarith [hLo _ hS]
          · exact hS.1
          · linarith [hUp _ hS]
        have e : levelMove (fun y => l + w * y)
            ((!₂[q.1 0, (q.1 1 - l) / w, q.1 2] : Space), q.2) = q := by
          refine Prod.ext ?_ rfl
          ext j; fin_cases j <;> simp [levelMove]
          field_simp
          ring
        exact ⟨(!₂[q.1 0, (q.1 1 - l) / w, q.1 2], q.2),
            ⟨.inl ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi.symm⟩, h2, hv⟩,
          hex _ e⟩, e⟩
      · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
        rw [(axisRadiusSq_of_mem_meridianAt hq).2.1] at hl
        linarith [hout t ht]
      · simp only [Q₁, mem_iUnion, exists_prop, Finset.mem_image] at hq
        obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
        obtain ⟨p, hp, e⟩ : q ∈ levelMove (fun y => l + w * y) '' meridianAt t := by
          rw [levelMove_image_meridianAt]; exact hq
        exact ⟨p, ⟨.inr (mem_iUnion₂.2 ⟨t, ht, hp⟩), hex p e⟩, e⟩
  show HoldsInBox (φ ∘ windowMap l w) (boxRest I φ (windowMap l w) C Q₀) (loopedRow x Sin) L
  rw [← hrest]
  refine h.pullback hφ.2.1 hφ.1.injective ?_ (fun p hp => ((mem_image_windowMap hw hlw).1 hp).1) ?_
  · exact contMDiff_iff_contDiff.1 (isPositiveEmbedding_planeMap (by simpa using hw)).2.1
  · rw [chartPush_windowMap hw.ne' fun q hq => level_of_mem_loopedRow hq, hS]

/-- Flat points held in a window in place of the strands are held in the box between the flat
pieces. -/
lemma HoldsInBox.pushforward_window (hφ : IsPositiveEmbedding o φ) (hC : HoldsInBox φ C S' L)
    (hw : 0 < w) (hlw : |l| + w ≤ 1) (hLo : ∀ p ∈ Lo, p.2 ≤ l - w) (hUp : ∀ p ∈ Up, l + w ≤ p.2)
    (hends : ∀ p ∈ windowLines x l w, |p.2 - l| = w → p ∈ Lo ∪ Up)
    (hout : ∀ t ∈ Sout, w ≤ |t - l|)
    (hT : ∀ p ∈ T, |p.1| < 1 ∧ |p.2| ≤ 1 ∧ (|p.2| = 1 → windowPlane l w p ∈ Lo ∪ Up))
    (h : HoldsInBox (φ ∘ windowMap l w) (windowRest I φ C x l w Lo Up Sout) (planarLift T) W) :
    HoldsInBox φ C
      (planarLift (Lo ∪ windowPlane l w '' T ∪ Up) ∪ ⋃ t ∈ Sout, meridianAt t) W := by
  set Q₀ := planarLift (Lo ∪ windowLines x l w ∪ Up) ∪ ⋃ t ∈ Sout, meridianAt t
  have hsm : ContDiff ℝ ∞ (windowMap l w) :=
    contMDiff_iff_contDiff.1 (isPositiveEmbedding_planeMap (by simpa using hw)).2.1
  have hmem : ∀ q : Space × Space, q.1 ∈ windowMap l w '' modelBox ↔
      q.1 ∈ modelBox ∧ |q.1 1 - l| < w := fun q => mem_image_windowMap hw hlw
  have hh : HoldsInBox φ C
      ({q ∈ Q₀ | q.1 ∉ windowMap l w '' modelBox} ∪ chartPush (windowMap l w) (planarLift T)) W :=
          by
    refine ⟨hC.1, ?_⟩
    rw [h.2, image_framed_comp_chart hφ.2.1 hsm, windowRest, boxRest, union_assoc, ← image_union]
    congr 2
    ext q
    constructor
    · rintro (⟨⟨hq, hb⟩, hU⟩ | hq)
      · exact ⟨.inl ⟨hq, hU⟩, hb⟩
      · exact ⟨.inr hq, ((hmem q).1 (fst_mem_of_mem_chartPush hq)).1⟩
    · rintro ⟨⟨hq, hU⟩ | hq, hb⟩
      · exact .inl ⟨⟨hq, hb⟩, hU⟩
      · exact .inr hq
  have hlev : ∀ q ∈ planarLift T, q.2 1 = 0 := fun q hq => by rw [hq.2.2]; simp [vertical]
  refine hh.congr ?_
  rw [chartPush_windowMap hw.ne' hlev, inBox_planarLift, levelMove_image_planarLift]
  ext q
  constructor
  · rintro ⟨⟨hq | hq, hU⟩ | hq, hb⟩
    · obtain ⟨hS, h2, hv⟩ := hq
      refine ⟨.inl ⟨?_, h2, hv⟩, hb⟩
      rcases hS with (hS | hS) | hS
      · exact .inl (.inl hS)
      · have hge : w ≤ |q.1 1 - l| := not_lt.1 fun hlt => hU ((hmem q).2 ⟨hb, hlt⟩)
        exact (hends _ hS (le_antisymm hS.2 hge)).elim (fun h => .inl (.inl h)) .inr
      · exact .inr hS
    · exact ⟨.inr hq, hb⟩
    · obtain ⟨⟨p, ⟨hp, -⟩, e⟩, h2, hv⟩ := hq
      exact ⟨.inl ⟨.inl (.inr ⟨p, hp, e⟩), h2, hv⟩, hb⟩
  · rintro ⟨⟨hS, h2, hv⟩ | hq, hb⟩
    · have houtside : ∀ {p}, p = (q.1 0, q.1 1) → p ∈ Lo ∪ Up →
          q.1 ∉ windowMap l w '' modelBox := fun {p} e hp hU => by
        obtain ⟨-, hl⟩ := (hmem q).1 hU
        obtain ⟨h1, h2⟩ := abs_lt.1 hl
        rcases hp with hp | hp
        · have := hLo p hp; rw [e] at this; linarith
        · have := hUp p hp; rw [e] at this; linarith
      rcases hS with (hS | ⟨p, hp, e⟩) | hS
      · exact ⟨.inl ⟨.inl ⟨.inl (.inl hS), h2, hv⟩, houtside rfl (.inl hS)⟩, hb⟩
      · obtain ⟨hp0, hp1, hend⟩ := hT p hp
        rcases hp1.lt_or_eq with hp1 | hp1
        · exact ⟨.inr ⟨⟨p, ⟨hp, hp0, hp1⟩, e⟩, h2, hv⟩, hb⟩
        · rcases hend hp1 with hS | hS <;> rw [show windowPlane l w p = (q.1 0, q.1 1) from e] at hS
          · exact ⟨.inl ⟨.inl ⟨.inl (.inl hS), h2, hv⟩, houtside rfl (.inl hS)⟩, hb⟩
          · exact ⟨.inl ⟨.inl ⟨.inr hS, h2, hv⟩, houtside rfl (.inr hS)⟩, hb⟩
      · exact ⟨.inl ⟨.inl ⟨.inr hS, h2, hv⟩, houtside rfl (.inr hS)⟩, hb⟩
    · refine ⟨.inl ⟨.inr hq, fun hU => ?_⟩, hb⟩
      obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
      have hl := ((hmem q).1 hU).2
      rw [(axisRadiusSq_of_mem_meridianAt hq).2.1] at hl
      linarith [hout t ht]

end Canon.Skein.Encircling

end
