import Canon.Other.Proofs.Lemmas.Skein.Encircling.ChartPiece
import Canon.Other.Proofs.Lemmas.Skein.Encircling.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving one crossing of strands in a box

If near the crossing of a slanted strand with a vertical one a link holds just these two, then up
to links that meet the level of the crossing in two points fewer it is a power of the parameter
times the link in which the two strands have been exchanged for two arcs that are graphs.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- The path of the slanted strand of a crossing. -/
def slantPath (over : Bool) (k x₀ y₀ y : ℝ) : ℝ × ℝ := (x₀ + k * (y - y₀), slantHeight over)

/-- The position along a crossing of the point at the height `y`. -/
def crossingPos (δ y₀ y : ℝ) : ℝ := (y - y₀) / δ

/-- The two arcs of a resolved crossing, for the signs `σ = 1` and `σ = -1`. -/
def arcPath (over : Bool) (k δ x₀ y₀ σ y : ℝ) : ℝ × ℝ :=
  (x₀ + k * δ * ((crossingPos δ y₀ y + σ * smoothingWidth (crossingPos δ y₀ y)) / 2),
    upperHeight over - bend (((crossingPos δ y₀ y +
      (if over then σ else -σ) * smoothingWidth (crossingPos δ y₀ y)) / 2) ^ 2))

/-- The model of the smoothing into two graphs. -/
def graphModel (e : ℝ) : Set Space :=
  {p | |p 0 - e * p 1| = smoothingWidth (p 0 + e * p 1) ∧ p 2 = 0}

/-- The model of the smoothing that misses the level of the crossing. -/
def turnModel (e : ℝ) : Set Space :=
  {p | |p 0 + e * p 1| = smoothingWidth (p 0 - e * p 1) ∧ p 2 = 0}

variable {over : Bool} {e k δ x₀ y₀ : ℝ}

/-- The framed points that a vertically framed model gives in the box of a crossing. -/
def chartSet (over : Bool) (e k δ x₀ y₀ : ℝ) (S : Set Space) : Set (Space × Space) :=
  (fun p => (crossingChart over e k δ x₀ y₀ p, vertical)) '' (S ∩ modelBox)

namespace IsCrossing

variable (hX : IsCrossing over e k δ x₀ y₀)
include hX

omit hX in
lemma mem_chartSet {S : Set Space} {P : Set (Space × Space)}
    (h : ∀ p ∈ modelBox, p ∈ S ↔ (crossingChart over e k δ x₀ y₀ p, vertical) ∈ P)
    (hP : ∀ q ∈ P, q.2 = vertical) :
    chartSet over e k δ x₀ y₀ S =
      {q ∈ P | q.1 ∈ crossingChart over e k δ x₀ y₀ '' modelBox} := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨p, ⟨hS, hp⟩, hpe⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpe
    exact ⟨(h p hp).1 hS, p, hp, rfl⟩
  · rintro ⟨hq, p, hp, rfl⟩
    obtain rfl : v = vertical := hP _ hq
    exact ⟨p, ⟨(h p hp).2 hq, hp⟩, rfl⟩

omit hX in
lemma height_eq_iff {p : Space} {a : ℝ} (ha : |a| ≤ 1 / 15) :
    crossingHeight (p 2 - bend (p 0 ^ 2)) = a ↔ p 2 - bend (p 0 ^ 2) = a := by
  conv_lhs => rw [← crossingHeight_eq_self ha]
  exact crossingHeight_injective.eq_iff

lemma chartSet_crossingModel : chartSet over e k δ x₀ y₀ crossingModel =
    {q ∈ graphSet (slantPath over k x₀ y₀) ∪ graphSet (fun _ => (x₀, 0)) |
      q.1 ∈ crossingChart over e k δ x₀ y₀ '' modelBox} := by
  refine mem_chartSet (fun p hp => ?_) fun q hq => hq.elim (·.2.2) (·.2.2)
  obtain ⟨c0, c1, c2⟩ := image_coords (over := over) (e := e) (k := k) (δ := δ) (x₀ := x₀)
    (y₀ := y₀) (p := p)
  have hb : |(-(1 / 16) : ℝ)| ≤ 1 / 15 := by norm_num
  have h0 : |(0 : ℝ)| ≤ 1 / 15 := by norm_num
  have hkδ : k * δ ≠ 0 := mul_ne_zero hX.slope_ne_zero hX.pos.ne'
  have hee := hX.sign_mul_self
  have he : e ≠ 0 := fun h => by simp [h] at hee
  have hbend : bend (0 ^ 2) = 1 / 16 := by simp [bend, Real.smoothTransition.one_of_one_le]
  have hx : ∀ t, crossingChart over e k δ x₀ y₀ p 0 = x₀ + k * (crossingChart over e k δ x₀ y₀ p 1
      - y₀) + t ↔ k * δ * (if over then p 0 else e * p 1) = k * δ * (p 0 + e * p 1) + t := fun t =>
    by rw [← c0, c1]; constructor <;> intro h <;> linarith
  simp only [crossingModel, mem_union, mem_ofPred_eq, graphSet, slantPath, and_true]
  rw [show x₀ + k * (crossingChart over e k δ x₀ y₀ p 1 - y₀) =
      x₀ + k * (crossingChart over e k δ x₀ y₀ p 1 - y₀) + 0 from (add_zero _).symm, hx, add_zero,
    mul_right_inj' hkδ, c2, show (crossingChart over e k δ x₀ y₀ p 0 = x₀) ↔
      (if over then p 0 else e * p 1) = 0 by
        rw [← sub_eq_zero, c0, mul_eq_zero, or_iff_right hkδ]]
  cases over
  · simp only [upperHeight, slantHeight, Bool.false_eq_true, if_false, zero_add,
      height_eq_iff hb, height_eq_iff h0, right_eq_add, mul_eq_zero, he, false_or]
    refine or_comm.trans (or_congr ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
      (and_congr_right fun _ => sub_eq_zero.symm))
    · rw [h.1, h.2, hbend]; norm_num
    · have := h.2; rw [h.1, hbend] at this; linarith
  · simp only [upperHeight, slantHeight, if_true, left_eq_add, mul_eq_zero, he, false_or,
      add_eq_left, height_eq_iff h0, ← eq_sub_iff_add_eq', zero_sub, height_eq_iff hb, sub_eq_zero]
    refine or_congr Iff.rfl ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · rw [h.1, h.2, hbend]; norm_num
    · have := h.2; rw [h.1, hbend] at this; linarith

lemma chartSet_graphModel : chartSet over e k δ x₀ y₀ (graphModel e) =
    {q ∈ graphSet (arcPath over k δ x₀ y₀ 1) ∪ graphSet (arcPath over k δ x₀ y₀ (-1)) |
      q.1 ∈ crossingChart over e k δ x₀ y₀ '' modelBox} := by
  refine mem_chartSet (fun p hp => ?_) fun q hq => hq.elim (·.2.2) (·.2.2)
  obtain ⟨c0, c1, c2⟩ := image_coords (over := over) (e := e) (k := k) (δ := δ) (x₀ := x₀)
    (y₀ := y₀) (p := p)
  have hkδ : k * δ ≠ 0 := mul_ne_zero hX.slope_ne_zero hX.pos.ne'
  have hw : crossingPos δ y₀ (crossingChart over e k δ x₀ y₀ p 1) = p 0 + e * p 1 := by
    rw [crossingPos, c1, mul_div_cancel_left₀ _ hX.pos.ne']
  have hsign : ∀ σ : ℝ,
      ((crossingChart over e k δ x₀ y₀ p, vertical) ∈ graphSet (arcPath over k δ x₀ y₀ σ)) ↔
        p 0 - e * p 1 = (if over then σ else -σ) * smoothingWidth (p 0 + e * p 1) ∧ p 2 = 0 := fun σ
            => by
    have hh : ∀ t, |-bend (t ^ 2)| ≤ 1 / 15 := fun t => by
      simpa [zero_sub] using (bend_sq_mem t).le
    simp only [graphSet, mem_ofPred_eq, arcPath, hw, and_true, c2]
    rw [← sub_eq_iff_eq_add', c0, mul_right_inj' hkδ, sub_eq_add_neg (upperHeight over),
      add_right_inj, height_eq_iff (hh _)]
    refine ⟨fun ⟨h0, h2⟩ => ?_, fun ⟨h0, h2⟩ => ⟨?_, ?_⟩⟩
    · cases over <;> simp only [Bool.false_eq_true, if_false, if_true] at h0 h2 ⊢
      · have hp0 : (p 0 + e * p 1 + -σ * smoothingWidth (p 0 + e * p 1)) / 2 = p 0 := by linarith
        rw [hp0] at h2
        exact ⟨by linarith, by linarith⟩
      · rw [← h0] at h2
        exact ⟨by linarith, by linarith⟩
    · cases over <;> simp only [Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;> linarith
    · rw [← h0, h2]; ring_nf
  simp only [graphModel, mem_union, hsign, mem_ofPred_eq]
  rw [abs_eq (smoothingWidth_pos _).le]
  cases over <;> simp only [Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, neg_neg,
    or_and_right]
  exact or_comm

/-- The other smoothing misses the level of the crossing. -/
lemma chartSet_turnModel_level {q : Space × Space}
    (hq : q ∈ chartSet over e k δ x₀ y₀ (turnModel e)) : q.1 1 ≠ y₀ := by
  obtain ⟨p, ⟨⟨h, -⟩, -⟩, rfl⟩ := hq
  intro e'
  rw [← sub_eq_zero, image_coords.2.1, mul_eq_zero, or_iff_right hX.pos.ne'] at e'
  rw [e', abs_zero] at h
  exact (smoothingWidth_pos _).ne h

end IsCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {Q : Set (Space × Space)} {L : FramedLink I M}

/-- In the planes of the models the chart keeps the framing vertical. -/
lemma chartImage_crossingChart {S : Set Space}
    (hS : ∀ p ∈ S ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15) :
    chartImage (crossingChart over e k δ x₀ y₀) S = chartSet over e k δ x₀ y₀ S :=
  image_congr fun p hp => Prod.ext rfl (IsCrossing.fderiv_vertical (hS p hp))

/-- **One crossing.** A link that holds just a slanted and a vertical strand in the box of a
crossing is, up to the span of the links with two points fewer on a level, a power of the
parameter times the link with the two arcs that are graphs. -/
theorem exists_resolved [T2Space M] (hφ : IsPositiveEmbedding o φ) {R : Type*} [CommRing R]
    (A : Rˣ) {ν : ℤ} (hν : ν = 1 ∨ ν = -1) (hX : IsCrossing over (ν : ℝ) k δ x₀ y₀)
    (hL : HoldsInBox φ C Q L)
    (hQ : {q ∈ Q | q.1 ∈ crossingChart over (ν : ℝ) k δ x₀ y₀ '' modelBox} =
      {q ∈ graphSet (slantPath over k x₀ y₀) ∪ graphSet (fun _ => (x₀, 0)) |
        q.1 ∈ crossingChart over (ν : ℝ) k δ x₀ y₀ '' modelBox})
    {n : ℕ} {P : Finset Space}
    (hP : ∀ q ∈ inBox Q, q.1 1 = y₀ → q.1 ∉ crossingChart over (ν : ℝ) k δ x₀ y₀ '' modelBox →
      q.1 ∈ P)
    (hn : P.card + 2 ≤ n) :
    ∃ L', HoldsInBox φ C
        ({q ∈ Q | q.1 ∉ crossingChart over (ν : ℝ) k δ x₀ y₀ '' modelBox} ∪
          {q ∈ graphSet (arcPath over k δ x₀ y₀ 1) ∪ graphSet (arcPath over k δ x₀ y₀ (-1)) |
            q.1 ∈ crossingChart over (ν : ℝ) k δ x₀ y₀ '' modelBox}) L' ∧
      SkeinModule.mk o R A L - ((A ^ ν : Rˣ) : R) • SkeinModule.mk o R A L' ∈
        fewerSpan o R A φ C n := by
  set ψ := crossingChart over (ν : ℝ) k δ x₀ y₀ with hψdef
  set U := ψ '' modelBox with hU
  set Q₀ := {q ∈ Q | q.1 ∉ U} with hQ₀
  have hsub : U ⊆ modelBox := hX.image_subset
  have hψ : IsPositiveEmbedding o (φ ∘ ψ) :=
    hX.isPositiveEmbedding.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  -- how a model in the small cube sits in the box
  have hmodel : ∀ {S : Set Space}, (∀ p ∈ S ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15) →
      ∀ L' : FramedLink I M, AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox Q₀) S L' →
        HoldsInBox φ C (Q₀ ∪ chartSet over (ν : ℝ) k δ x₀ y₀ S) L' := fun {S} hS L' h =>
    chartImage_crossingChart hS ▸
      holdsInBox_of_agreesWith_chart hL.1 hφ.2.1 contDiff_crossingChart hsub h
  have hcrossS : ∀ p ∈ crossingModel ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15 := by
    rintro p ⟨⟨-, h⟩ | ⟨h, h'⟩, -⟩
    · rw [h, sub_self]; norm_num
    · rw [h, h']; exact bend_sq_mem 0
  have hflat : ∀ {S : Set Space}, (∀ p ∈ S, p 2 = 0) →
      ∀ p ∈ S ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15 := fun hS p hp => by
    rw [hS p hp.1]; exact bend_sq_mem _
  have hC : AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox Q₀) crossingModel L :=
    hL.agreesWith_chart hφ.2.1 hφ.1.injective contDiff_crossingChart hsub
      (by rw [chartImage_crossingChart hcrossS, hX.chartSet_crossingModel, ← hQ])
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hψ hC
  have hrel := SkeinModule.mk_kauffmanTriple (R := R) (A := A) ⟨_, _, hψ, hC, hA, hB⟩
  -- the smoothing that misses the level
  have hspan : ∀ {S : Set Space} {L' : FramedLink I M}, S = turnModel (ν : ℝ) →
      AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox Q₀) S L' →
      SkeinModule.mk o R A L' ∈ fewerSpan o R A φ C n := fun {S L'} hS h => by
    subst hS
    refine (hmodel (hflat fun p hp => hp.2) L' h).mk_mem_fewerSpan hφ.1.injective (c := y₀)
      ((le_add_of_nonneg_right (by linarith [hX.pos])).trans_lt hX.snd_lt) ?_ hn
    rintro q ⟨hq | hq, hb⟩ hy
    · exact hP q ⟨hq.1, hb⟩ hy hq.2
    · exact absurd hy (hX.chartSet_turnModel_level hq)
  have hgraph : ∀ {S : Set Space} {L' : FramedLink I M}, S = graphModel (ν : ℝ) →
      AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox Q₀) S L' →
      HoldsInBox φ C (Q₀ ∪ {q ∈ graphSet (arcPath over k δ x₀ y₀ 1) ∪
        graphSet (arcPath over k δ x₀ y₀ (-1)) | q.1 ∈ U}) L' := fun {S L'} hS h => by
    subst hS
    rw [← hX.chartSet_graphModel]
    exact hmodel (hflat fun p hp => hp.2) L' h
  rcases hν with rfl | rfl
  · refine ⟨LA, hgraph ?_ hA, ?_⟩
    · ext p; rw [mem_smoothingModelA_iff]; simp [graphModel]
    · rw [hrel, zpow_one, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (hspan (by
        ext p; rw [mem_smoothingModelB_iff]; simp [turnModel]) hB)
  · refine ⟨LB, hgraph ?_ hB, ?_⟩
    · ext p; rw [mem_smoothingModelB_iff]; simp [graphModel, sub_eq_add_neg]
    · rw [hrel, zpow_neg_one, add_sub_cancel_right]
      exact Submodule.smul_mem _ _ (hspan (by
        ext p; rw [mem_smoothingModelA_iff]; simp [turnModel, sub_eq_add_neg]) hA)

end Canon.Skein.Encircling
