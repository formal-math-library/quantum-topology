import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.BallPosition
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedUp
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.TurnedColumn

/-!
# Graphs that differ in a cube as drawings with common surroundings

Closed graphs in space that agree off the cube, show there drawings of sliced diagrams and go
straight on below and above it are isotopic to drawings of closed diagrams that differ only in one
middle, where they show their diagrams with vertical strands to the right. The cube is shrunk into
a small ball, the ball turned to the lower half space and the rest drawn below and above the slab
that the cube has become.

## Main results

* `Canon.Skein.exists_common_surroundings`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (restrict_ribbonSet)
open BallHalfSpace (halfSpaceMap)
open BallPosition (turned low high)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The prolonged cube holds its picture off the sides. -/
lemma bounded_prolonged {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {η δ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (hin : ∀ z ∈ (P.restrict {z | ∀ k, |z k| ≤ 1}).points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1)
    (hs : IsStraightRow P s x (-(1 + δ)) (-1)) (ht : IsStraightRow P t x' 1 (1 + δ)) :
    ∀ z ∈ (P.restrict (columnBox (-(1 + η)) (1 + η))).points,
      |z 0| < 1 ∧ |z 1| ≤ 1 + η ∧ |z 2| < 1 := by
  have hcube : ∀ z : Space, |z 0| ≤ 1 → |z 1| ≤ 1 → |z 2| ≤ 1 → ∀ k, |z k| ≤ 1 :=
    fun z h0 h1 h2 k => by
      fin_cases k
      exacts [h0, h1, h2]
  rintro z (hz | hz)
  · rw [restrict_ribbonSet] at hz
    obtain ⟨hz, h0, h2, h1⟩ := hz
    by_cases hin1 : |z 1| ≤ 1
    · obtain ⟨a, b, c⟩ := hin z (.inl (by
        rw [restrict_ribbonSet]; exact ⟨hz, hcube z h0 hin1 h2⟩))
      exact ⟨a, b.trans (by linarith), c⟩
    refine (lt_abs.1 (not_le.1 hin1)).elim (fun hgt => ?_) fun hlt => ?_
    · obtain ⟨j, hj⟩ := ht.exists_place hz ⟨h0, h2, hgt.le, h1.2.trans (by linarith)⟩
      exact ⟨by rw [hj]; simpa using ht.abs_lt j, abs_le.2 h1, by rw [hj]; simp⟩
    · obtain ⟨j, hj⟩ := hs.exists_place hz ⟨h0, h2, by linarith [h1.1], by linarith⟩
      exact ⟨by rw [hj]; simpa using hs.abs_lt j, abs_le.2 h1, by rw [hj]; simp⟩
  · obtain ⟨q, ⟨hq, p, h0, h2, h1⟩, p', rfl⟩ := mem_iUnion₂.1 hz
    have hC : q ∈ (P.restrict {z | ∀ k, |z k| ≤ 1}).coupons := ⟨hq, p, hcube _ h0
      (le_of_not_gt fun hgt => (lt_abs.1 hgt).elim
        (fun hgt => eq_empty_iff_forall_notMem.1 ht.coupons q
          ⟨hq, p, h0, h2, hgt.le, h1.2.trans (by linarith)⟩)
        fun hlt => eq_empty_iff_forall_notMem.1 hs.coupons q
          ⟨hq, p, h0, h2, by linarith [h1.1], by linarith⟩) h2⟩
    obtain ⟨a, b, c⟩ := hin _ (.inr (mem_iUnion₂.2 ⟨q, hC, p', rfl⟩))
    exact ⟨a, b.trans (by linarith), c⟩

/-- A graph in ball position is isotopic to one with the turned picture. -/
lemma exists_turned_graph {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    {x' : Fin t.length → ℝ} {ρ σ η : ℝ} {Ψ : AmbientIsotopy}
    (h : BallPosition T P s t x x' ρ σ η Ψ) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, T.IsIsotopic T' ∧
      RibbonPicture.ofGraph T'.1 = turned T Ψ := by
  have hd : ∀ Φ : AmbientIsotopy, Differentiable ℝ (Φ.toFun 1) := fun Φ =>
    (Φ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  obtain ⟨V, hV, hVeq⟩ := T.exists_moved_ambient Ψ
  have hmem : ∀ y ∈ V.1.image, ∃ w ∈ (RibbonPicture.ofGraph T.1).points, Ψ.toFun 1 w = y := by
    intro y hy
    rw [← RibbonPicture.points_ofGraph, hVeq, RibbonPicture.points_map] at hy
    exact hy
  obtain ⟨χ, hχ⟩ := BallHalfSpace.exists_ambientIsotopy_halfSpaceMap V.1 fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hmem y hy
    exact h.denom_ne_zero hw
  obtain ⟨W, hW, hWeq⟩ := V.exists_moved_ambient χ
  refine ⟨W, .trans _ _ _ hV hW, ?_⟩
  rw [hWeq, hVeq, RibbonPicture.map_map _ (hd Ψ).mdifferentiable (hd χ).mdifferentiable]
  refine RibbonPicture.map_congr_germ (RibbonPicture.direction_proj T.1) fun w hw => ?_
  refine (hχ (Ψ.toFun 1 w) ?_).comp_tendsto (hd Ψ).continuous.continuousAt
  rw [← RibbonPicture.points_ofGraph, hVeq, RibbonPicture.points_map]
  exact ⟨w, hw, rfl⟩

/-- A turned graph in ball position is in slab position. -/
lemma slabPosition_turned {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    {x' : Fin t.length → ℝ} {ρ σ η : ℝ} {Ψ : AmbientIsotopy}
    (h : BallPosition T P s t x x' ρ σ η Ψ) {v : List (SlicedTangle.Slice κ Coupon)}
    (hv : IsWordPicture P v s (-(1 + η)) (1 + η)) :
    SlabPosition (turned T Ψ) (v.map (SlicedTangle.Slice.whisker · [] (turnEnds s)))
      (s ++ turnEnds s) (t ++ turnEnds s) (low σ η) (high σ η) (ρ ^ 2 / 400) := by
  obtain ⟨he, -, -, he0⟩ := h.sizes
  refine ⟨by have := h.pos; positivity, by simp only [low, high]; linarith,
    h.isWordPicture_slab hv, h.hasEnds_slab.1, h.hasEnds_slab.2, fun q hq p => ?_,
    fun d hd hy => h.straight_near_slab hd hy⟩
  rcases h.coupon_slab hq p with h' | h'
  · refine .inr (lt_of_lt_of_le ?_ h')
    simp only [high]
    nlinarith [h.pos, h.le_hundredth]
  · exact .inl h'

/-- Graphs in ball position that agree off their small cubes agree after the turning outside the
slab. -/
lemma restrict_turned_eq {T S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {P Q : SpacePicture κ Coupon} {s t : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    {x' : Fin t.length → ℝ} {ρ σ η : ℝ} {Ψ : AmbientIsotopy}
    (hT : BallPosition T P s t x x' ρ σ η Ψ) (hS : BallPosition S Q s t x x' ρ σ η Ψ)
    (h : (RibbonPicture.ofGraph T.1).restrict
        (axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0] '' closedBox)ᶜ =
      (RibbonPicture.ofGraph S.1).restrict
        (axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0] '' closedBox)ᶜ) :
    (turned T Ψ).restrict {z | z 1 ≤ low σ η ∨ high σ η ≤ z 1} =
      (turned S Ψ).restrict {z | z 1 ≤ low σ η ∨ high σ η ≤ z 1} := by
  set B : Set Space := axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0] '' closedBox
  set g := halfSpaceMap ∘ Ψ.toFun 1
  set S' : Set Space := g ⁻¹' {z | z 1 ≤ low σ η ∨ high σ η ≤ z 1}
  have key : ∀ {U : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {R : SpacePicture κ Coupon},
      BallPosition U R s t x x' ρ σ η Ψ → ∀ z ∈ (RibbonPicture.ofGraph U.1).points,
      (z ∈ S' ↔ z ∈ S' ∩ Bᶜ) := by
    intro U R hU z hz
    refine ⟨fun hzS => ⟨hzS, ?_⟩, fun hzS => hzS.1⟩
    rintro ⟨u, hu, rfl⟩
    have hσ := hU.scale_pos
    obtain ⟨-, hσρ, -, -⟩ := hU.sizes
    have hρ := hU.le_hundredth
    have hb : ∀ k, |σ * u k| ≤ σ := fun k => by
      rw [abs_mul, abs_of_pos hσ]
      exact mul_le_of_le_one_right hσ.le (hu k)
    have hση : σ < σ * (1 + η) := lt_mul_of_one_lt_right hσ (by linarith [hU.margin_pos])
    have h0 := abs_le.1 (hb 0)
    have h1 := abs_le.1 (hb 1)
    have h2 := abs_le.1 (hb 2)
    have hn := (hU.middle_mem hz ⟨abs_le.2 ⟨by simp; linarith, by simp; linarith⟩,
      abs_le.2 ⟨by simp; linarith, by simp; linarith⟩,
      by simp; linarith, by simp; linarith⟩).1
    simp only [S', g, mem_preimage, mem_ofPred_eq, comp_apply, (hU.apply_near hn).2.1, low,
      high] at hzS
    simp at hzS
    rcases hzS with h | h <;> linarith
  rw [turned, turned, RibbonPicture.restrict_map, RibbonPicture.restrict_map,
    (RibbonPicture.ofGraph T.1).restrict_congr (U' := S' ∩ Bᶜ) (key hT),
    (RibbonPicture.ofGraph S.1).restrict_congr (U' := S' ∩ Bᶜ) (key hS),
    ← RibbonPicture.restrict_restrict _ (U := Bᶜ) inter_subset_right, h,
    RibbonPicture.restrict_restrict _ inter_subset_right]

/-- **Graphs that differ in a cube are drawings with common surroundings.** Graphs that agree off
the cube, show drawings of the diagrams `d i` in it and go straight on from `s` below and to `t`
above are isotopic to drawings of closed diagrams made of a common word below, the slices of
`d i` with the turned ends of `s` to their right, and a common word above. -/
theorem exists_common_surroundings {ι : Type*} [Finite ι] [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) {s t : List (TangleEnd κ)}
    (d : ι → SlicedTangle κ Coupon s t)
    (hout : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ =
      (RibbonPicture.ofGraph (T j).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ)
    (hin : ∀ i, IsDrawing ((RibbonPicture.ofGraph (T i).1).restrict {z | ∀ k, |z k| ≤ 1}) (d i))
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (T i).1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (T i).1) t x' 1 (1 + δ)) :
    ∃ b a : List (SlicedTangle.Slice κ Coupon), SlicedTangle.IsPath [] b (s ++ turnEnds s) ∧
      SlicedTangle.IsPath (t ++ turnEnds s) a [] ∧
      ∀ i, ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
        (D : SlicedTangle κ Coupon [] []), (T i).IsIsotopic T' ∧
          IsDrawing (RibbonPicture.ofGraph T'.1) D ∧
          D.slices =
            b ++ ((d i).slices.map (SlicedTangle.Slice.whisker · [] (turnEnds s)) ++ a) := by
  obtain ⟨ρ, hρ, hρ', Ψ, hfix, hlin, -, hnear⟩ := BallHalfSpace.exists_straightening
  set η := min (δ / 8) 1
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hηδ : η ≤ δ := (min_le_left _ _).trans (by linarith)
  set σ := ρ ^ 2 / 800 with hσ_def
  have hσ : 0 < σ := by positivity
  have hσ' : σ ≤ ρ / 4 := by nlinarith
  obtain ⟨U, hU⟩ := exists_ballPosition T hδ (fun i z hz => (hin i).1 z hz) hrow (c := ρ / 4)
    (η := η) (by linarith) (by linarith) hσ (by linarith) hη (min_le_left _ _) (min_le_right _ _)
  have hball : ∀ i, BallPosition (U i)
      ((RibbonPicture.ofGraph (T i).1).restrict (columnBox (-(1 + η)) (1 + η)))
      s t x x' ρ σ η Ψ := fun i =>
    ⟨hρ, hρ', hfix, hlin, hnear, hσ, le_rfl, hη, min_le_right _ _, (hU i).2.1, (hU i).2.2.1,
      (hU i).2.2.2.1, fun e he => RibbonPicture.direction_proj _ e he.1,
      bounded_prolonged hη hηδ (hin i).1 (hrow i).1 (hrow i).2,
      (hrow i).1.abs_lt, (hrow i).2.abs_lt⟩
  choose W hW hWeq using fun i => exists_turned_graph (hball i)
  obtain ⟨b, a, hb, ha, hD⟩ := exists_closed_up W
    (fun i => (d i).slices.map (SlicedTangle.Slice.whisker · [] (turnEnds s)))
    (s := s ++ turnEnds s) (t := t ++ turnEnds s)
    (fun i => by simpa using (d i).isPath.whisker [] (turnEnds s))
    (fun i => hWeq i ▸ slabPosition_turned (hball i)
      (isWordPicture_prolonged hη hηδ (hin i) (hrow i).1 (hrow i).2))
    fun i j => by
      rw [hWeq, hWeq]
      exact restrict_turned_eq (hball i) (hball j) ((hU i).2.2.2.2 j (hout i j))
  refine ⟨b, a, hb, ha, fun i => ?_⟩
  obtain ⟨T', D, hiso, hdraw, hsl⟩ := hD i
  exact ⟨T', D, .trans _ _ _ (hU i).1 (.trans _ _ _ (hW i) hiso), hdraw, hsl⟩

end Canon.Skein

end
