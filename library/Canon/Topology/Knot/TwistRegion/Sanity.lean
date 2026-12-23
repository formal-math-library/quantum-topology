import Canon.Knot.DoubleTwist
import Canon.Lemmas.ComplementaryLemmas.AugmentedBorromean
import Canon.Lemmas.ComplementaryLemmas.AugmentedComponents
import Canon.Lemmas.ComplementaryLemmas.StrandDirections
import Canon.Lemmas.ComplementaryLemmas.TwistRegionCount
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Lescop.BorromeanZeta

/-!
# Checks for the twist number and augmented links

The trefoil has one twist region, the figure-eight knot two, and the diagram of the Borromean rings
six, as it has no bigon.  The augmented link of the figure-eight knot is the link of the Borromean
rings, and so is the augmented link of the double twist knot `J(-2, -2)`; one crossing of the
trefoil is left in its augmented link, and it cannot be replaced by its mirror image.
-/

namespace TwistRegionSanity

open Diagram ComplementaryLemmas
open scoped Manifold

/-! ### The twist number -/

/-- The trefoil, drawn as the closure of two strands with three crossings. -/
abbrev trefoil : PD := Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]

/-- **The trefoil has one twist region.** -/
theorem twistNumber_trefoil : twistNumber trefoil = 1 :=
  (natCard_sameTwistRegion (fun _ => ⟨0, by decide +kernel⟩) 1 (by decide +kernel)
    fun _ _ _ => rfl).trans (by decide +kernel)

/-- **The figure-eight knot has two twist regions.** -/
theorem twistNumber_figureEight : twistNumber (Knot.doubleTwistDiagram 2 (-2)) = 2 :=
  (natCard_sameTwistRegion (fun c => ⟨c / 2 * 2, by revert c; decide +kernel⟩) 1
    (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

/-- The double twist knot `J(-2, -2)` has two twist regions, though its diagram is not
alternating. -/
theorem twistNumber_doubleTwist : twistNumber (Knot.doubleTwistDiagram (-2) (-2)) = 2 :=
  (natCard_sameTwistRegion (fun c => ⟨c / 2 * 2, by revert c; decide +kernel⟩) 1
    (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

/-- The diagram of the Borromean rings has no bigon, so each of its six crossings is a twist
region. -/
theorem twistNumber_borromean : twistNumber (Braid.closureDiagram Lescop.borromeanWord) = 6 :=
  (natCard_sameTwistRegion id 0 (fun _ => .inl rfl) (by decide +kernel)).trans (by decide +kernel)

/-- Only a diagram without crossings has no twist region. -/
theorem twistNumber_eq_zero_iff {D : PD} : twistNumber D = 0 ↔ D.numCrossings = 0 := by
  rw [twistNumber, Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance)]
  constructor
  · intro h
    by_contra h0
    exact h.elim (Quot.mk _ ⟨0, Nat.pos_of_ne_zero h0⟩)
  · intro h
    exact ⟨fun q => by
      obtain ⟨c, rfl⟩ := Quot.exists_rep q
      exact absurd c.isLt (by omega)⟩

/-- There are as many twist regions as crossings exactly if no bigon joins two crossings. -/
theorem twistNumber_eq_numCrossings_iff {D : PD} :
    twistNumber D = D.numCrossings ↔ ∀ c c', D.BoundBigon c c' → c = c' := by
  constructor
  · intro h c c' hc
    have hb := (Nat.bijective_iff_surjective_and_card (Quot.mk D.SameTwistRegion)).2
      ⟨Quot.mk_surjective, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h.symm⟩
    exact hb.1 (Quot.sound (.rel _ _ hc))
  · exact fun h => (natCard_sameTwistRegion id 0 (fun _ => .inl rfl) h).trans (by simp)

/-- A relabelling of a diagram keeps the twist number. -/
theorem twistNumber_congr {D D' : PD} (h : D.Iso D') : twistNumber D = twistNumber D' := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 h
  have hn : ∀ d, D'.nextCorner (h.dartEquiv d) = h.dartEquiv (D.nextCorner d) := fun d => by
    show D'.rot (D'.edge _) = h.dartEquiv (D.rot (D.edge d))
    rw [h.edge_dartEquiv, h.rot_dartEquiv]
  have hb : ∀ c c', D.BoundBigon c c' ↔ D'.BoundBigon (e c) (e c') := fun c c' => by
    constructor
    · rintro ⟨d, rfl, rfl, hd⟩
      exact ⟨h.dartEquiv d, rfl, by rw [hn]; rfl, by rw [hn, hn, hd]⟩
    · rintro ⟨d, hc, hc', hd⟩
      obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
      rw [hn] at hc' hd
      rw [hn] at hd
      exact ⟨d, e.injective hc, e.injective hc', h.dartEquiv.injective hd⟩
  have hs : ∀ {D D' : PD} (e : D.Crossing ≃ D'.Crossing),
      (∀ c c', D.BoundBigon c c' → D'.BoundBigon (e c) (e c')) →
        ∀ c c', D.SameTwistRegion c c' → D'.SameTwistRegion (e c) (e c') := fun e he c c' h => by
    induction h with
    | rel c c' h => exact .rel _ _ (he _ _ h)
    | refl c => exact .refl _
    | symm c c' _ ih => exact ih.symm
    | trans c c' c'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  refine Nat.card_congr (Quot.congr e fun c c' =>
    ⟨hs e (fun c c' => (hb c c').1) c c', fun h' => ?_⟩)
  simpa using hs e.symm (fun c c' h => (hb _ _).2 (by simpa using h)) _ _ h'

/-! ### Double twist knots and the Borromean rings -/

/-- A column of `k` crossings `e` beside a column of `l` crossings `f`, closed up to a knot or
link. -/
def doubleTwistWord (e f : Elementary) (k l : ℕ) : List (List Elementary) :=
  [.max] :: [.id, .id, .max] :: ((List.replicate k [e]).map (Sliced.pad 1 1) ++
    ((List.replicate l [f]).map (Sliced.pad 0 2) ++ [[.id, .min, .id], [.min]]))

/-- If both columns have full twists only, two crossing circles around an unknot are left. -/
theorem isAugmentedWord_doubleTwistWord {e f : Elementary} (he : e.isCross = true)
    (hf : f.isCross = true) {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (hk' : k % 2 = 0)
    (hl' : l % 2 = 0) :
    IsAugmentedWord 2 (doubleTwistWord e f k l) BorromeanAugmented.twoCircles := by
  have h := IsAugmentedWord.row [.max] (by decide) (.row [.id, .id, .max] (by decide)
    (.column 1 1 k e he hk (.column 0 2 l f hf hl
      (.row [.id, .min, .id] (by decide) (.row [.min] (by decide) .nil)))))
  rwa [hk', hl'] at h

/-- **The augmented diagram of the figure-eight knot.** -/
theorem isAugmentedDiagram_figureEight : IsAugmentedDiagram (Knot.doubleTwistDiagram 2 (-2))
    (Sliced.toPD BorromeanAugmented.twoCircles) := by
  refine ⟨doubleTwistWord .crossNeg .crossPos 2 2, _, by decide, ?_, ?_, PD.Iso.refl _⟩
  · rw [twistNumber_figureEight]
    exact isAugmentedWord_doubleTwistWord rfl rfl (by decide) (by decide) rfl rfl
  · exact ⟨by decide +kernel, ⟨fun c => ⟨[0, 1, 3, 2].getD c 0, by revert c; decide +kernel⟩,
      fun c => ⟨[0, 1, 3, 2].getD c 0, by revert c; decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩, fun c => (([2, 2, 3, 3].getD c 0 : ℕ) : ZMod 4), by decide +kernel,
      by decide +kernel⟩

/-- **The augmented diagram of the double twist knot `J(-2, -2)`** is the same. -/
theorem isAugmentedDiagram_doubleTwist : IsAugmentedDiagram (Knot.doubleTwistDiagram (-2) (-2))
    (Sliced.toPD BorromeanAugmented.twoCircles) := by
  refine ⟨doubleTwistWord .crossNeg .crossNeg 2 2, _, by decide, ?_, ?_, PD.Iso.refl _⟩
  · rw [twistNumber_doubleTwist]
    exact isAugmentedWord_doubleTwistWord rfl rfl (by decide) (by decide) rfl rfl
  · exact ⟨by decide +kernel, ⟨fun c => ⟨[0, 1, 3, 2].getD c 0, by revert c; decide +kernel⟩,
      fun c => ⟨[0, 1, 3, 2].getD c 0, by revert c; decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩, fun c => (([2, 2, 3, 3].getD c 0 : ℕ) : ZMod 4), by decide +kernel,
      by decide +kernel⟩

/-- **The Borromean rings are the augmented link of the figure-eight knot** and of the double twist
knot `J(-2, -2)`. -/
theorem isAugmentedLink_borromean :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (Braid.closureDiagram Lescop.borromeanWord).IsDiagramOfSphere
        (Braid.closureOrientation Lescop.borromeanWord) L ∧
      IsAugmentedLink (Knot.doubleTwistDiagram 2 (-2)) L ∧
      IsAugmentedLink (Knot.doubleTwistDiagram (-2) (-2)) L := by
  obtain ⟨L, hL⟩ := Lescop.exists_isZeta_borromeanWord.1
  obtain ⟨K, hK, h⟩ := id hL
  obtain ⟨o, ho⟩ := (Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent
    BorromeanAugmented.reidemeisterEquivalent).2 ⟨_, h⟩
  exact ⟨L, hL, ⟨_, o, isAugmentedDiagram_figureEight, K, hK, ho⟩,
    ⟨_, o, isAugmentedDiagram_doubleTwist, K, hK, ho⟩⟩

/-! ### The crossing that is left -/

/-- Rows `v` on two strands, closed up side by side. -/
def closedWord (v : List (List Elementary)) : List (List Elementary) :=
  [.max] :: [.id, .max, .id] :: (v.map (Sliced.pad 0 2) ++ [[.id, .min, .id], [.min]])

/-- **The augmented link of the trefoil**: one of its three crossings is left, and a crossing circle
runs around its two strands. -/
theorem isAugmentedDiagram_trefoil : IsAugmentedDiagram trefoil
    (Sliced.toPD (closedWord (crossingCircle ++ [[.crossPos]]))) := by
  refine ⟨closedWord (List.replicate 3 [.crossPos]), _, by decide, ?_, ?_, PD.Iso.refl _⟩
  · rw [twistNumber_trefoil]
    exact .row _ (by decide) (.row _ (by decide) (.column 0 2 3 _ rfl (by decide)
      (.row _ (by decide) (.row _ (by decide) .nil))))
  · exact ⟨by decide +kernel, ⟨fun c => ⟨c.val, by revert c; decide +kernel⟩,
      fun c => ⟨c.val, by revert c; decide +kernel⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => 1,
      by decide +kernel, by decide +kernel⟩

/-- All crossings of the trefoil are positive, in both directions. -/
theorem sign_trefoil (O : trefoil.Orientation) (c : trefoil.Crossing) : trefoil.sign O c = 1 := by
  have hc : 0 < trefoil.numCrossings := by decide +kernel
  rw [sign_eq_strandSign (a := (⟨0, hc⟩, 0)) (b := (⟨0, hc⟩, 0)) O (by revert hc; decide +kernel)]
  generalize O.out (⟨0, hc⟩, 0) = x
  revert hc x c
  decide +kernel

/-- The augmented diagram of the trefoil with the crossing of its two strands changed. -/
abbrev changed : PD := Sliced.toPD (closedWord (crossingCircle ++ [[.crossNeg]]))

/-- The signs of its five crossings add up to `3` modulo `4`, for all directions. -/
theorem writhe_changed (O : changed.Orientation) : changed.writhe O % 4 = 3 := by
  have hc : 0 < changed.numCrossings := by decide +kernel
  have h := sign_eq_strandSign (a := (⟨0, hc⟩, 0)) (b := (⟨0, hc⟩, 1)) O
    (by revert hc; decide +kernel)
  rw [PD.writhe, Finset.sum_congr rfl fun c _ => h c]
  clear h
  generalize O.out (⟨0, hc⟩, 0) = x
  generalize O.out (⟨0, hc⟩, 1) = y
  revert hc x y
  decide +kernel

/-- **The crossing that is left is one of the crossings that were there**: with the other strand on
top, the diagram is not an augmented diagram of the trefoil. -/
theorem not_isAugmentedDiagram_changed : ¬ IsAugmentedDiagram trefoil changed := by
  intro h
  obtain ⟨O, m, hm⟩ := h.exists_writhe sign_trefoil
  have h₁ := writhe_changed O
  rw [hm, show changed.numCrossings = 5 by decide +kernel] at h₁
  omega

/-- **Both strands of the trefoil pass through the crossing circle**: the signs of its augmented
diagrams add up to `1` modulo `4`, for some directions of the components. -/
theorem exists_writhe_of_isAugmentedDiagram {D' : PD} (h : IsAugmentedDiagram trefoil D') :
    ∃ O : D'.Orientation, D'.writhe O % 4 = 1 := by
  obtain ⟨O, m, hm⟩ := h.exists_writhe sign_trefoil
  have hn := h.numCrossings
  rw [twistNumber_trefoil, show trefoil.numCrossings = 3 by decide +kernel] at hn
  exact ⟨O, by omega⟩

/-! ### Laws -/

/-- An augmented diagram has four crossings for each twist region, and one more for each twist
region with an odd number of crossings. -/
theorem numCrossings_of_isAugmentedDiagram {D D' : PD} (h : IsAugmentedDiagram D D') :
    4 * twistNumber D ≤ D'.numCrossings ∧ D'.numCrossings ≤ 5 * twistNumber D ∧
      D'.numCrossings % 2 = D.numCrossings % 2 :=
  h.numCrossings

/-- A diagram with crossings is not its own augmented diagram if it has at most three of them. -/
theorem not_isAugmentedDiagram_self {D : PD} (h0 : D.numCrossings ≠ 0) (h3 : D.numCrossings ≤ 3) :
    ¬ IsAugmentedDiagram D D := fun h => by
  have := h.numCrossings.1
  have := mt twistNumber_eq_zero_iff.1 h0
  omega

/-- A diagram without crossings is its only augmented diagram. -/
theorem iso_of_isAugmentedDiagram {D D' : PD} (h0 : D.numCrossings = 0)
    (h : IsAugmentedDiagram D D') : D.Iso D' := by
  obtain ⟨w, w', -, hw, hD, hD'⟩ := h
  rw [twistNumber_eq_zero_iff.2 h0] at hw
  obtain ⟨rfl, -⟩ := hw.eq_of_zero
  exact hD.trans hD'.symm

/-- **The crossing circles are new components**: an augmented link has the components of the diagram
and one more for each twist region. -/
theorem components_of_isAugmentedLink {D : PD} {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsAugmentedLink D L) : n = D.numComponentsB + twistNumber D := by
  obtain ⟨D', o, h, hL⟩ := h
  exact hL.numComponents_eq.symm.trans h.numComponents

/-- No link of two components is an augmented link of the round circle. -/
theorem not_isAugmentedLink_circle
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ IsAugmentedLink (twoBridge []) L := by
  intro h
  have h₁ := components_of_isAugmentedLink h
  rw [twistNumber_eq_zero_iff.2 (by decide +kernel),
    show (twoBridge []).numComponentsB = 1 by decide +kernel] at h₁
  omega

end TwistRegionSanity
