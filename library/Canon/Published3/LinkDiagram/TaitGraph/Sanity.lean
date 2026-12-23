/-
Tests of the Tait graph of a link diagram.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.StateGraph
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Graph.TaitPlanar
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.LinkDiagram.TaitGraph
import Canon.Virtual.RibbonGraph.Sanity

/-!
# Tests of the Tait graph of a link diagram

* The two Tait graphs of the trefoil are a triangle and two vertices joined by three edges.
* The two Tait graphs of a diagram have together as many vertices as Euler's formula says; circles
  without crossings have a graph without edges.
* An edge is a loop of one of the two graphs exactly when its crossing is an isthmus.
* The Tait graph is the state graph of the state whose circles bound the black regions; if all
  edges are positive this is the all-`B` state.
* The sign of an edge changes with the colours and in the mirror image; a diagram is alternating
  when crossings that are joined by an arc have the same sign.
* The vertices and the signs are those of the ribbon graph of a virtual diagram that has no virtual
  crossings.
-/

namespace Published3.LinkDiagram.TaitGraphSanity

open Diagram LinkPoly

open scoped Graph

variable {D : PD} {χ : D.Dart → Bool}

/-- The colouring with black and white exchanged. -/
theorem not_colouring (hχ : D.IsCheckerboardColouring χ) :
    D.IsCheckerboardColouring fun d => !χ d :=
  ⟨fun d => congrArg (!·) (hχ.1 d), fun d => congrArg (!·) (hχ.2 d)⟩

/-! ### Vertices and edges -/

/-- The edge of a crossing joins the regions of two corners exactly when these are the regions of
the two black corners at the crossing. -/
theorem isLink_iff (hχ : D.IsCheckerboardColouring χ) {c : D.Crossing} {d e : D.Dart} :
    (taitGraph D hχ).IsLink c (regionAt D d) (regionAt D e) ↔
      ∃ i, χ (c, i) = true ∧ D.nextCorner.SameCycle d (c, i) ∧
        D.nextCorner.SameCycle e (c, i + 2) := by
  simp only [taitGraph, regionAt_eq_iff]

/-- The region of a corner is a vertex exactly when the corner is black. -/
theorem regionAt_mem_iff (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    regionAt D d ∈ V(taitGraph D hχ) ↔ χ d = true := by
  constructor
  · rintro (⟨e, he, h⟩ | ⟨j, h⟩)
    · rw [← he]
      exact CombinatorialMapB.eq_of_sameCycle hχ.1 (regionAt_eq_iff.1 h)
    · exact (regionAt_ne_loopSide _ _ _ h).elim
  · exact fun h => Or.inl ⟨d, h, rfl⟩

/-- One of the two sides of a component without crossings is a vertex. -/
theorem loopSide_mem_iff (hχ : D.IsCheckerboardColouring χ) (j : Fin D.loops) (s : Bool) :
    loopSide D j s ∈ V(taitGraph D hχ) ↔ s = true := by
  constructor
  · rintro (⟨e, -, h⟩ | ⟨k, h⟩)
    · exact (regionAt_ne_loopSide _ _ _ h.symm).elim
    · exact congrArg Prod.snd (Sum.inr_injective h)
  · rintro rfl
    exact Or.inr ⟨j, rfl⟩

/-- The number of vertices is that of the black regions and of the components without crossings. -/
theorem ncard_vertexSet (hχ : D.IsCheckerboardColouring χ) :
    V(taitGraph D hχ).ncard =
      ((Finset.univ.filter fun d => χ d = true).image (regionAt D)).card + D.loops := by
  have h : V(taitGraph D hχ) =
      ((Finset.univ.filter fun d => χ d = true).image (regionAt D) ∪
        Finset.univ.image fun j => loopSide D j true : Finset (Region D)) := by
    ext v
    simp only [taitGraph, Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm (a := v)]
  rw [h, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective
    (f := fun j => loopSide D j true), Finset.card_univ, Fintype.card_fin]
  · exact fun j k h => congrArg Prod.fst (Sum.inr_injective h)
  · simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨d, -, rfl⟩ j - h
    exact regionAt_ne_loopSide _ _ _ h.symm

/-- The two Tait graphs of a diagram have together two vertices more than the diagram has
crossings, for a diagram in one piece with a crossing. -/
theorem ncard_vertexSet_add (hχ : D.IsCheckerboardColouring χ) :
    V(taitGraph D hχ).ncard + V(taitGraph D (not_colouring hχ)).ncard =
      D.numCrossings + 2 * D.numPieces + 2 * D.loops := by
  have hdisj : Disjoint ((Finset.univ.filter fun d => χ d = true).image (regionAt D))
      ((Finset.univ.filter fun d => (!χ d) = true).image (regionAt D)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨e, he, hde⟩ := Finset.mem_image.1 hr'
    have h := CombinatorialMapB.eq_of_sameCycle hχ.1 (regionAt_eq_iff.1 hde)
    simp_all
  have hunion : (Finset.univ.filter fun d => χ d = true).image (regionAt D) ∪
      (Finset.univ.filter fun d => (!χ d) = true).image (regionAt D) =
        Finset.univ.image (regionAt D) := by
    rw [← Finset.image_union]
    refine congrArg (Finset.image _) (Finset.eq_univ_iff_forall.2 fun d => ?_)
    cases h : χ d <;> simp [h]
  have hcard : (Finset.univ.image (regionAt D)).card = D.numFaces := by
    refine (Set.ncard_coe_finset _).symm.trans
      (Eq.trans ?_ (numCycles_eq_natCard D.nextCorner).symm)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (congrArg Set.ncard (Quotient.mk_surjective.range_comp Sum.inl)).trans
      (Nat.card_range_of_injective (Sum.inl_injective (β := Fin D.loops × Bool)))
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, hcard, D.numFaces_eq] at h
  rw [ncard_vertexSet, ncard_vertexSet]
  omega

/-- Circles without crossings have a Tait graph with one vertex for each circle and no edge. -/
theorem loops_graph (k : ℕ) (χ : (HomflyExample.loops k).Dart → Bool)
    (hχ : (HomflyExample.loops k).IsCheckerboardColouring χ) :
    V(taitGraph _ hχ).ncard = k ∧ ∀ c, c ∉ E(taitGraph _ hχ) := by
  refine ⟨?_, fun c => c.elim0⟩
  rw [ncard_vertexSet, Finset.univ_eq_empty_iff.2 ⟨fun d => d.1.elim0⟩]
  exact Nat.zero_add k

/-- The edge of a crossing is a loop in one of the two Tait graphs exactly when the crossing is an
isthmus. -/
theorem exists_isLink_self_iff (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    ((∃ v, (taitGraph D hχ).IsLink c v v) ∨ ∃ v, (taitGraph D (not_colouring hχ)).IsLink c v v) ↔
      D.IsIsthmus c := by
  constructor
  · rintro (⟨v, i, -, h, h'⟩ | ⟨v, i, -, h, h'⟩) <;>
    · refine ⟨i, i + 2, fun h2 => absurd (add_eq_left.1 h2.symm) (by decide), ?_⟩
      exact regionAt_eq_iff.1 (h.symm.trans h')
  · rintro ⟨i, j, hij, h⟩
    have hc := CombinatorialMapB.eq_of_sameCycle hχ.1 h
    have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → ∀ i j, i ≠ j → f i = f j →
        j = i + 2 := by decide
    obtain rfl := key (fun k => χ (c, k)) (fun k => D.checkerboard_rot hχ.1 hχ.2 (c, k)) i j hij hc
    have hr := regionAt_eq_iff.2 h
    cases hi : χ (c, i)
    · exact Or.inr ⟨_, i, by simp [hi], rfl, by rw [hr]⟩
    · exact Or.inl ⟨_, i, hi, rfl, by rw [hr]⟩

/-! ### The trefoil -/

/-- The colouring of the trefoil with the three regions with two corners in black. -/
theorem trefoil_bigons :
    HomflyExample.trefoilLeft.IsCheckerboardColouring HomflyExample.trefoilLeft.isOver := by
  decide

set_option synthInstance.maxSize 2000 in
/-- The Tait graph of the regions of the trefoil with two corners is a triangle. -/
theorem trefoil_triangle :
    V(taitGraph _ trefoil_bigons).ncard = 3 ∧
      ∀ d e, HomflyExample.trefoilLeft.isOver d = true →
        HomflyExample.trefoilLeft.isOver e = true →
        regionAt HomflyExample.trefoilLeft d ≠ regionAt HomflyExample.trefoilLeft e →
        ∃! c, (taitGraph _ trefoil_bigons).IsLink c (regionAt _ d) (regionAt _ e) := by
  constructor
  · rw [ncard_vertexSet]
    decide
  · simp only [isLink_iff, ne_eq, regionAt_eq_iff, ExistsUnique]
    decide

/-- The Tait graph of the regions of the trefoil with three corners has two vertices, and each of
its three edges joins them. -/
theorem trefoil_theta :
    V(taitGraph _ (not_colouring trefoil_bigons)).ncard = 2 ∧
      ∀ c d e, HomflyExample.trefoilLeft.isOver d = false →
        HomflyExample.trefoilLeft.isOver e = false →
        ((taitGraph _ (not_colouring trefoil_bigons)).IsLink c (regionAt _ d) (regionAt _ e) ↔
          regionAt HomflyExample.trefoilLeft d ≠ regionAt HomflyExample.trefoilLeft e) := by
  constructor
  · rw [ncard_vertexSet]
    decide
  · simp only [isLink_iff, ne_eq, regionAt_eq_iff]
    decide

/-! ### State graphs -/

/-- Two permutations that agree on the darts of one colour, which they keep, have the same cycles
there. -/
theorem sameCycle_iff_of_agree {σ τ : Equiv.Perm D.Dart} (hσ : ∀ d, χ (σ d) = χ d)
    (h : ∀ d, χ d = true → σ d = τ d) {d e : D.Dart} (hd : χ d = true) :
    σ.SameCycle d e ↔ τ.SameCycle d e := by
  have key : ∀ n : ℕ, (σ ^ n) d = (τ ^ n) d ∧ χ ((σ ^ n) d) = true := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hd⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, ← ih.1, h _ ih.2]
      exact ⟨rfl, ih.2⟩
  constructor <;> intro hc <;> obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq'
  · rw [(key n).1]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  · rw [← (key n).1]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Two black corners lie in one region exactly when one circle of the state of the colouring
passes them. -/
theorem regionAt_eq_iff_dartCircle (hχ : D.IsCheckerboardColouring χ) {d e : D.Dart}
    (hd : χ d = true) (he : χ e = true) :
    regionAt D d = regionAt D e ↔
      D.dartCircle (D.checkerState χ) d = D.dartCircle (D.checkerState χ) e := by
  rw [regionAt_eq_iff, PD.dartCircle_eq_iff_sameCycle hχ.1 hχ.2 _ (hd.trans he.symm)]
  refine sameCycle_iff_of_agree hχ.1 (fun x hx => ?_) hd
  have h := PD.smooth_checkerState hχ.1 hχ.2 (D.edge x)
  rw [hχ.2, hx] at h
  exact h.symm

/-- The Tait graph is the state graph of the state of the colouring, whose circles bound the black
regions. -/
theorem isLink_iff_stateGraph (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) {d e : D.Dart}
    (hd : χ d = true) (he : χ e = true) :
    (taitGraph D hχ).IsLink c (regionAt D d) (regionAt D e) ↔
      (D.stateGraph (D.checkerState χ)).IsLink c (D.dartCircle (D.checkerState χ) d)
        (D.dartCircle (D.checkerState χ) e) := by
  have hopp : ∀ i, χ (c, i + 2) = χ (c, i) := fun i => D.checkerboard_opp hχ.1 hχ.2 (c, i)
  have hcirc : ∀ i, χ (c, i) = true → D.dartCircle (D.checkerState χ) (c, i) =
      D.dartCircle (D.checkerState χ) (c, i - 1) := fun i hi => by
    have h := PD.smooth_checkerState hχ.1 hχ.2 (c, i)
    rw [if_pos hi] at h
    rw [← D.dartCircle_smooth, h]
  change _ ↔ s(_, _) = s(_, _)
  rw [isLink_iff, Sym2.eq_iff]
  have hex : (∃ i, χ (c, i) = true ∧ D.nextCorner.SameCycle d (c, i) ∧
      D.nextCorner.SameCycle e (c, i + 2)) ↔ ∃ i, χ (c, i) = true ∧
        D.dartCircle (D.checkerState χ) d = D.dartCircle (D.checkerState χ) (c, i) ∧
        D.dartCircle (D.checkerState χ) e = D.dartCircle (D.checkerState χ) (c, i + 2) := by
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [← regionAt_eq_iff, ← regionAt_eq_iff, regionAt_eq_iff_dartCircle hχ hd hi,
      regionAt_eq_iff_dartCircle hχ he ((hopp i).trans hi)]
  rw [hex]
  have hrot : ∀ i, χ (c, i + 1) = !χ (c, i) := fun i => D.checkerboard_rot hχ.1 hχ.2 (c, i)
  have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → ∀ i, f i = true →
      (f 0 = true ∧ (i = 0 ∨ i = 2)) ∨ (f 1 = true ∧ f 3 = true ∧ (i = 1 ∨ i = 3)) := by decide
  have key' : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → (f 0 = true ∧ f 2 = true) ∨
      (f 1 = true ∧ f 3 = true) := by decide
  have e1 : χ (c, 1) = true → D.dartCircle (D.checkerState χ) (c, 1) =
      D.dartCircle (D.checkerState χ) (c, 0) := hcirc 1
  have e3 : χ (c, 3) = true → D.dartCircle (D.checkerState χ) (c, 3) =
      D.dartCircle (D.checkerState χ) (c, 2) := hcirc 3
  constructor
  · rintro ⟨i, hi, hd', he'⟩
    rcases key (fun k => χ (c, k)) hrot i hi with ⟨-, rfl | rfl⟩ | ⟨h1, h3, rfl | rfl⟩
    · exact Or.inl ⟨hd', he'⟩
    · exact Or.inr ⟨hd', he'⟩
    · exact Or.inl ⟨hd'.trans (e1 h1), he'.trans (e3 h3)⟩
    · exact Or.inr ⟨hd'.trans (e3 h3), he'.trans (e1 h1)⟩
  · rcases key' (fun k => χ (c, k)) hrot with ⟨h0, h2⟩ | ⟨h1, h3⟩
    · rintro (⟨hd', he'⟩ | ⟨hd', he'⟩)
      · exact ⟨0, h0, hd', he'⟩
      · exact ⟨2, h2, hd', he'⟩
    · rintro (⟨hd', he'⟩ | ⟨hd', he'⟩)
      · exact ⟨1, h1, hd'.trans (e1 h1).symm, he'.trans (e3 h3).symm⟩
      · exact ⟨3, h3, hd'.trans (e3 h3).symm, he'.trans (e1 h1).symm⟩

/-! ### Signs -/

/-- An edge is positive exactly when the state of the colouring, whose circles bound the black
regions, has the `B`-smoothing at the crossing. -/
theorem isPositiveEdge_iff (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    IsPositiveEdge D χ c ↔ D.checkerState χ c = true := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → (∀ k, g (k + 1) = !g k) →
      ((∀ i, f i = true → g i = false) ↔ (g 0 != f 0) = true) := by decide
  rw [PD.checkerState, ← key (fun k => χ (c, k)) (fun k => D.isOver (c, k))
    (fun k => D.checkerboard_rot hχ.1 hχ.2 (c, k)) (D.isOver_rot c)]
  have h4 : ∀ i : ZMod 4, i - 1 ≠ i + 1 := by decide
  refine forall₂_congr fun i _ => ?_
  unfold PD.smooth
  cases h : D.isOver (c, i) <;> simp [h4]

/-- On the left-handed trefoil the edges between the regions with three corners are positive and
those between the regions with two corners are negative. -/
theorem trefoil_isPositiveEdge (c : HomflyExample.trefoilLeft.Crossing) :
    IsPositiveEdge HomflyExample.trefoilLeft (fun d => !HomflyExample.trefoilLeft.isOver d) c ∧
      ¬ IsPositiveEdge HomflyExample.trefoilLeft HomflyExample.trefoilLeft.isOver c := by
  revert c
  decide

/-- Exchanging black and white changes the signs of all edges. -/
theorem isPositiveEdge_not (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    IsPositiveEdge D (fun d => !χ d) c ↔ ¬ IsPositiveEdge D χ c := by
  rw [isPositiveEdge_iff hχ, isPositiveEdge_iff (not_colouring hχ)]
  change (D.isOver (c, 0) != !χ (c, 0)) = true ↔ ¬ (D.isOver (c, 0) != χ (c, 0)) = true
  cases D.isOver (c, 0) <;> cases χ (c, 0) <;> decide

/-- In the mirror image all edges have the other sign. -/
theorem isPositiveEdge_mirror (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    IsPositiveEdge D.mirror χ c ↔ ¬ IsPositiveEdge D χ c := by
  rw [isPositiveEdge_iff hχ]
  refine (isPositiveEdge_iff (D := D.mirror) (χ := χ) hχ c).trans ?_
  change ((!D.isOver (c, 0)) != χ (c, 0)) = true ↔ ¬ (D.isOver (c, 0) != χ (c, 0)) = true
  cases D.isOver (c, 0) <;> cases χ (c, 0) <;> decide

/-- A diagram is alternating exactly when any two crossings joined by an arc have the same sign,
so that there is one sign on each connected piece. -/
theorem isAlternating_iff (hχ : D.IsCheckerboardColouring χ) :
    D.IsAlternating ↔
      ∀ d, IsPositiveEdge D χ (D.edge d).1 ↔ IsPositiveEdge D χ d.1 := by
  have hs : ∀ d : D.Dart, IsPositiveEdge D χ d.1 ↔ (D.isOver d != χ d) = true := fun d => by
    have key : ∀ f g : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → (∀ k, g (k + 1) = !g k) →
        ∀ i, (g 0 != f 0) = (g i != f i) := by decide
    rw [isPositiveEdge_iff hχ, PD.checkerState, key (fun k => χ (d.1, k))
      (fun k => D.isOver (d.1, k)) (fun k => D.checkerboard_rot hχ.1 hχ.2 (d.1, k))
      (D.isOver_rot d.1) d.2]
  refine forall_congr' fun d => ?_
  rw [hs, hs, hχ.2]
  cases D.isOver (D.edge d) <;> cases D.isOver d <;> cases χ d <;> decide

/-! ### The ribbon graph of a virtual diagram -/

/-- For a diagram without virtual crossings the vertices with corners and the signs are those of the
ribbon graph of its black regions. -/
theorem ribbonGraph_classical {X : Virtual.LinkDiagram} (hX : ∀ c, X.isVirtual c = false)
    {χ : X.code.Dart → Bool} (hχ : X.IsCheckerboardColouring χ) (h h' : X.BlackCorner χ) :
    ((X.ribbonGraph χ hχ).vert h = (X.ribbonGraph χ hχ).vert h' ↔
      regionAt X.code h.1 = regionAt X.code h'.1) ∧
    ((X.ribbonGraph χ hχ).edgeOf h ∈ X.negativeEdges χ hχ ↔
      ¬ IsPositiveEdge X.code χ h.1.1) := by
  have hn : X.nextCorner = X.code.nextCorner := by
    refine Equiv.ext fun d => ?_
    show (if X.isVirtual (X.code.edge d).1 then X.code.opp (X.code.edge d)
      else X.code.rot (X.code.edge d)) = X.code.rot (X.code.edge d)
    rw [hX]
    rfl
  have hD : X.code.IsCheckerboardColouring χ := ⟨fun d => hn ▸ hχ.1 d, hχ.2⟩
  constructor
  · rw [regionAt_eq_iff, ← hn]
    exact Virtual.LinkDiagram.RibbonGraphSanity.vert_eq_iff hχ h h'
  · rw [Virtual.LinkDiagram.mem_negativeEdges_iff hχ h, isPositiveEdge_iff hD]
    rw [PD.isOver_eq_xor_checkerboard hD.1 hD.2 h.1, h.2.2, PD.checkerState]
    simp

end Published3.LinkDiagram.TaitGraphSanity
