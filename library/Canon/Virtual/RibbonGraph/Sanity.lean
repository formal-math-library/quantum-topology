/-
Tests of the ribbon graph of a checkerboard coloured virtual link diagram.
-/
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Lemmas.Virtual.ColourDuality
import Canon.Lemmas.Virtual.ColourGenus
import Canon.Lemmas.Virtual.StateBands
import Canon.Virtual.LinkDiagram.Sanity
import Canon.Virtual.RibbonGraph
import Mathlib.Tactic

/-!
# Tests of the ribbon graph of the black regions

* The edges are as many as the classical crossings; the ends of an edge are opposite corners of
  one crossing, and both give the same sign.
* The two colourings of a classical curl: a positive loop, and a negative bridge.
* The example on the torus: one region with two interlaced loops of the signs `+` and `-`.
* The cyclic order of the corners on the torus example passes straight through the virtual
  crossings.
* The example on the torus has genus one.
* The order at a vertex is always the one in which the walk around the region passes the
  corners; on the trefoil it is checked on the two regions with three corners.
* A curve with virtual crossings only gives one disc without bands.
* The boundary circles of every spanning subgraph are the curves of the matching state.
* Circles without crossings give discs; when all edges are negative the graph is the all-`A` one.
* The two colourings give dual graphs: regions and boundary circles, and the signs, are exchanged.
-/

namespace Virtual.LinkDiagram

namespace RibbonGraphSanity

open Diagram Diagram.BasicTest Sanity

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- A classical crossing has exactly two black corners, exchanged by the flip, and this gives one
edge for each classical crossing. -/
theorem card_edge (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (D.ribbonGraph χ hχ).Edge = Nat.card D.ClassicalCrossing := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun h : D.BlackCorner χ => (⟨h.1.1, h.2.1⟩ : D.ClassicalCrossing)) ?_)
    ⟨?_, ?_⟩)
  · intro a b h
    rcases h with rfl | rfl <;> rfl
  · intro p q
    induction p using Quotient.inductionOn with
    | h a => induction q using Quotient.inductionOn with
      | h b =>
        intro e
        obtain ⟨⟨c, i⟩, hc, hi⟩ := a
        obtain ⟨⟨c', i'⟩, hc', hi'⟩ := b
        obtain rfl : c = c' := congrArg Subtype.val e
        refine Quotient.sound ?_
        show _ = _ ∨ _ = _
        have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → ∀ i i', f i = true →
            f i' = true → i' = i ∨ i' = i + 2 := by decide
        rcases key (fun j => χ (c, j)) (hχ.apply_add_one hc) i i' hi hi' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  · intro c
    have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → ∃ i, f i = true := by decide
    obtain ⟨i, hi⟩ := key (fun j => χ (c.1, j)) (hχ.apply_add_one c.2)
    exact ⟨Quotient.mk _ ⟨(c.1, i), c.2, hi⟩, rfl⟩

/-- Each edge joins opposite corners of one crossing. -/
theorem flip_spec (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) :
    ((D.ribbonGraph χ hχ).flip h).1 = (h.1.1, h.1.2 + 2) := rfl

/-- An edge is negative exactly when a black corner of it, and then each, has an over end
named after it. -/
theorem mem_negativeEdges_iff (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) :
    (D.ribbonGraph χ hχ).edgeOf h ∈ D.negativeEdges χ hχ ↔ D.code.isOver h.1 = true :=
  Virtual.LinkDiagram.mem_negativeEdges_iff hχ h

/-- Two corners lie at one vertex exactly when one boundary walk passes both. -/
theorem vert_eq_iff (hχ : D.IsCheckerboardColouring χ) (h h' : D.BlackCorner χ) :
    (D.ribbonGraph χ hχ).vert h = (D.ribbonGraph χ hχ).vert h' ↔
      D.nextCorner.SameCycle h.1 h'.1 := by
  constructor
  · intro e
    have e' : (blackWalk hχ).SameCycle ⟨h.1, h.2.2⟩ ⟨h'.1, h'.2.2⟩ :=
      Quotient.exact (Sum.inl.inj e)
    unfold blackWalk at e'
    have e'' := Equiv.Perm.sameCycle_subtypePerm.1 e'
    exact e''
  · intro e
    exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 e))

/-- In every diagram a spanning subgraph has as many boundary circles as the state has curves
that joins the two black corners at a crossing exactly when the edge of the crossing is in it. -/
theorem numBoundary_eq_numCircles (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.ribbonGraph χ hχ).Edge) (s : D.State)
    (hs : ∀ h : D.BlackCorner χ,
      (D.ribbonGraph χ hχ).edgeOf h ∈ F ↔ s ⟨h.1.1, h.2.1⟩ = D.code.isOver h.1) :
    (D.ribbonGraph χ hχ).numBoundary F = D.numCircles s :=
  numBoundary_ribbonGraph hχ F s hs

/-- The graph of one colour, with all its edges, has one boundary circle for each region of the
other colour, and each graph has one edge at every classical crossing. -/
theorem numBoundary_univ_eq_regions (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph χ hχ).numBoundary Set.univ = Nat.card (BlackRegion hχ.compl) ∧
      Nat.card (D.ribbonGraph (fun d => !χ d) hχ.compl).Edge =
        Nat.card (D.ribbonGraph χ hχ).Edge :=
  ⟨numBoundary_univ hχ, by rw [card_edge, card_edge]⟩

/-- The graphs of the two colours have the same genus, whether or not the diagram is connected. -/
theorem genus_exchanged (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).genus = (D.ribbonGraph χ hχ).genus :=
  genus_compl hχ

/-- The edge of a crossing is negative for one colour exactly when it is positive for the other. -/
theorem negativeEdges_exchanged (hχ : D.IsCheckerboardColouring χ)
    (a : D.BlackCorner χ) (b : D.BlackCorner fun d => !χ d) (h : b.1.1 = a.1.1) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).edgeOf b ∈
        D.negativeEdges (fun d => !χ d) hχ.compl ↔
      (D.ribbonGraph χ hχ).edgeOf a ∉ D.negativeEdges χ hχ :=
  mem_negativeEdges_compl_iff hχ a b h

/-- The colouring of a curl that is black on the region with two corners. -/
def curlOuter (d : (classical (curl true)).code.Dart) : Bool := decide (d.2 = 0 ∨ d.2 = 2)

/-- The colouring of a curl that is black on the two regions with one corner. -/
def curlInner (d : (classical (curl true)).code.Dart) : Bool := decide (d.2 = 1 ∨ d.2 = 3)

/-- Both are colourings. -/
theorem isCheckerboardColouring_curl :
    (classical (curl true)).IsCheckerboardColouring curlOuter ∧
      (classical (curl true)).IsCheckerboardColouring curlInner := by
  decide +kernel

/-- An end of the curl. -/
def curlDart (i : ZMod 4) : (classical (curl true)).code.Dart := ((0 : Fin 1), i)

/-- Black on the region with two corners, the curl gives a positive loop: the two corners follow
each other at one vertex. -/
theorem ribbonGraph_curlOuter :
    let G := (classical (curl true)).ribbonGraph curlOuter isCheckerboardColouring_curl.1
    (∀ h h', G.vert h = G.vert h') ∧
      (∀ h, G.next h = G.flip h) ∧
      (classical (curl true)).negativeEdges curlOuter isCheckerboardColouring_curl.1 = ∅ := by
  intro G
  refine ⟨fun h h' => (vert_eq_iff _ h h').2 ?_, fun h => Subtype.ext ?_,
    Set.eq_empty_iff_forall_notMem.2 fun e => ?_⟩
  · revert h h'
    decide +kernel
  · show (classical (curl true)).cornerAfter 5 h.1 = (h.1.1, h.1.2 + 2)
    revert h
    decide +kernel
  · obtain ⟨h, rfl⟩ := Quotient.exists_rep e
    show ¬ G.edgeOf h ∈ _
    rw [mem_negativeEdges_iff]
    revert h
    decide +kernel

/-- Black on the two regions with one corner, the curl gives a negative bridge. -/
theorem ribbonGraph_curlInner :
    let G := (classical (curl true)).ribbonGraph curlInner isCheckerboardColouring_curl.2
    (∀ h, G.vert h ≠ G.vert (G.flip h)) ∧ (∀ h, G.next h = h) ∧
      (classical (curl true)).negativeEdges curlInner isCheckerboardColouring_curl.2 = Set.univ := by
  intro G
  refine ⟨fun h e => ?_, fun h => Subtype.ext ?_, Set.eq_univ_of_forall fun e => ?_⟩
  · have e' := (vert_eq_iff _ h (G.flip h)).1 e
    change (classical (curl true)).nextCorner.SameCycle h.1 (h.1.1, h.1.2 + 2) at e'
    clear e
    revert e'
    revert h
    decide +kernel
  · show (classical (curl true)).cornerAfter 5 h.1 = h.1
    revert h
    decide +kernel
  · obtain ⟨h, rfl⟩ := Quotient.exists_rep e
    show G.edgeOf h ∈ _
    rw [mem_negativeEdges_iff]
    revert h
    decide +kernel

/-- On the torus example the black corners follow each other alternately from the two classical
crossings around one region, so that there are two interlaced loops. -/
theorem ribbonGraph_torus :
    let G := torusDiagram.ribbonGraph torusColouring isCheckerboardColouring_torus
    (∀ h h', G.vert h = G.vert h') ∧ (∀ h, (G.next h).1.1 ≠ h.1.1) ∧
      (∀ h, G.next (G.next h) = G.flip h) := by
  intro G
  refine ⟨fun h h' => (vert_eq_iff _ h h').2 ?_, fun h => ?_, fun h => Subtype.ext ?_⟩
  · revert h h'
    decide +kernel
  · show (torusDiagram.cornerAfter 17 h.1).1 ≠ h.1.1
    revert h
    decide +kernel
  · show torusDiagram.cornerAfter 17 (torusDiagram.cornerAfter 17 h.1) = (h.1.1, h.1.2 + 2)
    revert h
    decide +kernel

/-- The order around a region on an example: `0`, then the first corner at the crossing `1`. -/
theorem cornerAfter_torus :
    torusDiagram.cornerAfter 17 (torusDart 0 0) = torusDart 1 0 ∧
      torusDiagram.cornerAfter 17 (torusDart 1 0) = torusDart 0 2 := by
  decide +kernel

/-- Of the two crossings of the torus example the first gives a positive edge, the second a
negative one. -/
theorem negativeEdges_torus (h : torusDiagram.BlackCorner torusColouring) :
    (torusDiagram.ribbonGraph torusColouring isCheckerboardColouring_torus).edgeOf h ∈
        torusDiagram.negativeEdges torusColouring isCheckerboardColouring_torus ↔
      h.1.1.val = 1 := by
  rw [mem_negativeEdges_iff]
  revert h
  decide +kernel

/-- The corner `(0, 0)` of the example is followed by `(1, 0)`: the region is on the right of the
arcs that leave its corners. -/
theorem ribbonGraph_next_torus :
    ((torusDiagram.ribbonGraph torusColouring isCheckerboardColouring_torus).next
      ⟨torusDart 0 0, by decide +kernel⟩).1 = torusDart 1 0 := by
  show torusDiagram.cornerAfter 17 (torusDart 0 0) = torusDart 1 0
  exact cornerAfter_torus.1

/-- The cyclic order of the corners on the torus example passes straight through the virtual
crossing: `(0, 0)`, `(1, 0)`, `(0, 2)`, `(1, 2)`. -/
theorem cornerPerm_torus :
    (cornerPerm isCheckerboardColouring_torus ⟨torusDart 0 0, by decide +kernel⟩).1 =
        torusDart 1 0 ∧
      (cornerPerm isCheckerboardColouring_torus ⟨torusDart 0 2, by decide +kernel⟩).1 =
        torusDart 1 2 := by
  show torusDiagram.cornerAfter 17 (torusDart 0 0) = _ ∧
    torusDiagram.cornerAfter 17 (torusDart 0 2) = _
  decide +kernel

/-- Between them the walk passes the virtual crossing `2` on a black side, which is no corner. -/
theorem nextCorner_torus_skipped :
    (torusDiagram.nextCorner (torusDart 0 0)).1.val = 2 ∧
      torusDiagram.isVirtual (torusDiagram.nextCorner (torusDart 0 0)).1 = true ∧
      torusColouring (torusDiagram.nextCorner (torusDart 0 0)) = true := by
  decide +kernel

/-- The ribbon graph of the example on the torus has genus one. -/
theorem genus_ribbonGraph_torus :
    (torusDiagram.ribbonGraph torusColouring isCheckerboardColouring_torus).genus = 1 := by
  have hc := isCheckerboardColouring_torus
  have hE : Nat.card (torusDiagram.ribbonGraph torusColouring hc).Edge = 2 := by
    rw [card_edge, Nat.card_eq_fintype_card]
    decide +kernel
  let h₀ : torusDiagram.BlackCorner torusColouring :=
    ⟨torusDart 0 0, by decide +kernel, by decide +kernel⟩
  have hV : ∀ v : BlackRegion hc, v = regionAt hc h₀ := by
    rintro (q | l)
    · induction q using Quotient.inductionOn with
      | h a =>
        refine congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 ?_))
        revert a
        decide +kernel
    · exact (l : Fin 0).elim0
  have : Subsingleton (BlackRegion hc) := ⟨fun a b => (hV a).trans (hV b).symm⟩
  have : Nonempty (BlackRegion hc) := ⟨regionAt hc h₀⟩
  have hB : (torusDiagram.ribbonGraph torusColouring hc).numBoundary Set.univ = 1 := by
    classical
    unfold Combinatorics.RibbonGraph.numBoundary
    have hall : ∀ a b : torusDiagram.BlackCorner torusColouring,
        ((torusDiagram.ribbonGraph torusColouring hc).next *
          (torusDiagram.ribbonGraph torusColouring hc).flipOn Set.univ).SameCycle a b := by
      have key : ∀ a b : torusDiagram.BlackCorner torusColouring, ∃ n : Fin 4,
          (fun d => torusDiagram.cornerAfter 17 (torusDiagram.code.opp d))^[n.val] a.1 = b.1 := by
        decide +kernel
      have step : ∀ (n : ℕ) (a : torusDiagram.BlackCorner torusColouring),
          ((((torusDiagram.ribbonGraph torusColouring hc).next *
            (torusDiagram.ribbonGraph torusColouring hc).flipOn Set.univ) ^ n) a).1 =
          (fun d => torusDiagram.cornerAfter 17 (torusDiagram.code.opp d))^[n] a.1 := by
        intro n
        induction n with
        | zero => intro a; rfl
        | succ n ih =>
          intro a
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih a,
            Equiv.Perm.mul_apply]
          have e : ∀ x : torusDiagram.BlackCorner torusColouring,
              (torusDiagram.ribbonGraph torusColouring hc).flipOn Set.univ x =
                (torusDiagram.ribbonGraph torusColouring hc).flip x := fun x => if_pos trivial
          rw [e]
          rfl
      intro a b
      obtain ⟨n, hn⟩ := key a b
      exact ⟨(n.val : ℤ), by rw [zpow_natCast]; exact Subtype.ext ((step n.val a).trans hn)⟩
    have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid
        ((torusDiagram.ribbonGraph torusColouring hc).next *
          (torusDiagram.ribbonGraph torusColouring hc).flipOn Set.univ))) :=
      ⟨fun p q => Quotient.inductionOn₂ p q fun a b => Quotient.sound (hall a b)⟩
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid
        ((torusDiagram.ribbonGraph torusColouring hc).next *
          (torusDiagram.ribbonGraph torusColouring hc).flipOn Set.univ))) := ⟨Quotient.mk _ h₀⟩
    rw [Nat.card_unique, Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun v =>
      Set.mem_range.2 ⟨h₀, Subsingleton.elim _ _⟩), Set.ncard_empty]
  have hk : (torusDiagram.ribbonGraph torusColouring hc).numComponentsOn Set.univ = 1 := by
    unfold Combinatorics.RibbonGraph.numComponentsOn Graph.rank
    have hs : Subsingleton ↥(torusDiagram.ribbonGraph torusColouring hc).underlyingGraph.vertexSet :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have : Nonempty (Quotient (Relation.EqvGen.setoid fun u v :
        ↥(torusDiagram.ribbonGraph torusColouring hc).underlyingGraph.vertexSet =>
        ∃ e ∈ (Set.univ : Set (torusDiagram.ribbonGraph torusColouring hc).Edge),
          (torusDiagram.ribbonGraph torusColouring hc).underlyingGraph.IsLink e u v)) :=
      ⟨Quotient.mk _ ⟨regionAt hc h₀, Set.mem_univ _⟩⟩
    rw [Nat.card_unique, Nat.card_unique]
    simp [Combinatorics.RibbonGraph.underlyingGraph, Set.ncard_univ, Nat.card_unique]
  unfold Combinatorics.RibbonGraph.genus
  rw [hk, hE, hB, Nat.card_unique]

/-- A curve with one virtual crossing and no classical one gives a disc without bands, whose
boundary is one circle. -/
theorem numBoundary_virtualCurl : ∀ (χ : virtualCurl.code.Dart → Bool)
    (hχ : virtualCurl.IsCheckerboardColouring χ),
    (virtualCurl.ribbonGraph χ hχ).numBoundary Set.univ = 1 := by
  intro χ hχ
  have hE : IsEmpty (virtualCurl.BlackCorner χ) := ⟨fun h => by simpa [virtualCurl] using h.2.1⟩
  have hsame : ∀ a b : virtualCurl.code.Dart, ∀ c : virtualCurl.code.Dart → Bool,
      virtualCurl.IsCheckerboardColouring c → c a = true → c b = true →
        virtualCurl.nextCorner.SameCycle a b := by
    decide +kernel
  have hex : ∀ c : virtualCurl.code.Dart → Bool, virtualCurl.IsCheckerboardColouring c →
      ∃ a, c a = true := by
    decide +kernel
  obtain ⟨a, ha⟩ := hex χ hχ
  let v : BlackRegion hχ := Sum.inl (Quotient.mk _ ⟨a, ha⟩)
  have hv : ∀ w : BlackRegion hχ, w = v := by
    rintro (q | l)
    · induction q using Quotient.inductionOn with
      | h b => exact congrArg Sum.inl (Quotient.sound
          (Equiv.Perm.sameCycle_subtypePerm.2 (hsame b.1 a χ hχ b.2 ha)))
    · exact (l : Fin 0).elim0
  unfold Combinatorics.RibbonGraph.numBoundary
  rw [show (Set.range (virtualCurl.ribbonGraph χ hχ).vert)ᶜ = {v} from
    Set.ext fun w => ⟨fun _ => hv w, fun _ ⟨h, _⟩ => hE.elim h⟩, Set.ncard_singleton,
    Nat.card_of_isEmpty, zero_add]

/-- In every diagram the next half-edge at a vertex is the first black corner at a classical
crossing that the walk around the region, on the right of its arcs, meets. -/
theorem next_isFirstReturn (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) :
    ∃ k, 0 < k ∧ ((D.ribbonGraph χ hχ).next h).1 = (D.nextCorner ^ k) h.1 ∧
      ∀ l, 0 < l → l < k →
        ¬(D.isVirtual ((D.nextCorner ^ l) h.1).1 = false ∧ χ ((D.nextCorner ^ l) h.1) = true) :=
  nextBlackCorner_spec hχ h

/-- An end of the trefoil. -/
def trefoilDart (c : Fin 3) (i : ZMod 4) : (classical (trefoil true)).code.Dart := (c, i)

/-- Black outside and in the middle, the trefoil gives two vertices with three half-edges each;
at both the crossings follow one another along the walk, `0`, `1`, `2` at one and `0`, `2`, `1` at the other. -/
theorem ribbonGraph_next_trefoil : ∀ (χ : (classical (trefoil true)).code.Dart → Bool)
    (hχ : (classical (trefoil true)).IsCheckerboardColouring χ)
    (h : (classical (trefoil true)).BlackCorner χ), (h.1.2 = 0 ∨ h.1.2 = 2) → h.1.1.val = 0 →
    (((classical (trefoil true)).ribbonGraph χ hχ).next h).1 =
      if h.1.2 = 0 then trefoilDart 1 0 else trefoilDart 2 2 := by
  intro χ hχ h
  show (h.1.2 = 0 ∨ h.1.2 = 2) → h.1.1.val = 0 →
    (classical (trefoil true)).cornerAfter 13 h.1 = _
  generalize h.1 = d
  revert d
  decide +kernel

/-- The trefoil diagram alternates, and in each of its colourings all edges have one sign. -/
theorem negativeEdges_trefoil (χ : (classical (trefoil true)).code.Dart → Bool)
    (hχ : (classical (trefoil true)).IsCheckerboardColouring χ)
    (h h' : (classical (trefoil true)).BlackCorner χ) :
    (((classical (trefoil true)).ribbonGraph χ hχ).edgeOf h ∈
        (classical (trefoil true)).negativeEdges χ hχ ↔
      ((classical (trefoil true)).ribbonGraph χ hχ).edgeOf h' ∈
        (classical (trefoil true)).negativeEdges χ hχ) := by
  have key : ∀ f : (classical (trefoil true)).code.Crossing → Bool,
      (classical (trefoil true)).IsCheckerboardColouring
          (fun d => xor (f d.1) (decide (d.2 = 1 ∨ d.2 = 3))) →
      ∀ d d' : (classical (trefoil true)).code.Dart, xor (f d.1) (decide (d.2 = 1 ∨ d.2 = 3)) = true →
        xor (f d'.1) (decide (d'.2 = 1 ∨ d'.2 = 3)) = true →
        (classical (trefoil true)).code.isOver d = (classical (trefoil true)).code.isOver d' := by
    decide +kernel
  have heq : χ = fun d => xor (χ (d.1, 0)) (decide (d.2 = 1 ∨ d.2 = 3)) := by
    have four : ∀ x : ZMod 4 → Bool, (∀ j, x (j + 1) = !x j) →
        ∀ i, x i = xor (x 0) (decide (i = 1 ∨ i = 3)) := by decide
    funext d
    obtain ⟨c, i⟩ := d
    exact four (fun j => χ (c, j)) (hχ.apply_add_one rfl) i
  have hd := (congrFun heq h.1).symm.trans h.2.2
  have hd' := (congrFun heq h'.1).symm.trans h'.2.2
  rw [mem_negativeEdges_iff, mem_negativeEdges_iff,
    key (fun c => χ (c, 0)) (heq ▸ hχ) h.1 h'.1 hd hd']

/-- The sign is the one of the `A`-regions, the corners swept when the over strand turns
counterclockwise: an edge is positive exactly when each of its black corners follows,
counterclockwise, an over end. -/
theorem not_mem_negativeEdges_iff_swept (hχ : D.IsCheckerboardColouring χ)
    (h : D.BlackCorner χ) :
    (D.ribbonGraph χ hχ).edgeOf h ∉ D.negativeEdges χ hχ ↔
      D.code.isOver (h.1.1, h.1.2 - 1) = true := by
  rw [mem_negativeEdges_iff]
  have e := D.code.isOver_rot h.1.1 (h.1.2 - 1)
  rw [sub_add_cancel] at e
  simp [e]

/-- Flipping both smoothing choices flips the sign: a negative edge is one whose black corners
are joined by the `B`-smoothing, whose arcs cut off the white corners. -/
theorem mem_negativeEdges_iff_smooth_true (hχ : D.IsCheckerboardColouring χ)
    (h : D.BlackCorner χ) :
    (D.ribbonGraph χ hχ).edgeOf h ∈ D.negativeEdges χ hχ ↔
      D.code.smooth (fun _ => true) h.1 = (h.1.1, h.1.2 + 1) := by
  rw [mem_negativeEdges_iff]
  have hne : ∀ i : ZMod 4, i - 1 ≠ i + 1 := by decide
  cases e : D.code.isOver h.1
  · simp [Diagram.PD.smooth, e, hne h.1.2]
  · simp [Diagram.PD.smooth, e]

/-- Circles without crossings give as many discs without bands. -/
theorem numBoundary_circles : ∀ (k : ℕ) (χ : (classical (circles k)).code.Dart → Bool)
    (hχ : (classical (circles k)).IsCheckerboardColouring χ),
    ((classical (circles k)).ribbonGraph χ hχ).numBoundary Set.univ = k := by
  intro k χ hχ
  have hE : IsEmpty ((classical (circles k)).BlackCorner χ) := ⟨fun h => h.1.1.elim0⟩
  have hB : IsEmpty ((classical (circles k)).BlackDart χ) := ⟨fun h => h.1.1.elim0⟩
  unfold Combinatorics.RibbonGraph.numBoundary
  rw [show (Set.range ((classical (circles k)).ribbonGraph χ hχ).vert)ᶜ = Set.univ from
    Set.eq_univ_of_forall fun w ⟨h, _⟩ => hE.elim h, Set.ncard_univ, Nat.card_of_isEmpty, zero_add]
  exact Nat.card_sum.trans (by rw [Nat.card_of_isEmpty, zero_add, Nat.card_fin]; rfl)

/-- A component without crossings is a vertex at which no half-edge lies. -/
theorem loop_not_mem_range_vert (hχ : D.IsCheckerboardColouring χ) (l : Fin D.code.loops) :
    (Sum.inr l : BlackRegion hχ) ∉ Set.range (D.ribbonGraph χ hχ).vert :=
  fun ⟨_, h⟩ => Sum.inl_ne_inr h

/-- A black region that passes virtual crossings only is a vertex too, without half-edges. -/
theorem vertex_virtualCurl (χ : virtualCurl.code.Dart → Bool)
    (hχ : virtualCurl.IsCheckerboardColouring χ) :
    Nonempty (BlackRegion hχ) ∧
      ∀ v : BlackRegion hχ, v ∉ Set.range (virtualCurl.ribbonGraph χ hχ).vert := by
  have hex : ∀ c : virtualCurl.code.Dart → Bool, virtualCurl.IsCheckerboardColouring c →
      ∃ a, c a = true := by
    decide +kernel
  obtain ⟨a, ha⟩ := hex χ hχ
  exact ⟨⟨Sum.inl (Quotient.mk _ ⟨a, ha⟩)⟩,
    fun v ⟨h, _⟩ => by simpa [virtualCurl] using h.2.1⟩

/-- On a diagram without virtual crossings all of whose edges are negative the black regions are
the circles of the all-`A` state, and the graph is the all-`A` ribbon graph for the other
colouring: the half-edges, the edges, the cyclic orders and the vertices agree. -/
theorem ribbonGraph_eq_allARibbonGraph {D : PD} {χ : (classical D).code.Dart → Bool}
    (hχ : (classical D).IsCheckerboardColouring χ) (hc : D.IsCheckerboardColouring fun d => !χ d)
    (hneg : (classical D).negativeEdges χ hχ = Set.univ)
    (h h' : (classical D).BlackCorner χ) :
    let G := (classical D).ribbonGraph χ hχ
    let A := D.allARibbonGraph (fun d => !χ d) hc
    let f : (classical D).BlackCorner χ → {d : D.Dart // (!χ d) = false} :=
      fun x => ⟨x.1, by simp [x.2.2]⟩
    f (G.next h) = A.next (f h) ∧ f (G.flip h) = A.flip (f h) ∧
      (G.vert h = G.vert h' ↔ A.vert (f h) = A.vert (f h')) := by
  intro G A f
  have hover : ∀ x : (classical D).BlackCorner χ, D.isOver x.1 = true := fun x =>
    (mem_negativeEdges_iff hχ x).1 (hneg ▸ Set.mem_univ _)
  have hnext : ∀ x, f (G.next x) = A.next (f x) := by
    intro x
    have e : ((classical D).nextCorner x.1) = D.smooth (fun _ => false) (D.edge x.1) := by
      show D.rot (D.edge x.1) = _
      have h1 : χ (D.rot (D.edge x.1)) = true := (hχ.1 x.1).trans x.2.2
      have h2 := hover ⟨D.rot (D.edge x.1), rfl, h1⟩
      have h3 : D.isOver (D.rot (D.edge x.1)) = !D.isOver (D.edge x.1) := D.isOver_rot _ _
      rw [h2] at h3
      simp [PD.smooth, PD.rot, show D.isOver (D.edge x.1) = false by simpa using h3.symm]
    obtain ⟨i, hi, e1, e2⟩ := next_isFirstReturn hχ x
    obtain rfl : i = 1 := by
      by_contra hne
      exact e2 1 Nat.one_pos (by omega) ⟨rfl, (hχ.1 x.1).trans x.2.2⟩
    exact Subtype.ext (e1.trans (by rw [pow_one]; exact e))
  refine ⟨hnext h, Subtype.ext rfl, ?_⟩
  constructor
  · intro e
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' e
    rw [← hn]
    clear hn e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hnext, A.vert_next]; exact ih
  · intro e
    obtain ⟨n, hn⟩ := A.exists_pow_next_eq (f h) (f h') e
    have key : ∀ n, f ((G.next ^ n) h) = (A.next ^ n) (f h) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih, pow_succ', Equiv.Perm.mul_apply]
    have hh : h' = (G.next ^ n) h :=
      Subtype.ext (congrArg Subtype.val ((key n).trans hn)).symm
    rw [hh]
    clear hh key hn e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.vert_next]; exact ih

/-- The curl, black on the regions with one corner, is a diagram of this kind. -/
theorem ribbonGraph_curlInner_allA :
    (curl true).IsCheckerboardColouring (fun d => !curlInner d) ∧
      (classical (curl true)).negativeEdges curlInner isCheckerboardColouring_curl.2 = Set.univ :=
  ⟨by decide +kernel, ribbonGraph_curlInner.2.2⟩

end RibbonGraphSanity

end Virtual.LinkDiagram
