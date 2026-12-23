import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeApart

/-!
# The low and the high graph of probes

With no edge cut and every vertex present the pieces of probes fall into a graph among the low
points and one among the high points; a change of colours and coupon colours makes each a colouring
of the same shape.

## Main definitions

* `Canon.Skein.ProbeBoxes.graph`: the graph of a mode.
* `Canon.Skein.ProbeBoxes.lowGraph`, `Canon.Skein.ProbeBoxes.highGraph`: its two parts when no edge
  is cut.

## Main statements

* `Canon.Skein.ProbeBoxes.image_lowGraph_subset`, `disjoint_image_highGraph`: where they lie.
* `Canon.Skein.ProbeBoxes.hasPieces_union`: together they are the graph with no edge cut.
* `Canon.Skein.ProbeBoxes.exists_recolour_highGraph`: high graphs are colourings.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v u' v'

/-- The low squares: those of the low strands. -/
def ProbeSquare.IsLow {Vertex Edge : Type} : ProbeSquare Vertex Edge → Prop
  | .frame _ l => l = true
  | .port a t => t = !a.2
  | .loop _ k => k = 0 ∨ k = 5
  | .close _ => True

/-- The strands with the low colour. -/
def ProbeStrand.IsLow {Edge : Type} : ProbeStrand Edge → Prop
  | .arc _ l => l = true
  | .loop _ k => (k : ℕ) < 3
  | .cut _ k => k = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low}
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {κ' : Type u'} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}

namespace ProbeMode

variable (endPoint) in
/-- No edge is cut and every vertex is present. -/
def allLoop : ProbeMode endPoint := ⟨∅, univ, fun _ _ _ => mem_univ _⟩

/-- With no edge cut there is no strand of a cut band. -/
lemma not_hasStrand_cut {a : Edge × Bool} {k : Fin 2} :
    ¬(allLoop endPoint).HasStrand (.cut a k) := fun h => h.1

/-- The square at an end of a strand of a band with the loop or of an arc is low exactly if the
strand has the low colour. -/
lemma isLow_place (B : ProbeBoxes P κ Coupon) {i : ProbeStrand Edge}
    (hi : (allLoop endPoint).HasStrand i) (s : Bool) : (B.place (i, s)).1.IsLow ↔ i.IsLow := by
  rcases i with ⟨⟨e, b⟩, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
  · cases l <;> cases b <;> cases s <;>
      simp [ProbeBoxes.place, ProbeSquare.IsLow, ProbeStrand.IsLow]
  · fin_cases k <;> cases s <;> simp [ProbeBoxes.place, ProbeSquare.IsLow, ProbeStrand.IsLow]
  · exact absurd hi not_hasStrand_cut

variable [Finite Vertex] [Finite Edge]

/-- Where the layout of a mode puts an end. -/
lemma attach_layout (m : ProbeMode endPoint) (B : ProbeBoxes P κ Coupon)
    (i : Fin (Nat.card {i // m.HasStrand i})) (s : Bool) :
    ((Finite.equivFin {c // m.HasSquare c}).symm ((m.layout B).attach (i, s)).1).1 =
      (B.place (((Finite.equivFin _).symm i).1, s)).1 :=
  congrArg (fun x : Σ c : {c // m.HasSquare c}, (B.square c.1).label.Port => x.1.1)
    (StepLayout.attach_ofPlaces (χ := fun i : {i // m.HasStrand i} => P.strandChart i.1)
      (S := fun i => B.strand i.1) (χ' := fun c : {c // m.HasSquare c} => P.squareChart c.1)
      (m.bijective_place B) i s)

end ProbeMode

namespace ProbeBoxes

variable [Finite Vertex] [Finite Edge] (B : ProbeBoxes P κ Coupon)

/-- The graph of a mode. -/
def graph (m : ProbeMode endPoint) : ClosedEmbeddedRibbonGraph κ Coupon I N :=
  StepLayout.graph (m.isLaidOut_layout B)

/-- The numbered squares of the low strands when no edge is cut. -/
def lowSquares (c : Fin (Nat.card {c // (ProbeMode.allLoop endPoint).HasSquare c})) : Prop :=
  ((Finite.equivFin _).symm c).1.IsLow

/-- The two ends of a strand are at squares of the same kind. -/
lemma lowSquares_attach (i : Fin ((ProbeMode.allLoop endPoint).layout B).numStrands) (s : Bool) :
    lowSquares (((ProbeMode.allLoop endPoint).layout B).attach (i, s)).1 ↔
      ((Finite.equivFin {i // (ProbeMode.allLoop endPoint).HasStrand i}).symm i).1.IsLow := by
  unfold lowSquares
  erw [ProbeMode.attach_layout]
  exact ProbeMode.isLow_place B ((Finite.equivFin _).symm i).2 s

/-- The graph of the low pieces. -/
def lowGraph : ClosedEmbeddedRibbonGraph κ Coupon I N :=
  StepLayout.graph (StepLayout.isLaidOut_part (P := lowSquares)
    (hP := fun i => (B.lowSquares_attach i false).trans (B.lowSquares_attach i true).symm)
    ((ProbeMode.allLoop endPoint).isLaidOut_layout B))

/-- The graph of the high pieces. -/
def highGraph : ClosedEmbeddedRibbonGraph κ Coupon I N :=
  StepLayout.graph (StepLayout.isLaidOut_part (P := fun c => ¬lowSquares c)
    (hP := fun i => not_congr ((B.lowSquares_attach i false).trans
      (B.lowSquares_attach i true).symm))
    ((ProbeMode.allLoop endPoint).isLaidOut_layout B))

/-- The two parts do not meet. -/
lemma disjoint_highGraph_lowGraph : Disjoint B.highGraph.1.image B.lowGraph.1.image :=
  (StepLayout.disjoint_image_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B)).symm

/-- The high graph and the low graph together are the graph with no edge cut. -/
theorem hasPieces_union : (B.graph (ProbeMode.allLoop endPoint)).1.HasPieces
    (B.highGraph.union B.lowGraph B.disjoint_highGraph_lowGraph).1
    (B.highGraph.union B.lowGraph B.disjoint_highGraph_lowGraph).1.loop
    (B.highGraph.union B.lowGraph B.disjoint_highGraph_lowGraph).1.edge
    (B.highGraph.union B.lowGraph B.disjoint_highGraph_lowGraph).1.coupon :=
  (EmbeddedRibbonGraph.hasPieces_union_comm B.lowGraph.1 B.highGraph.1
    B.disjoint_highGraph_lowGraph.symm).symm.trans
      (StepLayout.hasPieces_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B))

section Low

omit [Finite Vertex] [Finite Edge]

/-- A point near a port in the coordinates of its band lies in the room of the band, far from the
middle. -/
private lemma zone_mem (a : Edge × Bool) {u Y : ℝ} (hu : |u| ≤ 1 / 8) (hY : |Y| ≤ 1 / 5) :
    !₂[u, portLevel a.2 + Y, 0] ∈ bandRoom ∧ 2 ≤ |!₂[u, portLevel a.2 + Y, 0] 1| := by
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  refine ⟨⟨by simpa using hu, ?_, by simp⟩, ?_⟩ <;> cases a.2 <;>
    simp [portLevel, abs_le, le_abs] <;> first
      | (constructor <;> linarith) | exact .inl (by linarith) | exact .inr (by linarith)

/-- A strand with no cut is among the low points exactly if it has the low colour. -/
theorem strandChart_mem_iff {i : ProbeStrand Edge}
    (hi : (ProbeMode.allLoop endPoint).HasStrand i) {y : ℝ}
    (hy : y ∈ Icc (B.strand i).lo (B.strand i).hi) :
    P.strandChart i ((B.strand i).point y) ∈ low ↔ i.IsLow := by
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
  · cases l
    · refine iff_of_false ?_ (by simp [ProbeStrand.IsLow])
      rcases B.arc_mem a false hy with h | ⟨u, Y, hu, hY, hpos, he⟩
      · exact P.sheet_notMem _ _ h
      · show P.sheet _ _ ∉ low
        rw [he, ← P.band_port a hu hY]
        exact P.band_notMem _ _ (zone_mem a hu hY).1 (.inl (by simpa using hpos))
    · refine iff_of_true ?_ rfl
      rcases B.arc_mem a true hy with h | ⟨u, Y, hu, hY, hneg, he⟩
      · exact P.sheet_mem _ _ h
      · show P.sheet _ _ ∈ low
        rw [he, ← P.band_port a hu hY]
        exact P.band_mem _ _ (zone_mem a hu hY).1 (by simpa using hneg) (by simp)
          (.inr (zone_mem a hu hY).2)
  · obtain ⟨hm, -, hl, hh⟩ := loopStrand_facts (B.lowColour e) (B.highColour e) (B.loopColour e) k
        hy
    by_cases hk : (k : ℕ) < 3
    · exact iff_of_true (P.band_mem _ _ hm (hl hk).1 (hl hk).2.1 (.inl (hl hk).2.2)) hk
    · exact iff_of_false (P.band_notMem _ _ hm (hh (not_lt.1 hk))) hk
  · exact absurd hi ProbeMode.not_hasStrand_cut

/-- A square with no cut is among the low points exactly if it is one of the low strands. -/
theorem squareChart_mem_iff {c : ProbeSquare Vertex Edge}
    (hc : (ProbeMode.allLoop endPoint).HasSquare c) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    P.squareChart c ((B.square c).map p) ∈ low ↔ c.IsLow := by
  rcases c with ⟨v, l⟩ | ⟨⟨e, s⟩, t⟩ | ⟨e, k⟩ | a
  · cases l
    · exact iff_of_false (P.sheet_notMem _ _ (B.frame_mem v false hp)) (by simp [ProbeSquare.IsLow])
    · exact iff_of_true (P.sheet_mem _ _ (B.frame_mem v true hp)) rfl
  · obtain ⟨k, L, hk2, hk, h⟩ := (B.square_port_eq (e, s)).1 t
    obtain ⟨hm, -, hl, hh⟩ := portSquare_facts s k L ⟨p, hp⟩
    rw [h]
    by_cases hlow : t = !s
    · obtain ⟨h0, h2, h1⟩ := hl (by subst hlow; cases s <;> fin_cases k <;> simp_all)
      exact iff_of_true (P.band_mem _ _ hm h0 h2 (.inr h1)) hlow
    · exact iff_of_false
        (P.band_notMem _ _ hm (.inl (hh (by cases s <;> cases t <;> fin_cases k <;> simp_all))))
        hlow
  · obtain ⟨hm, -, hl, hh⟩ := loopSquare_facts _ _ _ (B.band e) k ⟨p, hp⟩
    by_cases hk : k = 0 ∨ k = 5
    · exact iff_of_true (P.band_mem _ _ hm (hl hk).1 (hl hk).2.1 (.inl (hl hk).2.2)) hk
    · exact iff_of_false
        (P.band_notMem _ _ hm (hh (fun h => hk (.inl h)) fun h => hk (.inr h))) hk
  · exact absurd hc.1 (notMem_empty _)

end Low

/-- The low graph lies among the low points. -/
theorem image_lowGraph_subset : B.lowGraph.1.image ⊆ low := by
  rw [lowGraph, StepLayout.image_graph]
  rintro x hx
  simp only [mem_union, mem_iUnion, mem_image] at hx
  rcases hx with ⟨i, y, hy, rfl⟩ | ⟨c, p, hp, rfl⟩
  · obtain ⟨i', hi', rfl⟩ : ∃ i', ∃ hi' : lowSquares
        (((ProbeMode.allLoop endPoint).layout B).attach (i', false)).1,
        Finite.equivFin {i // lowSquares
          (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1} ⟨i', hi'⟩ = i :=
      ⟨_, _, Equiv.apply_symm_apply _ i⟩
    simp only [StepLayout.part, StepLayout.ofPlaces, Equiv.symm_apply_apply] at hy ⊢
    exact (B.strandChart_mem_iff (Subtype.prop _) hy).2 ((B.lowSquares_attach _ false).1 hi')
  · obtain ⟨c', hc', rfl⟩ : ∃ c', ∃ hc' : lowSquares c',
        Finite.equivFin {c // lowSquares (endPoint := endPoint) c} ⟨c', hc'⟩ = c :=
      ⟨_, _, Equiv.apply_symm_apply _ c⟩
    simp only [StepLayout.part, StepLayout.ofPlaces] at hp ⊢
    erw [Equiv.symm_apply_apply]
    exact (B.squareChart_mem_iff (Subtype.prop _) hp).2 hc'

/-- The high graph misses the low points. -/
theorem disjoint_image_highGraph : Disjoint B.highGraph.1.image low := by
  rw [highGraph, StepLayout.image_graph, disjoint_left]
  rintro x hx hA
  simp only [mem_union, mem_iUnion, mem_image] at hx
  rcases hx with ⟨i, y, hy, rfl⟩ | ⟨c, p, hp, rfl⟩
  · obtain ⟨i', hi', rfl⟩ : ∃ i', ∃ hi' : ¬lowSquares
        (((ProbeMode.allLoop endPoint).layout B).attach (i', false)).1,
        Finite.equivFin {i // ¬lowSquares
          (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1} ⟨i', hi'⟩ = i :=
      ⟨_, _, Equiv.apply_symm_apply _ i⟩
    simp only [StepLayout.part, StepLayout.ofPlaces, Equiv.symm_apply_apply] at hy hA
    exact hi' ((B.lowSquares_attach _ false).2
      ((B.strandChart_mem_iff (Subtype.prop _) hy).1 hA))
  · obtain ⟨c', hc', rfl⟩ : ∃ c', ∃ hc' : ¬lowSquares c',
        Finite.equivFin {c // ¬lowSquares (endPoint := endPoint) c} ⟨c', hc'⟩ = c :=
      ⟨_, _, Equiv.apply_symm_apply _ c⟩
    simp only [StepLayout.part, StepLayout.ofPlaces] at hp hA
    erw [Equiv.symm_apply_apply] at hA
    exact hc' ((B.squareChart_mem_iff (Subtype.prop _) hp).1 hA)

section Colours

variable (f : κ → κ') {B' : ProbeBoxes P κ' Coupon'}
  (hl : ∀ e, B'.lowColour e = f (B.lowColour e)) (hh : ∀ e, B'.highColour e = f (B.highColour e))
  (hw : ∀ e, B'.loopColour e = f (B.loopColour e))
include hl hh hw

omit [Finite Vertex] [Finite Edge] in
/-- The strands with the colours changed. -/
lemma strand_eq_mapColour (i : ProbeStrand Edge) : B'.strand i = (B.strand i).mapColour f := by
  rcases i with ⟨⟨e, b⟩, l⟩ | ⟨e, k⟩ | ⟨⟨e, b⟩, k⟩
  · cases l <;> cases b <;> simp only [strand, hl, hh] <;> rfl
  · simp only [strand, hl, hh, hw]
    fin_cases k <;> rfl
  · simp only [strand, hl, hh]
    fin_cases k <;> cases b <;> rfl

omit [Finite Vertex] [Finite Edge] in
/-- The squares with the colours changed. -/
lemma square_mapColour (c : ProbeSquare Vertex Edge) :
    (B'.square c).map = (B.square c).map ∧
      (B'.square c).label.bottom = (B.square c).label.bottom.map (Prod.map f id) ∧
      (B'.square c).label.top = (B.square c).label.top.map (Prod.map f id) := by
  rcases c with ⟨v, l⟩ | ⟨⟨e, b⟩, t⟩ | ⟨e, k⟩ | ⟨e, b⟩
  · cases l <;>
      simp [square, FlatSquare.map, lowSquare, highSquare, rectangle, hl, hh, Function.comp_def]
  · cases b <;> cases t <;> simp [square, FlatSquare.map, portBox, PortBox.turnLabel,
      PortBox.passLabel, turnSquare, passSquare, rectangle, hl, hh]
  · fin_cases k <;> simp [square, FlatSquare.map, loopSquare, rectangle, hl, hh, hw]
  · cases b <;> simp [square, FlatSquare.map, portBox, PortBox.bandLabel, endSquare, rectangle,
      hl, hh]

/-- With the colours changed the high graph is, up to numbering, a colouring of the high graph. -/
theorem exists_recolour_highGraph : ∃ g, B'.highGraph.1.HasPieces (B.highGraph.recolour f g).1
    (B.highGraph.recolour f g).1.loop (B.highGraph.recolour f g).1.edge
    (B.highGraph.recolour f g).1.coupon := by
  refine StepLayout.exists_hasPieces_recolour f
    (StepLayout.isLaidOut_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B))
    (StepLayout.isLaidOut_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B'))
    ((Finite.equivFin _).symm.trans ((Equiv.subtypeEquivRight fun i => ?_).trans
      (Finite.equivFin _))) (Equiv.refl _) (fun i => ?_) fun c => ⟨rfl,
        B.square_mapColour f hl hh hw ((Finite.equivFin _).symm ((Finite.equivFin _).symm c).1).1⟩
  · exact not_congr ((B.lowSquares_attach i false).trans (B'.lowSquares_attach i false).symm)
  · have key : ∀ {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (i : Fin (Nat.card α)),
        (Finite.equivFin β).symm (((Finite.equivFin α).symm.trans (e.trans (Finite.equivFin β))) i)
            =
          e ((Finite.equivFin α).symm i) := fun e i => by simp
    simp only [StepLayout.part, StepLayout.ofPlaces]
    erw [key]
    exact ⟨rfl, B.strand_eq_mapColour f hl hh hw _⟩

end Colours

end ProbeBoxes

end Canon.Skein

end
