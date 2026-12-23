import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeCharts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeLayout
import Mathlib.Tactic.DeriveFintype

/-!
# The pieces of probes on a graph

All strands and squares that occur in the probes of a graph with given charts, each with its chart
and, for the ends of strands, its place: the frames in the sheets of the vertices, the squares of
the ports, a band with a loop along each edge or, in its place, the two ends of a cut band. A mode
says which edges are cut and which vertices are present.

## Main definitions

* `Canon.Skein.ProbeBoxes`: the colours and coupon colours of the pieces.
* `Canon.Skein.ProbeStrand`, `Canon.Skein.ProbeSquare`: the indices of the pieces.
* `Canon.Skein.ProbeMode`: which edges are cut and which vertices are present.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v

/-- The strands of probes: the arcs in the sheets (low or high), the strands of a band with a loop
and those of the ends of a cut band. -/
inductive ProbeStrand (Edge : Type)
  /-- The low (`true`) or high arc of an end. -/
  | arc (a : Edge × Bool) (low : Bool)
  /-- A strand of a band with a loop. -/
  | loop (e : Edge) (k : Fin 9)
  /-- A strand at the end of a cut band. -/
  | cut (a : Edge × Bool) (k : Fin 2)
  deriving Fintype

/-- The squares of probes: those above and below the ports of a sheet, the turn and the pass at a
port, the squares of a band with a loop and those that end cut bands. -/
inductive ProbeSquare (Vertex Edge : Type)
  /-- The square of the low (`true`) or high strands at a vertex. -/
  | frame (v : Vertex) (low : Bool)
  /-- The turn (`true`) or the pass at an end. -/
  | port (a : Edge × Bool) (turn : Bool)
  /-- A square of a band with a loop. -/
  | loop (e : Edge) (k : Fin 7)
  /-- The end of a cut band. -/
  | close (a : Edge × Bool)
  deriving Fintype

/-- A graph with finitely many edges has finitely many strands of probes. -/
instance {Edge : Type} [Finite Edge] : Finite (ProbeStrand Edge) := by
  have := Fintype.ofFinite Edge
  infer_instance

/-- A finite graph has finitely many squares of probes. -/
instance {Vertex Edge : Type} [Finite Vertex] [Finite Edge] :
    Finite (ProbeSquare Vertex Edge) := by
  have := Fintype.ofFinite Edge
  have := Fintype.ofFinite Vertex
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} (P : ProbeCharts o endPoint low)
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (κ Coupon) in
/-- A colour for the low strand, the high strand and the loop of each edge and what the coupons
carry. -/
structure ProbeBoxes where
  /-- The colour of the low strand of an edge. -/
  lowColour : Edge → κ
  /-- The colour of the high strand of an edge. -/
  highColour : Edge → κ
  /-- The colour of the loop around an edge. -/
  loopColour : Edge → κ
  /-- The squares of a band with a loop. -/
  band : ∀ e, BandBoxes Coupon (lowColour e) (highColour e) (loopColour e)
  /-- The turn where an edge starts. -/
  turnStart : ∀ e, Coupon [] [(lowColour e, false), (lowColour e, true)]
  /-- The pass where an edge starts. -/
  passStart : ∀ e, Coupon [(highColour e, false)] [(highColour e, false)]
  /-- The end of a cut band where its edge starts. -/
  bandStart : ∀ e, Coupon [(lowColour e, true), (highColour e, false)] []
  /-- The end of a cut band where its edge ends. -/
  bandEnd : ∀ e, Coupon [] [(lowColour e, true), (highColour e, false)]
  /-- The pass where an edge ends. -/
  passEnd : ∀ e, Coupon [(lowColour e, true)] [(lowColour e, true)]
  /-- The turn where an edge ends. -/
  turnEnd : ∀ e, Coupon [(highColour e, false), (highColour e, true)] []
  /-- The square below the ports of a vertex. -/
  high : ∀ v, Coupon [] ((P.ends v).map fun a => (highColour a.1, a.2))
  /-- The square above the ports of a vertex. -/
  lowBox : ∀ v, Coupon ((P.ends v).map fun a => (lowColour a.1, a.2)) []

namespace ProbeCharts

/-- The position of an end among the ports of its vertex. -/
def index (a : Edge × Bool) : Fin (P.degree (endPoint a)) :=
  (P.portAt (endPoint a)).symm ⟨a, rfl⟩

/-- The end at the position of an end is that end. -/
lemma portAt_index (a : Edge × Bool) : (P.portAt (endPoint a) (P.index a)).1 = a := by
  rw [index, Equiv.apply_symm_apply]

/-- The end at a position has that position. -/
lemma index_portAt (v : Vertex) (i : Fin (P.degree v)) :
    (P.index (P.portAt v i).1 : ℕ) = i := by
  have key : ∀ a (h : endPoint a = v), (P.index a : ℕ) = ((P.portAt v).symm ⟨a, h⟩ : ℕ) := by
    rintro a rfl
    rfl
  rw [key _ (P.portAt v i).2]
  exact congrArg Fin.val ((P.portAt v).symm_apply_apply i)

end ProbeCharts

variable {P} (B : ProbeBoxes P κ Coupon)

namespace ProbeBoxes

/-- The coupons at a port. -/
def portBox : Edge × Bool → PortBox Coupon
  | (e, false) => .outgoing (B.lowColour e) (B.highColour e) (B.turnStart e) (B.passStart e)
      (B.bandStart e)
  | (e, true) => .incoming (B.lowColour e) (B.highColour e) (B.bandEnd e) (B.passEnd e)
      (B.turnEnd e)

/-- A strand of the probes, in the coordinates of its chart. -/
def strand : ProbeStrand Edge → StepStrand κ
  | .arc a true => lowArc (P.index a) a.2 (B.lowColour a.1)
  | .arc a false => highArc (P.index a) a.2 (B.highColour a.1)
  | .loop e k => loopStrand (B.lowColour e) (B.highColour e) (B.loopColour e) k
  | .cut a k => cutStrand a.2 0 (portLevel a.2) (B.lowColour a.1) (B.highColour a.1) k

/-- A square of the probes, in the coordinates of its chart. -/
def square : ProbeSquare Vertex Edge → FlatSquare κ Coupon
  | .frame v true => lowSquare (P.degree v) ⟨_, _, B.lowBox v⟩
  | .frame v false => highSquare (P.degree v) ⟨_, _, B.high v⟩
  | .port a true => turnSquare a.2 0 (portLevel a.2) (B.portBox a).turnLabel
  | .port a false => passSquare a.2 0 (portLevel a.2) (B.portBox a).passLabel
  | .loop e k => loopSquare (B.band e) k
  | .close a => endSquare a.2 0 (portLevel a.2) (B.portBox a).bandLabel

end ProbeBoxes

namespace ProbeCharts

variable (P)

/-- The chart of a strand: the sheet for an arc, else the band. -/
def strandChart : ProbeStrand Edge → Space → N
  | .arc a _ => P.sheet (endPoint a)
  | .loop e _ => P.band e
  | .cut a _ => P.band a.1

/-- The chart of a square: the sheet for those above and below the ports, else the band. -/
def squareChart : ProbeSquare Vertex Edge → Space → N
  | .frame v _ => P.sheet v
  | .port a _ => P.band a.1
  | .loop e _ => P.band e
  | .close a => P.band a.1

/-- The place of an arc on the square above or below the ports. -/
def portLeg (f : Edge × Bool → TangleEnd κ) (a : Edge × Bool) :
    Fin ((P.ends (endPoint a)).map f).length :=
  (P.index a).cast (by simp [ends])

end ProbeCharts

namespace ProbeBoxes

/-- The place of each end of a strand. -/
def place : ProbeStrand Edge × Bool → Σ c : ProbeSquare Vertex Edge, (B.square c).label.Port
  | (.arc a true, true) => ⟨.frame (endPoint a) true, .inl (P.portLeg _ a)⟩
  | (.arc (e, false) true, false) => ⟨.port (e, false) true, .inr ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.arc (e, true) true, false) => ⟨.port (e, true) false, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.arc a false, false) => ⟨.frame (endPoint a) false, .inr (P.portLeg _ a)⟩
  | (.arc (e, false) false, true) => ⟨.port (e, false) false, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.arc (e, true) false, true) => ⟨.port (e, true) true, .inl ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.loop e 0, false) => ⟨.port (e, false) true, .inr ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.loop e 0, true) => ⟨.loop e 0, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 1, false) => ⟨.loop e 0, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 1, true) => ⟨.loop e 5, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 2, false) => ⟨.loop e 5, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 2, true) => ⟨.port (e, true) false, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 3, false) => ⟨.port (e, false) false, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 3, true) => ⟨.loop e 1, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 4, false) => ⟨.loop e 1, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 4, true) => ⟨.loop e 6, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 5, false) => ⟨.loop e 6, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 5, true) => ⟨.port (e, true) true, .inl ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.loop e 6, false) => ⟨.loop e 2, .inr ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.loop e 6, true) => ⟨.loop e 3, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 7, false) => ⟨.loop e 3, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.loop e 7, true) => ⟨.loop e 4, .inl ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.loop e 8, false) => ⟨.loop e 2, .inr ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.loop e 8, true) => ⟨.loop e 4, .inl ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.cut (e, false) 0, false) => ⟨.port (e, false) true, .inr ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.cut (e, false) 0, true) => ⟨.close (e, false), .inl ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.cut (e, false) 1, false) => ⟨.port (e, false) false, .inr ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.cut (e, false) 1, true) => ⟨.close (e, false), .inl ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.cut (e, true) 0, false) => ⟨.close (e, true), .inr ⟨0, Nat.zero_lt_succ 1⟩⟩
  | (.cut (e, true) 0, true) => ⟨.port (e, true) false, .inl ⟨0, Nat.zero_lt_succ 0⟩⟩
  | (.cut (e, true) 1, false) => ⟨.close (e, true), .inr ⟨1, Nat.lt_succ_self 1⟩⟩
  | (.cut (e, true) 1, true) => ⟨.port (e, true) true, .inl ⟨0, Nat.zero_lt_succ 1⟩⟩

/-- Each end lies on the side of its place on which it is to lie. -/
lemma isLeft_place (q : ProbeStrand Edge × Bool) : (B.place q).2.isLeft = q.2 := by
  rcases q with ⟨⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩, s⟩
  · obtain ⟨e, b⟩ := a
    cases l <;> cases b <;> cases s <;> rfl
  · fin_cases k <;> cases s <;> rfl
  · obtain ⟨e, b⟩ := a
    fin_cases k <;> cases b <;> cases s <;> rfl

/-- Each end has the colour and direction of its place. -/
lemma portEnd_place (q : ProbeStrand Edge × Bool) :
    (B.square (B.place q).1).label.portEnd (B.place q).2 = (B.strand q.1).tip := by
  rcases q with ⟨⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩, s⟩
  · have key : ∀ f : Edge × Bool → TangleEnd κ,
        ((P.ends (endPoint a)).map f).get (P.portLeg f a) = f a := fun f => by
      rw [List.get_eq_getElem, List.getElem_map]
      refine congrArg f ?_
      simp only [ProbeCharts.ends, List.getElem_ofFn]
      exact P.portAt_index a
    obtain ⟨e, b⟩ := a
    cases l <;> cases b <;> cases s <;> first
      | rfl
      | exact key fun a => (B.highColour a.1, a.2)
      | exact key fun a => (B.lowColour a.1, a.2)
  · fin_cases k <;> cases s <;> rfl
  · obtain ⟨e, b⟩ := a
    fin_cases k <;> cases b <;> cases s <;> rfl

end ProbeBoxes

/-- Which edges are cut and which vertices are present; an edge that is not cut has both its
vertices. -/
structure ProbeMode (endPoint : Edge × Bool → Vertex) where
  /-- The cut edges. -/
  cut : Set Edge
  /-- The vertices present. -/
  present : Set Vertex
  mem_present : ∀ e ∉ cut, ∀ s, endPoint (e, s) ∈ present

namespace ProbeMode

variable (m : ProbeMode endPoint)

/-- The strands of a mode. -/
def HasStrand : ProbeStrand Edge → Prop
  | .arc a _ => endPoint a ∈ m.present
  | .loop e _ => e ∉ m.cut
  | .cut a _ => a.1 ∈ m.cut ∧ endPoint a ∈ m.present

/-- The squares of a mode. -/
def HasSquare : ProbeSquare Vertex Edge → Prop
  | .frame v _ => v ∈ m.present
  | .port a _ => endPoint a ∈ m.present
  | .loop e _ => e ∉ m.cut
  | .close a => a.1 ∈ m.cut ∧ endPoint a ∈ m.present

/-- The strands of a mode lie at its squares. -/
lemma hasSquare_place (B : ProbeBoxes P κ Coupon) {i : ProbeStrand Edge} (hi : m.HasStrand i)
    (s : Bool) : m.HasSquare (B.place (i, s)).1 := by
  rcases i with ⟨⟨e, b⟩, l⟩ | ⟨e, k⟩ | ⟨⟨e, b⟩, k⟩
  · cases l <;> cases b <;> cases s <;> exact hi
  · fin_cases k <;> cases s <;> first | exact hi | exact m.mem_present e hi _
  · fin_cases k <;> cases b <;> cases s <;> first | exact hi | exact hi.2

/-- The place of an end of a strand of a mode. -/
def place (B : ProbeBoxes P κ Coupon) (q : {i // m.HasStrand i} × Bool) :
    Σ c : {c // m.HasSquare c}, (B.square c.1).label.Port :=
  ⟨⟨(B.place (q.1.1, q.2)).1, m.hasSquare_place B q.1.2 q.2⟩, (B.place (q.1.1, q.2)).2⟩

/-- Each place of a mode has an end of one of its strands. -/
lemma surjective_place (B : ProbeBoxes P κ Coupon) : Surjective (m.place B) := by
  suffices h : ∀ (c : ProbeSquare Vertex Edge) (p : (B.square c).label.Port), m.HasSquare c →
      ∃ i, m.HasStrand i ∧ ∃ s, B.place (i, s) = ⟨c, p⟩ by
    rintro ⟨⟨c, hc⟩, p⟩
    obtain ⟨i, hi, s, hs⟩ := h c p hc
    refine ⟨(⟨i, hi⟩, s), ?_⟩
    have key : ∀ x : Σ c, (B.square c).label.Port, x = ⟨c, p⟩ → ∀ hx : m.HasSquare x.1,
        (⟨⟨x.1, hx⟩, x.2⟩ : Σ c : {c // m.HasSquare c}, (B.square c.1).label.Port) =
          ⟨⟨c, hc⟩, p⟩ := by
      rintro _ rfl hx
      rfl
    exact key _ hs _
  intro c p hc
  rcases c with ⟨v, l⟩ | ⟨⟨e, b⟩, t⟩ | ⟨e, k⟩ | ⟨e, b⟩
  · have key : ∀ (f : Edge × Bool → TangleEnd κ) (j : Fin ((P.ends v).map f).length),
        ∃ a, (⟨endPoint a, P.portLeg f a⟩ : Σ v, Fin ((P.ends v).map f).length) = ⟨v, j⟩ := by
      intro f j
      have hn : ((P.ends v).map f).length = P.degree v := by simp [ProbeCharts.ends]
      refine ⟨(P.portAt v (j.cast hn)).1, Sigma.ext (P.portAt v _).2 ?_⟩
      refine (Fin.heq_ext_iff ?_).2 ?_
      · exact congrArg (fun w => ((P.ends w).map f).length) (P.portAt v (j.cast hn)).2
      · exact P.index_portAt v (j.cast hn)
    cases l
    · rcases p with ⟨j, hj⟩ | j
      · exact absurd hj (Nat.not_lt_zero j)
      obtain ⟨a, ha⟩ := key (fun a => (B.highColour a.1, a.2)) j
      cases ha
      exact ⟨.arc a false, hc, false, rfl⟩
    · rcases p with j | ⟨j, hj⟩
      · obtain ⟨a, ha⟩ := key (fun a => (B.lowColour a.1, a.2)) j
        cases ha
        exact ⟨.arc a true, hc, true, rfl⟩
      · exact absurd hj (Nat.not_lt_zero j)
  · by_cases he : e ∈ m.cut <;> cases b <;> cases t <;> rcases p with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      rcases j with _ | _ | j <;>
      first
        | exact ⟨.arc (e, _) true, hc, false, rfl⟩ | exact ⟨.arc (e, _) false, hc, true, rfl⟩
        | exact ⟨.loop e 0, he, false, rfl⟩ | exact ⟨.loop e 2, he, true, rfl⟩
        | exact ⟨.loop e 3, he, false, rfl⟩ | exact ⟨.loop e 5, he, true, rfl⟩
        | exact ⟨.cut (e, false) 0, ⟨he, hc⟩, false, rfl⟩
        | exact ⟨.cut (e, false) 1, ⟨he, hc⟩, false, rfl⟩
        | exact ⟨.cut (e, true) 0, ⟨he, hc⟩, true, rfl⟩
        | exact ⟨.cut (e, true) 1, ⟨he, hc⟩, true, rfl⟩
        | (exfalso; simp [ProbeBoxes.square, ProbeBoxes.portBox, turnSquare, passSquare,
            PortBox.turnLabel, PortBox.passLabel, rectangle] at hj)
  · fin_cases k <;> rcases p with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases j with _ | _ | j <;>
      first
        | exact ⟨.loop e 0, hc, true, rfl⟩ | exact ⟨.loop e 1, hc, false, rfl⟩
        | exact ⟨.loop e 1, hc, true, rfl⟩ | exact ⟨.loop e 2, hc, false, rfl⟩
        | exact ⟨.loop e 3, hc, true, rfl⟩ | exact ⟨.loop e 4, hc, false, rfl⟩
        | exact ⟨.loop e 4, hc, true, rfl⟩ | exact ⟨.loop e 5, hc, false, rfl⟩
        | exact ⟨.loop e 6, hc, false, rfl⟩ | exact ⟨.loop e 8, hc, false, rfl⟩
        | exact ⟨.loop e 6, hc, true, rfl⟩ | exact ⟨.loop e 7, hc, false, rfl⟩
        | exact ⟨.loop e 7, hc, true, rfl⟩ | exact ⟨.loop e 8, hc, true, rfl⟩
        | (exfalso; simp [ProbeBoxes.square, loopSquare, rectangle] at hj)
  · cases b <;> rcases p with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases j with _ | _ | j <;>
      first
        | exact ⟨.cut (e, false) 0, hc, true, rfl⟩ | exact ⟨.cut (e, false) 1, hc, true, rfl⟩
        | exact ⟨.cut (e, true) 0, hc, false, rfl⟩ | exact ⟨.cut (e, true) 1, hc, false, rfl⟩
        | (exfalso; simp [ProbeBoxes.square, ProbeBoxes.portBox, endSquare,
            PortBox.bandLabel, rectangle] at hj)

end ProbeMode

end Canon.Skein

end
