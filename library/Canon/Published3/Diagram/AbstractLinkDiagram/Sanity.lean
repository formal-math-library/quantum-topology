/-
Tests of abstract link diagrams.
-/
import Canon.Lemmas.Links3.AbstractLinkDiagram.Unlink
import Canon.Published3.Diagram.AbstractLinkDiagram
import Canon.Virtual.LinkDiagram.Sanity

/-!
# Tests of abstract link diagrams

* The link diagrams in the plane are the abstract link diagrams on the sphere (`planeEquiv`).
* The virtual Hopf link and the virtual trefoil, of genus one, are diagrams of no link in the plane.
* Every virtual link diagram in the plane has an abstract link diagram, got by going straight on at
  the virtual crossings (`exists_isSkimming`).
* Over and under matter, the names of the ends do not: the two trefoils are different diagrams.
* Every diagram can be directed; the signs are those of the diagrams in the plane, and the linking
  numbers of the virtual Hopf link are not symmetric.
* The diagram of disjoint circles is the standard diagram of the unlink.
-/

namespace Published3.AbstractLinkDiagram

namespace Sanity

open Diagram Diagram.BasicTest Diagram.Example

/-! ### Link diagrams in the plane -/

/-- A link diagram in the plane as an abstract link diagram. -/
def ofPD (P : PD) : AbstractLinkDiagram :=
  ⟨P.numCrossings, P.edge, P.edge_edge, P.edge_ne, P.isOver, P.isOver_rot, P.loops⟩

/-- An abstract link diagram on the sphere as a link diagram in the plane. -/
def toPD (A : AbstractLinkDiagram) (h : IsPlanarPairing A.edge) : PD :=
  haveI : Fact (IsPlanarPairing A.edge) := ⟨h⟩
  ⟨A.numCrossings, A.edge, A.edge_edge, A.edge_ne, A.isOver, A.isOver_add_one, A.loops⟩

/-- **The link diagrams in the plane are the abstract link diagrams on the sphere.** -/
def planeEquiv : PD ≃ {A : AbstractLinkDiagram // IsPlanarPairing A.edge} where
  toFun P := ⟨ofPD P, P.planar.out⟩
  invFun A := toPD A.1 A.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The genus of an abstract link diagram.**  The boundary circles of its surface fall short of
Euler's count for spheres by an even number `2 g`, and the diagram is one of a link in the plane
exactly when `g = 0`. -/
theorem exists_genus (A : AbstractLinkDiagram) :
    ∃ g : ℕ, faceCount A.edge A.edge_edge + 2 * g = A.numCrossings + 2 * pieceCount A.edge ∧
      ((∃ P : PD, ofPD P = A) ↔ g = 0) := by
  obtain ⟨g, hg⟩ := exists_genus_pairing A.edge A.edge_edge A.edge_ne
  refine ⟨g, hg, ?_, fun h => ?_⟩
  · rintro ⟨P, rfl⟩
    have h := (isPlanarPairing_iff (ofPD P).edge_edge).1 P.planar.out
    omega
  · exact ⟨toPD A ((isPlanarPairing_iff A.edge_edge).2 (by omega)), rfl⟩

/-! ### Examples -/

/-- The virtual Hopf link: one crossing of two closed curves. -/
def virtualHopf : AbstractLinkDiagram :=
  ⟨1, virtualHopfEdge, virtualHopfEdge_edge, virtualHopfEdge_ne, PD.overOfOdd fun _ => true,
    PD.overOfOdd_rot _, 0⟩

/-- The virtual trefoil: one closed curve, which meets each of two crossings twice, in turn. -/
def virtualTrefoil : AbstractLinkDiagram :=
  ⟨2, virtualTrefoilEdge, virtualTrefoilEdge_edge, virtualTrefoilEdge_ne,
    PD.overOfOdd ![true, false], PD.overOfOdd_rot _, 0⟩

/-- The virtual Hopf link lies on a torus: its surface has one boundary circle. -/
theorem faceCount_virtualHopf : faceCount virtualHopf.edge virtualHopf.edge_edge = 1 := by decide

/-- The virtual Hopf link and the virtual trefoil are not diagrams of links in the plane. -/
theorem not_exists_plane :
    (¬ ∃ P : PD, ofPD P = virtualHopf) ∧ ¬ ∃ P : PD, ofPD P = virtualTrefoil :=
  ⟨fun ⟨P, h⟩ => not_isPlanarPairing_virtual.1
      (h ▸ P.planar.out : IsPlanarPairing virtualHopf.edge),
    fun ⟨P, h⟩ => not_isPlanarPairing_virtual.2
      (h ▸ P.planar.out : IsPlanarPairing virtualTrefoil.edge)⟩

/-! ### Virtual link diagrams in the plane -/

/-- The end `y` is reached from the end `x` along an arc that goes straight on at every virtual
crossing on its way: after `k` virtual crossings one arrives at the classical crossing of `y`. -/
def Leads (V : Virtual.LinkDiagram) (x y : V.code.Dart) : Prop :=
  ∃ k : ℕ, (∀ j < k, V.isVirtual ((fun z => V.code.edge (V.code.opp z))^[j] (V.code.edge x)).1) ∧
    V.isVirtual y.1 = false ∧ (fun z => V.code.edge (V.code.opp z))^[k] (V.code.edge x) = y

variable {V : Virtual.LinkDiagram} {x y y' : V.code.Dart}

theorem Leads.unique (h : Leads V x y) (h' : Leads V x y') : y = y' := by
  obtain ⟨k, hk, hy, rfl⟩ := h
  obtain ⟨k', hk', hy', rfl⟩ := h'
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · rw [hk' k hlt] at hy
    exact absurd hy (by decide)
  · rfl
  · rw [hk k' hlt] at hy'
    exact absurd hy' (by decide)

theorem opp_opp (V : Virtual.LinkDiagram) (d : V.code.Dart) : V.code.opp (V.code.opp d) = d := by
  have key : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  exact Prod.ext rfl (key d.2)

theorem opp_ne (V : Virtual.LinkDiagram) (d : V.code.Dart) : V.code.opp d ≠ d := by
  have key : ∀ i : ZMod 4, i + 2 ≠ i := by decide
  exact fun h => key d.2 (congrArg Prod.snd h)

/-- Back along the way: `j` steps from the far end lead to the end opposite to the one passed
`j + 1` steps before the arrival. -/
theorem iterate_back (k : ℕ) (hy : (fun z => V.code.edge (V.code.opp z))^[k] (V.code.edge x) = y) :
    (∀ j < k, (fun z => V.code.edge (V.code.opp z))^[j] (V.code.edge y) =
      V.code.opp ((fun z => V.code.edge (V.code.opp z))^[k - 1 - j] (V.code.edge x))) ∧
    (fun z => V.code.edge (V.code.opp z))^[k] (V.code.edge y) = x := by
  have h1 : ∀ j < k, (fun z => V.code.edge (V.code.opp z))^[j] (V.code.edge y) =
      V.code.opp ((fun z => V.code.edge (V.code.opp z))^[k - 1 - j] (V.code.edge x)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply'] at hy
      rw [← hy]
      exact V.code.edge_edge _
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, k - 1 - j = m + 1 := ⟨k - 2 - j, by omega⟩
      have hm' : k - 1 - (j + 1) = m := by omega
      rw [hm, hm', Function.iterate_succ_apply', opp_opp, V.code.edge_edge]
  refine ⟨h1, ?_⟩
  cases k with
  | zero =>
    rw [← hy]
    exact V.code.edge_edge x
  | succ k =>
    rw [Function.iterate_succ_apply', h1 k (by omega), opp_opp]
    have : k + 1 - 1 - k = 0 := by omega
    rw [this]
    exact V.code.edge_edge x

theorem Leads.symm (h : Leads V x y) (hx : V.isVirtual x.1 = false) : Leads V y x := by
  obtain ⟨k, hk, hy, hxy⟩ := h
  obtain ⟨h1, h2⟩ := iterate_back k hxy
  refine ⟨k, fun j hj => ?_, hx, h2⟩
  rw [h1 j hj]
  exact hk (k - 1 - j) (by omega)

theorem Leads.ne (h : Leads V x y) : y ≠ x := by
  rintro rfl
  obtain ⟨k, hk, -, hxy⟩ := h
  obtain ⟨h1, -⟩ := iterate_back k hxy
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · cases m with
    | zero => exact V.code.edge_ne y hxy
    | succ m =>
      have h2 := h1 (m + 1) (by omega)
      have h3 : 2 * (m + 1) - 1 - (m + 1) = m := by omega
      rw [h3, Function.iterate_succ_apply'] at h2
      exact V.code.edge_ne _ h2
  · have h2 := h1 m (by omega)
    have h3 : 2 * m + 1 - 1 - m = m := by omega
    rw [h3] at h2
    exact opp_ne V _ h2.symm

/-- From every end at a classical crossing an arc leads to an end at a classical crossing. -/
theorem exists_leads (hx : V.isVirtual x.1 = false) : ∃ y, Leads V x y := by
  have hσ : Function.Injective fun z => V.code.edge (V.code.opp z) := fun a b hab => by
    rw [← opp_opp V a, ← V.code.edge_edge (V.code.opp a),
      show V.code.edge (V.code.opp a) = _ from hab, V.code.edge_edge, opp_opp]
  have hex : ∃ k, V.isVirtual ((fun z => V.code.edge (V.code.opp z))^[k] (V.code.edge x)).1 =
      false := by
    obtain ⟨N, hN, h⟩ := Function.mem_periodicPts.1 (hσ.mem_periodicPts (V.code.edge x))
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have h1 : V.code.opp ((fun z => V.code.edge (V.code.opp z))^[m] (V.code.edge x)) = x := by
      have h2 := congrArg V.code.edge (h.eq)
      rw [Function.iterate_succ_apply', V.code.edge_edge, V.code.edge_edge] at h2
      exact h2
    exact ⟨m, (congrArg (fun d => V.isVirtual d.1) h1).trans hx⟩
  exact ⟨_, Nat.find hex, fun j hj => by simpa using Nat.find_min hex hj, Nat.find_spec hex, rfl⟩

/-- The number of closed curves of a virtual link diagram that meet no classical crossing: the
components of its code without crossings, and the classes of ends, joined along arcs and straight
across crossings, with virtual crossings alone. -/
noncomputable def numFree (V : Virtual.LinkDiagram) : ℕ :=
  V.code.loops + Nat.card {q : Quotient (Relation.EqvGen.setoid fun x y : V.code.Dart =>
    y = V.code.edge x ∨ y = V.code.opp x) // ∀ d, Quotient.mk _ d = q → V.isVirtual d.1 = true}

/-- The abstract link diagram `A` is got from the virtual link diagram `V` by skimming: its
crossings are the classical crossings of `V`, with their over and under strands, and its arcs go
straight on at the virtual crossings. -/
def IsSkimming (V : Virtual.LinkDiagram) (A : AbstractLinkDiagram) : Prop :=
  ∃ e : Fin A.numCrossings ≃ V.ClassicalCrossing,
    (∀ c i, Leads V ((e c).1, i) ((e (A.edge (c, i)).1).1, (A.edge (c, i)).2)) ∧
      (∀ c i, A.isOver (c, i) = V.code.isOver ((e c).1, i)) ∧ A.loops = numFree V

/-- **Every virtual link diagram has an abstract link diagram.** -/
theorem exists_isSkimming (V : Virtual.LinkDiagram) : ∃ A, IsSkimming V A := by
  classical
  let e : Fin (Fintype.card V.ClassicalCrossing) ≃ V.ClassicalCrossing :=
    (Fintype.equivFin V.ClassicalCrossing).symm
  let δ : Fin (Fintype.card V.ClassicalCrossing) × ZMod 4 → V.code.Dart := fun d =>
    ((e d.1).1, d.2)
  have hδ : ∀ d, V.isVirtual (δ d).1 = false := fun d => (e d.1).2
  have hinj : Function.Injective δ := fun a b h =>
    Prod.ext (e.injective (Subtype.ext (congrArg (fun d => d.1) h))) (congrArg (fun d => d.2) h)
  have hex : ∀ d, ∃ d', Leads V (δ d) (δ d') := fun d => by
    obtain ⟨y, hy⟩ := exists_leads (hδ d)
    have hy1 : V.isVirtual y.1 = false := by obtain ⟨_, _, h, _⟩ := hy; exact h
    have hd' : δ (e.symm ⟨y.1, hy1⟩, y.2) = y := by simp [δ]
    exact ⟨(e.symm ⟨y.1, hy1⟩, y.2), hd'.symm ▸ hy⟩
  choose f hf using hex
  exact ⟨⟨_, f, fun d => hinj ((hf (f d)).unique ((hf d).symm (hδ d))),
    fun d h => (hf d).ne (congrArg δ h), fun d => V.code.isOver (δ d),
    fun c i => V.code.isOver_rot (e c).1 i, numFree V⟩, e, fun c i => hf (c, i), fun _ _ => rfl,
    rfl⟩

/-- The virtual Hopf link in the plane, with one classical and one virtual crossing, skims to the
abstract virtual Hopf link. -/
theorem isSkimming_virtualHopf :
    IsSkimming Virtual.LinkDiagram.Sanity.virtualHopf virtualHopf := by
  have hc : ∀ d : Virtual.LinkDiagram.Sanity.virtualHopf.code.Dart,
      Virtual.LinkDiagram.Sanity.virtualHopf.isVirtual d.1 = true →
        Virtual.LinkDiagram.Sanity.virtualHopf.isVirtual
          (Virtual.LinkDiagram.Sanity.virtualHopf.code.edge d).1 = false := by decide +kernel
  have h0 : numFree Virtual.LinkDiagram.Sanity.virtualHopf = 0 := by
    have : IsEmpty {q : Quotient (Relation.EqvGen.setoid
        fun x y : Virtual.LinkDiagram.Sanity.virtualHopf.code.Dart =>
          y = Virtual.LinkDiagram.Sanity.virtualHopf.code.edge x ∨
            y = Virtual.LinkDiagram.Sanity.virtualHopf.code.opp x) //
        ∀ d, Quotient.mk _ d = q → Virtual.LinkDiagram.Sanity.virtualHopf.isVirtual d.1 = true} :=
      ⟨fun ⟨q, hq⟩ => by
        induction q using Quotient.inductionOn with
        | h d =>
          have h1 := hc d (hq d rfl)
          rw [hq _ (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl rfl))))] at h1
          exact absurd h1 (by decide)⟩
    rw [numFree, Nat.card_of_isEmpty]
    rfl
  refine ⟨⟨fun _ => ⟨(0 : Fin 2), rfl⟩, fun _ => (0 : Fin 1),
    fun _ => Subsingleton.elim (α := Fin 1) _ _, fun c => ?_⟩, fun c i => ⟨1, ?_, ?_, ?_⟩,
    fun c i => ?_, h0.symm⟩
  · revert c
    decide +kernel
  all_goals
    revert c i
    decide +kernel

/-! ### Components, over and under -/

/-- The passage from an end across the crossing to the opposite end. -/
def across (A : AbstractLinkDiagram) : Equiv.Perm (Fin A.numCrossings × ZMod 4) where
  toFun d := (d.1, d.2 + 2)
  invFun d := (d.1, d.2 - 2)
  left_inv d := by simp
  right_inv d := by simp

theorem across_across (A : AbstractLinkDiagram) (d : Fin A.numCrossings × ZMod 4) :
    across A (across A d) = d := by
  have key : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  exact Prod.ext rfl (key d.2)

theorem across_ne (A : AbstractLinkDiagram) (d : Fin A.numCrossings × ZMod 4) :
    across A d ≠ d := by
  have key : ∀ i : ZMod 4, i + 2 ≠ i := by decide
  exact fun h => key d.2 (congrArg Prod.snd h)

/-- The two ends of one strand at a crossing are both over or both under. -/
theorem isOver_opposite (A : AbstractLinkDiagram) (c : Fin A.numCrossings) (i : ZMod 4) :
    A.isOver (c, i + 2) = A.isOver (c, i) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → ∀ j, f (j + 2) = f j := by decide
  exact key (fun j => A.isOver (c, j)) (A.isOver_add_one c) i

/-- The number of closed curves: each curve with crossings is followed in both directions. -/
def numComponents (A : AbstractLinkDiagram) : ℕ :=
  numCycles (across A * Function.Involutive.toPerm A.edge A.edge_edge) / 2 + A.loops

/-- The virtual Hopf link has two components. -/
theorem numComponents_virtualHopf : numComponents virtualHopf = 2 := by decide

/-- The virtual trefoil is a knot. -/
theorem numComponents_virtualTrefoil : numComponents virtualTrefoil = 1 := by decide

/-- The abstract diagram of a link diagram in the plane has the same components. -/
theorem numComponents_ofPD (P : PD) : numComponents (ofPD P) = P.numComponentsB := rfl

/-- Two codes of one diagram: a renaming of the crossings and a turn of the names of the four ends
at each crossing carry arcs to arcs and over strands to over strands. -/
def Same (A B : AbstractLinkDiagram) : Prop :=
  A.loops = B.loops ∧ ∃ (φ : Fin A.numCrossings ≃ Fin B.numCrossings)
    (r : Fin A.numCrossings → ZMod 4),
      (∀ c i, B.edge (φ c, i + r c) =
        (φ (A.edge (c, i)).1, (A.edge (c, i)).2 + r (A.edge (c, i)).1)) ∧
      ∀ c i, B.isOver (φ c, i + r c) = A.isOver (c, i)

instance (A B : AbstractLinkDiagram) : Decidable (Same A B) := by
  unfold Same
  infer_instance

/-- Over and under are part of the diagram: the two trefoils are different. -/
theorem not_same_trefoil : ¬ Same (ofPD (trefoil true)) (ofPD (trefoil false)) := by
  decide +kernel

/-- The names are not: the trefoil with its ends renamed is the same diagram. -/
theorem same_trefoilTurned : Same (ofPD (trefoil true)) (ofPD trefoilTurned) := by
  decide +kernel

/-! ### Directions -/

/-- Two involutions without fixed points are both reversed by a suitable mark. -/
theorem exists_alternating {H : Type*} [Finite H] {α τ : Equiv.Perm H} (hα : ∀ x, α (α x) = x)
    (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) :
    ∃ f : H → Bool, (∀ x, f (α x) = !f x) ∧ ∀ x, f (τ x) = !f x := by
  classical
  let rep : H → H := fun x => (Quotient.mk (StateCircles.circleSetoid α τ) x).out
  have hrep : ∀ x, StateCircles.circleSetoid α τ (rep x) x := fun x =>
    Quotient.exact (Quotient.out_eq _)
  have hα1 : ∀ x, rep (α x) = rep x := fun x => congrArg Quotient.out
    (Quotient.sound (Setoid.symm' _ (StateCircles.circleSetoid_left α τ x)))
  have hτ1 : ∀ x, rep (τ x) = rep x := fun x => congrArg Quotient.out
    (Quotient.sound (Setoid.symm' _ (StateCircles.circleSetoid_right α τ x)))
  have hflip : ∀ x, (τ * α).SameCycle (rep x) (α x) ↔ ¬ (τ * α).SameCycle (rep x) x := by
    intro x
    constructor
    · exact fun h h' => StateCircles.not_sameCycle_alpha hα hαf hτ hτf x (h'.symm.trans h)
    · intro h
      have h1 := ((StateCircles.circleSetoid_iff_sameCycle hα hτ _ _).1 (hrep x)).resolve_left h
      rw [← StateCircles.sameCycle_alpha_iff hα hτ, hα] at h1
      exact h1
  have hstep : ∀ x, τ x = (τ * α) (α x) := fun x => by rw [Equiv.Perm.mul_apply, hα]
  refine ⟨fun x => decide ((τ * α).SameCycle (rep x) x), fun x => ?_, fun x => ?_⟩
  · show decide ((τ * α).SameCycle (rep (α x)) (α x)) = !decide ((τ * α).SameCycle (rep x) x)
    rw [hα1, ← decide_not]
    exact decide_eq_decide.2 (hflip x)
  · show decide ((τ * α).SameCycle (rep (τ x)) (τ x)) = !decide ((τ * α).SameCycle (rep x) x)
    rw [hτ1, ← decide_not, hstep]
    exact decide_eq_decide.2 (Equiv.Perm.sameCycle_apply_right.trans (hflip x))

/-- Every abstract link diagram can be directed. -/
theorem exists_directed (A : AbstractLinkDiagram) :
    ∃ X : OrientedAbstractLinkDiagram, X.toAbstractLinkDiagram = A := by
  obtain ⟨f, h1, h2⟩ := exists_alternating (α := Function.Involutive.toPerm A.edge A.edge_edge)
    (τ := across A) A.edge_edge A.edge_ne (across_across A) (across_ne A)
  exact ⟨{ A with out := f, out_edge := h1, out_add_two := fun c i => h2 (c, i) }, rfl⟩

/-- The sign of a crossing: positive when a quarter turn counterclockwise takes the direction of the
over strand to that of the under strand. -/
def sign (X : OrientedAbstractLinkDiagram) (c : Fin X.numCrossings) : ℤ :=
  if (X.out (c, 0) == X.out (c, 1)) != X.isOver (c, 1) then 1 else -1

/-- A directed link diagram in the plane as a directed abstract link diagram. -/
def ofOriented (P : PD) (o : P.Orientation) : OrientedAbstractLinkDiagram :=
  { ofPD P with out := o.out, out_edge := o.out_edge, out_add_two := fun c i => o.out_opp (c, i) }

/-- The signs of the crossings are those in the plane. -/
theorem sign_ofOriented (P : PD) (o : P.Orientation) (c : Fin P.numCrossings) :
    sign (ofOriented P o) c = P.sign o c := rfl

/-- The virtual Hopf link with the under strand running from its first to its third end, and the
over strand in one of its two directions. -/
def directedHopf (b : Bool) : OrientedAbstractLinkDiagram :=
  { virtualHopf with
    out := fun d => if d.2 = 0 then false else if d.2 = 2 then true else if d.2 = 1 then b else !b
    out_edge := by revert b; decide
    out_add_two := by revert b; decide }

/-- The virtual Hopf link is positive or negative, according to the directions. -/
theorem sign_directedHopf : ∀ b, sign (directedHopf b) (0 : Fin 1) = if b then 1 else -1 := by
  decide

/-- The linking number of the curves with the ends `S` over those with the ends `T`: the sum of the
signs of the crossings at which a curve of the first kind passes over one of the second. -/
def linking (X : OrientedAbstractLinkDiagram) (S T : Finset (Fin X.numCrossings × ZMod 4)) : ℤ :=
  ∑ c, if ∃ i j, X.isOver (c, i) = true ∧ X.isOver (c, j) = false ∧ (c, i) ∈ S ∧ (c, j) ∈ T then
    sign X c else 0

/-- The linking numbers of the positive virtual Hopf link are not symmetric: they are `1` and `0`,
as for no link in the plane. -/
theorem linking_directedHopf :
    linking (directedHopf true) {((0 : Fin 1), 1), ((0 : Fin 1), 3)}
        {((0 : Fin 1), 0), ((0 : Fin 1), 2)} = 1 ∧
      linking (directedHopf true) {((0 : Fin 1), 0), ((0 : Fin 1), 2)}
        {((0 : Fin 1), 1), ((0 : Fin 1), 3)} = 0 := by
  decide

/-- The diagram of `n` circles has no crossing and `n` components. -/
theorem circles_spec (n : ℕ) : (OrientedAbstractLinkDiagram.circles n).numCrossings = 0 ∧
    numComponents (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram = n := by
  refine ⟨rfl, ?_⟩
  have h := numComponents_ofPD (BasicTest.circles n)
  rw [BasicTest.numComponents_circles] at h
  exact h

/-- Three circles have three components, and no circle has none. -/
theorem numComponents_circles :
    numComponents (OrientedAbstractLinkDiagram.circles 3).toAbstractLinkDiagram = 3 ∧
      numComponents (OrientedAbstractLinkDiagram.circles 0).toAbstractLinkDiagram = 0 := by
  decide

/-- It is the diagram of `n` disjoint circles in the plane. -/
theorem ofPD_circles (n : ℕ) :
    ofPD (BasicTest.circles n) = (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram :=
  rfl

/-- It is the standard diagram of the unlink with `n` components. -/
theorem ofPD_unlink (n : ℕ) : (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram =
    ofPD (Published2.StandardDiagram.unlink n) :=
  circles_eq_unlink n

end Sanity

end Published3.AbstractLinkDiagram
