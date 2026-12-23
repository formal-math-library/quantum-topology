import Canon.Topology.Knot.Polynomial.Jones.Complexity
import Canon.Lemmas.Knot.TwoKinks
import Canon.Models.CableModels
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Polynomial LaurentPolynomial Set

namespace Khovanov.JonesComplexity.Sanity

open PDCode

/-- The positive Hopf link. -/
def hopfCode : PDCode := ⟨[((2, 3, 1, 4), 1), ((3, 2, 4, 1), 1)], 0⟩

/-- The one-crossing figure-eight curl with a positive crossing, a diagram of the unknot. -/
def curlCode : PDCode := ⟨[((1, 1, 2, 2), 1)], 0⟩

/-- The one-crossing figure-eight curl with a negative crossing. -/
def mirrorCurlCode : PDCode := ⟨[((1, 2, 2, 1), -1)], 0⟩

/-- A one-crossing code joining opposite slots (a virtual diagram on the torus). -/
def virtualCode : PDCode := ⟨[((1, 2, 1, 2), 1)], 0⟩

/-- A Reidemeister II diagram of the two-component unlink (one circle twice over). -/
def r2Code : PDCode := ⟨[((4, 1, 3, 2), 1), ((3, 1, 4, 2), -1)], 0⟩

/-- Two disjoint curls, a split diagram of the two-component unlink. -/
def twoCurlsCode : PDCode := ⟨[((1, 1, 2, 2), 1), ((3, 3, 4, 4), 1)], 0⟩

/-- The crossingless unknot. -/
def unknotCode : PDCode := ⟨[], 1⟩

/-- The empty link. -/
def emptyCode : PDCode := ⟨[], 0⟩

/-- A graph without edges has as many components as distinct vertices. -/
theorem numComponents_nil {α : Type*} [DecidableEq α] (vs : List α) :
    numComponents vs [] = vs.dedup.length := by
  simp [numComponents]

/-- Two vertices joined by an edge are one component. -/
theorem numComponents_pair {α : Type*} [DecidableEq α] (a b : α) :
    numComponents [a, b] [(a, b)] = 1 := by
  by_cases h : a = b <;> simp [numComponents, h]

/-- Merging along edges: the path `1 - 2 - 3 - 4` and the point `5` are two components. -/
theorem numComponents_path : numComponents [1, 2, 3, 4, 5] [(1, 2), (3, 4), (2, 3)] = 2 := by decide

/-- A triangle and a point are two components: the edge closing a cycle merges nothing. -/
theorem numComponents_triangle : numComponents [1, 2, 3, 4] [(1, 2), (2, 3), (3, 1)] = 2 := by
  decide

/-- A loop merges nothing, and a vertex listed twice is counted once. -/
theorem numComponents_loop : numComponents [1, 2, 2] [(1, 1)] = 2 := by decide

/-- Each edge adds at most one block: a graph has at most as many components, in the count of
`Khovanov.PDCode.numComponents`, as it has vertices and edges together. -/
theorem numComponents_le {α : Type*} [DecidableEq α] (vs : List α) (es : List (α × α)) :
    numComponents vs es ≤ vs.length + es.length := by
  unfold numComponents
  have key : ∀ (es : List (α × α)) (B : List (List α)),
      (es.foldl (fun B e => (e.1 :: e.2 :: (B.filter fun b => e.1 ∈ b ∨ e.2 ∈ b).flatten) ::
        B.filter fun b => ¬(e.1 ∈ b ∨ e.2 ∈ b)) B).length ≤ B.length + es.length := by
    intro es
    induction es with
    | nil => intro B; simp
    | cons e es ih =>
      intro B
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      rw [List.length_cons, List.length_cons]
      have := List.length_filter_le (fun b => decide ¬(e.1 ∈ b ∨ e.2 ∈ b)) B
      omega
  refine (key es _).trans ?_
  rw [List.length_map]
  have := List.Sublist.length_le (List.dedup_sublist vs)
  omega

/-- The blocks `B` are the classes on the set `V` of the equivalence relation generated
by `R`. -/
structure IsClasses {α : Type*} (B : List (List α)) (V : Set α) (R : α → α → Prop) : Prop where
  ne_nil : ∀ b ∈ B, b ≠ []
  disjoint : B.Pairwise List.Disjoint
  cover : ∀ x, (∃ b ∈ B, x ∈ b) ↔ x ∈ V
  conn : ∀ b ∈ B, ∀ x ∈ b, ∀ y ∈ b, Relation.EqvGen R x y
  edge : ∀ x y, R x y → ∃ b ∈ B, x ∈ b ∧ y ∈ b

/-- Two blocks with a common element are the same block. -/
theorem IsClasses.eq_of_mem {α : Type*} {B : List (List α)} {V : Set α} {R : α → α → Prop}
    (h : IsClasses B V R) {b b' : List α} (hb : b ∈ B) (hb' : b' ∈ B) {x : α} (hx : x ∈ b)
    (hx' : x ∈ b') : b = b' := by
  by_contra hne
  have : Std.Symm (List.Disjoint (α := α)) := ⟨fun _ _ h => h.symm⟩
  exact h.disjoint.forall hb hb' hne hx hx'

/-- The singletons of the distinct entries of a list are the classes of the empty relation. -/
theorem isClasses_dedup {α : Type*} [DecidableEq α] (vs : List α) :
    IsClasses (vs.dedup.map ([·])) {x | x ∈ vs} fun _ _ => False where
  ne_nil b hb := by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
    exact List.cons_ne_nil _ _
  disjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_dedup vs).imp fun {a b} hab =>
      List.singleton_disjoint.2 fun hb => hab (List.mem_singleton.1 hb)
  cover x := by
    constructor
    · rintro ⟨b, hb, hx⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_singleton.1 hx]
      exact List.mem_dedup.1 ha
    · intro hx
      exact ⟨[x], List.mem_map.2 ⟨x, List.mem_dedup.2 hx, rfl⟩, List.mem_singleton_self x⟩
  conn b hb x hx y hy := by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
    exact Relation.EqvGen.refl _
  edge _ _ h := h.elim

/-- Putting the blocks of the two ends of a new edge into one block gives the classes of the
relation with the new edge. -/
theorem IsClasses.step {α : Type*} [DecidableEq α] {B : List (List α)} {V : Set α}
    {R : α → α → Prop} (h : IsClasses B V R) (e : α × α) :
    IsClasses ((e.1 :: e.2 :: (B.filter fun b => e.1 ∈ b ∨ e.2 ∈ b).flatten) ::
      B.filter fun b => ¬(e.1 ∈ b ∨ e.2 ∈ b)) {x | x ∈ V ∨ x = e.1 ∨ x = e.2}
      fun x y => R x y ∨ (x, y) = e := by
  obtain ⟨u, v⟩ := e
  have hmem : ∀ x, x ∈ u :: v :: (B.filter fun b => u ∈ b ∨ v ∈ b).flatten ↔
      x = u ∨ x = v ∨ ∃ b ∈ B, (u ∈ b ∨ v ∈ b) ∧ x ∈ b := by
    intro x
    simp only [List.mem_cons, List.mem_flatten, List.mem_filter, decide_eq_true_eq, and_assoc]
  have hold : ∀ b, b ∈ B.filter (fun b => ¬(u ∈ b ∨ v ∈ b)) ↔ b ∈ B ∧ ¬(u ∈ b ∨ v ∈ b) := by
    intro b
    simp only [List.mem_filter, decide_eq_true_eq]
  have hmono : ∀ x y, Relation.EqvGen R x y →
      Relation.EqvGen (fun x y => R x y ∨ (x, y) = (u, v)) x y := fun x y hxy =>
    Relation.EqvGen.mono (fun a b hab => Or.inl hab) x y hxy
  have huv : Relation.EqvGen (fun x y => R x y ∨ (x, y) = (u, v)) v u :=
    Relation.EqvGen.symm u v (Relation.EqvGen.rel u v (Or.inr rfl))
  have hu : ∀ x ∈ u :: v :: (B.filter fun b => u ∈ b ∨ v ∈ b).flatten,
      Relation.EqvGen (fun x y => R x y ∨ (x, y) = (u, v)) x u := by
    intro x hx
    rcases (hmem x).1 hx with rfl | rfl | ⟨b, hb, hb' | hb', hxb⟩
    · exact Relation.EqvGen.refl _
    · exact huv
    · exact hmono _ _ (h.conn b hb x hxb u hb')
    · exact (hmono _ _ (h.conn b hb x hxb v hb')).trans _ _ _ huv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact List.cons_ne_nil _ _
    · exact h.ne_nil b ((hold b).1 hb).1
  · refine List.pairwise_cons.2 ⟨fun b' hb' => ?_, h.disjoint.filter _⟩
    obtain ⟨hb'B, hb'uv⟩ := (hold b').1 hb'
    rw [List.disjoint_left]
    intro x hx hx'
    rcases (hmem x).1 hx with rfl | rfl | ⟨b, hb, hbuv, hxb⟩
    · exact hb'uv (Or.inl hx')
    · exact hb'uv (Or.inr hx')
    · rw [h.eq_of_mem hb hb'B hxb hx'] at hbuv
      exact hb'uv hbuv
  · intro x
    constructor
    · rintro ⟨b, hb, hx⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · rcases (hmem x).1 hx with rfl | rfl | ⟨b, hb, -, hxb⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ((h.cover x).1 ⟨b, hb, hxb⟩)
      · exact Or.inl ((h.cover x).1 ⟨b, ((hold b).1 hb).1, hx⟩)
    · rintro (hx | rfl | rfl)
      · obtain ⟨b, hb, hxb⟩ := (h.cover x).2 hx
        by_cases hbuv : u ∈ b ∨ v ∈ b
        · exact ⟨_, List.mem_cons_self, (hmem x).2 (Or.inr (Or.inr ⟨b, hb, hbuv, hxb⟩))⟩
        · exact ⟨b, List.mem_cons_of_mem _ ((hold b).2 ⟨hb, hbuv⟩), hxb⟩
      · exact ⟨_, List.mem_cons_self, (hmem _).2 (Or.inl rfl)⟩
      · exact ⟨_, List.mem_cons_self, (hmem _).2 (Or.inr (Or.inl rfl))⟩
  · intro b hb x hx y hy
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (hu x hx).trans _ _ _ (hu y hy).symm
    · exact hmono _ _ (h.conn b ((hold b).1 hb).1 x hx y hy)
  · rintro x y (hxy | hxy)
    · obtain ⟨b, hb, hxb, hyb⟩ := h.edge x y hxy
      by_cases hbuv : u ∈ b ∨ v ∈ b
      · exact ⟨_, List.mem_cons_self, (hmem x).2 (Or.inr (Or.inr ⟨b, hb, hbuv, hxb⟩)),
          (hmem y).2 (Or.inr (Or.inr ⟨b, hb, hbuv, hyb⟩))⟩
      · exact ⟨b, List.mem_cons_of_mem _ ((hold b).2 ⟨hb, hbuv⟩), hxb, hyb⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨_, List.mem_cons_self, (hmem _).2 (Or.inl rfl), (hmem _).2 (Or.inr (Or.inl rfl))⟩

/-- The classes do not depend on how the set and the relation are written. -/
theorem IsClasses.congr {α : Type*} {B : List (List α)} {V V' : Set α} {R R' : α → α → Prop}
    (h : IsClasses B V R) (hV : ∀ x, x ∈ V ↔ x ∈ V') (hR : ∀ x y, R x y ↔ R' x y) :
    IsClasses B V' R' := by
  obtain rfl : V = V' := Set.ext hV
  obtain rfl : R = R' := funext fun x => funext fun y => propext (hR x y)
  exact h

/-- Putting the blocks of the ends of the edges of a list into one block, edge after edge, gives
the classes of the relation with these edges. -/
theorem IsClasses.foldl {α : Type*} [DecidableEq α] (es : List (α × α)) :
    ∀ {B : List (List α)} {V : Set α} {R : α → α → Prop}, IsClasses B V R →
      IsClasses (es.foldl (fun B e =>
        (e.1 :: e.2 :: (B.filter fun b => e.1 ∈ b ∨ e.2 ∈ b).flatten) ::
          B.filter fun b => ¬(e.1 ∈ b ∨ e.2 ∈ b)) B) {x | x ∈ V ∨ ∃ e ∈ es, x = e.1 ∨ x = e.2}
        fun x y => R x y ∨ (x, y) ∈ es := by
  induction es with
  | nil =>
    intro B V R h
    exact h.congr (fun x => by simp) (fun x y => by simp)
  | cons e es ih =>
    intro B V R h
    refine (ih (h.step e)).congr (fun x => ?_) (fun x y => ?_)
    · simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, or_assoc]
    · simp only [List.mem_cons, or_assoc]

/-- The number of classes is the number of connected components, in the sense of
`SimpleGraph.ConnectedComponent`, of the graph on `V` whose edges are the pairs in `R`. -/
theorem IsClasses.length_eq {α : Type*} {B : List (List α)} {V : Set α} {R : α → α → Prop}
    (h : IsClasses B V R) :
    B.length = Nat.card (SimpleGraph.fromRel fun x y : V => R x.1 y.1).ConnectedComponent := by
  have h1 : ∀ x y : V, (SimpleGraph.fromRel fun x y : V => R x.1 y.1).Reachable x y →
      ∀ b ∈ B, x.1 ∈ b → y.1 ∈ b := by
    intro x y hxy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact fun b _ hx => hx
    | tail _ hyz ih =>
      intro b hb hx
      obtain ⟨-, hyz | hyz⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hyz
      · obtain ⟨b', hb', hy, hz⟩ := h.edge _ _ hyz
        rw [h.eq_of_mem hb hb' (ih b hb hx) hy]
        exact hz
      · obtain ⟨b', hb', hz, hy⟩ := h.edge _ _ hyz
        rw [h.eq_of_mem hb hb' (ih b hb hx) hy]
        exact hz
  have h2 : ∀ x y, Relation.EqvGen R x y → (x ∈ V ↔ y ∈ V) ∧ ∀ hx hy,
      (SimpleGraph.fromRel fun x y : V => R x.1 y.1).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨b, hb, hxb, hyb⟩ := h.edge x y hxy
      refine ⟨iff_of_true ((h.cover x).1 ⟨b, hb, hxb⟩) ((h.cover y).1 ⟨b, hb, hyb⟩),
        fun hx hy => ?_⟩
      by_cases hxy' : x = y
      · subst hxy'
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨fun e => hxy' (congrArg Subtype.val e), Or.inl hxy⟩)
    | refl x => exact ⟨Iff.rfl, fun _ _ => SimpleGraph.Reachable.refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => (ih.2 hy hx).symm⟩
    | trans x y z _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hx hz =>
        (ih1.2 hx (ih1.1.1 hx)).trans (ih2.2 (ih1.1.1 hx) hz)⟩
  have hne : ∀ i : Fin B.length, B[i] ≠ [] := fun i => h.ne_nil _ (List.getElem_mem _)
  have hV : ∀ i : Fin B.length, (B[i]).head (hne i) ∈ V := fun i =>
    (h.cover _).1 ⟨B[i], List.getElem_mem _, List.head_mem _⟩
  have hg : Function.Bijective fun i : Fin B.length =>
      (SimpleGraph.fromRel fun x y : V => R x.1 y.1).connectedComponentMk ⟨_, hV i⟩ := by
    constructor
    · intro i j hij
      have hji := h1 _ _ (SimpleGraph.ConnectedComponent.eq.1 hij) B[i] (List.getElem_mem _)
        (List.head_mem _)
      by_contra hne'
      rcases lt_or_gt_of_ne (fun e => hne' (Fin.ext e)) with hlt | hlt
      · exact (List.pairwise_iff_getElem.1 h.disjoint i j i.2 j.2 hlt) hji (List.head_mem _)
      · exact (List.pairwise_iff_getElem.1 h.disjoint j i j.2 i.2 hlt) (List.head_mem _) hji
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        obtain ⟨b, hb, hxb⟩ := (h.cover x.1).2 x.2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
        exact ⟨⟨i, hi⟩, SimpleGraph.ConnectedComponent.eq.2
          ((h2 _ _ (h.conn _ hb _ (List.head_mem _) _ hxb)).2 _ _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hg), Nat.card_fin]

/-- `numComponents vs es` is the number of connected components, in the sense of
`SimpleGraph.ConnectedComponent`, of the graph whose vertices are the entries of `vs` and the ends
of the pairs in `es`, two distinct vertices being adjacent when they are the ends of a pair. -/
theorem numComponents_eq_card {α : Type*} [DecidableEq α] (vs : List α) (es : List (α × α)) :
    numComponents vs es = Nat.card (SimpleGraph.fromRel
      fun x y : {x // x ∈ vs ∨ ∃ e ∈ es, x = e.1 ∨ x = e.2} => (x.1, y.1) ∈ es).ConnectedComponent :=
  (((isClasses_dedup vs).foldl es).congr (V' := {x | x ∈ vs ∨ ∃ e ∈ es, x = e.1 ∨ x = e.2})
    (R' := fun x y => (x, y) ∈ es) (fun _ => Iff.rfl) (fun _ _ => by simp)).length_eq

/-- The crossing records do not tell how many circles pass through no crossing: for every
number `f` there is a code without records and with `f` free circles. -/
theorem exists_freeCircles (f : ℕ) : ∃ c : PDCode, c.crossings = [] ∧ c.freeCircles = f :=
  ⟨⟨[], f⟩, rfl, rfl⟩

/-- A slot of a record that the code does not have carries the label `0`. -/
theorem label_of_le (c : PDCode) (s : ℕ × Fin 4) (h : c.crossings.length ≤ s.1) :
    c.label s = 0 := by
  obtain ⟨r, m⟩ := s
  have : c.crossings.getD r ((0, 0, 0, 0), 0) = ((0, 0, 0, 0), 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]
  simp only [label, this]
  fin_cases m <;> rfl

/-- The slots are the places `(r, m)` with `r` the number of a record. -/
theorem mem_slots (c : PDCode) (s : ℕ × Fin 4) : s ∈ c.slots ↔ s.1 < c.crossings.length := by
  obtain ⟨r, m⟩ := s
  simp only [slots, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r', hr', h⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> exact h.1 ▸ hr'
  · intro h
    refine ⟨r, h, ?_⟩
    fin_cases m <;> simp

/-- Every slot is listed once. -/
theorem nodup_slots (c : PDCode) : c.slots.Nodup := by
  unfold slots
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => by simp, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro r r' _ _ hne
  simp only [Function.onFun, List.disjoint_left]
  intro s hs hs'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with h | h | h | h <;>
    exact hne (congrArg Prod.fst h)

/-- A code with `n` crossings has `4 n` slots, four for each record. -/
theorem length_slots (c : PDCode) : c.slots.length = 4 * c.crossings.length := by
  simp [slots, List.length_flatMap, mul_comm]

/-- The labels at the slots, in their order, are the entries of the records, in their order. -/
theorem map_label_slots (c : PDCode) :
    c.slots.map c.label = c.crossings.flatMap fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2] := by
  obtain ⟨l, f⟩ := c
  have key : ∀ (l : List ((ℕ × ℕ × ℕ × ℕ) × SignType)) (g : (ℕ × ℕ × ℕ × ℕ) × SignType → List ℕ),
      (List.range l.length).flatMap (fun r => g (l.getD r ((0, 0, 0, 0), 0))) = l.flatMap g := by
    intro l g
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons, ← ih]
      rfl
  rw [← key]
  simp only [slots, List.map_flatMap]
  rfl

/-- The slots of a one-crossing code. -/
theorem slots_virtualCode : virtualCode.slots = [(0, 0), (0, 1), (0, 2), (0, 3)] := by decide

/-- A slot whose label stands nowhere else is its own other end. -/
theorem other_of_unique : (⟨[((1, 2, 3, 4), 1)], 0⟩ : PDCode).other (0, 0) = (0, 0) := by decide

/-- At a crossing of sign `+1` the strands come in along `a` and `d`. -/
theorem incoming_hopfCode : [(0, 0), (0, 1), (0, 2), (0, 3)].map hopfCode.incoming =
    [true, false, false, true] := by decide

/-- The Hopf link code is valid. -/
theorem isValid_hopfCode : hopfCode.IsValid := by decide

/-- The curl `X₁₁₂₂` with sign `+1` is valid, and with sign `-1` it is not: the over-strand goes
out along `b`. -/
theorem isValid_curlCode : curlCode.IsValid ∧ ¬ (⟨[((1, 1, 2, 2), -1)], 0⟩ : PDCode).IsValid := by
  decide

/-- The curl `X₁₂₂₁` with sign `-1` is valid, and with sign `+1` it is not: the over-strand comes
in along `b`. -/
theorem isValid_mirrorCurlCode :
    mirrorCurlCode.IsValid ∧ ¬ (⟨[((1, 2, 2, 1), 1)], 0⟩ : PDCode).IsValid := by
  decide

/-- The Reidemeister II code is valid. -/
theorem isValid_r2Code : r2Code.IsValid := by decide

/-- Two disjoint curls are valid: two spheres, with `2 + 2 * 2` faces. -/
theorem isValid_twoCurlsCode : twoCurlsCode.IsValid := by decide

/-- A code without crossings is valid. -/
theorem isValid_of_crossings_eq_nil (f : ℕ) : (⟨[], f⟩ : PDCode).IsValid := by
  unfold PDCode.IsValid; simp [slots, numComponents]

/-- The virtual one-crossing code is not valid. -/
theorem not_isValid_virtualCode : ¬ virtualCode.IsValid := by decide

/-- The virtual code fails only the last condition: its labels and directions are in order, and
its surface has one face, so `V - E + F = 1 - 2 + 1 = 0`, a torus. -/
theorem virtualCode_torus : (∀ a ∈ Finset.Icc 1 2,
      (virtualCode.slots.filter fun s => virtualCode.label s = a).length = 2) ∧
    (∀ s ∈ virtualCode.slots, virtualCode.incoming (virtualCode.other s) ≠ virtualCode.incoming s) ∧
    numComponents virtualCode.slots
      (virtualCode.slots.map fun s => ((s.1, s.2 - 1), virtualCode.other s)) = 1 := by decide

/-- A sign `0` is not valid: the curl `X₁₂₂₁` with the sign `0` in place of `-1`. -/
theorem not_isValid_sign_zero : ¬ (⟨[((1, 2, 2, 1), 0)], 0⟩ : PDCode).IsValid := by
  decide

/-- The labels of a valid code with one crossing are `1` and `2`: neither `0, 1` nor `2, 3`
will do. -/
theorem not_isValid_shifted : ¬ (⟨[((0, 0, 1, 1), 1)], 0⟩ : PDCode).IsValid ∧
    ¬ (⟨[((2, 2, 3, 3), 1)], 0⟩ : PDCode).IsValid := by
  decide

/-- A label that stands three times is not valid. -/
theorem not_isValid_thrice : ¬ (⟨[((1, 1, 1, 2), 1)], 0⟩ : PDCode).IsValid := by
  decide

/-- The signs of a valid code are `+1` and `-1`. -/
theorem sign_of_isValid {c : PDCode} (h : c.IsValid) : ∀ x ∈ c.crossings, x.2 = 1 ∨ x.2 = -1 := by
  intro x hx
  have := h.1 x hx
  rcases x with ⟨x, _ | _ | _⟩
  · exact absurd rfl this
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The two ends of an edge of a valid code are different slots. -/
theorem other_ne_of_isValid {c : PDCode} (h : c.IsValid) : ∀ s ∈ c.slots, c.other s ≠ s :=
  fun s hs he => h.2.2.1 s hs (congrArg c.incoming he)

/-- The labels of a valid code with `n` crossings are among `1, …, 2n`. -/
theorem label_mem_of_isValid {c : PDCode} (h : c.IsValid) :
    ∀ s ∈ c.slots, c.label s ∈ Finset.Icc 1 (2 * c.crossings.length) := by
  classical
  set m : Multiset ℕ := ((c.slots.map c.label : List ℕ) : Multiset ℕ) with hm
  have hcount : ∀ a ∈ Finset.Icc 1 (2 * c.crossings.length), m.count a = 2 := by
    intro a ha
    rw [hm, Multiset.coe_count, List.count, List.countP_map, List.countP_eq_length_filter,
      ← h.2.1 a ha]
    rfl
  have hsub : Finset.Icc 1 (2 * c.crossings.length) ⊆ m.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount a ha]
    norm_num
  have hcard : ∑ a ∈ m.toFinset, m.count a = 4 * c.crossings.length := by
    rw [Multiset.toFinset_sum_count_eq, hm, Multiset.coe_card, List.length_map, length_slots c]
  have hIcc : ∑ a ∈ Finset.Icc 1 (2 * c.crossings.length), m.count a =
      4 * c.crossings.length := by
    rw [Finset.sum_congr rfl hcount, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have hsd := Finset.sum_sdiff hsub (f := fun a => m.count a)
  have hz : ∑ a ∈ m.toFinset \ Finset.Icc 1 (2 * c.crossings.length), m.count a = 0 := by
    omega
  intro s hs
  by_contra hns
  have hmem : c.label s ∈ m.toFinset \ Finset.Icc 1 (2 * c.crossings.length) := by
    rw [Finset.mem_sdiff, Multiset.mem_toFinset, hm, Multiset.mem_coe]
    exact ⟨List.mem_map_of_mem hs, hns⟩
  have h0 := Finset.sum_eq_zero_iff.1 hz _ hmem
  rw [Multiset.count_eq_zero] at h0
  exact h0 (Multiset.mem_toFinset.1 (Finset.mem_sdiff.1 hmem).1)

/-- The Hopf link code and the curl are alternating. -/
theorem isAlternating_hopfCode : hopfCode.IsAlternating ∧ curlCode.IsAlternating := by
  decide

/-- The Reidemeister II code is not alternating. -/
theorem not_isAlternating_r2Code : ¬ r2Code.IsAlternating := by
  decide

/-- A code without crossings is alternating. -/
theorem isAlternating_of_crossings_eq_nil (f : ℕ) : (⟨[], f⟩ : PDCode).IsAlternating := by
  intro s hs
  simp [slots] at hs

/-- A code with a slot whose label stands at no other slot fails the alternation test: the slot
is its own other end. -/
theorem not_isAlternating_of_other_eq_self {c : PDCode} {s : ℕ × Fin 4} (hs : s ∈ c.slots)
    (h : c.other s = s) : ¬ c.IsAlternating := fun ha => ha s hs (by rw [h])

/-- A record with four different labels is not the code of an alternating diagram. -/
theorem not_isAlternating_of_unique : ¬ (⟨[((1, 2, 3, 4), 1)], 0⟩ : PDCode).IsAlternating := by
  decide

/-- The words of the empty link, of the unknot and of the curl `X₁₁₂₂`, `+`: the crossings in
unary, `0`, the records, `0`, the free circles in unary. -/
theorem encode_curlCode : encoding.encode emptyCode = [0, 0] ∧
    encoding.encode unknotCode = [0, 0, 1] ∧
    encoding.encode curlCode = [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0,
      0, 1, 1, 0, 0] := by decide

/-- Labels are written in binary, the lowest digit first, each digit after a letter `0`: the
record `X₅₆₇₈`, `-` with two free circles. -/
theorem encode_binary : encoding.encode ⟨[((5, 6, 7, 8), -1)], 2⟩ =
    [1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1] := by decide

/-- The word of the Hopf link decodes to the Hopf link. -/
theorem decode_hopfWord : encoding.decode [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0,
    0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    0, 1, 1, 0, 0, 1, 1, 0, 0] = some hopfCode := rfl

/-- Words that are not words of codes decode to nothing: no closing `0`, a record cut short, a
sign code `3`. -/
theorem decode_eq_none : encoding.decode [1, 1] = none ∧ encoding.decode [] = none ∧
    encoding.decode [1, 0, 0, 1, 1, 0, 0] = none ∧
    encoding.decode [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0,
      0, 1, 0, 1, 1, 0, 0] = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Exactly the words of codes are decoded. -/
theorem decode_eq_some_iff (w : List (Fin 2)) (c : PDCode) :
    encoding.decode w = some c ↔ encoding.encode c = w := by
  constructor
  · intro h
    have := (Option.filter_eq_some_iff.1 h).2
    exact (by simpa using this : c.word = w)
  · rintro rfl
    exact encoding.decode_encode c

/-- Different codes have different words. -/
theorem encode_injective : Function.Injective encoding.encode :=
  encoding.encode_injective

/-- The word of a code is at least as long as its number of crossings and free circles. -/
theorem le_length_encode (c : PDCode) :
    c.crossings.length + c.freeCircles ≤ (encoding.encode c).length := by
  show _ ≤ c.word.length
  simp only [word, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- The word of a natural number `m` has `2 s + 2` letters, `s` the number of binary digits of
`m`. -/
theorem length_natCode (m : ℕ) : (Computability.natCode m).length = 2 * Nat.size m + 2 := by
  simp [Computability.natCode, List.length_flatMap, Nat.size_eq_bits_len, mul_comm]

/-- The word of a list of integers of absolute value at most `M` has at most `2 s + 6` letters
for each integer, `s` the number of binary digits of `M`. -/
theorem length_intListCode_le (l : List ℤ) (M : ℕ) (h : ∀ z ∈ l, z.natAbs ≤ M) :
    (Computability.intListCode l).length ≤ l.length * (2 * Nat.size M + 6) := by
  induction l with
  | nil => simp [Computability.intListCode]
  | cons z l ih =>
    have h1 : (Computability.natCode (if z < 0 then 1 else 0)).length ≤ 4 := by
      rw [length_natCode]; split_ifs <;> simp
    have h2 : (Computability.natCode z.natAbs).length ≤ 2 * Nat.size M + 2 := by
      rw [length_natCode]
      have := Nat.size_le_size (h z List.mem_cons_self)
      omega
    have ih' := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [Computability.intListCode] at ih' ⊢
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons,
      Nat.succ_mul]
    omega

/-- The word of a valid code is no longer than a polynomial in the number of its crossings and
free circles: with `n` crossings and `f` free circles it has at most `23 (n + f + 1) ^ 2`
letters. -/
theorem length_encode_le_of_isValid {c : PDCode} (h : c.IsValid) :
    (encoding.encode c).length ≤ 23 * (c.crossings.length + c.freeCircles + 1) ^ 2 := by
  have hall : ∀ a ∈ c.crossings.flatMap (fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2]),
      a ≤ 2 * c.crossings.length := by
    rw [← map_label_slots]
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact (Finset.mem_Icc.1 (label_mem_of_isValid h s hs)).2
  have hsize : ∀ a ≤ 2 * c.crossings.length,
      (Computability.natCode a).length ≤ 2 * c.crossings.length + 4 := by
    intro a ha
    rw [length_natCode]
    have : Nat.size a ≤ c.crossings.length + 1 := by
      rw [Nat.size_le]
      have := Nat.lt_two_pow_self (n := c.crossings.length)
      rw [pow_succ]; omega
    omega
  have hsign : ∀ s : SignType, (Computability.natCode (signCode s)).length ≤ 6 := by
    intro s; cases s <;> decide
  have hrec : ∀ l : List ((ℕ × ℕ × ℕ × ℕ) × SignType),
      (∀ a ∈ l.flatMap (fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2]), a ≤ 2 * c.crossings.length) →
      ((l.flatMap fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, signCode x.2]).flatMap
        Computability.natCode).length ≤ l.length * (8 * c.crossings.length + 22) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro hl
      have ih' := ih fun a ha => hl a (by rw [List.flatMap_cons]; exact List.mem_append_right _ ha)
      have hi := hsize x.1.1 (hl _ (by simp))
      have hj := hsize x.1.2.1 (hl _ (by simp))
      have hk := hsize x.1.2.2.1 (hl _ (by simp))
      have hl' := hsize x.1.2.2.2 (hl _ (by simp))
      have hs := hsign x.2
      rw [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
        Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.append_nil]
      omega
  have henc : (Computability.natListEncoding.encode c.recordNumbers).length ≤
      c.crossings.length * (8 * c.crossings.length + 22) := hrec c.crossings hall
  have hw : (encoding.encode c).length = c.crossings.length +
      ((Computability.natListEncoding.encode c.recordNumbers).length + (c.freeCircles + 1) + 1) := by
    show c.word.length = _
    simp only [word, List.length_append, List.length_cons, List.length_replicate]
  rw [hw]
  nlinarith [henc, Nat.zero_le (c.crossings.length * c.freeCircles),
    Nat.zero_le (c.freeCircles * c.freeCircles), Nat.zero_le (c.crossings.length * c.crossings.length)]

/-- Labels are written in binary: the word of a code with `n` crossings and `f` free circles
whose labels are at most `M` has at most `n (8 s + 14) + n + f + 2` letters, `s` the number of
binary digits of `M`.  So the length of the word grows with the number of digits of the labels,
not with the labels. -/
theorem length_encode_le (c : PDCode) (M : ℕ)
    (h : ∀ x ∈ c.crossings, x.1.1 ≤ M ∧ x.1.2.1 ≤ M ∧ x.1.2.2.1 ≤ M ∧ x.1.2.2.2 ≤ M) :
    (encoding.encode c).length ≤
      c.crossings.length * (8 * Nat.size M + 14) + c.crossings.length + c.freeCircles + 2 := by
  have hsize : ∀ a ≤ M, (Computability.natCode a).length ≤ 2 * Nat.size M + 2 := by
    intro a ha
    rw [length_natCode]
    have := Nat.size_le_size ha
    omega
  have hsign : ∀ s : SignType, (Computability.natCode (signCode s)).length ≤ 6 := by
    intro s; cases s <;> decide
  have hrec : ∀ l : List ((ℕ × ℕ × ℕ × ℕ) × SignType),
      (∀ x ∈ l, x.1.1 ≤ M ∧ x.1.2.1 ≤ M ∧ x.1.2.2.1 ≤ M ∧ x.1.2.2.2 ≤ M) →
      ((l.flatMap fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, signCode x.2]).flatMap
        Computability.natCode).length ≤ l.length * (8 * Nat.size M + 14) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro hl
      have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨h1, h2, h3, h4⟩ := hl x List.mem_cons_self
      have hi := hsize _ h1
      have hj := hsize _ h2
      have hk := hsize _ h3
      have hl' := hsize _ h4
      have hs := hsign x.2
      rw [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
        Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.append_nil]
      omega
  have henc : (Computability.natListEncoding.encode c.recordNumbers).length ≤
      c.crossings.length * (8 * Nat.size M + 14) := hrec c.crossings h
  have hw : (encoding.encode c).length = c.crossings.length +
      ((Computability.natListEncoding.encode c.recordNumbers).length + (c.freeCircles + 1) + 1) := by
    show c.word.length = _
    simp only [word, List.length_append, List.length_cons, List.length_replicate]
  rw [hw]
  omega

/-- The word of a valid code with `n` crossings and `f` free circles has at most
`n (8 s + 14) + n + f + 2` letters, `s` the number of binary digits of `2 n`: of the order of
`n log n + f`. -/
theorem length_encode_le_size_of_isValid {c : PDCode} (h : c.IsValid) :
    (encoding.encode c).length ≤
      c.crossings.length * (8 * Nat.size (2 * c.crossings.length) + 14) + c.crossings.length +
        c.freeCircles + 2 := by
  have hall : ∀ a ∈ c.crossings.flatMap (fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2]),
      a ≤ 2 * c.crossings.length := by
    rw [← map_label_slots]
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact (Finset.mem_Icc.1 (label_mem_of_isValid h s hs)).2
  refine length_encode_le c _ fun x hx => ⟨?_, ?_, ?_, ?_⟩ <;>
    exact hall _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩)

/-- The empty plane diagram. -/
noncomputable def emptyDiagram : PlaneDiagram where
  n := 0
  toFun i := i.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  eq i := i.elim0
  deriv_ne_zero i := i.elim0
  no_triple i := i.elim0
  transverse i := i.elim0
  finite := finite_empty.subset fun _ ⟨i, _⟩ => i.elim0

/-- The empty diagram has no edges. -/
instance : IsEmpty emptyDiagram.Edge := ⟨fun E => by
  obtain ⟨⟨x, hx, -⟩, -⟩ := ConnectedComponents.surjective_coe E
  rw [PlaneDiagram.image, mem_iUnion] at hx
  obtain ⟨i, -⟩ := hx
  exact i.elim0⟩

/-- The empty diagram has no crossingless components. -/
theorem ncard_free_emptyDiagram :
    {i : Fin emptyDiagram.n | ∀ t, (emptyDiagram.toFun i t).1 ∉ emptyDiagram.crossings}.ncard
      = 0 :=
  (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun i _ => i.elim0)

/-- The empty diagram realises the empty code. -/
theorem realizes_emptyCode : emptyCode.Realizes emptyDiagram := by
  have : IsEmpty (Fin emptyCode.crossings.length) := Fin.isEmpty'
  have : IsEmpty emptyDiagram.crossings := ⟨fun ⟨_, i, _⟩ => i.elim0⟩
  exact ⟨ncard_free_emptyDiagram, fun _ => 0, Equiv.equivOfIsEmpty _ _, fun a => isEmptyElim a,
    fun r => isEmptyElim r⟩

/-- The empty diagram does not realise the one-circle code. -/
theorem not_realizes_unknotCode : ¬ unknotCode.Realizes emptyDiagram := fun h =>
  absurd (ncard_free_emptyDiagram.symm.trans h.1) (by decide)

/-- The empty diagram realises no code with a crossing. -/
theorem not_realizes_emptyDiagram (c : PDCode) (h : c.crossings ≠ []) :
    ¬ c.Realizes emptyDiagram := by
  rintro ⟨-, ℓ, f, -, -⟩
  obtain ⟨_, i, _⟩ := f ⟨0, List.length_pos_iff.2 h⟩
  exact i.elim0

/-- The kinked diagram with height factor `1`, whose crossing has the sign `-1`, realises the
code `(1, 2, 2, 1; -1)`: with the upper loop labelled `1` and the lower loop `2`, the under-strand
comes in along `1`, then counterclockwise come the edge `2` along which the over-strand comes in,
the edge `2` along which the under-strand goes out and the edge `1` along which the over-strand
goes out. -/
theorem realizes_mirrorCurlCode :
    mirrorCurlCode.Realizes (PlaneDiagram.kink 1 one_ne_zero) := by
  classical
  refine ⟨by rw [PlaneDiagram.kink_free_eq_empty]; exact Set.ncard_empty _,
    fun E => if E = PlaneDiagram.kinkUpperEdge 1 one_ne_zero then 1 else 2,
    PlaneDiagram.kinkCrossingEquiv 1 one_ne_zero, ?_, ?_⟩
  · intro E E' h
    rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E with rfl | rfl <;>
      rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E' with rfl | rfl
    · rfl
    · simp [(PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge 1 one_ne_zero).symm] at h
    · simp [(PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge 1 one_ne_zero).symm] at h
    · rfl
  · rintro ⟨r, hr⟩
    obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
    have hc : (PlaneDiagram.kink 1 one_ne_zero).IsCrossing
        (PlaneDiagram.kinkCrossingEquiv 1 one_ne_zero ⟨0, hr⟩ : ℝ × ℝ) (0 : Fin 1) 0 (0 : Fin 1)
        (1 / 2) :=
      (PlaneDiagram.coe_kinkCrossingEquiv 1 one_ne_zero ⟨0, hr⟩).symm ▸
        PlaneDiagram.kink_isCrossing_of_pos one_pos
    have hl := PlaneDiagram.kink_legOn_iff_of_pos one_pos hc
    refine ⟨(0 : Fin 1), 0, (0 : Fin 1), 1 / 2, hc,
      (PlaneDiagram.kink_crossingSign_of_pos one_pos hc).symm, _, _, _, _,
      (hl _).1.2 rfl, (hl _).2.1.2 rfl, (hl _).2.2.1.2 rfl, (hl _).2.2.2.2 rfl, ?_⟩
    rw [PlaneDiagram.kink_crossingSign_of_pos one_pos hc, if_neg (by decide)]
    simp only [↓reduceIte, (PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge 1 one_ne_zero).symm]
    rfl

/-- The kinked diagram with height factor `-1`, whose crossing has the sign `+1`, realises the
code `(1, 1, 2, 2; +1)`: with the lower loop labelled `1` and the upper loop `2`, the under-strand
comes in along `1`, then counterclockwise come the edge `1` along which the over-strand goes out,
the edge `2` along which the under-strand goes out and the edge `2` along which the over-strand
comes in. -/
theorem realizes_curlCode :
    curlCode.Realizes (PlaneDiagram.kink (-1) (neg_ne_zero.2 one_ne_zero)) := by
  classical
  refine ⟨by rw [PlaneDiagram.kink_free_eq_empty]; exact Set.ncard_empty _,
    fun E => if E = PlaneDiagram.kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero) then 1 else 2,
    PlaneDiagram.kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero), ?_, ?_⟩
  · intro E E' h
    rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E with rfl | rfl <;>
      rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E' with rfl | rfl
    · rfl
    · simp [PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)] at h
    · simp [PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)] at h
    · rfl
  · rintro ⟨r, hr⟩
    obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
    have hneg : (-1 : ℝ) < 0 := neg_one_lt_zero
    have hc : (PlaneDiagram.kink (-1) (neg_ne_zero.2 one_ne_zero)).IsCrossing
        (PlaneDiagram.kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero) ⟨0, hr⟩ : ℝ × ℝ)
        (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 :=
      (PlaneDiagram.coe_kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero) ⟨0, hr⟩).symm ▸
        PlaneDiagram.kink_isCrossing_of_neg hneg
    have hl := PlaneDiagram.kink_legOn_iff_of_neg hneg hc
    refine ⟨(0 : Fin 1), 1 / 2, (0 : Fin 1), 0, hc,
      (PlaneDiagram.kink_crossingSign_of_neg hneg hc).symm, _, _, _, _,
      (hl _).1.2 rfl, (hl _).2.1.2 rfl, (hl _).2.2.1.2 rfl, (hl _).2.2.2.2 rfl, ?_⟩
    rw [PlaneDiagram.kink_crossingSign_of_neg hneg hc, if_pos rfl]
    simp only [↓reduceIte,
      PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)]
    rfl

/-- The kinked diagram with height factor `1` does not realise the code with the same labels and
the sign `+1`: the sign of the record is the sign of the crossing. -/
theorem not_realizes_sign :
    ¬ (⟨[((1, 2, 2, 1), 1)], 0⟩ : PDCode).Realizes (PlaneDiagram.kink 1 one_ne_zero) := by
  rintro ⟨-, ℓ, f, -, h⟩
  obtain ⟨i, p, j, q, hc, hs, -⟩ := h ⟨0, Nat.one_pos⟩
  rw [PlaneDiagram.kink_crossingSign_of_pos one_pos hc] at hs
  exact absurd hs (by decide)

/-- The kinked diagram with height factor `1` does not realise the code `(1, 1, 2, 2; -1)`, which
lists its four edges clockwise from the edge along which the under-strand comes in: the labels
are read counterclockwise. -/
theorem not_realizes_clockwise :
    ¬ (⟨[((1, 1, 2, 2), -1)], 0⟩ : PDCode).Realizes (PlaneDiagram.kink 1 one_ne_zero) := by
  rintro ⟨-, ℓ, f, hℓ, h⟩
  obtain ⟨i, p, j, q, hc, -, a, b, a', b', ha, -, ha', -, hrec⟩ := h ⟨0, Nat.one_pos⟩
  rw [PlaneDiagram.kink_crossingSign_of_pos one_pos hc, if_neg (by decide)] at hrec
  have h1 : ℓ a = ℓ a' :=
    (congrArg Prod.fst hrec).symm.trans (congrArg (fun x => x.2.1) hrec)
  rw [(PlaneDiagram.kink_legOn_iff_of_pos one_pos hc _).1.1 ha,
    (PlaneDiagram.kink_legOn_iff_of_pos one_pos hc _).2.2.1.1 ha'] at h1
  exact PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge 1 one_ne_zero (hℓ h1)

/-- The kinked diagram with height factor `1` has no component without crossings: it does not
realise the code of its crossing with one free circle. -/
theorem not_realizes_free :
    ¬ (⟨[((1, 2, 2, 1), -1)], 1⟩ : PDCode).Realizes (PlaneDiagram.kink 1 one_ne_zero) := by
  rintro ⟨h, -⟩
  rw [PlaneDiagram.kink_free_eq_empty, Set.ncard_empty] at h
  exact absurd h (by decide)

/-- The kinked diagram with height factor `-1` does not realise the code `(1, 1, 1, 1; +1)`:
the under-strand comes in along the lower loop and goes out along the upper loop, and the
labelling gives different labels to different edges. -/
theorem not_realizes_oneLabel :
    ¬ (⟨[((1, 1, 1, 1), 1)], 0⟩ : PDCode).Realizes
      (PlaneDiagram.kink (-1) (neg_ne_zero.2 one_ne_zero)) := by
  rintro ⟨-, ℓ, f, hℓ, h⟩
  obtain ⟨i, p, j, q, hc, -, a, b, a', b', ha, hb, -, -, hrec⟩ := h ⟨0, Nat.one_pos⟩
  have hneg : (-1 : ℝ) < 0 := neg_one_lt_zero
  rw [PlaneDiagram.kink_crossingSign_of_neg hneg hc, if_pos rfl] at hrec
  have h1 : ℓ a = ℓ b :=
    (congrArg Prod.fst hrec).symm.trans (congrArg (fun x => x.2.2.1) hrec)
  rw [(PlaneDiagram.kink_legOn_iff_of_neg hneg hc _).1.1 ha,
    (PlaneDiagram.kink_legOn_iff_of_neg hneg hc _).2.1.1 hb] at h1
  exact PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge _ _ (hℓ h1).symm

/-- Realisation does not see the range of the labels, which belongs to validity: the kinked
diagram with height factor `-1` also realises the code `(5, 5, 9, 9; +1)`, which is not valid. -/
theorem realizes_relabelled :
    (⟨[((5, 5, 9, 9), 1)], 0⟩ : PDCode).Realizes
      (PlaneDiagram.kink (-1) (neg_ne_zero.2 one_ne_zero)) ∧
    ¬ (⟨[((5, 5, 9, 9), 1)], 0⟩ : PDCode).IsValid := by
  classical
  refine ⟨⟨by rw [PlaneDiagram.kink_free_eq_empty]; exact Set.ncard_empty _,
    fun E => if E = PlaneDiagram.kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero) then 5 else 9,
    PlaneDiagram.kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero), ?_, ?_⟩, by decide⟩
  · intro E E' h
    rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E with rfl | rfl <;>
      rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E' with rfl | rfl
    · rfl
    · simp [PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)] at h
    · simp [PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)] at h
    · rfl
  · rintro ⟨r, hr⟩
    obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
    have hneg : (-1 : ℝ) < 0 := neg_one_lt_zero
    have hc : (PlaneDiagram.kink (-1) (neg_ne_zero.2 one_ne_zero)).IsCrossing
        (PlaneDiagram.kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero) ⟨0, hr⟩ : ℝ × ℝ)
        (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 :=
      (PlaneDiagram.coe_kinkCrossingEquiv (-1) (neg_ne_zero.2 one_ne_zero) ⟨0, hr⟩).symm ▸
        PlaneDiagram.kink_isCrossing_of_neg hneg
    have hl := PlaneDiagram.kink_legOn_iff_of_neg hneg hc
    refine ⟨(0 : Fin 1), 1 / 2, (0 : Fin 1), 0, hc,
      (PlaneDiagram.kink_crossingSign_of_neg hneg hc).symm, _, _, _, _,
      (hl _).1.2 rfl, (hl _).2.1.2 rfl, (hl _).2.2.1.2 rfl, (hl _).2.2.2.2 rfl, ?_⟩
    rw [PlaneDiagram.kink_crossingSign_of_neg hneg hc, if_pos rfl]
    simp only [↓reduceIte,
      PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge (-1) (neg_ne_zero.2 one_ne_zero)]
    rfl

/-- The label at a slot of a record is the entry of the record at that place. -/
theorem label_eq_get (c : PDCode) (r : Fin c.crossings.length) (m : Fin 4) :
    c.label (r, m) = ![(c.crossings.get r).1.1, (c.crossings.get r).1.2.1,
      (c.crossings.get r).1.2.2.1, (c.crossings.get r).1.2.2.2] m := by
  have : c.crossings.getD r ((0, 0, 0, 0), 0) = c.crossings.get r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.2, Option.getD_some]
    rfl
  simp only [label, this]

/-- For a valid code with `n` crossings that a diagram realises, the injective labelling of the
edges takes each of the values `1, …, 2n`: it is a bijection from the edges at the crossings to
the labels. -/
theorem Realizes.exists_labelling {c : PDCode} {D : PlaneDiagram} (hv : c.IsValid)
    (h : c.Realizes D) : ∃ ℓ : D.Edge → ℕ, Function.Injective ℓ ∧
      ∀ a ∈ Finset.Icc 1 (2 * c.crossings.length), ∃ E, ℓ E = a := by
  obtain ⟨-, ℓ, f, hℓ, h⟩ := h
  refine ⟨ℓ, hℓ, fun a ha => ?_⟩
  have h2 := hv.2.1 a ha
  obtain ⟨⟨r, m⟩, hs⟩ : ∃ s, s ∈ c.slots.filter fun s => c.label s = a := by
    refine List.exists_mem_of_length_pos ?_
    rw [h2]
    exact Nat.two_pos
  obtain ⟨hs, hlab⟩ := List.mem_filter.1 hs
  have hr : r < c.crossings.length := (mem_slots c (r, m)).1 hs
  obtain ⟨i, p, j, q, -, -, a₀, b₀, a', b', -, -, -, -, hrec⟩ := h ⟨r, hr⟩
  have hlab : c.label (r, m) = a := by simpa using hlab
  rw [label_eq_get c ⟨r, hr⟩ m, hrec] at hlab
  split_ifs at hlab <;> fin_cases m
  exacts [⟨a₀, hlab⟩, ⟨b', hlab⟩, ⟨b₀, hlab⟩, ⟨a', hlab⟩, ⟨a₀, hlab⟩, ⟨a', hlab⟩, ⟨b₀, hlab⟩,
    ⟨b', hlab⟩]

/-- A diagram that realises a code has as many crossings as the code has records. -/
theorem Realizes.ncard_crossings {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    D.crossings.ncard = c.crossings.length := by
  obtain ⟨-, ℓ, f, -, -⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr f, Nat.card_fin]

/-- The direction at a slot of a record, read on the record. -/
theorem incoming_eq_get (c : PDCode) (r : Fin c.crossings.length) (m : Fin 4) :
    c.incoming (r, m) = decide (m = 0 ∨ m = if (c.crossings.get r).2 = 1 then 3 else 1) := by
  have : c.crossings.getD r ((0, 0, 0, 0), 0) = c.crossings.get r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.2, Option.getD_some]
    rfl
  simp only [incoming, this]

/-- The ends of the edges at the crossings of a diagram that realises a code: each record `r` has
an under branch (`β = false`) and an over branch (`β = true`) at its crossing, each branch has
the edge along which it comes in (`ι = true`) and the edge along which it goes out, and the label
at the slot `(r, m)` is the label of the edge of the over branch for `m = 1, 3` and of the under
branch for `m = 0, 2`, in the direction of the slot. -/
theorem Realizes.exists_ends {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    ∃ (ℓ : D.Edge → ℕ) (f : Fin c.crossings.length ≃ D.crossings)
      (k : Fin c.crossings.length → Bool → Fin D.n) (u : Fin c.crossings.length → Bool → ℝ)
      (E : Fin c.crossings.length → Bool → Bool → D.Edge), Function.Injective ℓ ∧
      (∀ r β, (D.toFun (k r β) (u r β)).1 = f r) ∧
      (∀ r, (D.toFun (k r false) (u r false)).2 < (D.toFun (k r true) (u r true)).2) ∧
      (∀ r β ι, D.LegOn (k r β) (u r β) (if ι then -1 else 1) (E r β ι)) ∧
      ∀ (r : Fin c.crossings.length) (m : Fin 4),
        c.label (r, m) = ℓ (E r (decide (m = 1 ∨ m = 3)) (c.incoming (r, m))) := by
  obtain ⟨-, ℓ, f, hℓ, h⟩ := h
  choose i p j q hc hsign a b a' b' ha hb ha' hb' hrec using h
  refine ⟨ℓ, f, fun r β => if β then i r else j r, fun r β => if β then p r else q r,
    fun r β ι => if β then (if ι then a' r else b' r) else (if ι then a r else b r), hℓ,
    ?_, ?_, ?_, ?_⟩
  · rintro r (_ | _)
    · exact (hc r).2.1
    · exact (hc r).1
  · intro r
    exact (hc r).2.2
  · rintro r (_ | _) (_ | _)
    · exact hb r
    · exact ha r
    · exact hb' r
    · exact ha' r
  · intro r m
    rw [label_eq_get c r m, incoming_eq_get c r m, hrec r, hsign r]
    by_cases hs : D.crossingSign (i r) (p r) (j r) (q r) = 1
    · simp only [hs, if_true]
      fin_cases m <;> simp
    · simp only [hs, if_false]
      fin_cases m <;> simp

/-- The four slots of a record are told apart by their branch (`1, 3`: the over branch) and
their direction. -/
theorem slot_eq_of_incoming_eq (c : PDCode) (r : Fin c.crossings.length) {m m' : Fin 4}
    (h1 : decide (m = 1 ∨ m = 3) = decide (m' = 1 ∨ m' = 3))
    (h2 : c.incoming (r, m) = c.incoming (r, m')) : m = m' := by
  rw [incoming_eq_get, incoming_eq_get] at h2
  by_cases hs : (c.crossings.get r).2 = 1
  · rw [if_pos hs] at h2
    fin_cases m <;> fin_cases m' <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · rw [if_neg hs] at h2
    fin_cases m <;> fin_cases m' <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- Each branch of a record has a slot in each direction. -/
theorem exists_slot_of_incoming (c : PDCode) (r : Fin c.crossings.length) (β ι : Bool) :
    ∃ m : Fin 4, decide (m = 1 ∨ m = 3) = β ∧ c.incoming (r, m) = ι := by
  by_cases hs : (c.crossings.get r).2 = 1
  · rcases β with _ | _ <;> rcases ι with _ | _
    · exact ⟨2, by decide, by rw [incoming_eq_get, if_pos hs]; decide⟩
    · exact ⟨0, by decide, by rw [incoming_eq_get, if_pos hs]; decide⟩
    · exact ⟨1, by decide, by rw [incoming_eq_get, if_pos hs]; decide⟩
    · exact ⟨3, by decide, by rw [incoming_eq_get, if_pos hs]; decide⟩
  · rcases β with _ | _ <;> rcases ι with _ | _
    · exact ⟨2, by decide, by rw [incoming_eq_get, if_neg hs]; decide⟩
    · exact ⟨0, by decide, by rw [incoming_eq_get, if_neg hs]; decide⟩
    · exact ⟨3, by decide, by rw [incoming_eq_get, if_neg hs]; decide⟩
    · exact ⟨1, by decide, by rw [incoming_eq_get, if_neg hs]; decide⟩

/-- In a code that a diagram realises, two slots with the same label and the same direction are
one slot: an edge of a diagram comes in at one end only and goes out at one end only. -/
theorem Realizes.eq_of_label_eq {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D)
    {s s' : ℕ × Fin 4} (hs : s ∈ c.slots) (hs' : s' ∈ c.slots) (hl : c.label s = c.label s')
    (hi : c.incoming s = c.incoming s') : s = s' := by
  obtain ⟨ℓ, f, k, u, E, hℓ, hx, hlt, hleg, hlab⟩ := Realizes.exists_ends h
  obtain ⟨r, m⟩ := s
  obtain ⟨r', m'⟩ := s'
  have hr : r < c.crossings.length := (mem_slots c (r, m)).1 hs
  have hr' : r' < c.crossings.length := (mem_slots c (r', m')).1 hs'
  have hE : E ⟨r, hr⟩ (decide (m = 1 ∨ m = 3)) (c.incoming (r, m)) =
      E ⟨r', hr'⟩ (decide (m' = 1 ∨ m' = 3)) (c.incoming (r, m)) := by
    apply hℓ
    rw [← hlab ⟨r, hr⟩ m, hi, ← hlab ⟨r', hr'⟩ m']
    exact hl
  have hcr : ∀ (R : Fin c.crossings.length) (β : Bool),
      (D.toFun (k R β) (u R β)).1 ∈ D.crossings := fun R β => by
    rw [hx R β]
    exact (f R).2
  have h3 : D.toFun (k ⟨r, hr⟩ (decide (m = 1 ∨ m = 3))) (u ⟨r, hr⟩ (decide (m = 1 ∨ m = 3))) =
      D.toFun (k ⟨r', hr'⟩ (decide (m' = 1 ∨ m' = 3)))
        (u ⟨r', hr'⟩ (decide (m' = 1 ∨ m' = 3))) := by
    have l1 := hleg ⟨r, hr⟩ (decide (m = 1 ∨ m = 3)) (c.incoming (r, m))
    have l2 := hleg ⟨r', hr'⟩ (decide (m' = 1 ∨ m' = 3)) (c.incoming (r, m))
    rw [← hE] at l2
    cases hι : c.incoming (r, m)
    · rw [hι] at l1 l2
      exact PlaneDiagram.LegOn.toFun_eq_of_one l1 l2 (hcr _ _) (hcr _ _)
    · rw [hι] at l1 l2
      exact PlaneDiagram.LegOn.toFun_eq_of_neg_one l1 l2 (hcr _ _) (hcr _ _)
  have hR : (⟨r, hr⟩ : Fin c.crossings.length) = ⟨r', hr'⟩ := by
    apply f.injective
    apply Subtype.ext
    rw [← hx ⟨r, hr⟩ (decide (m = 1 ∨ m = 3)), ← hx ⟨r', hr'⟩ (decide (m' = 1 ∨ m' = 3)), h3]
  obtain rfl : r = r' := congrArg Fin.val hR
  have hβ : decide (m = 1 ∨ m = 3) = decide (m' = 1 ∨ m' = 3) := by
    by_contra hne
    have := hlt ⟨r, hr⟩
    cases h1 : decide (m = 1 ∨ m = 3) <;> cases h2 : decide (m' = 1 ∨ m' = 3) <;>
      rw [h1, h2] at h3 hne
    · exact hne rfl
    · rw [h3] at this
      exact lt_irrefl _ this
    · rw [h3] at this
      exact lt_irrefl _ this
    · exact hne rfl
  rw [slot_eq_of_incoming_eq c ⟨r, hr⟩ hβ hi]

/-- The branches of a code that a diagram realises.  Each record `r` has its over branch, the
component `k r true` at the parameter `u r true`, and its under branch, at one crossing; every
passage of a component through a crossing is a branch of a record; and the edge at the slot
`(r, m)`, followed against the strand from a slot where the strand comes in and along it from a
slot where it goes out, ends at the neighbouring crossing of the component, at a slot `(r₀, m₀)`
with the same label and the other direction.  The slots `1, 3` are on the over branch. -/
theorem Realizes.exists_branches {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    ∃ (k : Fin c.crossings.length → Bool → Fin D.n) (u : Fin c.crossings.length → Bool → ℝ),
      (∀ r, D.IsCrossing (D.toFun (k r true) (u r true)).1 (k r true) (u r true) (k r false)
        (u r false)) ∧
      (∀ i p, (D.toFun i p).1 ∈ D.crossings → ∃ r β, D.toFun i p = D.toFun (k r β) (u r β)) ∧
      ∀ (r : Fin c.crossings.length) (m : Fin 4), ∃ (u₀ : ℝ) (r₀ : Fin c.crossings.length)
        (m₀ : Fin 4), c.label (r₀, m₀) = c.label (r, m) ∧
          c.incoming (r₀, m₀) = !c.incoming (r, m) ∧
          D.toFun (k r (decide (m = 1 ∨ m = 3))) u₀ =
            D.toFun (k r₀ (decide (m₀ = 1 ∨ m₀ = 3))) (u r₀ (decide (m₀ = 1 ∨ m₀ = 3))) ∧
          if c.incoming (r, m) then u₀ < u r (decide (m = 1 ∨ m = 3)) ∧
            ∀ t ∈ Ioo u₀ (u r (decide (m = 1 ∨ m = 3))),
              (D.toFun (k r (decide (m = 1 ∨ m = 3))) t).1 ∉ D.crossings
          else u r (decide (m = 1 ∨ m = 3)) < u₀ ∧
            ∀ t ∈ Ioo (u r (decide (m = 1 ∨ m = 3))) u₀,
              (D.toFun (k r (decide (m = 1 ∨ m = 3))) t).1 ∉ D.crossings := by
  obtain ⟨ℓ, f, k, u, E, hℓ, hx, hlt, hleg, hlab⟩ := Realizes.exists_ends h
  have hcr : ∀ (R : Fin c.crossings.length) (β : Bool),
      (D.toFun (k R β) (u R β)).1 ∈ D.crossings := fun R β => by
    rw [hx R β]
    exact (f R).2
  have hbr : ∀ i p, (D.toFun i p).1 ∈ D.crossings →
      ∃ r β, D.toFun i p = D.toFun (k r β) (u r β) := by
    intro i p hp
    have hf : ((f (f.symm ⟨_, hp⟩) : D.crossings) : ℝ × ℝ) = (D.toFun i p).1 := by
      rw [Equiv.apply_symm_apply]
    rcases D.no_triple i (k (f.symm ⟨_, hp⟩) false) (k (f.symm ⟨_, hp⟩) true) p
      (u (f.symm ⟨_, hp⟩) false) (u (f.symm ⟨_, hp⟩) true)
      (hf.symm.trans (hx _ _).symm) (hf.symm.trans (hx _ _).symm) with h1 | h1 | h1
    · exact ⟨_, false, h1⟩
    · exact ⟨_, true, h1⟩
    · have := hlt (f.symm ⟨_, hp⟩)
      rw [h1] at this
      exact absurd this (lt_irrefl _)
  refine ⟨k, u, fun r => ⟨rfl, (hx r false).trans (hx r true).symm, hlt r⟩, hbr, fun r m => ?_⟩
  have l1 := hleg r (decide (m = 1 ∨ m = 3)) (c.incoming (r, m))
  cases hι : c.incoming ((r : ℕ), m)
  · -- the strand goes out: the edge comes in at the next crossing
    rw [hι] at l1
    obtain ⟨u₀, hlt₀, hu₀, hno, hl₀⟩ := l1.exists_legOn_neg_one (hcr _ _)
    obtain ⟨r₀, β₀, hβ₀⟩ := hbr _ u₀ hu₀
    have hE := (hl₀.of_toFun_eq hβ₀).unique (hleg r₀ β₀ true)
    obtain ⟨m₀, hm₀, hι₀⟩ := exists_slot_of_incoming c r₀ β₀ true
    refine ⟨u₀, r₀, m₀, ?_, by rw [hι₀]; rfl, by rw [hm₀]; exact hβ₀, ?_⟩
    · rw [hlab r₀ m₀, hm₀, hι₀, ← hE, hlab r m, hι]
    · rw [if_neg Bool.false_ne_true]
      exact ⟨hlt₀, hno⟩
  · -- the strand comes in: the edge goes out at the crossing before
    rw [hι] at l1
    obtain ⟨u₀, hlt₀, hu₀, hno, hl₀⟩ := l1.exists_legOn_one (hcr _ _)
    obtain ⟨r₀, β₀, hβ₀⟩ := hbr _ u₀ hu₀
    have hE := (hl₀.of_toFun_eq hβ₀).unique (hleg r₀ β₀ false)
    obtain ⟨m₀, hm₀, hι₀⟩ := exists_slot_of_incoming c r₀ β₀ false
    refine ⟨u₀, r₀, m₀, ?_, by rw [hι₀]; rfl, by rw [hm₀]; exact hβ₀, ?_⟩
    · rw [hlab r₀ m₀, hm₀, hι₀, ← hE, hlab r m, hι]
    · rw [if_pos rfl]
      exact ⟨hlt₀, hno⟩

/-- In a code that a diagram realises, every slot has a slot with the same label and the other
direction: an edge that comes in at a crossing goes out at a crossing, and an edge that goes out
at a crossing comes in at a crossing. -/
theorem Realizes.exists_other_end {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D)
    {s : ℕ × Fin 4} (hs : s ∈ c.slots) :
    ∃ s' ∈ c.slots, c.label s' = c.label s ∧ c.incoming s' ≠ c.incoming s := by
  obtain ⟨k, u, -, -, h3⟩ := Realizes.exists_branches h
  obtain ⟨r, m⟩ := s
  obtain ⟨u₀, r₀, m₀, hl, hi, -⟩ := h3 ⟨r, (mem_slots c (r, m)).1 hs⟩ m
  refine ⟨(r₀, m₀), (mem_slots c _).2 r₀.2, hl, ?_⟩
  rw [hi]
  cases c.incoming (r, m) <;> simp

/-- A code that a diagram realises satisfies conditions (ii) and (iii) of validity: every edge
comes in at one of its two ends and goes out at the other. -/
theorem Realizes.incoming_other_ne {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    ∀ s ∈ c.slots, c.incoming (c.other s) ≠ c.incoming s := by
  intro s hs
  obtain ⟨s₁, hs₁, hl₁, hi₁⟩ := Realizes.exists_other_end h hs
  have hmem : s₁ ∈ c.slots.filter fun s' => s' ≠ s ∧ c.label s' = c.label s :=
    List.mem_filter.2 ⟨hs₁, by
      have : s₁ ≠ s := fun e => hi₁ (by rw [e])
      simp [this, hl₁]⟩
  cases hL : c.slots.filter fun s' => s' ≠ s ∧ c.label s' = c.label s with
  | nil => rw [hL] at hmem; exact absurd hmem List.not_mem_nil
  | cons s₂ t =>
    have h2 : s₂ ∈ c.slots.filter fun s' => s' ≠ s ∧ c.label s' = c.label s := by
      rw [hL]; exact List.mem_cons_self
    obtain ⟨h2s, h2'⟩ := List.mem_filter.1 h2
    have h2ne : s₂ ≠ s := by simpa using (of_decide_eq_true h2').1
    have h2l : c.label s₂ = c.label s := by simpa using (of_decide_eq_true h2').2
    have ho : c.other s = s₂ := by
      unfold other
      rw [hL]
      rfl
    rw [ho]
    exact fun e => h2ne (Realizes.eq_of_label_eq h h2s hs h2l e)

/-- In a code that a diagram realises, the label at a slot stands at exactly two slots: the
two ends of an edge (condition (i) of validity for the labels of the code). -/
theorem Realizes.length_filter_label {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    ∀ s ∈ c.slots, (c.slots.filter fun s' => c.label s' = c.label s).length = 2 := by
  intro s hs
  obtain ⟨s₁, hs₁, hl₁, hi₁⟩ := Realizes.exists_other_end h hs
  have hne : s₁ ≠ s := fun e => hi₁ (by rw [e])
  have hnd : (c.slots.filter fun s' => c.label s' = c.label s).Nodup :=
    (nodup_slots c).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have : (c.slots.filter fun s' => c.label s' = c.label s).toFinset = {s, s₁} := by
    ext s₂
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h2, h2l⟩
      by_cases hi : c.incoming s₂ = c.incoming s
      · exact Or.inl (Realizes.eq_of_label_eq h h2 hs h2l hi)
      · refine Or.inr (Realizes.eq_of_label_eq h h2 hs₁ (h2l.trans hl₁.symm) ?_)
        cases h₁ : c.incoming s₂ <;> cases h₂ : c.incoming s <;> cases h₃ : c.incoming s₁ <;>
          simp_all
    · rintro (rfl | rfl)
      · exact ⟨hs, rfl⟩
      · exact ⟨hs₁, hl₁⟩
  rw [this, Finset.card_pair hne.symm]

/-- The signs of a code that a diagram realises are `±1`: the branches at a crossing are
transverse. -/
theorem Realizes.sign_ne_zero {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    ∀ x ∈ c.crossings, x.2 ≠ 0 := by
  obtain ⟨-, ℓ, f, -, h⟩ := h
  intro x hx
  obtain ⟨r, rfl⟩ := List.get_of_mem hx
  obtain ⟨i, p, j, q, hc, hs, -⟩ := h r
  rw [hs]
  exact hc.crossingSign_ne_zero

/-- Every plane diagram realises a code: number the edges, and list for each crossing its sign
and the numbers of its four edges. -/
theorem exists_realizes (D : PlaneDiagram) : ∃ c : PDCode, c.Realizes D := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_injective_nat D.Edge
  have hfin : Finite D.crossings := D.finite
  have hx : ∀ x : D.crossings, ∃ i p j q, D.IsCrossing x i p j q ∧ ∃ a b a' b',
      D.LegOn j q (-1) a ∧ D.LegOn j q 1 b ∧ D.LegOn i p (-1) a' ∧ D.LegOn i p 1 b' := by
    intro x
    obtain ⟨i, p, j, q, hc⟩ := PlaneDiagram.exists_isCrossing_of_mem_crossings x.2
    obtain ⟨a, ha⟩ := D.exists_legOn_neg_one j q
    obtain ⟨b, hb⟩ := D.exists_legOn_one j q
    obtain ⟨a', ha'⟩ := D.exists_legOn_neg_one i p
    obtain ⟨b', hb'⟩ := D.exists_legOn_one i p
    exact ⟨i, p, j, q, hc, a, b, a', b', ha, hb, ha', hb'⟩
  choose i p j q hc a b a' b' ha hb ha' hb' using hx
  refine ⟨⟨List.ofFn fun r : Fin (Nat.card D.crossings) =>
      let x := (Finite.equivFin D.crossings).symm r
      (if D.crossingSign (i x) (p x) (j x) (q x) = 1 then (ℓ (a x), ℓ (b' x), ℓ (b x), ℓ (a' x))
        else (ℓ (a x), ℓ (a' x), ℓ (b x), ℓ (b' x)), D.crossingSign (i x) (p x) (j x) (q x)),
    {i : Fin D.n | ∀ t, (D.toFun i t).1 ∉ D.crossings}.ncard⟩, rfl, ℓ,
    (finCongr List.length_ofFn).trans (Finite.equivFin D.crossings).symm, hℓ, fun r => ?_⟩
  refine ⟨_, _, _, _, hc _, ?_, _, _, _, _, ha _, hb _, ha' _, hb' _, ?_⟩
  · simp only [List.get_ofFn]
    rfl
  · simp only [List.get_ofFn]
    rfl

/-- In a code with `n` crossings that a diagram realises, if the labels are among `1, …, 2n`
then each of them stands at exactly two slots: condition (i) of validity. -/
theorem Realizes.length_filter_eq_two {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D)
    (hl : ∀ s ∈ c.slots, c.label s ∈ Finset.Icc 1 (2 * c.crossings.length)) :
    ∀ a ∈ Finset.Icc 1 (2 * c.crossings.length),
      (c.slots.filter fun s => c.label s = a).length = 2 := by
  have h2 : ∀ a ∈ c.slots.toFinset.image c.label,
      (c.slots.toFinset.filter fun s => c.label s = a).card = 2 := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    have e : (c.slots.toFinset.filter fun s' => c.label s' = c.label s) =
        (c.slots.filter fun s' => c.label s' = c.label s).toFinset := by
      ext x
      simp
    rw [e, List.toFinset_card_of_nodup ((nodup_slots c).filter _)]
    exact Realizes.length_filter_label h s (List.mem_toFinset.1 hs)
  have hcard : 2 * (c.slots.toFinset.image c.label).card = 2 * (2 * c.crossings.length) := by
    have := Finset.card_eq_sum_card_image c.label c.slots.toFinset
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
      List.toFinset_card_of_nodup (nodup_slots c), length_slots] at this
    omega
  have himg : c.slots.toFinset.image c.label = Finset.Icc 1 (2 * c.crossings.length) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
      exact hl s (List.mem_toFinset.1 hs)
    · rw [Nat.card_Icc]
      omega
  intro a ha
  rw [← himg] at ha
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
  exact Realizes.length_filter_label h s (List.mem_toFinset.1 hs)

/-- For a code that a diagram realises, with labels among `1, …, 2n`, validity is condition (iv)
alone, that the surface of the code consists of spheres: conditions (i), (ii) and (iii) hold for
every diagram. -/
theorem Realizes.isValid_iff {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D)
    (hl : ∀ s ∈ c.slots, c.label s ∈ Finset.Icc 1 (2 * c.crossings.length)) :
    c.IsValid ↔ numComponents c.slots (c.slots.map fun s => ((s.1, s.2 - 1), c.other s)) =
      c.crossings.length + 2 * numComponents (List.range c.crossings.length)
        (c.slots.map fun s => (s.1, (c.other s).1)) :=
  ⟨fun hv => hv.2.2.2, fun h4 => ⟨Realizes.sign_ne_zero h, Realizes.length_filter_eq_two h hl,
    Realizes.incoming_other_ne h, h4⟩⟩

/-- In a code that a diagram realises, different records have different first labels: the
under-strands come in at different crossings along different edges, and the labelling is one
labelling of the edges of the diagram, not a labelling chosen crossing by crossing. -/
theorem Realizes.injective_fst {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    Function.Injective fun r : Fin c.crossings.length => (c.crossings.get r).1.1 := by
  intro r r' e
  have h0 : ((r : ℕ), (0 : Fin 4)) = ((r' : ℕ), (0 : Fin 4)) :=
    Realizes.eq_of_label_eq h ((mem_slots c _).2 r.2) ((mem_slots c _).2 r'.2)
      (by rw [label_eq_get c r 0, label_eq_get c r' 0]; exact e)
      (by rw [incoming_eq_get, incoming_eq_get]; simp)
  exact Fin.ext (congrArg Prod.fst h0)

/-- The other end of the edge at a slot is a slot other than it with its label, as soon as
there is one. -/
theorem other_spec (c : PDCode) {s s' : ℕ × Fin 4} (hs' : s' ∈ c.slots) (hne : s' ≠ s)
    (hl : c.label s' = c.label s) :
    c.other s ∈ c.slots ∧ c.other s ≠ s ∧ c.label (c.other s) = c.label s := by
  have hmem : s' ∈ c.slots.filter fun s'' => s'' ≠ s ∧ c.label s'' = c.label s :=
    List.mem_filter.2 ⟨hs', by simp [hne, hl]⟩
  cases hL : c.slots.filter fun s'' => s'' ≠ s ∧ c.label s'' = c.label s with
  | nil => rw [hL] at hmem; exact absurd hmem List.not_mem_nil
  | cons s₂ t =>
    have h2 : s₂ ∈ c.slots.filter fun s'' => s'' ≠ s ∧ c.label s'' = c.label s := by
      rw [hL]; exact List.mem_cons_self
    obtain ⟨h2s, h2'⟩ := List.mem_filter.1 h2
    have ho : c.other s = s₂ := by
      unfold other
      rw [hL]
      rfl
    rw [ho]
    exact ⟨h2s, by simpa using (of_decide_eq_true h2').1, by simpa using (of_decide_eq_true h2').2⟩

/-- In a code that a diagram realises, the other end of the edge at a slot is the slot with the
same label and the other direction. -/
theorem Realizes.other_eq {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) {s s' : ℕ × Fin 4}
    (hs : s ∈ c.slots) (hs' : s' ∈ c.slots) (hl : c.label s' = c.label s)
    (hi : c.incoming s' = !c.incoming s) : c.other s = s' := by
  have hne : s' ≠ s := fun e => by
    rw [e] at hi
    cases h0 : c.incoming s <;> rw [h0] at hi <;> exact absurd hi (by decide)
  obtain ⟨h1, -, h3⟩ := other_spec c hs' hne hl
  refine Realizes.eq_of_label_eq h h1 hs' (h3.trans hl.symm) ?_
  have h4 := Realizes.incoming_other_ne h s hs
  rw [hi]
  cases h0 : c.incoming s <;> cases h5 : c.incoming (c.other s) <;> simp_all

/-- A slot is on the over branch of its record exactly when its number is odd. -/
theorem decide_eq_iff_mod_two : ∀ m m₀ : Fin 4,
    decide (m = 1 ∨ m = 3) = decide (m₀ = 1 ∨ m₀ = 3) ↔ (m : ℕ) % 2 = (m₀ : ℕ) % 2 := by
  decide

/-- A plane diagram passes alternately over and under: along each of its components, at two
consecutive crossings, the component is the upper strand at exactly one of them. -/
def PassesAlternately (D : PlaneDiagram) : Prop :=
  ∀ (i : Fin D.n) (s t : ℝ), s < t → (D.toFun i s).1 ∈ D.crossings →
    (D.toFun i t).1 ∈ D.crossings → (∀ u ∈ Ioo s t, (D.toFun i u).1 ∉ D.crossings) →
      ((∃ j q, D.IsCrossing (D.toFun i s).1 i s j q) ↔
        ¬ ∃ j q, D.IsCrossing (D.toFun i t).1 i t j q)

/-- The alternation test on codes is the alternation of diagrams: a code that a diagram realises
passes the test exactly when each component of the diagram passes alternately over and under at
the crossings that it meets. -/
theorem Realizes.isAlternating_iff {c : PDCode} {D : PlaneDiagram} (h : c.Realizes D) :
    c.IsAlternating ↔ PassesAlternately D := by
  obtain ⟨k, u, h1, h2, h3⟩ := Realizes.exists_branches h
  -- a passage through a crossing is over exactly on the over branch of its record
  have hover : ∀ (r : Fin c.crossings.length) (β : Bool) (i : Fin D.n) (p : ℝ),
      D.toFun i p = D.toFun (k r β) (u r β) →
        ((∃ j q, D.IsCrossing (D.toFun i p).1 i p j q) ↔ β = true) := by
    intro r β i p e
    obtain ⟨-, hp, hlt⟩ := h1 r
    constructor
    · rintro ⟨j, q, -, hq, hjq⟩
      by_contra hβ
      obtain rfl : β = false := by simpa using hβ
      rw [e] at hq hjq
      rcases D.no_triple (k r false) j (k r true) (u r false) q (u r true) hq.symm hp with
        h4 | h4 | h4
      · rw [h4] at hjq
        exact lt_irrefl _ hjq
      · rw [h4] at hlt
        exact lt_irrefl _ hlt
      · rw [h4] at hjq
        exact lt_irrefl _ (hjq.trans hlt)
    · rintro rfl
      exact ⟨k r false, u r false, rfl, by rw [e]; exact hp, by rw [e]; exact hlt⟩
  have hcr : ∀ (r : Fin c.crossings.length) (β : Bool),
      (D.toFun (k r β) (u r β)).1 ∈ D.crossings := by
    intro r β
    obtain ⟨-, hp, hlt⟩ := h1 r
    have hne : D.toFun (k r true) (u r true) ≠ D.toFun (k r false) (u r false) := fun e => by
      rw [e] at hlt
      exact lt_irrefl _ hlt
    cases β
    · exact ⟨k r true, k r false, u r true, u r false, hp.symm, rfl, hne⟩
    · exact ⟨k r true, k r false, u r true, u r false, rfl, hp, hne⟩
  constructor
  · intro hc i s t hst hs ht hno
    obtain ⟨R, β, hRβ⟩ := h2 i t ht
    obtain ⟨m, hm, hinc⟩ := exists_slot_of_incoming c R β true
    obtain ⟨u₀, r₀, m₀, hl, hi, hto, hgeo⟩ := h3 R m
    rw [hinc, if_pos rfl, hm] at hgeo
    rw [hm] at hto
    obtain ⟨rfl, n, hn⟩ := D.eq i (k R β) t (u R β) hRβ
    have hu₀ : u₀ = s + n := by
      refine PlaneDiagram.prev_crossing_unique hgeo.1 (by rw [hn]; linarith) ?_ ?_ hgeo.2 ?_
      · rw [hto]
        exact hcr _ _
      · rw [D.toFun_add_int]
        exact hs
      · intro v hv
        have hv' : v - n ∈ Ioo s t := ⟨by linarith [hv.1], by rw [hn] at hv; linarith [hv.2]⟩
        have := hno (v - n) hv'
        rwa [← D.toFun_add_int _ (v - n) n, sub_add_cancel] at this
    have hs' : D.toFun (k R β) s =
        D.toFun (k r₀ (decide (m₀ = 1 ∨ m₀ = 3))) (u r₀ (decide (m₀ = 1 ∨ m₀ = 3))) := by
      rw [← hto, hu₀, D.toFun_add_int]
    rw [hover r₀ _ _ s hs', hover R β _ t hRβ]
    have hpar := hc (R, m) ((mem_slots c _).2 R.2)
    rw [Realizes.other_eq h ((mem_slots c _).2 R.2) ((mem_slots c _).2 r₀.2) hl hi] at hpar
    have hne : decide (m₀ = 1 ∨ m₀ = 3) ≠ β := fun e =>
      hpar ((decide_eq_iff_mod_two m m₀).1 (hm.trans e.symm))
    cases β <;> cases h6 : decide (m₀ = 1 ∨ m₀ = 3) <;> simp_all
  · intro hD s hs
    obtain ⟨r, m⟩ := s
    obtain ⟨u₀, r₀, m₀, hl, hi, hto, hgeo⟩ := h3 ⟨r, (mem_slots c (r, m)).1 hs⟩ m
    rw [Realizes.other_eq h hs ((mem_slots c _).2 r₀.2) hl hi]
    intro hpar
    have hβ := (decide_eq_iff_mod_two m m₀).2 hpar
    have hcr₀ : (D.toFun (k ⟨r, (mem_slots c (r, m)).1 hs⟩ (decide (m = 1 ∨ m = 3))) u₀).1 ∈
        D.crossings := by
      rw [hto]
      exact hcr _ _
    cases hι : c.incoming (r, m)
    · rw [hι, if_neg Bool.false_ne_true] at hgeo
      have := hD _ _ u₀ hgeo.1 (hcr _ _) hcr₀ hgeo.2
      rw [hover _ _ _ _ rfl, hover r₀ _ _ u₀ hto, hβ] at this
      cases h6 : decide (m₀ = 1 ∨ m₀ = 3) <;> simp_all
    · rw [hι, if_pos rfl] at hgeo
      have := hD _ u₀ _ hgeo.1 hcr₀ (hcr _ _) hgeo.2
      rw [hover _ _ _ _ rfl, hover r₀ _ _ u₀ hto, hβ] at this
      cases h6 : decide (m₀ = 1 ∨ m₀ = 3) <;> simp_all

/-- No diagram realises a code with two records `(1, 2, 2, 1; -1)`: the two crossings would
share their edges, the under-strand coming in at both along the edge `1`. -/
theorem not_realizes_repeated (D : PlaneDiagram) :
    ¬ (⟨[((1, 2, 2, 1), -1), ((1, 2, 2, 1), -1)], 0⟩ : PDCode).Realizes D := fun h =>
  absurd (Realizes.injective_fst h (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) rfl) (by decide)

/-- The height factors `1` and `-1` are not zero. -/
theorem mixed_ne_zero (i : Fin 2) : (![1, -1] : Fin 2 → ℝ) i ≠ 0 := by
  fin_cases i <;> simp

/-- Two kinked circles side by side with the height factors `1` and `-1`, a diagram with two
crossings of the signs `-1` and `+1`, realise the code `(1, 2, 2, 1; -1), (3, 3, 4, 4; +1)`, with
the upper and the lower loop of the first circle labelled `1` and `2` and the lower and the upper
loop of the second circle labelled `3` and `4`. -/
theorem realizes_twoKinks :
    (⟨[((1, 2, 2, 1), -1), ((3, 3, 4, 4), 1)], 0⟩ : PDCode).Realizes
      (PlaneDiagram.twoKinks ![1, -1] mixed_ne_zero) := by
  refine ⟨by rw [PlaneDiagram.twoKinks_free_eq_empty]; exact Set.ncard_empty _,
    PlaneDiagram.twoKinksLabel ![1, -1] mixed_ne_zero
      (fun i β => if i = 0 then (if β then 1 else 2) else (if β then 4 else 3)),
    PlaneDiagram.twoKinksCrossingEquiv ![1, -1] mixed_ne_zero,
    PlaneDiagram.twoKinksLabel_injective (by decide), ?_⟩
  rintro ⟨r, hr⟩
  have hr' : r = 0 ∨ r = 1 := by
    have : r < 2 := hr
    omega
  rcases hr' with rfl | rfl
  · have hpos : (0 : ℝ) < (![1, -1] : Fin 2 → ℝ) 0 := by simp
    have hc := PlaneDiagram.twoKinks_isCrossing_of_pos (hc := mixed_ne_zero) hpos
    have hl := PlaneDiagram.twoKinks_legOn_iff_of_pos hpos hc
    refine ⟨(0 : Fin 2), 0, (0 : Fin 2), 1 / 2, hc,
      (PlaneDiagram.twoKinks_crossingSign_of_pos hpos hc).symm, _, _, _, _,
      (hl _).1.2 rfl, (hl _).2.1.2 rfl, (hl _).2.2.1.2 rfl, (hl _).2.2.2.2 rfl, ?_⟩
    rw [PlaneDiagram.twoKinks_crossingSign_of_pos hpos hc, if_neg (by decide)]
    simp only [PlaneDiagram.twoKinksLabel_twoKinksEdge]
    rfl
  · have hneg : (![1, -1] : Fin 2 → ℝ) 1 < 0 := by simp
    have hc := PlaneDiagram.twoKinks_isCrossing_of_neg (hc := mixed_ne_zero) hneg
    have hl := PlaneDiagram.twoKinks_legOn_iff_of_neg hneg hc
    refine ⟨(1 : Fin 2), 1 / 2, (1 : Fin 2), 0, hc,
      (PlaneDiagram.twoKinks_crossingSign_of_neg hneg hc).symm, _, _, _, _,
      (hl _).1.2 rfl, (hl _).2.1.2 rfl, (hl _).2.2.1.2 rfl, (hl _).2.2.2.2 rfl, ?_⟩
    rw [PlaneDiagram.twoKinks_crossingSign_of_neg hneg hc, if_pos rfl]
    simp only [PlaneDiagram.twoKinksLabel_twoKinksEdge]
    rfl

/-- The two kinked circles with the height factors `1` and `-1` do not realise the code
`(1, 2, 2, 1; +1), (3, 3, 4, 4; +1)`: both records have the sign `+1`, and only the crossing of
the second circle has this sign, so no bijection from the records to the crossings carries the
signs. -/
theorem not_realizes_twoKinks_sign :
    ¬ (⟨[((1, 2, 2, 1), 1), ((3, 3, 4, 4), 1)], 0⟩ : PDCode).Realizes
      (PlaneDiagram.twoKinks ![1, -1] mixed_ne_zero) := by
  rintro ⟨-, ℓ, f, -, h⟩
  -- both records have the sign `+1`, so both crossings lie on the second circle
  have key : ∀ r, f r = PlaneDiagram.twoKinksCrossingEquiv ![1, -1] mixed_ne_zero 1 := by
    intro r
    obtain ⟨i, p, j, q, hc, hsign, -⟩ := h r
    obtain ⟨hx, hs⟩ := PlaneDiagram.twoKinks_isCrossing_eq hc
    have h1 : ((⟨[((1, 2, 2, 1), 1), ((3, 3, 4, 4), 1)], 0⟩ : PDCode).crossings.get r).2 = 1 := by
      obtain ⟨r, hr⟩ := r
      have hr' : r < 2 := hr
      interval_cases r <;> rfl
    rw [h1, hs] at hsign
    have aux : ∀ i : Fin 2,
        (1 : SignType) = (if 0 < (![1, -1] : Fin 2 → ℝ) i then -1 else 1) → i = 1 := by
      intro i hi
      fin_cases i
      · simp at hi
      · rfl
    rw [aux i hsign] at hx
    exact Subtype.ext hx
  exact absurd (f.injective ((key ⟨0, by decide⟩).trans (key ⟨1, by decide⟩).symm)) (by decide)

/-- The two kinked circles pass alternately over and under, by the test on the code that they
realise: each circle passes once over and once under at its crossing. -/
theorem passesAlternately_twoKinks :
    PassesAlternately (PlaneDiagram.twoKinks ![1, -1] mixed_ne_zero) :=
  (Realizes.isAlternating_iff realizes_twoKinks).1 (by decide)

/-- A diagram that realises the Reidemeister II code does not pass alternately over and under:
one strand passes over the other at both crossings. -/
theorem not_passesAlternately_of_realizes_r2Code (D : PlaneDiagram) (h : r2Code.Realizes D) :
    ¬ PassesAlternately D := fun hD =>
  not_isAlternating_r2Code ((Realizes.isAlternating_iff h).2 hD)

/-- `Φ_2 = X + 1`. -/
theorem cyclotomic_two_mul_one : cyclotomic (2 * ((1 : ℕ+) : ℕ)) ℤ = X + 1 := by
  rw [show 2 * ((1 : ℕ+) : ℕ) = 2 from rfl, cyclotomic_two]

/-- `Φ_4 = X² + 1`. -/
theorem cyclotomic_two_mul_two : cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ = X ^ 2 + 1 := by
  rw [show 2 * ((2 : ℕ+) : ℕ) = 2 ^ (1 + 1) from rfl,
    cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

/-- `Φ_{2r}` has positive degree. -/
theorem natDegree_cyclotomic_pos (r : ℕ+) : 0 < (cyclotomic (2 * (r : ℕ)) ℤ).natDegree := by
  rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (Nat.mul_pos two_pos r.pos)

/-- `1` is the first power-basis vector of `ℤ[X]/Φ_{2r}`. -/
theorem repr_one (r : ℕ+) :
    (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr 1 =
      Finsupp.single ⟨0, natDegree_cyclotomic_pos r⟩ 1 := by
  have h : (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis
      ⟨0, natDegree_cyclotomic_pos r⟩ = 1 := by
    rw [PowerBasis.basis_eq_pow]; exact pow_zero _
  rw [← h]; exact (AdjoinRoot.powerBasis' _).basis.repr_self _

/-- A powerset sum whose summand depends only on the size of the subset. -/
theorem sum_powerset_range {β : Type*} [AddCommMonoid β] (k : ℕ) (g : Finset ℕ → β) (f : ℕ → β)
    (h : ∀ L ∈ (Finset.range k).powerset, g L = f L.card) :
    ∑ L ∈ (Finset.range k).powerset, g L = ∑ m ∈ Finset.range (k + 1), k.choose m • f m := by
  rw [Finset.sum_congr rfl h, Finset.sum_powerset_apply_card, Finset.card_range]

/-- The circles of the Hopf states: two when both or neither crossing is `1`-resolved, else one. -/
theorem numCircles_hopfCode : ∀ L ∈ (Finset.range 2).powerset,
    hopfCode.numCircles L = if L.card = 1 then 1 else 2 := by decide

/-- The circles of the curl states: two for the `0`-resolution, one for the `1`-resolution. -/
theorem numCircles_curlCode : ∀ L ∈ (Finset.range 1).powerset,
    curlCode.numCircles L = if L.card = 0 then 2 else 1 := by decide

/-- A code without crossings has its free circles as the circles of its one state. -/
theorem numCircles_of_crossings_eq_nil (f : ℕ) (L : Finset ℕ) :
    (⟨[], f⟩ : PDCode).numCircles L = f := by
  simp [numCircles, slots, numComponents]

/-- The free circles are circles of every state: two circles without crossings are two circles. -/
theorem numCircles_unlink : (⟨[], 2⟩ : PDCode).numCircles ∅ = 2 := by decide

/-- The crossingless unknot has `V = 1`. -/
theorem jonesPolynomial_unknotCode : unknotCode.jonesPolynomial = 1 := by
  have hc : unknotCode.numCircles ∅ = 1 := by decide
  rw [PDCode.jonesPolynomial, show unknotCode.crossings = [] from rfl]
  simp [hc]

/-- The curl (Reidemeister I) has `V = 1`: fails if the two smoothings are swapped. -/
theorem jonesPolynomial_curlCode : curlCode.jonesPolynomial = 1 := by
  have hp : (curlCode.crossings.filter (·.2 = 1)).length = 1 := by decide
  have hn : (curlCode.crossings.filter (·.2 = -1)).length = 0 := by decide
  have e1 : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := (T_add 1 1).symm.trans (congrArg T (by norm_num))
  have e2 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := (T_add 1 (-1)).symm.trans (by norm_num)
  rw [PDCode.jonesPolynomial, hp, hn, show curlCode.crossings.length = 1 from rfl,
    sum_powerset_range 1 _ (fun m => T (((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) + (m : ℤ)) *
      (-T 1 - T (-1)) ^ ((if m = 0 then 2 else 1) - 1))]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    linear_combination e1 + e2
  · intro L hL; rw [numCircles_curlCode L hL]

/-- The positive Hopf link has `V = -t^{1/2} - t^{5/2}` (the mirror has `-t^{-1/2} - t^{-5/2}`). -/
theorem jonesPolynomial_hopfCode : hopfCode.jonesPolynomial = -T 1 - T 5 := by
  have hp : (hopfCode.crossings.filter (·.2 = 1)).length = 2 := by decide
  have hn : (hopfCode.crossings.filter (·.2 = -1)).length = 0 := by decide
  have e1 : (T 2 * T 1 : ℤ[T;T⁻¹]) = T 3 := (T_add 2 1).symm.trans (congrArg T (by norm_num))
  have e2 : (T 2 * T (-1) : ℤ[T;T⁻¹]) = T 1 :=
    (T_add 2 (-1)).symm.trans (congrArg T (by norm_num))
  have e3 : (T 4 * T 1 : ℤ[T;T⁻¹]) = T 5 := (T_add 4 1).symm.trans (congrArg T (by norm_num))
  have e4 : (T 4 * T (-1) : ℤ[T;T⁻¹]) = T 3 := (T_add 4 (-1)).symm.trans (congrArg T (by norm_num))
  rw [PDCode.jonesPolynomial, hp, hn, show hopfCode.crossings.length = 2 from rfl,
    sum_powerset_range 2 _ (fun m => T (((2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) + (m : ℤ)) *
      (-T 1 - T (-1)) ^ ((if m = 1 then 1 else 2) - 1))]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    linear_combination -e1 - e2 - e3 - e4
  · intro L hL; rw [numCircles_hopfCode L hL]

/-- At `r = 2` (`t^{1/2} = e^{πi/2} = i`) the Hopf link has `V = -2i`: fails for `t^{1/2} = -i`. -/
theorem eval₂_jonesRoot_hopfCode :
    eval₂ (Int.castRingHom _) (jonesRoot 2) hopfCode.jonesPolynomial =
      -(2 * AdjoinRoot.root _) := by
  have hr : AdjoinRoot.root (cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ) ^ 2 + 1 = 0 := by
    have h := AdjoinRoot.mk_eq_zero.2 (dvd_of_eq cyclotomic_two_mul_two)
    rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  have hv : ((jonesRoot 2 : (AdjoinRoot (cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ))ˣ) :
      AdjoinRoot (cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ)) = AdjoinRoot.root _ := by
    dsimp only [jonesRoot]
    simp only [show ¬ Odd ((2 : ℕ+) : ℕ) by decide, if_false, Units.val_mkOfMulEqOne]
  rw [jonesPolynomial_hopfCode, map_sub, map_neg, eval₂_T, eval₂_T, zpow_one, zpow_ofNat,
    Units.val_pow_eq_pow_val, hv]
  linear_combination (AdjoinRoot.root _ - AdjoinRoot.root _ ^ 3) * hr

/-- At `r = 1` (`t = 1`) the two-component unlink has the printed `V(1) = (-2)^{2-1} = -2`: fails
for `t^{1/2} = X = -1` in `ℤ[X]/(X + 1)`, where the value is `+2`. -/
theorem eval₂_jonesRoot_one_unlink :
    eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * ((1 : ℕ+) : ℕ)) ℤ))) (jonesRoot 1)
      (PDCode.jonesPolynomial ⟨[], 2⟩) = -2 := by
  have hc : PDCode.numCircles ⟨[], 2⟩ ∅ = 2 := by decide
  have hV : PDCode.jonesPolynomial ⟨[], 2⟩ = -T 1 - T (-1) := by
    rw [PDCode.jonesPolynomial]
    simp only [List.length_nil, pow_zero, one_mul, Finset.range_zero, Finset.powerset_empty,
      Finset.sum_singleton, List.filter_nil, Nat.cast_zero, mul_zero, sub_zero, Finset.card_empty,
      add_zero, T_zero, hc]
    norm_num
  have hr : AdjoinRoot.root (cyclotomic (2 * ((1 : ℕ+) : ℕ)) ℤ) = -1 := by
    have h := AdjoinRoot.mk_eq_zero.2 (dvd_of_eq cyclotomic_two_mul_one)
    rw [map_add, AdjoinRoot.mk_X, map_one] at h
    linear_combination h
  have h1 : jonesRoot 1 = 1 := by
    ext
    dsimp only [jonesRoot]
    simp only [show Odd ((1 : ℕ+) : ℕ) by decide, if_true, Units.val_neg, Units.val_mkOfMulEqOne,
      hr, neg_neg, Units.val_one]
  rw [hV, h1, map_sub, map_neg, eval₂_T, eval₂_T, one_zpow, one_zpow, Units.val_one]
  norm_num

/-- A list of one entry. -/
theorem ofFn_of_eq_one {d : ℕ} (hd : d = 1) (f : Fin d → ℤ) :
    List.ofFn f = [f ⟨0, by omega⟩] := by
  subst hd; simp

/-- A list of two entries. -/
theorem ofFn_of_eq_two {d : ℕ} (hd : d = 2) (f : Fin d → ℤ) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst hd; simp [List.ofFn_succ]

/-- At `r = 1` the unknot has the one coordinate `V(1) = 1`. -/
theorem jonesCoordList_unknotCode : unknotCode.jonesCoordList 1 = [1] := by
  have hd : (cyclotomic (2 * ((1 : ℕ+) : ℕ)) ℤ).natDegree = 1 := by
    rw [cyclotomic_two_mul_one]; compute_degree!
  rw [PDCode.jonesCoordList, ofFn_of_eq_one hd, PDCode.jonesCoords, jonesPolynomial_unknotCode,
    map_one, repr_one]
  exact congrArg (fun x => [x]) Finsupp.single_eq_same

/-- The coordinates of `-2i` in the basis `1, i` of `ℤ[X]/(X² + 1)` are `0, -2`. -/
theorem repr_neg_two_root
    (i : Fin (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * ((2 : ℕ+) : ℕ)) ℤ)).dim) :
    (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * ((2 : ℕ+) : ℕ)) ℤ)).basis.repr
      (-(2 * AdjoinRoot.root _)) i = if (i : ℕ) = 1 then -2 else 0 := by
  have hd : (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * ((2 : ℕ+) : ℕ)) ℤ)).dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim, cyclotomic_two_mul_two]; compute_degree!
  have h1 : (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * ((2 : ℕ+) : ℕ)) ℤ)).basis
      ⟨1, by rw [hd]; norm_num⟩ = AdjoinRoot.root _ := by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; exact pow_one _
  have h2 : -(2 * AdjoinRoot.root (cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ)) =
      (-2 : ℤ) • (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * ((2 : ℕ+) : ℕ)) ℤ)).basis
        ⟨1, by rw [hd]; norm_num⟩ := by
    rw [h1, neg_smul, zsmul_eq_mul, Int.cast_ofNat]
  rw [h2, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h : (i : ℕ) = 1
  · rw [if_pos (Fin.ext h.symm), if_pos h]; rfl
  · rw [if_neg (fun h' => h (congrArg Fin.val h').symm), if_neg h, smul_zero]

/-- At `r = 2` the Hopf link has the coordinates `0, -2` of `V(i) = -2i` in the basis `1, i`. -/
theorem jonesCoordList_hopfCode : hopfCode.jonesCoordList 2 = [0, -2] := by
  have hd : (cyclotomic (2 * ((2 : ℕ+) : ℕ)) ℤ).natDegree = 2 := by
    rw [cyclotomic_two_mul_two]; compute_degree!
  rw [PDCode.jonesCoordList, ofFn_of_eq_two hd, PDCode.jonesCoords, eval₂_jonesRoot_hopfCode]
  exact congrArg₂ (fun a b => [a, b]) (repr_neg_two_root ⟨0, _⟩) (repr_neg_two_root ⟨1, _⟩)

/-- A state of a code with `n` crossings and `f` free circles has at most `6 n + f` circles. -/
theorem numCircles_le (c : PDCode) (L : Finset ℕ) :
    c.numCircles L ≤ 6 * c.crossings.length + c.freeCircles := by
  unfold numCircles
  refine Nat.add_le_add_right ((numComponents_le _ _).trans ?_) _
  have h : ∀ r, (if r ∈ L then [(c.label (r, 0), c.label (r, 3)), (c.label (r, 1), c.label (r, 2))]
      else [(c.label (r, 0), c.label (r, 1)), (c.label (r, 2), c.label (r, 3))]).length = 2 :=
    fun r => by split_ifs <;> rfl
  rw [List.length_map, length_slots, List.length_flatMap]
  simp only [h, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-- `x` is a sum of `K` terms `± ζ_{2r} ^ m` in `ℤ[ζ_{2r}]`. -/
def IsPowSum (r : ℕ+) (K : ℕ) (x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) : Prop :=
  ∃ l : List (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)), l.length = K ∧
    (∀ y ∈ l, ∃ m : ℕ, y = AdjoinRoot.root _ ^ m ∨ y = -AdjoinRoot.root _ ^ m) ∧ x = l.sum

/-- Zero is the empty sum. -/
theorem isPowSum_zero (r : ℕ+) : IsPowSum r 0 0 :=
  ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩

/-- A power of `ζ_{2r}` is a sum of one term. -/
theorem isPowSum_root_pow (r : ℕ+) (m : ℕ) :
    IsPowSum r 1 (AdjoinRoot.root (cyclotomic (2 * (r : ℕ)) ℤ) ^ m) :=
  ⟨[AdjoinRoot.root _ ^ m], rfl, fun _ h => ⟨m, Or.inl (List.mem_singleton.1 h)⟩,
    (List.sum_singleton).symm⟩

/-- The sum of two sums of terms. -/
theorem IsPowSum.add_sum {r : ℕ+} {K L : ℕ} {x y : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (hx : IsPowSum r K x) (hy : IsPowSum r L y) : IsPowSum r (K + L) (x + y) := by
  obtain ⟨l₁, rfl, h₁, rfl⟩ := hx
  obtain ⟨l₂, rfl, h₂, rfl⟩ := hy
  exact ⟨l₁ ++ l₂, List.length_append, fun y hy => (List.mem_append.1 hy).elim (h₁ y) (h₂ y),
    List.sum_append.symm⟩

/-- The negative of a sum of terms. -/
theorem IsPowSum.neg {r : ℕ+} {K : ℕ} {x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (hx : IsPowSum r K x) : IsPowSum r K (-x) := by
  obtain ⟨l, rfl, h, rfl⟩ := hx
  refine ⟨l.map Neg.neg, List.length_map _, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨m, hm | hm⟩ := h z hz
    · exact ⟨m, Or.inr (by rw [hm])⟩
    · exact ⟨m, Or.inl (by rw [hm, neg_neg])⟩
  · clear h
    induction l with
    | nil => simp
    | cons b l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, neg_add, ih]

/-- A power of `ζ_{2r}` times a sum of terms. -/
theorem IsPowSum.root_pow_mul {r : ℕ+} {K : ℕ} {x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (j : ℕ) (hx : IsPowSum r K x) :
    IsPowSum r K (AdjoinRoot.root (cyclotomic (2 * (r : ℕ)) ℤ) ^ j * x) := by
  obtain ⟨l, rfl, h, rfl⟩ := hx
  refine ⟨l.map (AdjoinRoot.root (cyclotomic (2 * (r : ℕ)) ℤ) ^ j * ·), List.length_map _, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨m, hm | hm⟩ := h z hz
    · exact ⟨j + m, Or.inl (by rw [hm, pow_add])⟩
    · exact ⟨j + m, Or.inr (by rw [hm, pow_add, mul_neg])⟩
  · clear h
    induction l with
    | nil => simp
    | cons b l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih]

/-- The product of two sums of terms. -/
theorem IsPowSum.mul {r : ℕ+} {K L : ℕ} {x y : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (hx : IsPowSum r K x) (hy : IsPowSum r L y) : IsPowSum r (K * L) (x * y) := by
  obtain ⟨l, rfl, h, rfl⟩ := hy
  induction l with
  | nil => simpa using isPowSum_zero r
  | cons b l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, mul_add, List.length_cons, Nat.mul_succ, add_comm (K * l.length)]
    refine IsPowSum.add_sum ?_ ih'
    obtain ⟨m, hm | hm⟩ := h b List.mem_cons_self
    · rw [hm, mul_comm x]; exact hx.root_pow_mul m
    · rw [hm, mul_neg, mul_comm x]; exact (hx.root_pow_mul m).neg

/-- A power of a sum of terms. -/
theorem IsPowSum.pow {r : ℕ+} {K : ℕ} {x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (hx : IsPowSum r K x) (k : ℕ) : IsPowSum r (K ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using isPowSum_root_pow r 0
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hx

/-- A finite sum of sums of terms. -/
theorem IsPowSum.sum {r : ℕ+} {ι : Type*} (s : Finset ι) (K : ι → ℕ)
    (x : ι → AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) (h : ∀ i ∈ s, IsPowSum r (K i) (x i)) :
    IsPowSum r (∑ i ∈ s, K i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPowSum_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_sum
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The largest absolute value of a coordinate of a power `ζ_{2r} ^ m`, `m < 2r`, in the
basis `1, ζ_{2r}, …, ζ_{2r} ^ (d - 1)` of `ℤ[ζ_{2r}]`. -/
noncomputable def coordBound (r : ℕ+) : ℕ :=
  (Finset.range (2 * (r : ℕ))).sup fun m => Finset.univ.sup fun i =>
    ((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr
      (AdjoinRoot.root _ ^ m) i).natAbs

/-- An output length for the Jones evaluation problems at `r`: on words of length `n` it
is `d * (14 * n + 2 * s + 6)`, where `d = φ(2r)` is the number of coordinates and `s` is the
number of binary digits of `coordBound r`. -/
noncomputable def outLength (r : ℕ+) : Polynomial ℕ :=
  Polynomial.C (cyclotomic (2 * (r : ℕ)) ℤ).natDegree *
    (Polynomial.C 14 * Polynomial.X + Polynomial.C (2 * Nat.size (coordBound r) + 6))

/-- `ζ_{2r} ^ (2 r) = 1`. -/
theorem root_pow_two_mul (r : ℕ+) :
    AdjoinRoot.root (cyclotomic (2 * (r : ℕ)) ℤ) ^ (2 * (r : ℕ)) = 1 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, ← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub,
    AdjoinRoot.mk_eq_zero]
  exact cyclotomic.dvd_X_pow_sub_one _ _

/-- The coordinates of every power of `ζ_{2r}` are at most `coordBound r` in absolute value. -/
theorem natAbs_repr_root_pow_le (r : ℕ+) (m : ℕ)
    (i : Fin (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).dim) :
    ((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr
      (AdjoinRoot.root _ ^ m) i).natAbs ≤ coordBound r := by
  have hr : 0 < 2 * (r : ℕ) := Nat.mul_pos two_pos r.pos
  have h : AdjoinRoot.root (cyclotomic (2 * (r : ℕ)) ℤ) ^ m =
      AdjoinRoot.root _ ^ (m % (2 * (r : ℕ))) := by
    conv_lhs => rw [← Nat.div_add_mod m (2 * (r : ℕ)), pow_add, pow_mul, root_pow_two_mul,
      one_pow, one_mul]
  rw [h]
  unfold coordBound
  exact le_trans (Finset.le_sup (f := fun i =>
    ((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr
      (AdjoinRoot.root _ ^ (m % (2 * (r : ℕ)))) i).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := fun m => Finset.univ.sup fun i =>
      ((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr
        (AdjoinRoot.root _ ^ m) i).natAbs) (Finset.mem_range.2 (Nat.mod_lt _ hr)))

/-- The coordinates of a sum of `K` terms `± ζ_{2r} ^ m` are at most `K` times
`coordBound r` in absolute value. -/
theorem IsPowSum.natAbs_repr_le {r : ℕ+} {K : ℕ} {x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)}
    (hx : IsPowSum r K x)
    (i : Fin (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).dim) :
    ((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr x i).natAbs ≤
      K * coordBound r := by
  obtain ⟨l, rfl, h, rfl⟩ := hx
  induction l with
  | nil => simp
  | cons b l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, map_add, Finsupp.add_apply, List.length_cons, Nat.succ_mul l.length,
      add_comm (l.length * coordBound r)]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih')
    obtain ⟨m, hm | hm⟩ := h b List.mem_cons_self
    · rw [hm]; exact natAbs_repr_root_pow_le r m i
    · rw [hm, map_neg, Finsupp.neg_apply, Int.natAbs_neg]; exact natAbs_repr_root_pow_le r m i

/-- The square root `ζ` of `t` is a `2r`-th root of unity. -/
theorem jonesRoot_pow_two_mul (r : ℕ+) : jonesRoot r ^ (2 * (r : ℕ)) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  by_cases h : Odd (r : ℕ)
  · simp only [jonesRoot, h, if_true, Units.val_neg, Units.val_mkOfMulEqOne]
    rw [Even.neg_pow (even_two_mul _), root_pow_two_mul]
  · simp only [jonesRoot, h, if_false, Units.val_mkOfMulEqOne]
    exact root_pow_two_mul r

/-- Every integral power of `ζ` is `± ζ_{2r} ^ m` for some `m`. -/
theorem isPowSum_jonesRoot_zpow (r : ℕ+) (e : ℤ) :
    IsPowSum r 1 ((jonesRoot r ^ e : (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ))ˣ) :
      AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) := by
  have hr : ((2 * (r : ℕ) : ℕ) : ℤ) ≠ 0 := by
    have := r.pos
    exact_mod_cast (by omega : 2 * (r : ℕ) ≠ 0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, jonesRoot r ^ e = jonesRoot r ^ m := by
    refine ⟨(e % ((2 * (r : ℕ) : ℕ) : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hr)]
    conv_lhs => rw [← Int.emod_add_mul_ediv e ((2 * (r : ℕ) : ℕ) : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, jonesRoot_pow_two_mul, one_zpow, mul_one]
  rw [hm, Units.val_pow_eq_pow_val]
  by_cases h : Odd (r : ℕ)
  · simp only [jonesRoot, h, if_true, Units.val_neg, Units.val_mkOfMulEqOne]
    rw [neg_pow]
    rcases neg_one_pow_eq_or (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) m with h1 | h1 <;> rw [h1]
    · rw [one_mul]; exact isPowSum_root_pow r m
    · rw [neg_one_mul]; exact (isPowSum_root_pow r m).neg
  · simp only [jonesRoot, h, if_false, Units.val_mkOfMulEqOne]
    exact isPowSum_root_pow r m

/-- The value at `ζ` of the Jones polynomial of a code is a sum of terms `± ζ_{2r} ^ m`, as many
as `2 ^ (c(L) - 1)` summed over the states `L`. -/
theorem isPowSum_eval₂_jonesPolynomial (c : PDCode) (r : ℕ+) :
    IsPowSum r (∑ L ∈ (Finset.range c.crossings.length).powerset, 2 ^ (c.numCircles L - 1))
      (eval₂ (Int.castRingHom _) (jonesRoot r) c.jonesPolynomial) := by
  unfold jonesPolynomial
  rw [map_mul, map_pow, map_neg, map_one, map_sum]
  have h2 : IsPowSum r 2 (eval₂ (Int.castRingHom _) (jonesRoot r) (-T 1 - T (-1))) := by
    rw [map_sub, map_neg, eval₂_T, eval₂_T, sub_eq_add_neg]
    exact (isPowSum_jonesRoot_zpow r 1).neg.add_sum (isPowSum_jonesRoot_zpow r (-1)).neg
  have hs := IsPowSum.sum (r := r) (Finset.range c.crossings.length).powerset
    (fun L => 2 ^ (c.numCircles L - 1)) (fun L => eval₂ (Int.castRingHom _) (jonesRoot r)
      (T (((c.crossings.filter (·.2 = 1)).length : ℤ) -
        2 * (c.crossings.filter (·.2 = -1)).length + L.card) *
          (-T 1 - T (-1)) ^ (c.numCircles L - 1))) (fun L _ => by
      rw [map_mul, map_pow, eval₂_T]
      have := (isPowSum_jonesRoot_zpow r (((c.crossings.filter (·.2 = 1)).length : ℤ) -
        2 * (c.crossings.filter (·.2 = -1)).length + L.card)).mul (h2.pow (c.numCircles L - 1))
      rwa [Nat.one_mul] at this)
  rcases neg_one_pow_eq_or (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) c.crossings.length with
    h1 | h1 <;> rw [h1]
  · rw [one_mul]; exact hs
  · rw [neg_one_mul]; exact hs.neg

/-- The coordinates of the value at `ζ` of the Jones polynomial of a code with `n` crossings and
`f` free circles are at most `2 ^ (7 n + f)` times `coordBound r` in absolute
value. -/
theorem natAbs_jonesCoords_le (c : PDCode) (r : ℕ+)
    (i : Fin (cyclotomic (2 * (r : ℕ)) ℤ).natDegree) :
    (c.jonesCoords r i).natAbs ≤
      2 ^ (7 * c.crossings.length + c.freeCircles) * coordBound r := by
  refine ((isPowSum_eval₂_jonesPolynomial c r).natAbs_repr_le i).trans
    (Nat.mul_le_mul_right _ ?_)
  calc ∑ L ∈ (Finset.range c.crossings.length).powerset, 2 ^ (c.numCircles L - 1)
      ≤ ∑ _L ∈ (Finset.range c.crossings.length).powerset,
          2 ^ (6 * c.crossings.length + c.freeCircles) :=
        Finset.sum_le_sum fun L _ =>
          Nat.pow_le_pow_right two_pos ((Nat.sub_le _ _).trans (numCircles_le c L))
    _ = 2 ^ (7 * c.crossings.length + c.freeCircles) := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, smul_eq_mul, ← pow_add]
        congr 1; omega

/-- There is an output length for the Jones evaluation problems: for every code `c`, the word
`enc(c)` that lists the coordinates of `V_c(ζ)` is no longer than `outLength r` at the length of
the word of `c`.  This holds on every set of codes, so on the instances of every problem. -/
theorem fits_outLength (r : ℕ+) (S : Set PDCode) :
    Computability.Fits encoding S (fun c => c.jonesCoordList r) (outLength r) := by
  intro w c hw _
  have hcw : c.word = w := by
    have := (Option.filter_eq_some_iff.1 hw).2
    simpa using this
  subst hcw
  have hlen := length_intListCode_le (c.jonesCoordList r)
    (2 ^ (7 * c.crossings.length + c.freeCircles) * coordBound r) (by
      intro z hz
      obtain ⟨i, rfl⟩ := (List.mem_ofFn).1 hz
      exact natAbs_jonesCoords_le c r i)
  rw [jonesCoordList, List.length_ofFn] at hlen
  refine hlen.trans ?_
  simp only [outLength, eval_mul, eval_C, eval_add, eval_X]
  refine Nat.mul_le_mul_left _ ?_
  have hs : Nat.size (2 ^ (7 * c.crossings.length + c.freeCircles) * coordBound r) ≤
      7 * c.crossings.length + c.freeCircles + Nat.size (coordBound r) := by
    rw [Nat.size_le, pow_add _ (7 * c.crossings.length + c.freeCircles)]
    exact Nat.mul_lt_mul_of_le_of_lt le_rfl (Nat.lt_size_self _) (Nat.two_pow_pos _)
  have := le_length_encode c
  have hwl : (encoding.encode c).length = c.word.length := rfl
  omega

/-- The problem `JONES_r`, with the output length `outLength r`. -/
noncomputable def jones (r : ℕ+) : Computability.ComputingProblem :=
  jonesEvaluation r Set.univ (outLength r) (fits_outLength r _)

/-- The problem `JONES_r^alt`, with the output length `outLength r`. -/
noncomputable def jonesAlt (r : ℕ+) : Computability.ComputingProblem :=
  jonesEvaluation r {c | c.IsAlternating} (outLength r) (fits_outLength r _)

/-- The output for an input of length `n` has `q(n)` letters. -/
theorem outLength_jonesEvaluation (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (n : ℕ) : (jonesEvaluation r S q hq).outLength n = q.eval n :=
  rfl

/-- On the word of a valid code `c` in `S` with a crossing or a free circle the output is the
word `enc(c)` of the coordinates of `V_c(ζ)`, followed by letters `1`. -/
theorem jonesEvaluation_encode (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (c : PDCode) (hv : c.IsValid) (hc : c.crossings ≠ [] ∨ 0 < c.freeCircles) (hS : c ∈ S)
    (i : Fin ((jonesEvaluation r S q hq).outLength (encoding.encode c).length)) :
    (jonesEvaluation r S q hq).toFun _ (encoding.encode c).get i =
      (Computability.intListCode (c.jonesCoordList r)).getD i 1 := by
  have hd : encoding.decode (List.ofFn (encoding.encode c).get) = some c := by
    rw [List.ofFn_get]; exact encoding.decode_encode c
  simp only [jonesEvaluation, Computability.exactEvaluation]
  rw [hd]
  simp [jonesInstances, hv, hc, hS]

/-- On every other input the output consists of letters `1`. -/
theorem jonesEvaluation_eq_one (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (n : ℕ) (w : Fin n → Fin 2)
    (h : ∀ c : PDCode, c.IsValid → (c.crossings ≠ [] ∨ 0 < c.freeCircles) → c ∈ S →
      encoding.encode c ≠ List.ofFn w)
    (i : Fin ((jonesEvaluation r S q hq).outLength n)) :
    (jonesEvaluation r S q hq).toFun n w i = 1 := by
  simp only [jonesEvaluation, Computability.exactEvaluation]
  cases hd : encoding.decode (List.ofFn w) with
  | none => rfl
  | some c =>
    have hc : encoding.encode c = List.ofFn w := (decode_eq_some_iff _ _).1 hd
    exact if_neg fun hmem => h c hmem.1 hmem.2.1 hmem.2.2 hc

/-- The word `0 0` of the empty link is sent to letters `1`, whatever the set of codes. -/
theorem jonesEvaluation_emptyWord (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (i : Fin ((jonesEvaluation r S q hq).outLength 2)) :
    (jonesEvaluation r S q hq).toFun 2 ![0, 0] i = 1 := by
  refine jonesEvaluation_eq_one r S q hq 2 _ (fun c _ hc _ he => ?_) i
  have h2 : c = emptyCode := encoding.encode_injective (he.trans (by decide))
  subst h2
  revert hc
  simp [emptyCode]

/-- The word of the virtual code, which is not valid, is sent to letters `1`. -/
theorem jonesEvaluation_virtualWord (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (i : Fin ((jonesEvaluation r S q hq).outLength (encoding.encode virtualCode).length)) :
    (jonesEvaluation r S q hq).toFun _ (encoding.encode virtualCode).get i = 1 := by
  refine jonesEvaluation_eq_one r S q hq _ _ (fun c hv _ _ he => ?_) i
  rw [List.ofFn_get] at he
  exact not_isValid_virtualCode (encoding.encode_injective he ▸ hv)

/-- The word of a code that is not in `S` is sent to letters `1`. -/
theorem jonesEvaluation_of_notMem (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q)
    (c : PDCode) (hS : c ∉ S)
    (i : Fin ((jonesEvaluation r S q hq).outLength (encoding.encode c).length)) :
    (jonesEvaluation r S q hq).toFun _ (encoding.encode c).get i = 1 := by
  refine jonesEvaluation_eq_one r S q hq _ _ (fun c' _ _ hS' he => ?_) i
  rw [List.ofFn_get] at he
  exact hS (encoding.encode_injective he ▸ hS')

/-- `JONES_r^alt` sends the word of the (valid, non-alternating) Reidemeister II code to letters
`1`. -/
theorem jonesAlt_r2Word (r : ℕ+)
    (i : Fin ((jonesAlt r).outLength (encoding.encode r2Code).length)) :
    (jonesAlt r).toFun _ (encoding.encode r2Code).get i = 1 :=
  jonesEvaluation_of_notMem r _ _ _ r2Code not_isAlternating_r2Code i

/-- At `r = 1`, on the word `0 0 1` of the unknot: `V(1) = 1` is written `1 0` (sign), `0 1 1 0`
(absolute value `1`), and letters `1` follow. -/
theorem jonesEvaluation_unknotWord (S : Set PDCode) (hS : unknotCode ∈ S) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList 1) q)
    (i : Fin ((jonesEvaluation 1 S q hq).outLength 3)) :
    (jonesEvaluation 1 S q hq).toFun 3 ![0, 0, 1] i =
      ([1, 0, 0, 1, 1, 0] : List (Fin 2)).getD i 1 := by
  have h := jonesEvaluation_encode 1 S q hq unknotCode (isValid_of_crossings_eq_nil 1)
    (Or.inr Nat.one_pos) hS i
  rw [jonesCoordList_unknotCode] at h
  exact h

/-- At `r = 2`, on the word of the Hopf link: the coordinates `0, -2` of `V(i) = -2i` are written
`1 0`, `1 0` (sign and absolute value of `0`) and `0 1 1 0`, `0 0 0 1 1 0` (the sign code `1` of a
negative number, the absolute value `2`), and letters `1` follow. -/
theorem jonesEvaluation_hopfWord (S : Set PDCode) (hS : hopfCode ∈ S) (q : Polynomial ℕ)
    (hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList 2) q)
    (i : Fin ((jonesEvaluation 2 S q hq).outLength (encoding.encode hopfCode).length)) :
    (jonesEvaluation 2 S q hq).toFun _ (encoding.encode hopfCode).get i =
      ([1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0] : List (Fin 2)).getD i 1 := by
  have h := jonesEvaluation_encode 2 S q hq hopfCode isValid_hopfCode (Or.inl (by decide)) hS i
  rw [jonesCoordList_hopfCode] at h
  exact h

/-- On the word of an alternating code `JONES_r^alt` gives the output of `JONES_r`. -/
theorem jonesAlt_eq_jones (r : ℕ+) (c : PDCode) (hv : c.IsValid)
    (hc : c.crossings ≠ [] ∨ 0 < c.freeCircles) (ha : c.IsAlternating)
    (i : Fin ((jonesAlt r).outLength (encoding.encode c).length)) :
    (jonesAlt r).toFun _ (encoding.encode c).get i = (jones r).toFun _ (encoding.encode c).get i :=
  (jonesEvaluation_encode r _ _ _ c hv hc ha i).trans
    (jonesEvaluation_encode r _ _ _ c hv hc (Set.mem_univ c) i).symm

/-- The power-basis coordinates of `jonesCoords` give back `V_c` at `t^{1/2} = e^{πi/r}` for even
`r` and `t^{1/2} = -e^{πi/r}` for odd `r`: `Σ_i (jonesCoords r)_i e^{πi·i/r}` is that value. -/
theorem jonesCoord_sum (c : PDCode) (r : ℕ+) :
    ∑ i, (c.jonesCoords r i : ℂ) * Complex.exp (Real.pi * Complex.I / ((r : ℕ) : ℂ)) ^ (i : ℕ) =
      eval₂ (Int.castRingHom ℂ)
        ((if Odd (r : ℕ) then -1 else 1) *
          Units.mk0 (Complex.exp (Real.pi * Complex.I / ((r : ℕ) : ℂ))) (Complex.exp_ne_zero _))
        c.jonesPolynomial := by
  set z := Complex.exp (Real.pi * Complex.I / ((r : ℕ) : ℂ)) with hz_def
  have hr : (2 * (r : ℕ)) ≠ 0 := by have := r.pos; omega
  have hz : IsPrimitiveRoot z (2 * (r : ℕ)) := by
    have h := Complex.isPrimitiveRoot_exp (2 * (r : ℕ)) hr
    convert h using 2
    have : ((r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
    push_cast
    field_simp
  have hroot : Polynomial.eval₂ (Int.castRingHom ℂ) z (cyclotomic (2 * (r : ℕ)) ℤ) = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic, cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod]
    exact Finset.prod_eq_zero ((mem_primitiveRoots (Nat.pos_of_ne_zero hr)).2 hz)
      (by rw [eval_sub, eval_X, eval_C, sub_self])
  let φ := AdjoinRoot.lift (Int.castRingHom ℂ) z hroot
  have hφ (x : AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ)) : φ x =
      ∑ i, (((AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.repr x i : ℤ) : ℂ)
        * z ^ (i : ℕ) := by
    conv_lhs => rw [← (AdjoinRoot.powerBasis' (cyclotomic.monic (2 * (r : ℕ)) ℤ)).basis.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, PowerBasis.basis_eq_pow, map_pow, AdjoinRoot.powerBasis'_gen,
      AdjoinRoot.lift_root]
  have hu : Units.map φ.toMonoidHom (jonesRoot r) =
      (if Odd (r : ℕ) then -1 else 1) * Units.mk0 z (Complex.exp_ne_zero _) := by
    ext
    by_cases h : Odd (r : ℕ)
    · simp only [jonesRoot, h, if_true, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, Units.val_neg, Units.val_mkOfMulEqOne, map_neg, Units.val_mk0,
        neg_one_mul, φ, AdjoinRoot.lift_root]
    · simp only [jonesRoot, h, if_false, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, Units.val_mkOfMulEqOne, Units.val_mk0, one_mul, φ, AdjoinRoot.lift_root]
  have hcomp (P : ℤ[T;T⁻¹]) : φ (eval₂ (Int.castRingHom _) (jonesRoot r) P) =
      eval₂ (Int.castRingHom ℂ) (Units.map φ.toMonoidHom (jonesRoot r)) P := by
    induction P using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, ← map_zpow, Units.coe_map, Int.coe_castRingHom,
        Int.coe_castRingHom, map_intCast]
      rfl
  rw [← hu, ← hcomp, hφ]
  rfl

/-- `Khovanov.PDCode.label` gives a record of a code back: its values at the four slots of the
record number `r` are the four labels of that record, in their order. -/
theorem label_eq_getElem (c : PDCode) (r : ℕ) (hr : r < c.crossings.length) :
    (PDCode.label c (r, 0), PDCode.label c (r, 1), PDCode.label c (r, 2), PDCode.label c (r, 3)) =
      c.crossings[r].1 := by
  simp only [PDCode.label, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    Option.getD_some]
  rfl

/-- `Khovanov.PDCode.slots` lists the eight slots of the Hopf link code record by record. -/
theorem slots_hopfCode : PDCode.slots hopfCode =
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)] := by decide

/-- A code without crossings has no slots, whatever the number of its free circles. -/
theorem slots_of_crossings_eq_nil (f : ℕ) : PDCode.slots ⟨[], f⟩ = [] := rfl

/-- The place `(0, 3)` is a slot of the curl, and the place `(1, 0)` of a second record is not. -/
theorem mem_slots_curlCode : (0, 3) ∈ PDCode.slots curlCode ∧ (1, 0) ∉ PDCode.slots curlCode := by
  decide

/-- The slots of a code depend on the number of its records alone. -/
theorem slots_eq_of_length_eq (c c' : PDCode) (h : c.crossings.length = c'.crossings.length) :
    PDCode.slots c = PDCode.slots c' := by
  simp only [PDCode.slots, h]

/-- `Khovanov.PDCode.numComponents` on a square with a diagonal and two further points, one of
them an end of an edge that is not listed as a vertex: the square is one component, and the edge
`(5, 6)` is another. -/
theorem numComponents_square :
    PDCode.numComponents [1, 2, 3, 4, 5] [(1, 2), (3, 4), (4, 1), (2, 3), (1, 3), (5, 6)] = 2 := by
  decide

/-- `Khovanov.PDCode.numComponents` does not depend on the direction of the edges. -/
theorem numComponents_reversed :
    PDCode.numComponents [1, 2, 3, 4, 5] [(2, 1), (4, 3), (3, 2)] = 2 := by decide

/-- `Khovanov.PDCode.IsValid` fails for a code with a missing label: the curl with the label `3`
in place of `2`. -/
theorem not_isValid_missing : ¬ PDCode.IsValid ⟨[((1, 1, 3, 3), 1)], 0⟩ := by decide

/-- `Khovanov.PDCode.IsValid` does not depend on the number of free circles. -/
theorem isValid_freeCircles (l : List ((ℕ × ℕ × ℕ × ℕ) × SignType)) (f g : ℕ) :
    PDCode.IsValid ⟨l, f⟩ ↔ PDCode.IsValid ⟨l, g⟩ := Iff.rfl

end Khovanov.JonesComplexity.Sanity
