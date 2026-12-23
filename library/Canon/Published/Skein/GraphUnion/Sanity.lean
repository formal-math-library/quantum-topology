import Canon.Published.Skein.GraphUnion
import Canon.Skein.Graph.SkeinAlgebra

/-!
# Tests for disjoint unions of graphs in a space

The map of the union is the only one that restricts to the two given maps. In the commutative
algebra of graphs in `X` the class of a union is the product of the two classes. Up to isomorphism
of graphs the union is commutative and associative, and the empty graph is a unit for it. The union
of two loops has no vertices and two loops; it is not a single loop.
-/

namespace Published.Skein

namespace GraphUnionSanity

universe u v

open unitInterval _root_.Skein _root_.Skein.SikoraGraph

variable {X : Type u} [TopologicalSpace X] {D₁ D₂ : SikoraGraph} {n : ℕ}

/-- The union restricts to `f₁` on the first graph. -/
theorem graphUnion_map_left (f₁ f₂ : GraphRep X n) :
    (∀ v, (graphUnion f₁ f₂).map (vertex _ (.inl v)) = f₁.map (vertex _ v)) ∧
    (∀ e t, (graphUnion f₁ f₂).map (cellPoint _ (.inl (.inl e)) t) =
      f₁.map (cellPoint _ (.inl e) t)) ∧
    ∀ l t, (graphUnion f₁ f₂).map (cellPoint _ (.inr (.inl l)) t) =
      f₁.map (cellPoint _ (.inr l) t) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The union restricts to `f₂` on the second graph. -/
theorem graphUnion_map_right (f₁ f₂ : GraphRep X n) :
    (∀ v, (graphUnion f₁ f₂).map (vertex _ (.inr v)) = f₂.map (vertex _ v)) ∧
    (∀ e t, (graphUnion f₁ f₂).map (cellPoint _ (.inl (.inr e)) t) =
      f₂.map (cellPoint _ (.inl e) t)) ∧
    ∀ l t, (graphUnion f₁ f₂).map (cellPoint _ (.inr (.inr l)) t) =
      f₂.map (cellPoint _ (.inr l) t) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A map of the disjoint union of two graphs is determined by its restrictions to the two graphs:
it is the union of these restrictions. -/
theorem eq_unionMap (h : C((D₁.sum D₂).Realization, X)) (f₁ : C(D₁.Realization, X))
    (f₂ : C(D₂.Realization, X)) (hV₁ : ∀ v, h (vertex _ (.inl v)) = f₁ (vertex _ v))
    (hE₁ : ∀ e t, h (cellPoint _ (.inl (.inl e)) t) = f₁ (cellPoint _ (.inl e) t))
    (hL₁ : ∀ l t, h (cellPoint _ (.inr (.inl l)) t) = f₁ (cellPoint _ (.inr l) t))
    (hV₂ : ∀ v, h (vertex _ (.inr v)) = f₂ (vertex _ v))
    (hE₂ : ∀ e t, h (cellPoint _ (.inl (.inr e)) t) = f₂ (cellPoint _ (.inl e) t))
    (hL₂ : ∀ l t, h (cellPoint _ (.inr (.inr l)) t) = f₂ (cellPoint _ (.inr l) t)) :
    h = unionMap f₁ f₂ := by
  ext x
  obtain ⟨(v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩, rfl⟩ := Quot.exists_rep x
  exacts [hV₁ v, hV₂ v, hE₁ e t, hE₂ e t, hL₁ l t, hL₂ l t]

/-- In the algebra of graphs in `X` the class of a union is the product of the classes. -/
theorem of_graphUnion (R : Type v) [CommRing R] (f₁ f₂ : GraphRep X n) :
    GraphAlgebra.of X R n (Quot.mk _ (graphUnion f₁ f₂)) =
      GraphAlgebra.of X R n (Quot.mk _ f₁) * GraphAlgebra.of X R n (Quot.mk _ f₂) := by
  have h : unionRel X R n (.X (Quot.mk _ (graphUnion f₁ f₂)))
      (.X (Quot.mk _ f₁) * .X (Quot.mk _ f₂)) := by
    refine Or.inl ⟨f₁, f₂, graphUnion f₁ f₂, ?_, rfl, rfl⟩
    refine ⟨(Equiv.subtypeUnivEquiv fun _ => Set.notMem_empty _).symm, .inl, fun _ => id, id,
      fun _ => ⟨strictMono_id, continuous_id⟩, Function.injective_id, fun _ _ => Sum.inl_ne_inr,
      ?_, ?_, ?_, fun _ _ h => h.elim, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | l) s
      · exact Or.inl ⟨e, s, rfl, rfl⟩
      · exact Or.inr ⟨l, rfl⟩
    · exact fun e e' t t' he ht _ _ => ⟨Sum.inl_injective he, ht⟩
    · intro e e' he
      obtain rfl := Sum.inl_injective he
      exact Relation.EqvGen.refl _
    · exact fun e _ => ⟨e, rfl, rfl, rfl, rfl⟩
    · exact fun e _ => ⟨e, rfl, rfl, rfl, rfl⟩
    · rintro (v | v) <;> rfl
    · rintro (e | e) t <;> rfl
    · rintro (l | l) t <;> rfl
  exact (RingQuot.mkAlgHom_rel R h).trans (map_mul _ _ _)

/-- Two maps with the same values are homotopic. -/
theorem homotopic_of_forall {Y : Type*} [TopologicalSpace Y] {f g : C(Y, X)}
    (h : ∀ y, f y = g y) : f.Homotopic g :=
  ContinuousMap.ext h ▸ .refl f

/-- The union of graphs in `X` is commutative: `f₁ ∪ f₂` and `f₂ ∪ f₁` are the same graph in `X`. -/
theorem mk_graphUnion_comm (f₁ f₂ : GraphRep X n) :
    (Quot.mk _ (graphUnion f₁ f₂) : GraphIn X n) = Quot.mk _ (graphUnion f₂ f₁) := by
  refine Quot.sound ⟨⟨Equiv.sumComm _ _, Equiv.sumComm _ _, Equiv.sumComm _ _, ?_, ?_, ?_⟩, ?_⟩
  · rintro (e | e) <;> rfl
  · rintro (e | e) <;> rfl
  · rintro ⟨e | e, b⟩ <;> rfl
  · refine homotopic_of_forall fun x => ?_
    obtain ⟨(v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩, rfl⟩ := Quot.exists_rep x <;> rfl

/-- The union of graphs in `X` is associative. -/
theorem mk_graphUnion_assoc (f₁ f₂ f₃ : GraphRep X n) :
    (Quot.mk _ (graphUnion (graphUnion f₁ f₂) f₃) : GraphIn X n) =
      Quot.mk _ (graphUnion f₁ (graphUnion f₂ f₃)) := by
  refine Quot.sound ⟨⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _,
    ?_, ?_, ?_⟩, ?_⟩
  · rintro ((e | e) | e) <;> rfl
  · rintro ((e | e) | e) <;> rfl
  · rintro ⟨(e | e) | e, b⟩ <;> rfl
  · refine homotopic_of_forall fun x => ?_
    obtain ⟨((v | v) | v) | ⟨(e | e) | e, t⟩ | ⟨(l | l) | l, t⟩, rfl⟩ := Quot.exists_rep x <;> rfl

/-- The empty graph is a unit for the union. -/
theorem mk_graphUnion_empty (f e : GraphRep X n) [IsEmpty e.graph.V] [IsEmpty e.graph.E]
    [IsEmpty e.graph.L] : (Quot.mk _ (graphUnion f e) : GraphIn X n) = Quot.mk _ f := by
  refine Quot.sound ⟨⟨Equiv.sumEmpty _ _, Equiv.sumEmpty _ _, Equiv.sumEmpty _ _, ?_, ?_, ?_⟩, ?_⟩
  · rintro (e' | e')
    exacts [rfl, isEmptyElim e']
  · rintro (e' | e')
    exacts [rfl, isEmptyElim e']
  · rintro ⟨e' | e', b⟩
    exacts [rfl, isEmptyElim e']
  · refine homotopic_of_forall fun x => ?_
    obtain ⟨(v | v) | ⟨e' | e', t⟩ | ⟨l | l, t⟩, rfl⟩ := Quot.exists_rep x
    exacts [rfl, isEmptyElim v, rfl, isEmptyElim e', rfl, isEmptyElim l]

/-- The graph in `X` that consists of a single loop, run through along the path `p`. -/
def loop {x : X} (p : Path x x) : GraphRep X n :=
  ⟨circle, fun v => v.elim, circleLoopMap p⟩

/-- The union of two loops has no vertices, no edges and two loops. -/
theorem natCard_graphUnion_loop {x : X} (p q : Path x x) :
    IsEmpty (graphUnion (n := n) (loop p) (loop q)).graph.V ∧
      IsEmpty (graphUnion (n := n) (loop p) (loop q)).graph.E ∧
      Nat.card (graphUnion (n := n) (loop p) (loop q)).graph.L = 2 :=
  ⟨inferInstanceAs (IsEmpty (Empty ⊕ Empty)), inferInstanceAs (IsEmpty (Empty ⊕ Empty)),
    (Nat.card_eq_fintype_card (α := Unit ⊕ Unit)).trans rfl⟩

/-- The second loop of the union of two loops is run through along its own path. -/
theorem graphUnion_loop_apply {x : X} (p q : Path x x) (t : I) :
    (graphUnion (n := n) (loop p) (loop q)).map (cellPoint _ (.inr (.inr ())) t) = q t :=
  rfl

end GraphUnionSanity

end Published.Skein
