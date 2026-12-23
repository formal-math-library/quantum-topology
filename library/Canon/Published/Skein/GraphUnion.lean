import Canon.Skein.Graph.Sum

/-!
# Disjoint unions of graphs in a space

A graph in a space `X` is a continuous map from a graph, with `n`-valent sources and sinks for its
vertices, to `X` (`Skein.GraphRep`). The union of two graphs `f₁ : D₁ → X` and `f₂ : D₂ → X` is the
map `D₁ ∪ D₂ → X` from the disjoint union of `D₁` and `D₂` that restricts to `f₁` and to `f₂`. It is
the product of the commutative algebra of graphs in `X`.

## Main definitions

* `Published.Skein.unionMap f₁ f₂`: the map `D₁ ∪ D₂ → X` of two maps of graphs into `X`.
* `Published.Skein.graphUnion f₁ f₂`: the union of two graphs in `X`.
-/

universe u

open unitInterval

namespace Published.Skein

open _root_.Skein _root_.Skein.SikoraGraph

variable {X : Type u} [TopologicalSpace X] {D₁ D₂ : SikoraGraph} {n : ℕ}

/-- The map `D₁ ∪ D₂ → X` given by the maps `f₁ : D₁ → X` and `f₂ : D₂ → X` of two graphs: on the
vertices, edges and loops of `D₁` it is `f₁`, and on those of `D₂` it is `f₂`. -/
def unionMap (f₁ : C(D₁.Realization, X)) (f₂ : C(D₂.Realization, X)) :
    C((D₁.sum D₂).Realization, X) :=
  liftCells
    ⟨Sum.elim (Sum.elim (fun v => f₁ (Quot.mk _ (.inl v))) fun v => f₂ (Quot.mk _ (.inl v)))
      (Sum.elim
        (fun a => Sum.elim (fun e => f₁ (Quot.mk _ (.inr (.inl (e, a.2)))))
          (fun e => f₂ (Quot.mk _ (.inr (.inl (e, a.2))))) a.1)
        fun a => Sum.elim (fun l => f₁ (Quot.mk _ (.inr (.inr (l, a.2)))))
          (fun l => f₂ (Quot.mk _ (.inr (.inr (l, a.2))))) a.1),
      continuous_of_discreteTopology.sumElim
        ((continuous_prod_of_discrete_left.2 fun e => by
            cases e with
            | inl e => exact f₁.continuous.comp (by fun_prop)
            | inr e => exact f₂.continuous.comp (by fun_prop)).sumElim
          (continuous_prod_of_discrete_left.2 fun l => by
            cases l with
            | inl l => exact f₁.continuous.comp (by fun_prop)
            | inr l => exact f₂.continuous.comp (by fun_prop)))⟩
    fun _ _ h => by
      cases h with
      | src e => cases e with
        | inl e => exact congrArg f₁ (Quot.sound (Glue.src e))
        | inr e => exact congrArg f₂ (Quot.sound (Glue.src e))
      | tgt e => cases e with
        | inl e => exact congrArg f₁ (Quot.sound (Glue.tgt e))
        | inr e => exact congrArg f₂ (Quot.sound (Glue.tgt e))
      | loop l => cases l with
        | inl l => exact congrArg f₁ (Quot.sound (Glue.loop l))
        | inr l => exact congrArg f₂ (Quot.sound (Glue.loop l))

/-- In the disjoint union of two graphs whose vertices are `n`-valent sources and sinks, all
vertices are `n`-valent sources and sinks. -/
theorem isGn_sum (h₁ : D₁.IsGn n) (h₂ : D₂.IsGn n) : (D₁.sum D₂).IsGn n := by
  have hl (f : D₁.E → D₁.V) (g : D₂.E → D₂.V) (v : D₁.V) :
      {e | Sum.map f g e = Sum.inl v} = Sum.inl '' {e | f e = v} := by
    ext e
    cases e <;> simp
  have hr (f : D₁.E → D₁.V) (g : D₂.E → D₂.V) (v : D₂.V) :
      {e | Sum.map f g e = Sum.inr v} = Sum.inr '' {e | g e = v} := by
    ext e
    cases e <;> simp
  rintro (v | v)
  · refine (h₁ v).imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩
    · exact (congrArg Set.ncard (hl _ _ v)).trans
        ((Set.ncard_image_of_injective _ Sum.inl_injective).trans h.1)
    · rintro (e | e) he
      · exact h.2 e (Sum.inl_injective he)
      · exact Sum.inr_ne_inl he
    · exact (congrArg Set.ncard (hl _ _ v)).trans
        ((Set.ncard_image_of_injective _ Sum.inl_injective).trans h.1)
    · rintro (e | e) he
      · exact h.2 e (Sum.inl_injective he)
      · exact Sum.inr_ne_inl he
  · refine (h₂ v).imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩
    · exact (congrArg Set.ncard (hr _ _ v)).trans
        ((Set.ncard_image_of_injective _ Sum.inr_injective).trans h.1)
    · rintro (e | e) he
      · exact Sum.inl_ne_inr he
      · exact h.2 e (Sum.inr_injective he)
    · exact (congrArg Set.ncard (hr _ _ v)).trans
        ((Set.ncard_image_of_injective _ Sum.inr_injective).trans h.1)
    · rintro (e | e) he
      · exact Sum.inl_ne_inr he
      · exact h.2 e (Sum.inr_injective he)

/-- The *union* `f₁ ∪ f₂ : D₁ ∪ D₂ → X` of two graphs `f₁ : D₁ → X` and `f₂ : D₂ → X` in `X`: the
disjoint union of the graphs `D₁` and `D₂`, with the map that is `f₁` on `D₁` and `f₂` on `D₂`.

See more: sikora-sln-character-varieties-graphs p.7 -/
def graphUnion (f₁ f₂ : GraphRep X n) : GraphRep X n where
  graph := f₁.graph.sum f₂.graph
  isGn := isGn_sum f₁.isGn f₂.isGn
  map := unionMap f₁.map f₂.map

end Published.Skein
