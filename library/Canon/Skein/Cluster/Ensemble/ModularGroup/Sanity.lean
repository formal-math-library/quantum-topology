import Canon.Skein.Cluster.Ensemble.ModularGroup

/-!
# Tests for feed cluster transformations

A feed of type `B₂`, the transformation that mutates it in the direction `0` and then exchanges
the two indices, and its word. A transformation of the feed of type `A₂` into itself, a feed that
no transformation reaches, and the link with cluster equivalence of feeds.
-/

noncomputable section

namespace ModularGroupSanity

open ClusterAlgebra ClusterAlgebra.Feed

/-- A feed of type `B₂`. -/
def feed : Feed (Fin 2) := ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩

/-- Mutation in the direction `0`, followed by the exchange of the two indices. -/
def mutateSwap :
    feed.ClusterTransformation ((feed.mutate 0).relabel (Equiv.swap 0 1)) :=
  (Quiver.Path.nil (V := FeedQuiver (Fin 2))).cons (ClusterStep.mutate feed 0) |>.cons
    (ClusterStep.relabel (feed.mutate 0) (Equiv.swap 0 1))

/-- The word lists the steps in the order of application: first `μ₀`, then the exchange. -/
theorem word_mutateSwap :
    ClusterTransformation.word mutateSwap = [Sum.inl 0, Sum.inr (Equiv.swap 0 1)] :=
  rfl

/-- The empty transformation has the empty word. -/
theorem word_nil {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    ClusterTransformation.word (Quiver.Path.nil : i.ClusterTransformation i) = [] :=
  rfl

/-- The word of a composite is the word of the first transformation followed by the word of the
second. -/
theorem word_comp {I : Type} [Fintype I] [DecidableEq I] {i j : Feed I}
    (p : i.ClusterTransformation j) :
    ∀ {l : Feed I} (q : j.ClusterTransformation l),
      ClusterTransformation.word (Quiver.Path.comp p q) =
        ClusterTransformation.word p ++ ClusterTransformation.word q
  | _, .nil => (List.append_nil _).symm
  | _, .cons q e => by
    show ClusterTransformation.word (Quiver.Path.comp p q) ++ [_] = _
    rw [word_comp p q, List.append_assoc]
    rfl

/-- A mutation step is not a relabelling step: their labels differ. -/
theorem label_mutate_ne_relabel (i : Feed (Fin 2)) (k : Fin 2) (σ : Equiv.Perm (Fin 2)) :
    (ClusterStep.mutate i k).label ≠ (ClusterStep.relabel i σ).label :=
  Sum.inl_ne_inr

/-- A feed of type `A₂`. -/
def feedATwo : Feed (Fin 2) := ⟨!![0, 1; -1, 0], ![1, 1], by decide, by decide⟩

/-- The one-step transformation `μ_k : i → μ_k(i)` exists, with word `[k]`. -/
theorem exists_word_mutate (i : Feed (Fin 2)) (k : Fin 2) :
    ∃ c : i.ClusterTransformation (i.mutate k), ClusterTransformation.word c = [Sum.inl k] :=
  ⟨(Quiver.Path.nil (V := FeedQuiver (Fin 2))).cons (ClusterStep.mutate i k), rfl⟩

/-- The relabelling along `σ` ends at `σ · i`, with word `[σ]`. -/
theorem exists_word_relabel (i : Feed (Fin 3)) (σ : Equiv.Perm (Fin 3)) :
    ∃ c : i.ClusterTransformation (i.relabel σ), ClusterTransformation.word c = [Sum.inr σ] :=
  ⟨(Quiver.Path.nil (V := FeedQuiver (Fin 3))).cons (ClusterStep.relabel i σ), rfl⟩

/-- A mutation of a feed of type `A₂` followed by the exchange of the indices comes back to it. -/
theorem exists_loop_feedATwo :
    ∃ c : feedATwo.ClusterTransformation feedATwo,
      ClusterTransformation.word c = [Sum.inl 0, Sum.inr (Equiv.swap 0 1)] := by
  have h : (feedATwo.mutate 0).relabel (Equiv.swap 0 1) = feedATwo := by
    ext a b <;> revert a <;> decide +revert
  have key : ∃ c : feedATwo.ClusterTransformation ((feedATwo.mutate 0).relabel (Equiv.swap 0 1)),
      ClusterTransformation.word c = [Sum.inl 0, Sum.inr (Equiv.swap 0 1)] :=
    ⟨(Quiver.Path.nil (V := FeedQuiver (Fin 2))).cons (ClusterStep.mutate feedATwo 0) |>.cons
      (ClusterStep.relabel (feedATwo.mutate 0) (Equiv.swap 0 1)), rfl⟩
  rwa [h] at key

/-- Two feeds are cluster equivalent exactly when a feed cluster transformation joins them. -/
theorem nonempty_clusterTransformation_iff {I : Type} [Fintype I] [DecidableEq I] (i j : Feed I) :
    Nonempty (i.ClusterTransformation j) ↔ i.ClusterEquivalent j := by
  constructor
  · rintro ⟨c⟩
    induction c with
    | nil => exact Relation.ReflTransGen.refl
    | cons c e ih =>
      refine ih.tail ?_
      cases e with
      | mutate k => exact Or.inl ⟨k, rfl⟩
      | relabel σ => exact Or.inr ⟨σ, rfl⟩
  · intro h
    induction h with
    | refl => exact ⟨Quiver.Path.nil⟩
    | tail _ h ih =>
      obtain ⟨c⟩ := ih
      rcases h with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · exact ⟨c.cons (ClusterStep.mutate _ k)⟩
      · exact ⟨c.cons (ClusterStep.relabel _ σ)⟩

/-- Non-example: no transformation leads from the feed of type `B₂` to the feed of type `A₂`,
since every step keeps the values of the multipliers. -/
theorem isEmpty_feed_feedATwo : IsEmpty (feed.ClusterTransformation feedATwo) := by
  refine ⟨fun c => ?_⟩
  suffices h : ∀ {j : Feed (Fin 2)}, feed.ClusterTransformation j → ∃ a, j.d a = 2 by
    obtain ⟨a, ha⟩ := h c
    fin_cases a <;> simp [feedATwo] at ha
  intro j p
  induction p with
  | nil => exact ⟨1, rfl⟩
  | cons p e ih =>
    obtain ⟨a, ha⟩ := ih
    cases e with
    | mutate k => exact ⟨a, ha⟩
    | relabel σ => exact ⟨σ a, by simpa [Feed.relabel] using ha⟩

end ModularGroupSanity

end
