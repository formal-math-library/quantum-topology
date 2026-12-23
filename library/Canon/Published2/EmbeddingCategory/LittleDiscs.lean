import Canon.Published2.EmbeddingCategory
import Canon.Published2.LittleDiscs

/-!
# Little discs as embeddings of discs

The framed little discs are embedded in each other by rotations, dilations and translations. Their
operad is a part of the operad of all embeddings of discs.

## Main definitions

* `Published2.EmbeddingCategory.ofLittleDiscs`: the inclusion of the little discs in the embeddings
  of discs. -/

noncomputable section

namespace Published2.EmbeddingCategory

open InfinityCat LittleDiscs Metric Topology

universe u

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

/-- Little discs that do not overlap, with frames, are an open embedding of copies of the open unit
disc in itself. -/
private theorem isOpenEmbedding_discs {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {D : K → Operad.LittleDisk E × G}
    (hD : ∀ k l, k ≠ l → (D k).1.Apart (D l).1) :
    IsOpenEmbedding fun x : K × ball (0 : E) 1 =>
      (⟨(D x.1).1.radius • ρ (D x.1).2 x.2 + (D x.1).1.centre,
        discMap_mem_ball (ρ (D x.1).2) (D x.1).1 x.2.2⟩ : ball (0 : E) 1) := by
  have hr (k : K) := (D k).1.radius_pos
  let A (k : K) := ((ρ (D k).2).toHomeomorph.trans (.smulOfNeZero _ (hr k).ne')).trans
    (.addRight (D k).1.centre)
  have hmem (k : K) {v : E} (hv : v ∈ ball 0 1) : A k v ∈ ball (D k).1.centre (D k).1.radius := by
    show (D k).1.radius • ρ (D k).2 v + (D k).1.centre ∈ ball _ _
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (hr k).le]
    exact mul_lt_of_lt_one_right (hr k) (mem_ball_zero_iff.1 hv)
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_prod_of_discrete_left.2 fun k =>
      ((A k).continuous.comp continuous_subtype_val).subtype_mk _
  · rintro ⟨k, v⟩ ⟨l, w⟩ h
    have h : A k v = A l w := congrArg Subtype.val h
    obtain rfl : k = l := by
      by_contra hkl
      exact Set.disjoint_left.1 (hD k l hkl) (hmem k v.2) (h ▸ hmem l w.2)
    rw [Subtype.ext ((A k).injective h)]
  · exact isOpenMap_prod_of_discrete_left.2 fun k =>
      (isOpen_ball.isOpenEmbedding_subtypeVal).isOpenMap_iff.2 <|
        (A k).isOpenMap.comp isOpen_ball.isOpenMap_subtype_val

private theorem isSome_of_map {α β : Type*} {o : Option (α × β)} {a : α}
    (h : o.map Prod.fst = some a) : o.isSome :=
  Option.isSome_map ▸ Option.isSome_of_eq_some h

private theorem eq_some_of_map {α β : Type*} {o : Option (α × β)} {a : α}
    (h : o.map Prod.fst = some a) : o = some (a, (o.get (isSome_of_map h)).2) := by
  obtain ⟨⟨_, b⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- The inclusion of the framed little discs in the embeddings of discs. An operation of the framed
little discs operad consists of a map of pointed sets and, for each of the unit discs that it does
not forget, a dilation, an isometry and a translation that put this disc in a unit disc. Together
they embed the discs that go to one unit disc.

See more: lurie-ha p.932 ; lurie-ha p.933
Convention: in the source the isometries are those of `ℝᵏ` that preserve the orientation, or all of them; here they come from a group `G` that acts by isometries. When `G` is trivial this is the inclusion of the little discs. -/
def ofLittleDiscs (ρ : G →* (E ≃ₗᵢ[ℝ] E)) {m n : FinPtd.{u}}
    (c : Operation E G (Fin m.card) (Fin n.card)) : Hom (ball (0 : E) 1) m n :=
  ⟨fun i => (c.slot i).map Prod.fst, fun j =>
    have h := isOpenEmbedding_discs (K := {i // (c.slot i).map Prod.fst = some j}) ρ
      (D := fun i => ((c.slot i.1).get (isSome_of_map i.2)).2) fun k l hkl =>
        c.apart _ _ j _ _ (fun h => hkl (Subtype.ext h)) (eq_some_of_map k.2) (eq_some_of_map l.2)
    ⟨⟨fun x => (c.embedding ρ (⟨x.1, isSome_of_map x.1.2⟩, x.2)).2, h.continuous⟩, h⟩⟩

end Published2.EmbeddingCategory

end
