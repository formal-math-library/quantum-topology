import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Canon.Topology.Knot.FiniteType.JacobiDiagram.OpenIsomorphism
import Canon.Lemmas.JacobiDiagram.OfGraph
import Canon.Topology.Knot.FiniteType.JacobiAutomorphism

open JacobiDiagram

namespace JacobiDiagram.OpenSanity

/-- The class of an open diagram in `𝓑` over `ℚ`. -/
noncomputable abbrev mkB (D : JacobiDiagram (.twist 0) Unit) :
    RingQuot (JacobiDiagram.AlgRel ℚ Unit) :=
  RingQuot.mkAlgHom ℚ (JacobiDiagram.AlgRel ℚ Unit) (FreeAlgebra.ι ℚ D)

/-- The class of a chord diagram in `A` over `ℚ`. -/
noncomputable abbrev mkA (D : LinearChordDiagram) : ChordDiagramAlgebra ℚ :=
  RingQuot.mkAlgHom ℚ (LinearChordDiagram.circleRel ℚ) (MonoidAlgebra.of ℚ LinearChordDiagram D)


/-- What is reachable from a half-edge of a diagram lies in the diagram. -/
theorem reach_subset {D : JacobiDiagram (.twist 0) Unit} {e₀ b : HalfEdge (.twist 0) Unit}
    (h₀ : e₀ ∈ D.ends) (h : Relation.ReflTransGen D.Adj e₀ b) : b ∈ D.ends := by
  induction h with
  | refl => exact h₀
  | tail _ hab ih =>
    rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
    · by_contra hn
      exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) ih
    · exact D.inner_mem v k k' ih

/-- A diagram all of whose half-edges are linked to `e₀` has the one component of `e₀`. -/
theorem components_eq {D : JacobiDiagram (.twist 0) Unit} {e₀ : HalfEdge (.twist 0) Unit}
    (h₀ : e₀ ∈ D.ends) (hc : ∀ e ∈ D.ends,
      Relation.ReflTransGen D.Adj e e₀ ∧ Relation.ReflTransGen D.Adj e₀ e) :
    D.components = {{b | Relation.ReflTransGen D.Adj e₀ b}} := by
  ext S
  simp only [components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact Set.ext fun b => ⟨fun hb => (hc e he).2.trans hb, fun hb => (hc e he).1.trans hb⟩
  · rintro rfl; exact ⟨e₀, h₀, rfl⟩

/-- The strut has degree `1` and two legs. -/
theorem strut_degree_legs : strut.degree = 1 ∧ strut.legs.card = 2 := by decide

/-- The strut is not strutless. -/
theorem strut_not_isStrutless : ¬ strut.IsStrutless := fun h =>
  absurd (h (.leg () 0) (by decide) rfl) (by decide)

/-- The strut is boundary connected (an open diagram). -/
theorem strut_isBoundaryConnected : strut.IsBoundaryConnected := fun e he =>
  ⟨e, by simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
         rcases he with rfl | rfl <;> rfl, .refl⟩

/-- Both half-edges of the strut are linked to the leg `0`. -/
theorem strut_reach : ∀ e ∈ strut.ends, Relation.ReflTransGen strut.Adj e (.leg () 0) ∧
    Relation.ReflTransGen strut.Adj (.leg () 0) e := by
  intro e he
  simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (Or.inl rfl), .single (Or.inl rfl)⟩

/-- The wheel `w₃` has degree `3` and three legs. -/
theorem wheel_three_degree_legs : (wheel 3).degree = 3 ∧ (wheel 3).legs.card = 3 := by decide

/-- The wheel `w₀` is the empty diagram (the degenerate case).
Catalogue: qt-def-wheel-jacobi-diagram. -/
theorem wheel_zero_ends : (wheel 0).ends = ∅ := by decide

/-- Gluing the legs of the wheel `wₙ` to a Wilson loop and deleting the loop again gives back the
wheel `wₙ`.
Catalogue: qt-def-wheel-jacobi-diagram. -/
theorem internalGraph_rename_wheel (n : ℕ) :
    internalGraph ((wheel n).rename loopLegEquiv.symm fun _ _ => rfl) = wheel n := by
  ext1
  · show ((wheel n).ends.map loopLegEquiv.symm.toEmbedding).map loopLegEquiv.toEmbedding = _
    rw [Finset.map_map]
    ext e
    simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply, exists_eq_right]
  · funext x
    show loopLegEquiv (loopLegEquiv.symm ((wheel n).pair (loopLegEquiv.symm.symm
      (loopLegEquiv.symm x)))) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Every half-edge of the lollipop `w₁` is linked to slot `0` of its vertex. -/
theorem wheel_one_reach : ∀ e ∈ (wheel 1).ends, Relation.ReflTransGen (wheel 1).Adj e
    (.inner 0 0) ∧ Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) e := by
  intro e he
  have he' : e ∈ (Finset.range 1).biUnion fun v => ({.inner v 0, .inner v 1, .inner v 2,
      .leg () v} : Finset (HalfEdge (.twist 0) Unit)) := he
  obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.1 he'
  obtain rfl : v = 0 := by simpa using hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (Or.inr ⟨0, 1, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 1, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inr ⟨0, 2, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 2, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inl (by simp [wheel])), .single (Or.inl (by simp [wheel]))⟩

/-- The lollipop `w₁` is connected. -/
theorem wheel_one_components :
    (wheel 1).components = {{b | Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) b}} :=
  components_eq (by decide) wheel_one_reach

/-- The lollipop `w₁` is boundary connected. -/
theorem wheel_one_isBoundaryConnected : (wheel 1).IsBoundaryConnected := fun e he =>
  ⟨.leg () 0, rfl, (wheel_one_reach e he).1.trans (.single (Or.inl (by simp [wheel])))⟩

/-- A relabelling moves the half-edges in use to those in use. -/
theorem mem_ends_of_isRelabel {L : Type*} {σ : Equiv.Perm (HalfEdge (.twist 0) L)}
    {D D' : JacobiDiagram (.twist 0) L} (h : IsRelabel σ D D') (e : HalfEdge (.twist 0) L) :
    σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- The graph isomorphism given on the half-edges in use by a relabelling `σ` which moves the
vertices by `π`. -/
def ofRelabel {L : Type*} {D D' : JacobiDiagram (.twist 0) L}
    (σ : Equiv.Perm (HalfEdge (.twist 0) L)) (π : Equiv.Perm ℕ) (hσ : IsRelabel σ D D')
    (hin : ∀ v k, ∃ k', σ (.inner v k) = .inner (π v) k')
    (hleg : ∀ y n, ∃ m, σ (.leg y n) = .leg y m) : GraphIso D D' where
  toEquiv := σ.subtypeEquiv fun e => (mem_ends_of_isRelabel hσ e).symm
  vertexEquiv := π.subtypeEquiv fun v => by
    obtain ⟨k', hk⟩ := hin v 0
    refine (mem_ends_of_isRelabel hσ (.inner v 0)).symm.trans ?_
    rw [hk]
    exact ⟨D'.inner_mem _ _ _, D'.inner_mem _ _ _⟩
  map_pair e e' h := by
    show D'.pair (σ e) = σ e'
    rw [hσ, h]
  map_inner v k := hin v k
  map_leg e y n h := by
    show ∃ m, σ e = .leg y m
    rw [h]
    exact hleg y n

/-- A graph isomorphism is no more than its bijection of half-edges. -/
theorem graphIso_ext {L : Type*} {D D' : JacobiDiagram (.twist 0) L} (f g : GraphIso D D')
    (h : f.toEquiv = g.toEquiv) : f = g := by
  have hv : f.vertexEquiv = g.vertexEquiv := Equiv.ext fun v => Subtype.ext (by
    obtain ⟨a, ha⟩ := f.map_inner v 0
    obtain ⟨b, hb⟩ := g.map_inner v 0
    rw [h, hb] at ha
    exact (HalfEdge.inner.inj ha).1.symm)
  cases f; cases g; cases h; cases hv; rfl

/-- The isomorphisms of open diagrams are the graph isomorphisms that keep every cyclic order. -/
theorem nonempty_openIsomorphism_iff {L : Type*} {D D' : JacobiDiagram (.twist 0) L} :
    Nonempty (OpenIsomorphism D D') ↔ ∃ f : GraphIso D D', ∀ v, f.KeepsOrder v := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f.toEquiv, f.vertexEquiv, f.map_pair, fun v k => ?_, f.map_leg⟩, fun v => ?_⟩
    · obtain ⟨r, hr⟩ := f.map_inner v
      exact ⟨k + r, hr k _ rfl⟩
    · obtain ⟨r, hr⟩ := f.map_inner v
      exact ⟨r, fun k => hr k _ rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toEquiv, f.vertexEquiv, f.map_pair, fun v => ?_, f.map_leg⟩⟩
    obtain ⟨r, hr⟩ := hf v
    refine ⟨r, fun k e he => ?_⟩
    rw [← hr k]
    exact congrArg (fun x => (f.toEquiv x : HalfEdge (.twist 0) L)) (Subtype.ext he)

/-- The identity graph automorphism. -/
def idIso (D : JacobiDiagram (.twist 0) Unit) : GraphIso D D :=
  ofRelabel 1 1 (fun _ => rfl) (fun _ k => ⟨k, rfl⟩) fun _ n => ⟨n, rfl⟩

/-- The graph automorphism of the lollipop that exchanges the two ends of its loop. -/
def swapIso : GraphIso (wheel 1) (wheel 1) :=
  ofRelabel (Equiv.swap (.inner 0 1) (.inner 0 2)) 1
    (by
      rintro (⟨_ | v, k⟩ | ⟨⟨⟩, _ | m⟩ | ⟨j, t⟩)
      · fin_cases k <;> simp [wheel, Equiv.swap_apply_def]
      · simp [wheel, Equiv.swap_apply_def]
      · simp [wheel, Equiv.swap_apply_def]
      · simp [wheel, Equiv.swap_apply_def]
      · exact j.elim Fin.elim0 Fin.elim0)
    (by rintro (_ | v) k <;> fin_cases k <;> simp [Equiv.swap_apply_def])
    fun _ n => ⟨n, by simp [Equiv.swap_apply_def]⟩

/-- The graph automorphism of the tripod that exchanges two legs. -/
def tripodSwap : GraphIso (tripod fun _ : Fin 3 => ()) (tripod fun _ => ()) :=
  ofRelabel (Equiv.swap (.inner 0 1) (.inner 0 2) * Equiv.swap (.leg () 1) (.leg () 2)) 1
    (by
      rintro (⟨_ | v, k⟩ | ⟨⟨⟩, _ | _ | _ | n⟩ | ⟨j, t⟩)
      · fin_cases k <;> simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def, show ¬ n + 1 + 1 + 1 < 3 by omega]
      · exact j.elim Fin.elim0 Fin.elim0)
    (by rintro (_ | v) k <;> fin_cases k <;> simp [Equiv.swap_apply_def])
    (by
      rintro ⟨⟩ (_ | _ | _ | n)
      · exact ⟨0, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨2, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨1, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨n + 3, by simp [Equiv.swap_apply_def]⟩)

/-- The rotation of the tripod, which carries every slot and every leg one on. -/
def tripodRotate : GraphIso (tripod fun _ : Fin 3 => ()) (tripod fun _ => ()) :=
  ofRelabel (Equiv.swap (.inner 0 0) (.inner 0 1) * Equiv.swap (.inner 0 1) (.inner 0 2) *
    (Equiv.swap (.leg () 0) (.leg () 1) * Equiv.swap (.leg () 1) (.leg () 2))) 1
    (by
      rintro (⟨_ | v, k⟩ | ⟨⟨⟩, _ | _ | _ | n⟩ | ⟨j, t⟩)
      · fin_cases k <;> simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def]
      · simp [tripod, Equiv.swap_apply_def, show ¬ n + 1 + 1 + 1 < 3 by omega]
      · exact j.elim Fin.elim0 Fin.elim0)
    (by rintro (_ | v) k <;> fin_cases k <;> simp [Equiv.swap_apply_def])
    (by
      rintro ⟨⟩ (_ | _ | _ | n)
      · exact ⟨1, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨2, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨0, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨n + 3, by simp [Equiv.swap_apply_def]⟩)

/-- The reflection of the two-spoked wheel, which fixes both legs and reverses both vertices. -/
def wheelTwoFlip : GraphIso (wheel 2) (wheel 2) :=
  ofRelabel (Equiv.swap (.inner 0 1) (.inner 0 2) * Equiv.swap (.inner 1 1) (.inner 1 2)) 1
    (by
      rintro (⟨_ | _ | v, k⟩ | ⟨⟨⟩, _ | _ | m⟩ | ⟨j, t⟩)
      all_goals try exact j.elim Fin.elim0 Fin.elim0
      all_goals try fin_cases k
      all_goals simp [wheel, Equiv.swap_apply_def])
    (by rintro (_ | _ | v) k <;> fin_cases k <;> simp [Equiv.swap_apply_def])
    fun _ n => ⟨n, by simp [Equiv.swap_apply_def]⟩

/-- The trivalent vertices of the lollipop and the tripod are all `0`; those of the two-spoked
wheel are `0` and `1`. -/
theorem vertex_cases : (∀ v : {v : ℕ // HalfEdge.inner v 0 ∈ (wheel 1).ends}, v.1 = 0) ∧
    (∀ v : {v : ℕ // HalfEdge.inner v 0 ∈ (tripod fun _ : Fin 3 => ()).ends}, v.1 = 0) ∧
      ∀ v : {v : ℕ // HalfEdge.inner v 0 ∈ (wheel 2).ends}, v.1 < 2 :=
  ⟨fun v => by simpa [wheel] using v.2, fun v => by simpa [tripod] using v.2,
    fun v => by simpa [wheel] using v.2⟩

/-- The two swaps reverse the cyclic order at their vertex, the rotation of the tripod keeps it,
and the reflection of the two-spoked wheel reverses it at both vertices. -/
theorem keepsOrder_values : (∀ v, ¬ swapIso.KeepsOrder v) ∧ (∀ v, ¬ tripodSwap.KeepsOrder v) ∧
    (∀ v, tripodRotate.KeepsOrder v) ∧ ∀ v, ¬ wheelTwoFlip.KeepsOrder v := by
  refine ⟨fun ⟨v, h⟩ => ?_, fun ⟨v, h⟩ => ?_, fun ⟨v, h⟩ => ?_, fun ⟨v, h⟩ => ?_⟩
  · obtain rfl : v = 0 := vertex_cases.1 ⟨v, h⟩
    revert h; unfold GraphIso.KeepsOrder; decide
  · obtain rfl : v = 0 := vertex_cases.2.1 ⟨v, h⟩
    revert h; unfold GraphIso.KeepsOrder; decide
  · obtain rfl : v = 0 := vertex_cases.2.1 ⟨v, h⟩
    revert h; unfold GraphIso.KeepsOrder; decide
  · have hv : v < 2 := vertex_cases.2.2 ⟨v, h⟩
    revert h; unfold GraphIso.KeepsOrder; interval_cases v <;> decide

/-- Some automorphism of the tripod keeps the cyclic order and moves the first slot to the second:
keeping the order is not fixing the slots. -/
theorem exists_keepsOrder_moves_slot :
    ∃ f : GraphIso (tripod fun _ : Fin 3 => ()) (tripod fun _ => ()), (∀ v, f.KeepsOrder v) ∧
      ∀ h : HalfEdge.inner 0 0 ∈ (tripod fun _ : Fin 3 => ()).ends,
        (f.toEquiv ⟨_, h⟩ : HalfEdge (.twist 0) Unit) = .inner 0 1 :=
  ⟨tripodRotate, keepsOrder_values.2.2.1, by decide⟩

/-- There is a graph automorphism of the tripod of `B` that underlies no isomorphism of open
diagrams. -/
theorem exists_graphIso_not_openIsomorphism :
    ∃ f : GraphIso (tripod fun _ : Fin 3 => ()) (tripod fun _ => ()),
      ∀ o : OpenIsomorphism (tripod fun _ : Fin 3 => ()) (tripod fun _ => ()),
        o.toEquiv ≠ f.toEquiv := by
  refine ⟨tripodSwap, fun o ho => keepsOrder_values.2.1 ⟨0, by decide⟩ ?_⟩
  obtain ⟨r, hr⟩ := o.map_inner ⟨0, by decide⟩
  refine ⟨r, fun k => ?_⟩
  have h := hr k ⟨.inner 0 k, (tripod fun _ : Fin 3 => ()).inner_mem 0 0 k (by decide)⟩ rfl
  rw [ho] at h
  rw [h, vertex_cases.2.1 (o.vertexEquiv _)]
  rfl

/-- A graph automorphism of the tripod with three distinct labels fixes each slot of its vertex,
since labels and edges are kept. -/
theorem tripodFin_apply (f : GraphIso (tripod (id : Fin 3 → Fin 3)) (tripod id)) (k : Fin 3)
    (hk : HalfEdge.inner 0 k ∈ (tripod (id : Fin 3 → Fin 3)).ends) :
    (f.toEquiv ⟨.inner 0 k, hk⟩ : HalfEdge (.twist 0) (Fin 3)) = .inner 0 k := by
  have hl : HalfEdge.leg k (k : ℕ) ∈ (tripod (id : Fin 3 → Fin 3)).ends := by
    fin_cases k <;> simp [tripod]
  obtain ⟨m, hm⟩ := f.map_leg ⟨_, hl⟩ k k rfl
  have hmem : HalfEdge.leg k m ∈ (tripod (id : Fin 3 → Fin 3)).ends :=
    hm ▸ (f.toEquiv ⟨_, hl⟩).2
  have hmk : m = k := by
    fin_cases k <;> simpa [tripod] using hmem
  rw [← f.map_pair ⟨_, hl⟩ ⟨_, hk⟩ (by simp [tripod]), hm, hmk]
  simp [tripod]

/-- The lollipop and the tripod have the single internal vertex `0`. -/
theorem internalVertices_wheel_one_tripod : (wheel 1).internalVertices = {0} ∧
    (tripod fun _ : Fin 3 => ()).internalVertices = {0} := by
  constructor <;> ext v <;> simp [internalVertices, wheel, tripod]

/-- The loop exchange of the lollipop is an anti-automorphism. -/
theorem isAntiAutomorphism_swapIso : swapIso.IsAntiAutomorphism := by
  have h : {v | ¬ swapIso.KeepsOrder v} = {⟨0, by decide⟩} := by
    ext v
    exact ⟨fun _ => Subtype.ext (vertex_cases.1 v), fun _ => keepsOrder_values.1 v⟩
  rw [GraphIso.IsAntiAutomorphism, h, Set.ncard_singleton]
  exact odd_one

/-- The exchange of two legs of the tripod is an anti-automorphism. -/
theorem isAntiAutomorphism_tripodSwap : tripodSwap.IsAntiAutomorphism := by
  have h : {v | ¬ tripodSwap.KeepsOrder v} = {⟨0, by decide⟩} := by
    ext v
    exact ⟨fun _ => Subtype.ext (vertex_cases.2.1 v), fun _ => keepsOrder_values.2.1 v⟩
  rw [GraphIso.IsAntiAutomorphism, h, Set.ncard_singleton]
  exact odd_one

/-- An automorphism that keeps every cyclic order is no anti-automorphism. -/
theorem not_isAntiAutomorphism_of_keepsOrder {D : JacobiDiagram (.twist 0) Unit}
    (f : GraphIso D D) (hf : ∀ v, f.KeepsOrder v) : ¬ f.IsAntiAutomorphism := by
  have h : {v | ¬ f.KeepsOrder v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => hv (hf v)
  rw [GraphIso.IsAntiAutomorphism, h, Set.ncard_empty]
  exact Nat.not_odd_zero

/-- The rotation of the tripod, though it moves every slot, is no anti-automorphism. -/
theorem not_isAntiAutomorphism_tripodRotate : ¬ tripodRotate.IsAntiAutomorphism :=
  not_isAntiAutomorphism_of_keepsOrder _ keepsOrder_values.2.2.1

/-- The identity is no anti-automorphism. -/
theorem not_isAntiAutomorphism_idIso (D : JacobiDiagram (.twist 0) Unit) :
    ¬ (idIso D).IsAntiAutomorphism :=
  not_isAntiAutomorphism_of_keepsOrder _ fun _ => ⟨0, fun k => by rw [add_zero]; rfl⟩

/-- The reflection of the two-spoked wheel reverses two vertices, so is no anti-automorphism. -/
theorem not_isAntiAutomorphism_wheelTwoFlip : ¬ wheelTwoFlip.IsAntiAutomorphism := by
  have h : {v | ¬ wheelTwoFlip.KeepsOrder v} = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨v, hv⟩
    refine ⟨fun _ => ?_, fun _ => keepsOrder_values.2.2.2 _⟩
    have : v < 2 := vertex_cases.2.2 ⟨v, hv⟩
    interval_cases v
    exacts [Or.inl rfl, Or.inr rfl]
  rw [GraphIso.IsAntiAutomorphism, h, Set.ncard_pair (by simp)]
  decide

/-- Some automorphism of the two-spoked wheel reverses both vertices and is no anti-automorphism:
reversing some vertex is not enough. -/
theorem exists_reversing_not_isAntiAutomorphism : ∃ f : GraphIso (wheel 2) (wheel 2),
    (∀ v, ¬ f.KeepsOrder v) ∧ ¬ f.IsAntiAutomorphism :=
  ⟨wheelTwoFlip, keepsOrder_values.2.2.2, not_isAntiAutomorphism_wheelTwoFlip⟩

open Classical in
/-- The renaming that exchanges the slots `1` and `2` at the vertices in `S`. -/
noncomputable def flipPerm (S : Set ℕ) : Equiv.Perm (HalfEdge (.twist 0) Unit) :=
  Function.Involutive.toPerm
    (fun e => match e with
      | .inner v k => .inner v (if v ∈ S then Equiv.swap 1 2 k else k)
      | e => e)
    (by rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp <;> split_ifs <;> simp)

open Classical in
theorem flipPerm_inner (S : Set ℕ) (v : ℕ) (k : Fin 3) :
    flipPerm S (.inner v k) = .inner v (if v ∈ S then Equiv.swap 1 2 k else k) := rfl

theorem flipPerm_mem (S : Set ℕ) (D : JacobiDiagram (.twist 0) Unit) :
    ∀ e ∈ D.ends, flipPerm S e ∈ D.ends := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) he
  · exact D.inner_mem v k _ he
  · exact he
  · exact he

/-- `D` with the cyclic order reversed at the vertices in `S`. -/
noncomputable def flipped (S : Set ℕ) (D : JacobiDiagram (.twist 0) Unit) :
    JacobiDiagram (.twist 0) Unit :=
  JacobiDiagram.relabelOn (flipPerm S) D (flipPerm_mem S D) (flipPerm_mem S D)

open Classical in
/-- Reversing the cyclic order at `n` vertices multiplies the class in `B` by `(-1)ⁿ`. -/
theorem ofDiagram_flipped (R : Type*) [CommRing R] (D : JacobiDiagram (.twist 0) Unit)
    (S : Finset ℕ) (hS : ↑S ⊆ D.internalVertices) :
    JacobiAlgebra.ofDiagram R (flipped ↑S D) =
      (-1 : R) ^ S.card • JacobiAlgebra.ofDiagram R D := by
  induction S using Finset.induction with
  | empty =>
    have : flipped (∅ : Set ℕ) D = D := by
      ext1
      · rfl
      · funext x
        have h : ∀ y, flipPerm (∅ : Set ℕ) y = y := by
          rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
          · simp [flipPerm_inner]
          · rfl
          · rfl
        show flipPerm ∅ (D.pair ((flipPerm ∅).symm x)) = D.pair x
        rw [h, Equiv.symm_apply_eq (flipPerm ∅) |>.2 (h x).symm]
    rw [Finset.coe_empty, this, Finset.card_empty, pow_zero, one_smul]
  | insert a S ha ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hS
    have hsw : ∀ y, flipPerm (insert a ↑S) y =
        Equiv.swap (HalfEdge.inner a 1) (.inner a 2) (flipPerm ↑S y) := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · rw [flipPerm_inner, flipPerm_inner]
        by_cases hv : v = a
        · subst hv; fin_cases k <;> simp [ha, Equiv.swap_apply_def]
        · simp [hv, Equiv.swap_apply_def]
      · simp [flipPerm, Equiv.swap_apply_def]
      · simp [flipPerm, Equiv.swap_apply_def]
    have hrel : IsRelabel (Equiv.swap (HalfEdge.inner a 1) (.inner a 2)) (flipped ↑S D)
        (flipped (insert a ↑S) D) := by
      intro e
      show flipPerm _ (D.pair ((flipPerm _).symm (Equiv.swap _ _ e))) =
        Equiv.swap _ _ (flipPerm _ (D.pair ((flipPerm _).symm e)))
      have he : (flipPerm (insert a ↑S)).symm (Equiv.swap (HalfEdge.inner a 1) (.inner a 2) e) =
          (flipPerm ↑S).symm e := by
        rw [Equiv.symm_apply_eq, hsw, Equiv.apply_symm_apply]
      rw [he, hsw]
    rw [Finset.coe_insert,
      JacobiAlgebra.ofDiagram_neg_of_isAS (R := R)
        (show IsAS (flipped ↑S D) (flipped (insert a ↑S) D) from
          ⟨a, hS.1, by convert hrel using 4⟩), ih hS.2,
      Finset.card_insert_of_notMem ha, pow_succ, mul_neg_one, neg_smul]

open Classical in
/-- The lemma of the source: `b = -b` in `B` for a diagram `b` with an anti-automorphism. -/
theorem ofDiagram_eq_neg_of_isAntiAutomorphism (R : Type*) [CommRing R]
    {D : JacobiDiagram (.twist 0) Unit} (f : GraphIso D D) (hf : f.IsAntiAutomorphism) :
    JacobiAlgebra.ofDiagram R D = -JacobiAlgebra.ofDiagram R D := by
  let V := {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}
  have hfin : Finite V := Finite.of_injective
    (fun v : V => (⟨.inner v 0, v.2⟩ : D.ends))
    fun a b h => Subtype.ext (HalfEdge.inner.inj (congrArg Subtype.val h)).1
  let A : Set ℕ := Subtype.val '' {v | ¬ f.KeepsOrder v}
  have hAfin : A.Finite := (Set.toFinite _).image _
  have hsame : flipped A D = flipped ↑hAfin.toFinset D := by
    have hy : ∀ y ∈ D.ends, flipPerm A y = flipPerm ↑hAfin.toFinset y := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) he
      · rw [flipPerm_inner, flipPerm_inner, Set.Finite.coe_toFinset]
      · rfl
      · rfl
    ext1
    · rfl
    · funext x
      show flipPerm A (D.pair (flipPerm A x)) =
        flipPerm _ (D.pair (flipPerm _ x))
      by_cases hx : x ∈ D.ends
      · rw [hy x hx]
        refine hy _ ?_
        have hm := flipPerm_mem (↑hAfin.toFinset) D x hx
        by_contra hn
        exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) hm
      · have hfix : ∀ T : Set ℕ, flipPerm T (D.pair (flipPerm T x)) = x := fun T => by
          have hn : flipPerm T x ∉ D.ends := fun h => hx <| by
            have := flipPerm_mem T D _ h
            rwa [show flipPerm T (flipPerm T x) = x from (flipPerm T).symm_apply_apply x] at this
          rw [(D.pair_eq_self _).2 hn]
          exact (flipPerm T).symm_apply_apply x
        rw [hfix, hfix]
  let σ : Equiv.Perm (HalfEdge (.twist 0) Unit) := Equiv.Perm.ofSubtype f.toEquiv
  let π : Equiv.Perm ℕ := Equiv.Perm.ofSubtype f.vertexEquiv
  have hin : ∀ e : D.ends, σ e = f.toEquiv e := fun e => Equiv.Perm.ofSubtype_apply_coe _ _
  have hout : ∀ e, e ∉ D.ends → σ e = e := fun e he =>
    Equiv.Perm.ofSubtype_apply_of_not_mem _ he
  have hrel : IsRelabel σ D D := by
    intro e
    by_cases he : e ∈ D.ends
    · have hp : D.pair e ∈ D.ends := by
        by_contra hp
        have h1 := (D.pair_eq_self (D.pair e)).2 hp
        rw [D.pair_pair] at h1
        exact (D.pair_eq_self e).1 h1.symm he
      rw [hin ⟨e, he⟩, hin ⟨_, hp⟩]
      exact f.map_pair ⟨e, he⟩ ⟨_, hp⟩ rfl
    · rw [hout e he, (D.pair_eq_self e).2 he, hout e he]
  have hiso : IsIso (flipped A D) D := by
    refine ⟨σ * flipPerm A, fun e => ?_, fun v => ?_, fun y n => ?_,
      fun _ t => t, fun j => j.elim Fin.elim0 Fin.elim0, fun a => a.elim0,
      fun j => j.elim Fin.elim0 Fin.elim0⟩
    · show D.pair (σ (flipPerm A e)) = σ (flipPerm A (flipPerm A (D.pair _)))
      rw [show flipPerm A (flipPerm A (D.pair ((flipPerm A).symm e))) = _ from
        (flipPerm A).symm_apply_apply _, hrel]
      rfl
    · by_cases hv : HalfEdge.inner v 0 ∈ D.ends
      · have hσ : ∀ k, ∃ k', σ (.inner v k) = .inner (f.vertexEquiv ⟨v, hv⟩) k' := fun k => by
          obtain ⟨k', hk⟩ := f.map_inner ⟨v, hv⟩ k
          exact ⟨k', (hin ⟨_, D.inner_mem v 0 k hv⟩).trans hk⟩
        choose s hs using hσ
        have hinj : Function.Injective s := fun a b h => by
          have := σ.injective ((hs a).trans ((congrArg _ h).trans (hs b).symm))
          exact (HalfEdge.inner.inj this).2
        have hdec : ∀ t : Fin 3 → Fin 3, Function.Injective t → (∃ r, ∀ k, t k = k + r) ∨
            ∃ r, ∀ k, t (Equiv.swap 1 2 k) = k + r := by decide
        have hkeep : f.KeepsOrder ⟨v, hv⟩ ↔ ∃ r, ∀ k, s k = k + r := by
          refine ⟨fun ⟨r, hr⟩ => ⟨r, fun k => ?_⟩, fun ⟨r, hr⟩ => ⟨r, fun k => ?_⟩⟩
          · exact (HalfEdge.inner.inj ((hs k).symm.trans
              ((hin ⟨_, D.inner_mem v 0 k hv⟩).trans (hr k)))).2
          · rw [← hr k, ← hs k]
            exact (hin ⟨_, D.inner_mem v 0 k hv⟩).symm
        have hmem : v ∈ A ↔ ¬ f.KeepsOrder ⟨v, hv⟩ := by simp [A, hv]
        by_cases hk : f.KeepsOrder ⟨v, hv⟩
        · obtain ⟨r, hr⟩ := hkeep.1 hk
          exact ⟨_, r, fun k => by
            rw [Equiv.Perm.mul_apply, flipPerm_inner, if_neg (by simp [hmem, hk]), hs, hr]⟩
        · obtain ⟨r, hr⟩ := (hdec s hinj).resolve_left (hk ∘ hkeep.2)
          exact ⟨_, r, fun k => by
            rw [Equiv.Perm.mul_apply, flipPerm_inner, if_pos (hmem.2 hk), hs, hr]⟩
      · have hA : v ∉ A := fun ⟨w, _, hw⟩ => hv (hw ▸ w.2)
        exact ⟨v, 0, fun k => by
          rw [Equiv.Perm.mul_apply, flipPerm_inner, if_neg hA, add_zero,
            hout _ fun h => hv (D.inner_mem v k 0 h)]⟩
    · show ∃ m, σ (.leg y n) = .leg y m
      by_cases he : HalfEdge.leg y n ∈ D.ends
      · rw [hin ⟨_, he⟩]
        exact f.map_leg ⟨_, he⟩ y n rfl
      · exact ⟨n, hout _ he⟩
  have h := JacobiAlgebra.ofDiagram_eq_of_isIso R hiso
  have hcard : hAfin.toFinset.card = {v | ¬ f.KeepsOrder v}.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hAfin, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hsame, ofDiagram_flipped R D _ (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := (Set.Finite.mem_toFinset hAfin).1 hv
      exact w.2), hcard, hf.neg_one_pow, neg_one_smul] at h
  exact h.symm

/-- So the lollipop vanishes in `B` over `ℚ`. -/
theorem ofDiagram_wheel_one : JacobiAlgebra.ofDiagram ℚ (wheel 1) = 0 := by
  have h := ofDiagram_eq_neg_of_isAntiAutomorphism ℚ swapIso isAntiAutomorphism_swapIso
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℚ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- The tripod of `B` has degree `2` and three legs. -/
theorem tripod_degree_legs :
    (tripod fun _ : Fin 3 => ()).degree = 2 ∧ (tripod fun _ : Fin 3 => ()).legs.card = 3 := by
  decide

/-- The strut lies in `B₁²`. -/
theorem strut_mem_legGradedPart : mkB strut ∈ JacobiAlgebra.legGradedPart ℚ Unit 1 2 :=
  Submodule.subset_span ⟨strut, ⟨strut_isBoundaryConnected, by decide, by decide⟩, rfl⟩

/-- The lollipop's one component cannot be numbered as two components. -/
theorem wheel_one_not_hasComponentLegs : ¬ (wheel 1).HasComponentLegs {1, 1} := by
  rintro ⟨c, -⟩
  have h := Nat.card_congr c
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq, wheel_one_components,
    Set.ncard_singleton] at h
  simp at h

/-- The lollipop has one component, with one leg. -/
theorem wheel_one_hasComponentLegs : (wheel 1).HasComponentLegs {1} := by
  change ∃ c : Fin 1 ≃ (wheel 1).components,
    Finset.univ.val.map
      (fun i => ((c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑(wheel 1).legs).ncard) = {1}
  have hR : {b | Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) b} ∈ (wheel 1).components := by
    rw [wheel_one_components]; exact Set.mem_singleton _
  have hT : ∀ T, T ∈ (wheel 1).components →
      T = {b | Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) b} := fun T h => by
    rw [wheel_one_components] at h; exact h
  refine ⟨⟨fun _ => ⟨_, hR⟩, fun _ => 0, fun i => Subsingleton.elim _ _, fun S => Subtype.ext
    (hT S.1 S.2).symm⟩, ?_⟩
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  show {({b | Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) b} ∩ ↑(wheel 1).legs).ncard} =
    ({1} : Multiset ℕ)
  rw [show {b | Relation.ReflTransGen (wheel 1).Adj (.inner 0 0) b} = ↑(wheel 1).ends from
    Set.ext fun b => ⟨reach_subset (by decide), fun hb => (wheel_one_reach b hb).2⟩,
    ← Finset.coe_inter, Set.ncard_coe_finset]
  decide

/-- The lollipop lies in `B₁^{1}` (one component with one leg). -/
theorem wheel_one_mem_componentGradedPart :
    mkB (wheel 1) ∈ JacobiAlgebra.componentGradedPart ℚ Unit 1 {1} :=
  Submodule.subset_span
    ⟨wheel 1, ⟨wheel_one_isBoundaryConnected, by decide, wheel_one_hasComponentLegs⟩, rfl⟩

/-- The lollipop has one loop. -/
theorem wheel_one_loopNumber : (wheel 1).loopNumber = 1 := by
  rw [loopNumber, wheel_one_components, Set.ncard_singleton]; decide

/-- The strut has no loop. -/
theorem strut_loopNumber : strut.loopNumber = 0 := by
  rw [loopNumber, components_eq (by decide) strut_reach, Set.ncard_singleton]; decide

/-- The strut lies in `B₁^{2,0}` (two legs, no loop). -/
theorem strut_mem_loopGradedPart : mkB strut ∈ JacobiAlgebra.loopGradedPart ℚ Unit 1 2 0 :=
  Submodule.subset_span
    ⟨strut, ⟨strut_isBoundaryConnected, by decide, by decide, strut_loopNumber⟩, rfl⟩

/-- A diagram of positive degree has a half-edge. -/
theorem ends_nonempty_of_degree_pos {D : JacobiDiagram (.twist 0) Unit} (h : 0 < D.degree) :
    D.ends.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro he
  simp only [degree, he, Finset.filter_empty, Finset.card_empty] at h
  omega

/-- A boundary-connected diagram without legs is empty: from any half-edge a leg is reached, and
it lies in the diagram. -/
theorem ends_eq_empty_of_legs {D : JacobiDiagram (.twist 0) Unit} (hbc : D.IsBoundaryConnected)
    (hl : D.legs.card = 0) : D.ends = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun e he => ?_
  obtain ⟨e', hi, hr⟩ := hbc e he
  have h : e' ∈ D.legs := Finset.mem_filter.2 ⟨reach_subset he hr, by rw [hi]; rfl⟩
  rw [Finset.card_eq_zero.1 hl] at h
  exact Finset.notMem_empty _ h

/-- `Bₙ⁰ = 0` for `n > 0`: `B` has no vacuum components, so each of its diagrams of positive
degree has a leg.
Catalogue: qt-not-leg-grading-and-component-multigrading-on-b. -/
theorem legGradedPart_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    JacobiAlgebra.legGradedPart R Unit n 0 = ⊥ := by
  rw [JacobiAlgebra.legGradedPart, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨hbc, rfl, hl⟩, rfl⟩
  exact absurd (ends_eq_empty_of_legs hbc hl) (ends_nonempty_of_degree_pos hn).ne_empty

/-- `Bₙ^∅ = 0` for `n > 0`: a diagram of positive degree has a component, so its components are
not numbered by the empty multiset.
Catalogue: qt-not-leg-grading-and-component-multigrading-on-b. -/
theorem componentGradedPart_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    JacobiAlgebra.componentGradedPart R Unit n 0 = ⊥ := by
  rw [JacobiAlgebra.componentGradedPart, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨-, rfl, c, -⟩, rfl⟩
  obtain ⟨e, he⟩ := ends_nonempty_of_degree_pos hn
  exact (c.symm ⟨_, e, he, rfl⟩).elim0

/-- `Bₙ^{0,l} = 0` for `n > 0`: `B` has no vacuum components, whatever the number of loops.
Catalogue: qt-not-loop-first-betti-number-grading-on-b. -/
theorem loopGradedPart_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (l : ℕ) :
    JacobiAlgebra.loopGradedPart R Unit n 0 l = ⊥ := by
  rw [JacobiAlgebra.loopGradedPart, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨hbc, rfl, hl, -⟩, rfl⟩
  exact absurd (ends_eq_empty_of_legs hbc hl) (ends_nonempty_of_degree_pos hn).ne_empty

/-- `τ_B` fixes the strut, a diagram with two legs. -/
theorem orientationReversal_strut :
    JacobiAlgebra.orientationReversal ℚ Unit (mkB strut) = mkB strut := by
  simp only [JacobiAlgebra.orientationReversal, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [(strut_degree_legs).2, neg_one_sq, one_smul]

/-- `τ_B` negates the lollipop, a diagram with one leg. -/
theorem orientationReversal_wheel_one :
    JacobiAlgebra.orientationReversal ℚ Unit (mkB (wheel 1)) = - mkB (wheel 1) := by
  simp only [JacobiAlgebra.orientationReversal, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [show (wheel 1).legs.card = 1 by decide, pow_one, neg_one_smul]

/-- The pairing `{0, 2}, {1, 3}, {4, 5}`. -/
def exPair (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 3 else if i = 3 then 1 else
  if i = 4 then 5 else if i = 5 then 4 else i

/-- The linear chord diagram `{0, 2}, {1, 3}, {4, 5}`, not its own mirror image. -/
def exCD : LinearChordDiagram where
  degree := 3
  pair := exPair
  pair_pair i := by
    by_cases h : i < 6
    · interval_cases i <;> decide
    · have hi : exPair i = i := by unfold exPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show exPair i = i ↔ 2 * 3 ≤ i; unfold exPair; split_ifs <;> omega

/-- Reading `{0, 2}, {1, 3}, {4, 5}` backwards gives a different linear diagram. -/
theorem exCD_reverse_ne : exCD.reverse ≠ exCD := fun h =>
  absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)

/-- The one-chord diagram is its own reverse. -/
theorem reverse_theta : LinearChordDiagram.theta.reverse = LinearChordDiagram.theta := by
  refine LinearChordDiagram.ext rfl (funext fun i => ?_)
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> decide
  · have h1 : LinearChordDiagram.theta.reverse.pair i = i := if_neg (show ¬ i < 2 * 1 by omega)
    have h2 : LinearChordDiagram.theta.pair i = i := by
      show (if i = 0 then 1 else if i = 1 then 0 else i) = i
      rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2]

/-- An orientation reversal of `A` fixes `Θ`. -/
theorem isOrientationReversal_theta (τ : ChordDiagramAlgebra ℚ →ₗ[ℚ] ChordDiagramAlgebra ℚ)
    (h : ChordDiagramAlgebra.IsOrientationReversal ℚ τ) :
    τ (mkA LinearChordDiagram.theta) = mkA LinearChordDiagram.theta := by
  rw [h, reverse_theta]

/-- `τ` sends the class of every chord diagram to that of its reverse.
Catalogue: qt-def-orientation-reversal-involution-on-the-chord-diagram-algebra. -/
theorem isOrientationReversal_orientationReversal (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.IsOrientationReversal R
      (ChordDiagramAlgebra.orientationReversal R).toLinearMap := fun D => by
  simp only [AlgHom.toLinearMap_apply, ChordDiagramAlgebra.orientationReversal,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [LinearChordDiagram.liftMul_of]

/-- `Θ` is a symmetric element of `A`.
Catalogue: qt-def-orientation-reversal-involution-on-the-chord-diagram-algebra. -/
theorem isSymmetric_theta : ChordDiagramAlgebra.IsSymmetric ℚ (mkA LinearChordDiagram.theta) := by
  show ChordDiagramAlgebra.orientationReversal ℚ (mkA LinearChordDiagram.theta) = _
  rw [← AlgHom.toLinearMap_apply, isOrientationReversal_orientationReversal, reverse_theta]

/-- `τ` does not fix `{0, 2}, {1, 3}, {4, 5}` as a linear diagram: it sends it to the class of
the reversed diagram `exCD.reverse ≠ exCD`, and is multiplicative.
Catalogue: qt-def-orientation-reversal-involution-on-the-chord-diagram-algebra. -/
theorem orientationReversal_exCD_mul :
    ChordDiagramAlgebra.orientationReversal ℚ (mkA exCD * mkA exCD) =
      mkA exCD.reverse * mkA exCD.reverse := by
  rw [map_mul, ← AlgHom.toLinearMap_apply, isOrientationReversal_orientationReversal]

/-- `σ` negates `Θ`. -/
theorem mirror_theta :
    ChordDiagramAlgebra.mirror ℚ (mkA LinearChordDiagram.theta) =
      (-1 : ℚ) • mkA LinearChordDiagram.theta := by
  rw [ChordDiagramAlgebra.mirror, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]
  rw [show LinearChordDiagram.theta.degree = 1 from rfl, pow_one]

/-- `σ` fixes `Θ²`, of degree `2`. -/
theorem mirror_theta_sq : ChordDiagramAlgebra.mirror ℚ
    (mkA (LinearChordDiagram.theta.concat .theta)) =
      mkA (LinearChordDiagram.theta.concat .theta) := by
  rw [ChordDiagramAlgebra.mirror, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]
  rw [show (LinearChordDiagram.theta.concat .theta).degree = 2 from rfl, neg_one_sq, one_smul]

/-- The character of `A` sending every chord diagram to `1`. -/
noncomputable def count : ChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ (fun _ : LinearChordDiagram => (1 : ℚ))
    rfl (fun _ _ => (one_mul _).symm), fun {x y} h => by
      refine h.map_eq _ ?_ ?_ <;> intros <;> simp only [LinearChordDiagram.liftMul_of]⟩

/-- The source's `ω₂` (`n = 1`): the wheel with two spokes has two trivalent vertices joined by a
double edge, not two self-loops, and one leg at each vertex. -/
theorem wheel_two_double_edge :
    (wheel 2).pair (.inner 0 1) = .inner 1 2 ∧ (wheel 2).pair (.inner 0 2) = .inner 1 1 ∧
      (wheel 2).pair (.inner 0 0) = .leg () 0 ∧ (wheel 2).pair (.inner 1 0) = .leg () 1 := by
  decide

/-- The even wheels `ω₂` and `ω₄` of the source have degree `2` and `4`, with `2` and `4` legs and
`2` and `4` trivalent vertices (three half-edges each). -/
theorem wheel_even_degree_legs :
    ((wheel 2).degree = 2 ∧ (wheel 2).legs.card = 2 ∧ (wheel 2).ends.card = 2 * 3 + 2) ∧
      (wheel 4).degree = 4 ∧ (wheel 4).legs.card = 4 ∧ (wheel 4).ends.card = 4 * 3 + 4 := by
  decide

/-- The vertices of the wheel form one cycle: the second half-edge at the vertex `v` is joined to
the third half-edge at the next vertex, `v + 1` modulo `n`, and the first one to the leg `v`. So
the cyclic order at `v` reads: leg, next vertex, previous vertex. -/
theorem wheel_pair_inner (n v : ℕ) (hv : v < n) :
    (wheel n).pair (.inner v 0) = .leg () v ∧
      (wheel n).pair (.inner v 1) = .inner ((v + 1) % n) 2 ∧
      (wheel n).pair (.inner ((v + 1) % n) 2) = .inner v 1 := by
  have h1 : (wheel n).pair (.inner v 1) = .inner ((v + 1) % n) 2 := by
    by_cases h : v + 1 = n
    · simp [wheel, hv, h]
    · have : (v + 1) % n = v + 1 := Nat.mod_eq_of_lt (by omega)
      simp [wheel, hv, h, this]
  refine ⟨by simp [wheel, hv], h1, ?_⟩
  rw [← h1, (wheel n).pair_pair]

/-- In the even wheel `ω₄` no edge is a loop at a vertex, and the four vertices lie on one cycle
`0, 1, 2, 3`. -/
theorem wheel_four_cycle :
    (∀ v < 4, ∀ k k' : Fin 3, (wheel 4).pair (.inner v k) ≠ .inner v k') ∧
      (wheel 4).pair (.inner 3 1) = .inner 0 2 ∧ (wheel 4).pair (.inner 0 2) = .inner 3 1 := by
  decide

/-! ### Leg grading and component multigrading

`strutCharacter` is an algebra map `B → R` that sees the diagrams without trivalent vertices;
it separates the strut from the graded parts it does not belong to. -/

open Classical in
/-- The algebra map `B → R` sending a diagram without trivalent vertices (a union of struts)
to `1` and every diagram with a trivalent vertex to `0`. The relations AS and IHX only involve
diagrams with a trivalent vertex, so they are respected. -/
noncomputable def strutCharacter (R : Type*) [CommRing R] (L : Type*) : JacobiAlgebra R L →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D : JacobiDiagram (.twist 0) L =>
    if ∀ e ∈ D.ends, e.isInner = false then (1 : R) else 0, by
    have hnofoot : ∀ j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs,
        False := fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)
    have key : ∀ {D : JacobiDiagram (.twist 0) L} {e : HalfEdge (.twist 0) L}, e ∈ D.ends →
        e.isInner = true → (if ∀ e ∈ D.ends, e.isInner = false then (1 : R) else 0) = 0 :=
      fun {D e} he hi => if_neg fun h => by rw [h e he] at hi; exact Bool.noConfusion hi
    intro x y h
    cases h with
    | @union D E F hu =>
      obtain ⟨-, hF, -, -⟩ := hu
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      by_cases hD : ∀ e ∈ D.ends, e.isInner = false
      · by_cases hE : ∀ e ∈ E.ends, e.isInner = false
        · rw [if_pos hD, if_pos hE, one_mul, if_pos fun e he => ((hF e).1 he).elim (hD e) (hE e)]
        · rw [if_neg hE, mul_zero, if_neg fun h => hE fun e he => h e ((hF e).2 (Or.inr he))]
      · rw [if_neg hD, zero_mul, if_neg fun h => hD fun e he => h e ((hF e).2 (Or.inl he))]
    | @empty D hD =>
      rw [FreeAlgebra.lift_ι_apply, map_one,
        if_pos fun e he => absurd (hD ▸ he) (Finset.notMem_empty e)]
    | @relator r hr =>
      rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
      cases hr with
      | @iso D D' h =>
        obtain ⟨σ, hσ, hv, hl, φ, hf, -⟩ := h
        have hin : ∀ e, (σ e).isInner = e.isInner := by
          rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
          · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
          · obtain ⟨m, hm⟩ := hl y n; rw [hm]; rfl
          · exact (hnofoot j).elim
        have hiff : (∀ e ∈ D.ends, e.isInner = false) ↔ ∀ e ∈ D'.ends, e.isInner = false := by
          constructor
          · intro h e he
            obtain ⟨e, rfl⟩ := σ.surjective e
            rw [hin]; exact h e ((mem_ends_of_isRelabel hσ e).1 he)
          · intro h e he
            rw [← hin]; exact h _ ((mem_ends_of_isRelabel hσ e).2 he)
        simp only [map_sub, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, hiff, sub_self]
      | @as D D' _ h =>
        obtain ⟨v, hv, hσ⟩ := h
        have h' : HalfEdge.inner v 0 ∈ D'.ends := by
          have := (mem_ends_of_isRelabel hσ (.inner v 0)).2 hv
          rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at this
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, key hv rfl, key h' rfl, add_zero]
      | @ihx D₁ D₂ D₃ _ h =>
        obtain ⟨u, w, huw, hp, h₁₂, h₂₃⟩ := h
        have hfix : (Equiv.swap (HalfEdge.inner u 1) (.inner u 2) *
            Equiv.swap (.inner u 2) (.inner w 1) : Equiv.Perm (HalfEdge (.twist 0) L))
              (.inner u 0) = .inner u 0 := by
          rw [Equiv.Perm.mul_apply, show (Equiv.swap (HalfEdge.inner u 2) (.inner w 1) :
              Equiv.Perm (HalfEdge (.twist 0) L)) (.inner u 0) = .inner u 0 from
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        have h1 : HalfEdge.inner u 0 ∈ D₁.ends := by
          by_contra hn
          rw [(D₁.pair_eq_self _).2 hn] at hp
          exact huw (HalfEdge.inner.inj hp).1
        have h2 : HalfEdge.inner u 0 ∈ D₂.ends := by
          have := (mem_ends_of_isRelabel h₁₂ (.inner u 0)).2 h1
          rwa [hfix] at this
        have h3 : HalfEdge.inner u 0 ∈ D₃.ends := by
          have := (mem_ends_of_isRelabel h₂₃ (.inner u 0)).2 h2
          rwa [hfix] at this
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, key h1 rfl, key h2 rfl, key h3 rfl,
          add_zero]
      | @stu S T U h =>
        obtain ⟨v, j, -⟩ := h
        exact (hnofoot j).elim⟩

/-- The value of `strutCharacter` on a diagram. -/
theorem strutCharacter_mk (R : Type*) [CommRing R] (L : Type*) (D : JacobiDiagram (.twist 0) L) :
    strutCharacter R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) =
      if ∀ e ∈ D.ends, e.isInner = false then (1 : R) else 0 := by
  classical
  rw [strutCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The strut is not zero in `B`. -/
theorem mkB_strut_ne_zero : mkB strut ≠ 0 := fun h => by
  have h1 := congrArg (strutCharacter ℚ Unit) h
  rw [strutCharacter_mk, if_pos (by decide), map_zero] at h1
  exact one_ne_zero h1

/-- The degree of a diagram without trivalent vertices is half the number of its legs. -/
theorem degree_eq_of_forall_isInner_eq_false {L : Type*} {D : JacobiDiagram (.twist 0) L}
    (h : ∀ e ∈ D.ends, e.isInner = false) : D.degree = D.legs.card / 2 := by
  have h1 : D.ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by rw [h e he]; exact Bool.false_ne_true
  rw [degree, h1, Finset.card_empty, Nat.zero_div, zero_add]
  rfl

/-- `strutCharacter` vanishes on `B_n^k` unless `n = k / 2`: off that line every diagram of
degree `n` with `k` legs has a trivalent vertex. -/
theorem strutCharacter_eq_zero_of_mem_legGradedPart {n k : ℕ} (h : k / 2 ≠ n)
    {x : JacobiAlgebra ℚ Unit} (hx : x ∈ JacobiAlgebra.legGradedPart ℚ Unit n k) :
    strutCharacter ℚ Unit x = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hx
  rintro _ ⟨D, ⟨-, hdeg, hlegs⟩, rfl⟩
  rw [strutCharacter_mk, if_neg]
  intro hall
  exact h (by rw [← hdeg, ← hlegs, degree_eq_of_forall_isInner_eq_false hall])

/-- The strut, of degree `1`, does not lie in the part `B₂²` of degree `2`: the leg grading
records the degree as half the number of vertices. -/
theorem strut_notMem_legGradedPart_two : mkB strut ∉ JacobiAlgebra.legGradedPart ℚ Unit 2 2 :=
  fun h => by
    have h1 := strutCharacter_eq_zero_of_mem_legGradedPart (by decide) h
    rw [strutCharacter_mk, if_pos (by decide)] at h1
    exact one_ne_zero h1

/-- The strut, with two legs, does not lie in the part `B₁⁴` of diagrams with four legs. -/
theorem strut_notMem_legGradedPart_four : mkB strut ∉ JacobiAlgebra.legGradedPart ℚ Unit 1 4 :=
  fun h => by
    have h1 := strutCharacter_eq_zero_of_mem_legGradedPart (by decide) h
    rw [strutCharacter_mk, if_pos (by decide)] at h1
    exact one_ne_zero h1

/-- Adjacency of half-edges is symmetric. -/
theorem adj_symm' {L : Type*} {D : JacobiDiagram (.twist 0) L} {a b : HalfEdge (.twist 0) L}
    (h : D.Adj a b) : D.Adj b a := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact Or.inl (D.pair_pair a).symm
  · exact Or.inr ⟨v, k', k, rfl, rfl⟩

/-- Linkage of half-edges is symmetric. -/
theorem reach_symm {L : Type*} {D : JacobiDiagram (.twist 0) L} {a b : HalfEdge (.twist 0) L}
    (h : Relation.ReflTransGen D.Adj a b) : Relation.ReflTransGen D.Adj b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.head (adj_symm' hab)

/-- What is linked to a half-edge of a diagram lies in the diagram. -/
theorem reach_mem {L : Type*} {D : JacobiDiagram (.twist 0) L} {e₀ b : HalfEdge (.twist 0) L}
    (h₀ : e₀ ∈ D.ends) (h : Relation.ReflTransGen D.Adj e₀ b) : b ∈ D.ends := by
  induction h with
  | refl => exact h₀
  | tail _ hab ih =>
    rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
    · by_contra hn
      exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) ih
    · exact D.inner_mem v k k' ih

/-- The legs of a diagram are distributed over its components: if the components have
`k₁, …, k_m` legs, the diagram has `k₁ + ⋯ + k_m` legs. -/
theorem legs_card_eq_sum {L : Type*} {D : JacobiDiagram (.twist 0) L} {κ : Multiset ℕ}
    (h : D.HasComponentLegs κ) : D.legs.card = κ.sum := by
  classical
  obtain ⟨c, hc⟩ := h
  have hcomp : ∀ e ∈ D.ends, {b | Relation.ReflTransGen D.Adj e b} ∈ D.components :=
    fun e he => ⟨e, he, rfl⟩
  have hclass : ∀ S ∈ D.components, ∀ e ∈ S, S = {b | Relation.ReflTransGen D.Adj e b} := by
    rintro _ ⟨a, -, rfl⟩ e he
    exact Set.ext fun b => ⟨fun hb => (reach_symm he).trans hb, fun hb => he.trans hb⟩
  let T : Fin (Multiset.card κ) → Finset (HalfEdge (.twist 0) L) := fun i =>
    D.legs.filter (· ∈ (c i : Set (HalfEdge (.twist 0) L)))
  have hT : ∀ i, ((c i : Set (HalfEdge (.twist 0) L)) ∩ ↑D.legs).ncard = (T i).card := fun i => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [T, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, and_comm]
  have hU : D.legs = Finset.univ.biUnion T := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Finset.mem_filter]
    constructor
    · intro he
      refine ⟨c.symm ⟨_, hcomp e (Finset.mem_filter.1 he).1⟩, he, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Relation.ReflTransGen.refl
    · rintro ⟨i, he, -⟩
      exact he
  have hdisj : (↑(Finset.univ : Finset (Fin (Multiset.card κ))) :
      Set (Fin (Multiset.card κ))).PairwiseDisjoint T := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    simp only [T, Finset.mem_filter] at hei hej
    exact hij (c.injective (Subtype.ext
      ((hclass _ (c i).2 e hei.2).trans (hclass _ (c j).2 e hej.2).symm)))
  calc D.legs.card = (Finset.univ.biUnion T).card := congrArg Finset.card hU
    _ = ∑ i, (T i).card := Finset.card_biUnion hdisj
    _ = ∑ i, ((c i : Set (HalfEdge (.twist 0) L)) ∩ ↑D.legs).ncard :=
        Finset.sum_congr rfl fun i _ => (hT i).symm
    _ = κ.sum := (Finset.sum_eq_multiset_sum _ _).trans (congrArg Multiset.sum hc)

/-- The component multigrading refines the leg grading: `B_n^{k₁,…,k_m} ⊆ B_n^k` for
`k = k₁ + ⋯ + k_m`. -/
theorem componentGradedPart_le_legGradedPart (R : Type*) [CommRing R] (L : Type*) (n : ℕ)
    (κ : Multiset ℕ) :
    JacobiAlgebra.componentGradedPart R L n κ ≤ JacobiAlgebra.legGradedPart R L n κ.sum :=
  Submodule.span_mono (Set.image_mono fun _ ⟨hbc, hdeg, hκ⟩ => ⟨hbc, hdeg, legs_card_eq_sum hκ⟩)

/-- Every diagram has a multiset of leg counts of its components. -/
theorem exists_hasComponentLegs {L : Type*} (D : JacobiDiagram (.twist 0) L) :
    ∃ κ, D.HasComponentLegs κ := by
  have hfin : D.components.Finite :=
    (D.ends.finite_toSet.image fun e => {b | Relation.ReflTransGen D.Adj e b}).subset
      (by rintro S ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩)
  have := hfin.to_subtype
  let c₀ : Fin (Nat.card D.components) ≃ D.components := (Finite.equivFin D.components).symm
  let f : Fin (Nat.card D.components) → ℕ := fun i =>
    ((c₀ i : Set (HalfEdge (.twist 0) L)) ∩ ↑D.legs).ncard
  have hcard : Multiset.card (Finset.univ.val.map f) = Nat.card D.components := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.val.map f, (finCongr hcard).trans c₀, ?_⟩
  show Multiset.map (f ∘ finCongr hcard) Finset.univ.val = Multiset.map f Finset.univ.val
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The leg grading is the sum of the parts of the component multigrading: `B_n^k` is the sum
of the `B_n^{k₁,…,k_m}` with `k₁ + ⋯ + k_m = k`. -/
theorem legGradedPart_eq_iSup (R : Type*) [CommRing R] (L : Type*) (n k : ℕ) :
    JacobiAlgebra.legGradedPart R L n k =
      ⨆ κ : {κ : Multiset ℕ // κ.sum = k}, JacobiAlgebra.componentGradedPart R L n κ.1 := by
  apply le_antisymm
  · rw [JacobiAlgebra.legGradedPart, Submodule.span_le]
    rintro _ ⟨D, ⟨hbc, hdeg, hlegs⟩, rfl⟩
    obtain ⟨κ, hκ⟩ := exists_hasComponentLegs D
    exact Submodule.mem_iSup_of_mem ⟨κ, by rw [← legs_card_eq_sum hκ, hlegs]⟩
      (Submodule.subset_span ⟨D, ⟨hbc, hdeg, hκ⟩, rfl⟩)
  · refine iSup_le fun κ => ?_
    have h := componentGradedPart_le_legGradedPart R L n κ.1
    rwa [κ.2] at h

/-- A diagram all of whose half-edges are linked to `e₀` has one component, carrying all the
legs. -/
theorem hasComponentLegs_of_reach {D : JacobiDiagram (.twist 0) Unit}
    {e₀ : HalfEdge (.twist 0) Unit} (h₀ : e₀ ∈ D.ends)
    (hc : ∀ e ∈ D.ends, Relation.ReflTransGen D.Adj e e₀ ∧ Relation.ReflTransGen D.Adj e₀ e) :
    D.HasComponentLegs {D.legs.card} := by
  have hC := components_eq h₀ hc
  have hR : {b | Relation.ReflTransGen D.Adj e₀ b} ∈ D.components := by
    rw [hC]; exact Set.mem_singleton _
  have hT : ∀ T, T ∈ D.components → T = {b | Relation.ReflTransGen D.Adj e₀ b} := fun T h => by
    rw [hC] at h; exact h
  change ∃ c : Fin 1 ≃ D.components,
    Finset.univ.val.map
      (fun i => ((c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑D.legs).ncard) = {D.legs.card}
  refine ⟨⟨fun _ => ⟨_, hR⟩, fun _ => 0, fun i => Subsingleton.elim _ _, fun S => Subtype.ext
    (hT S.1 S.2).symm⟩, ?_⟩
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  show {({b | Relation.ReflTransGen D.Adj e₀ b} ∩ ↑D.legs).ncard} = ({D.legs.card} : Multiset ℕ)
  rw [show {b | Relation.ReflTransGen D.Adj e₀ b} = ↑D.ends from
    Set.ext fun b => ⟨reach_subset h₀, fun hb => (hc b hb).2⟩,
    ← Finset.coe_inter, Set.ncard_coe_finset,
    Finset.inter_eq_right.2 (show D.legs ⊆ D.ends from Finset.filter_subset _ _)]

/-- The strut's one component cannot be numbered as two components. -/
theorem strut_not_hasComponentLegs : ¬ strut.HasComponentLegs {2, 2} := fun h => by
  have h1 := legs_card_eq_sum h
  revert h1
  decide

/-- The strut has one component, with two legs. -/
theorem strut_hasComponentLegs : strut.HasComponentLegs {2} :=
  hasComponentLegs_of_reach (e₀ := .leg () 0) (by decide) strut_reach

/-- The strut lies in `B₁^{2}` (one component with two legs). -/
theorem strut_mem_componentGradedPart :
    mkB strut ∈ JacobiAlgebra.componentGradedPart ℚ Unit 1 {2} :=
  Submodule.subset_span
    ⟨strut, ⟨strut_isBoundaryConnected, by decide, strut_hasComponentLegs⟩, rfl⟩

/-- The strut, of degree `1`, does not lie in the part `B₂^{2}` of degree `2`. -/
theorem strut_notMem_componentGradedPart_two :
    mkB strut ∉ JacobiAlgebra.componentGradedPart ℚ Unit 2 {2} := fun h =>
  strut_notMem_legGradedPart_two (componentGradedPart_le_legGradedPart ℚ Unit 2 {2} h)

/-- The strut's one component does not count as two components with two legs each. -/
theorem strut_notMem_componentGradedPart_two_two :
    mkB strut ∉ JacobiAlgebra.componentGradedPart ℚ Unit 1 {2, 2} := fun h =>
  strut_notMem_legGradedPart_four (componentGradedPart_le_legGradedPart ℚ Unit 1 {2, 2} h)

/-- Two disjoint struts: the legs `0`, `1` are joined, and the legs `2`, `3`. -/
def twoStruts : JacobiDiagram (.twist 0) Unit where
  ends := {.leg () 0, .leg () 1, .leg () 2, .leg () 3}
  pair
    | .leg _ 0 => .leg () 1
    | .leg _ 1 => .leg () 0
    | .leg _ 2 => .leg () 3
    | .leg _ 3 => .leg () 2
    | e => e
  pair_pair := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by
    rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> simp
  inner_mem := by simp

/-- Two struts have degree `2` and four legs. -/
theorem twoStruts_degree_legs : twoStruts.degree = 2 ∧ twoStruts.legs.card = 4 := by decide

/-- Two struts form a boundary connected (an open) diagram. -/
theorem twoStruts_isBoundaryConnected : twoStruts.IsBoundaryConnected := fun e he =>
  ⟨e, by simp only [twoStruts, Finset.mem_insert, Finset.mem_singleton] at he
         rcases he with rfl | rfl | rfl | rfl <;> rfl, .refl⟩

/-- In a diagram without trivalent vertices a half-edge is linked to itself and to the other
half of its edge only: every component is a strut. -/
theorem reach_iff_of_forall_isInner_eq_false {L : Type*} {D : JacobiDiagram (.twist 0) L}
    (h : ∀ e ∈ D.ends, e.isInner = false) {e b : HalfEdge (.twist 0) L} (he : e ∈ D.ends) :
    Relation.ReflTransGen D.Adj e b ↔ b = e ∨ b = D.pair e := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Or.inl rfl
    | tail hc hcb ih =>
      rcases hcb with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (D.pair_pair e)
      · exact Bool.noConfusion (show true = false from h _ (reach_mem he hc))
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single (Or.inl rfl)

/-- No half-edge of the two struts is at a trivalent vertex. -/
theorem twoStruts_isInner : ∀ e ∈ twoStruts.ends, e.isInner = false := by decide

/-- The component of the leg `0` of the two struts is the first strut. -/
theorem twoStruts_reach_zero :
    {b | Relation.ReflTransGen twoStruts.Adj (.leg () 0) b} =
      ↑({.leg () 0, .leg () 1} : Finset (HalfEdge (.twist 0) Unit)) := by
  ext b
  rw [Set.mem_ofPred_eq, reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide)]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rfl

/-- The component of the leg `2` of the two struts is the second strut. -/
theorem twoStruts_reach_two :
    {b | Relation.ReflTransGen twoStruts.Adj (.leg () 2) b} =
      ↑({.leg () 2, .leg () 3} : Finset (HalfEdge (.twist 0) Unit)) := by
  ext b
  rw [Set.mem_ofPred_eq, reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide)]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rfl

/-- The two struts have two components, each with two legs. -/
theorem twoStruts_hasComponentLegs : twoStruts.HasComponentLegs {2, 2} := by
  have h0 : {b | Relation.ReflTransGen twoStruts.Adj (.leg () 0) b} ∈ twoStruts.components :=
    ⟨_, by decide, rfl⟩
  have h2 : {b | Relation.ReflTransGen twoStruts.Adj (.leg () 2) b} ∈ twoStruts.components :=
    ⟨_, by decide, rfl⟩
  have hne : {b | Relation.ReflTransGen twoStruts.Adj (.leg () 0) b} ≠
      {b | Relation.ReflTransGen twoStruts.Adj (.leg () 2) b} := by
    rw [twoStruts_reach_zero, twoStruts_reach_two, Ne, Finset.coe_inj]
    decide
  have hall : ∀ S ∈ twoStruts.components,
      S = {b | Relation.ReflTransGen twoStruts.Adj (.leg () 0) b} ∨
        S = {b | Relation.ReflTransGen twoStruts.Adj (.leg () 2) b} := by
    rintro _ ⟨e, he, rfl⟩
    simp only [twoStruts, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inl (Set.ext fun b => ?_)
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide),
        reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide)]
      exact or_comm
    · exact Or.inr rfl
    · refine Or.inr (Set.ext fun b => ?_)
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide),
        reach_iff_of_forall_isInner_eq_false twoStruts_isInner (by decide)]
      exact or_comm
  let f : Fin 2 → twoStruts.components := fun i => if i = 0 then ⟨_, h0⟩ else ⟨_, h2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd (congrArg Subtype.val hij) hne
        | exact absurd (congrArg Subtype.val hij).symm hne
    · rintro ⟨S, hS⟩
      rcases hall S hS with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  change ∃ c : Fin 2 ≃ twoStruts.components,
    Finset.univ.val.map
      (fun i => ((c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑twoStruts.legs).ncard) = {2, 2}
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  have c0 : (({b | Relation.ReflTransGen twoStruts.Adj (.leg () 0) b} :
      Set (HalfEdge (.twist 0) Unit)) ∩ ↑twoStruts.legs).ncard = 2 := by
    rw [twoStruts_reach_zero, ← Finset.coe_inter, Set.ncard_coe_finset]
    decide
  have c2 : (({b | Relation.ReflTransGen twoStruts.Adj (.leg () 2) b} :
      Set (HalfEdge (.twist 0) Unit)) ∩ ↑twoStruts.legs).ncard = 2 := by
    rw [twoStruts_reach_two, ← Finset.coe_inter, Set.ncard_coe_finset]
    decide
  rw [Fin.univ_val_map]
  simp only [List.ofFn_succ, List.ofFn_zero, Equiv.ofBijective_apply]
  have e0 : ((f 0 : Set (HalfEdge (.twist 0) Unit)) ∩ ↑twoStruts.legs).ncard = 2 := c0
  have e1 : ((f (Fin.succ 0) : Set (HalfEdge (.twist 0) Unit)) ∩ ↑twoStruts.legs).ncard = 2 := c2
  rw [e0, e1]
  rfl

/-- The two struts lie in `B₂^{2,2}`: degree `2`, two components with two legs each. -/
theorem twoStruts_mem_componentGradedPart :
    mkB twoStruts ∈ JacobiAlgebra.componentGradedPart ℚ Unit 2 {2, 2} :=
  Submodule.subset_span
    ⟨twoStruts, ⟨twoStruts_isBoundaryConnected, by decide, twoStruts_hasComponentLegs⟩, rfl⟩

/-- The two struts are not zero in `B`, so that their membership in `B₂^{2,2}` says something:
the part of two components with two legs each is not zero. -/
theorem mkB_twoStruts_ne_zero : mkB twoStruts ≠ 0 := fun h => by
  have h1 := congrArg (strutCharacter ℚ Unit) h
  rw [strutCharacter_mk, if_pos twoStruts_isInner, map_zero] at h1
  exact one_ne_zero h1

/-- The two struts lie in the part `B₂⁴` of the leg grading, which only counts the legs. -/
theorem twoStruts_mem_legGradedPart : mkB twoStruts ∈ JacobiAlgebra.legGradedPart ℚ Unit 2 4 :=
  componentGradedPart_le_legGradedPart ℚ Unit 2 {2, 2} twoStruts_mem_componentGradedPart

/-- `strutCharacter` vanishes on `B_n^{k}` for `k > 2`: a diagram without trivalent vertices
has components with at most two legs, so a diagram with one component carrying more than two
legs has a trivalent vertex. -/
theorem strutCharacter_eq_zero_of_mem_componentGradedPart {n k : ℕ} (hk : 2 < k)
    {x : JacobiAlgebra ℚ Unit} (hx : x ∈ JacobiAlgebra.componentGradedPart ℚ Unit n {k}) :
    strutCharacter ℚ Unit x = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hx
  rintro _ ⟨D, ⟨-, -, c, hc⟩, rfl⟩
  rw [strutCharacter_mk, if_neg]
  intro hall
  have i : Fin (Multiset.card ({k} : Multiset ℕ)) :=
    ⟨0, by rw [Multiset.card_singleton]; exact one_pos⟩
  have hmem := Multiset.mem_map_of_mem
    (fun i => ((c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑D.legs).ncard) (Finset.mem_univ_val i)
  rw [hc] at hmem
  have hi := Multiset.mem_singleton.1 hmem
  obtain ⟨e, he, hS⟩ := (c i).2
  have hsub : (c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑D.legs ⊆
      ↑({e, D.pair e} : Finset (HalfEdge (.twist 0) Unit)) := by
    rintro b ⟨hb, -⟩
    rw [hS, Set.mem_ofPred_eq, reach_iff_of_forall_isInner_eq_false hall he] at hb
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hb
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [hi, Set.ncard_coe_finset] at hle
  exact absurd (hle.trans Finset.card_le_two) (not_le.2 hk)

/-- The two struts do not lie in `B₂^{4}`, the part of the connected diagrams with four legs,
although they have degree `2` and four legs: the multigrading records how the legs are
distributed over the components. -/
theorem twoStruts_notMem_componentGradedPart_four :
    mkB twoStruts ∉ JacobiAlgebra.componentGradedPart ℚ Unit 2 {4} := fun h => by
  have h1 := strutCharacter_eq_zero_of_mem_componentGradedPart (by decide) h
  rw [strutCharacter_mk, if_pos twoStruts_isInner] at h1
  exact one_ne_zero h1

/-- The rotation of the names `0, …, n - 1` by one step, `v ↦ v + 1` modulo `n`; the names from
`n` on are fixed. -/
def spokeShift (n : ℕ) : Equiv.Perm ℕ where
  toFun v := if v < n then (if v + 1 = n then 0 else v + 1) else v
  invFun v := if v < n then (if v = 0 then n - 1 else v - 1) else v
  left_inv v := by
    dsimp only
    split_ifs <;> first | omega | contradiction
  right_inv v := by
    dsimp only
    split_ifs <;> omega

/-- The value of the shift. -/
theorem spokeShift_apply (n v : ℕ) :
    spokeShift n v = if v < n then (if v + 1 = n then 0 else v + 1) else v := rfl

/-- The value of the inverse shift: the predecessor modulo `n` below `n`. -/
theorem spokeShift_symm_apply (n v : ℕ) :
    (spokeShift n).symm v = if v < n then (if v = 0 then n - 1 else v - 1) else v := rfl

/-- The shift keeps the names below `n` below `n`. -/
theorem spokeShift_lt {n v : ℕ} (hv : v < n) : spokeShift n v < n := by
  rw [spokeShift_apply, if_pos hv]; split_ifs <;> omega

/-- The shift fixes the names from `n` on. -/
theorem spokeShift_of_le {n v : ℕ} (hv : n ≤ v) : spokeShift n v = v := by
  rw [spokeShift_apply, if_neg (by omega)]

/-- Below `n` the shift is the successor modulo `n`. -/
theorem spokeShift_eq_mod {n v : ℕ} (hv : v < n) : spokeShift n v = (v + 1) % n := by
  rw [spokeShift_apply, if_pos hv]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The renaming of the half-edges that moves every vertex and every leg one spoke on and keeps
the three slots at each vertex. -/
def spokeRotation (n : ℕ) : Equiv.Perm (HalfEdge (.twist 0) Unit) where
  toFun
    | .inner v k => .inner (spokeShift n v) k
    | .leg y m => .leg y (spokeShift n m)
    | .foot j t => .foot j t
  invFun
    | .inner v k => .inner ((spokeShift n).symm v) k
    | .leg y m => .leg y ((spokeShift n).symm m)
    | .foot j t => .foot j t
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (_ | _ | _) <;> simp

/-- The rotation on a half-edge at a vertex: the vertex is shifted, the slot kept. -/
theorem spokeRotation_inner (n v : ℕ) (k : Fin 3) :
    spokeRotation n (.inner v k) = .inner (spokeShift n v) k := rfl

/-- The rotation on a leg: its name is shifted. -/
theorem spokeRotation_leg (n m : ℕ) :
    spokeRotation n (.leg () m) = .leg () (spokeShift n m) := rfl

/-- The edges of the wheel at a vertex `v < n`: the first half-edge ends on the leg `v`, the
second on the third half-edge of the next vertex, the third on the second half-edge of the
previous vertex. -/
theorem wheel_pair_slots {n v : ℕ} (hv : v < n) :
    (wheel n).pair (.inner v 0) = .leg () v ∧
      (wheel n).pair (.inner v 1) = .inner (spokeShift n v) 2 ∧
      (wheel n).pair (.inner v 2) = .inner ((spokeShift n).symm v) 1 ∧
      (wheel n).pair (.leg () v) = .inner v 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [wheel, hv]
  · simp [wheel, hv, spokeShift_apply]
  · simp [wheel, hv, spokeShift_symm_apply]
  · simp [wheel, hv]

/-- The half-edges with a name from `n` on are not in use in the wheel `wₙ`. -/
theorem wheel_pair_of_le {n v : ℕ} (hv : n ≤ v) (k : Fin 3) :
    (wheel n).pair (.inner v k) = .inner v k ∧ (wheel n).pair (.leg () v) = .leg () v := by
  constructor <;> simp [wheel, show ¬ v < n by omega]

/-- The rotation of the wheel by one spoke, an automorphism that keeps the cyclic order at every
vertex. -/
def wheelRotation (n : ℕ) : GraphIso (wheel n) (wheel n) :=
  ofRelabel (spokeRotation n) (spokeShift n)
    (by
      rintro (⟨v, k⟩ | ⟨⟨⟩, m⟩ | ⟨j, t⟩)
      · rw [spokeRotation_inner]
        by_cases hv : v < n
        · have hs := spokeShift_lt hv
          obtain ⟨h0, h1, h2, -⟩ := wheel_pair_slots hv
          obtain ⟨g0, g1, g2, -⟩ := wheel_pair_slots hs
          have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
          rcases hk with rfl | rfl | rfl
          · exact g0.trans (by rw [h0, spokeRotation_leg])
          · exact g1.trans (by rw [h1, spokeRotation_inner])
          · refine g2.trans ?_
            rw [h2, spokeRotation_inner, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        · rw [spokeShift_of_le (not_lt.1 hv), (wheel_pair_of_le (not_lt.1 hv) k).1,
            spokeRotation_inner, spokeShift_of_le (not_lt.1 hv)]
      · rw [spokeRotation_leg]
        by_cases hm : m < n
        · rw [(wheel_pair_slots (spokeShift_lt hm)).2.2.2, (wheel_pair_slots hm).2.2.2,
            spokeRotation_inner]
        · rw [spokeShift_of_le (not_lt.1 hm), (wheel_pair_of_le (not_lt.1 hm) 0).2,
            spokeRotation_leg, spokeShift_of_le (not_lt.1 hm)]
      · exact j.elim Fin.elim0 Fin.elim0)
    (fun _ k => ⟨k, rfl⟩) fun _ m => ⟨spokeShift n m, rfl⟩

/-- The wheel has its rotation symmetry: an automorphism of `wₙ` that keeps the cyclic order at
every vertex moves each vertex `v` to the next one, `v + 1` modulo `n`. -/
theorem wheel_rotation (n : ℕ) : ∃ f : GraphIso (wheel n) (wheel n), (∀ v, f.KeepsOrder v) ∧
    ∀ v, (f.vertexEquiv v : ℕ) = (v + 1) % n :=
  ⟨wheelRotation n, fun _ => ⟨0, fun k => by rw [add_zero]; rfl⟩, fun v =>
    spokeShift_eq_mod (by simpa [wheel] using v.2)⟩

/-- The half-edges of `wₙ` at its trivalent vertices: three at each of the `n` vertices. -/
theorem wheel_filter_isInner (n : ℕ) :
    (wheel n).ends.filter (·.isInner) =
      (Finset.range n ×ˢ (Finset.univ : Finset (Fin 3))).image fun p => .inner p.1 p.2 := by
  ext e
  simp only [wheel, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · rintro ⟨⟨v, hv, rfl | rfl | rfl | rfl⟩, he⟩
    exacts [⟨v, 0, hv, rfl⟩, ⟨v, 1, hv, rfl⟩, ⟨v, 2, hv, rfl⟩, absurd he Bool.false_ne_true]
  · rintro ⟨v, k, hv, rfl⟩
    refine ⟨⟨v, hv, ?_⟩, rfl⟩
    fin_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]

/-- The legs of `wₙ`: one for each of the `n` vertices. -/
theorem wheel_legs (n : ℕ) : (wheel n).legs = (Finset.range n).image fun v => .leg () v := by
  ext e
  simp only [legs, wheel, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl | rfl | rfl | rfl⟩, he⟩
    exacts [absurd he Bool.false_ne_true, absurd he Bool.false_ne_true,
      absurd he Bool.false_ne_true, ⟨v, hv, rfl⟩]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv, Or.inr (Or.inr (Or.inr rfl))⟩, rfl⟩

/-- For every `n` the wheel `wₙ` has `n` trivalent vertices, with three half-edges each, and `n`
legs, so that its degree, half the number of its `2n` vertices, is `n`. -/
theorem wheel_degree_legs (n : ℕ) :
    (wheel n).degree = n ∧ (wheel n).legs.card = n ∧ (wheel n).ends.card = n * 3 + n := by
  have h1 : ((wheel n).ends.filter (·.isInner)).card = n * 3 := by
    rw [wheel_filter_isInner, Finset.card_image_of_injective _ (fun p q h => by
      obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h
      exact Prod.ext h1 h2), Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  have h2 : (wheel n).legs.card = n := by
    rw [wheel_legs, Finset.card_image_of_injective _ (fun v w h => (HalfEdge.leg.inj h).2),
      Finset.card_range]
  have h3 : ((wheel n).ends.filter fun e => !e.isInner).card = n := h2
  refine ⟨by rw [degree, h1, h3]; omega, h2, ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (p := fun e => e.isInner = true), h1,
    Finset.filter_congr (q := fun e => (!e.isInner) = true) fun e _ => by simp, h3]

section TwinNotion


/-- A rule on the three slots either rotates them or reverses their cyclic order, never both. -/
theorem reverses_iff_not_rotation : ∀ s : Fin 3 → Fin 3, Function.Injective s →
    ((∀ i, s (i + 1) + 1 = s i) ↔ ¬ ∃ r, ∀ k, s k = k + r) := by decide

variable {n m : ℕ}

/-- A graph automorphism of a uni-trivalent graph carries each trivalent vertex to a trivalent
vertex: its three half-edges cannot all go to the one half-edge of a leg. -/
theorem exists_onHalfEdge_inl {D : Jacobi.Diagram (Fin n) (Fin m)} (φ : D.Automorphism)
    (v : Fin n) : ∃ w, φ.onVertex (Sum.inl v) = Sum.inl w ∧
      ∀ i, ∃ k, φ.onHalfEdge (Sum.inl (v, i)) = Sum.inl (w, k) := by
  have hv : ∀ i, Jacobi.Diagram.vertexOf (φ.onHalfEdge (Sum.inl (v, i))) =
      φ.onVertex (Sum.inl v) := fun i => φ.vertexOf_onHalfEdge _
  have hinr : ∀ (x : Jacobi.HalfEdge (Fin n) (Fin m)) l,
      Jacobi.Diagram.vertexOf x = Sum.inr l → x = Sum.inr l := by
    rintro (⟨w, k⟩ | l') l h
    · cases h
    · cases h; rfl
  rcases h : φ.onVertex (Sum.inl v) with w | l
  · refine ⟨w, rfl, fun i => ?_⟩
    have hi := (hv i).trans h
    rcases hx : φ.onHalfEdge (Sum.inl (v, i)) with ⟨w', k⟩ | l'
    · rw [hx] at hi
      cases hi
      exact ⟨k, rfl⟩
    · rw [hx] at hi
      cases hi
  · have e := φ.onHalfEdge.injective
      ((hinr _ l ((hv 0).trans h)).trans (hinr _ l ((hv 1).trans h)).symm)
    simp at e

/-- The anti-automorphisms here are those of `Jacobi.Diagram.Automorphism.IsAnti`: an automorphism
of a uni-trivalent graph gives one of its Jacobi diagram, moving the half-edges alike, and one is
an anti-automorphism exactly when the other is. -/
theorem exists_graphIso_isAntiAutomorphism_iff (D : Jacobi.Diagram (Fin n) (Fin m))
    (φ : D.Automorphism) :
    ∃ f : GraphIso (ofGraph (fun _ => ()) D) (ofGraph (fun _ => ()) D),
      (∀ a, (f.toEquiv ⟨ofGraphHalfEdge n (fun _ => ()) a,
          mem_ends_ofGraph.2 ⟨a, rfl⟩⟩ : JacobiDiagram.HalfEdge (.twist 0) Unit) =
        ofGraphHalfEdge n (fun _ => ()) (φ.onHalfEdge a)) ∧
      (f.IsAntiAutomorphism ↔ φ.IsAnti) := by
  classical
  let ι := ofGraphHalfEdge (Y := Unit) n (fun _ : Fin m => ())
  let G := ofGraph (fun _ : Fin m => ()) D
  choose w hw hs using exists_onHalfEdge_inl φ
  choose s hs using hs
  have hwinj : Function.Injective w := fun a b h =>
    Sum.inl.inj (φ.onVertex.injective ((hw a).trans (h ▸ (hw b).symm)))
  let π : Fin n ≃ Fin n := Equiv.ofBijective w ⟨hwinj, Finite.surjective_of_injective hwinj⟩
  let he : Jacobi.HalfEdge (Fin n) (Fin m) ≃ G.ends :=
    Equiv.ofBijective (fun a => ⟨ι a, mem_ends_ofGraph.2 ⟨a, rfl⟩⟩)
      ⟨fun a b h => ι.injective (congrArg Subtype.val h),
        fun x => (mem_ends_ofGraph.1 x.2).imp fun a ha => Subtype.ext ha⟩
  let hv : Fin n ≃ {v : ℕ // JacobiDiagram.HalfEdge.inner v 0 ∈ G.ends} :=
    Equiv.ofBijective (fun v => ⟨v, mem_ends_ofGraph.2 ⟨Sum.inl (v, 0), rfl⟩⟩)
      ⟨fun a b h => Fin.ext (congrArg Subtype.val h), fun x => by
        obtain ⟨a, ha⟩ := mem_ends_ofGraph.1 x.2
        rcases a with ⟨v, i⟩ | l
        · exact ⟨v, Subtype.ext (JacobiDiagram.HalfEdge.inner.inj ha).1⟩
        · cases ha⟩
  let T : G.ends ≃ G.ends := he.symm.trans (φ.onHalfEdge.trans he)
  let W := hv.symm.trans (π.trans hv)
  have hT : ∀ a, T (he a) = he (φ.onHalfEdge a) := fun a => by simp [T]
  have hW : ∀ v, W (hv v) = hv (w v) := fun v => by simp [W]; rfl
  have hinner : ∀ (v : Fin n) (k : Fin 3),
      (T ⟨.inner (hv v) k, G.inner_mem (hv v) 0 k (hv v).2⟩ :
        JacobiDiagram.HalfEdge (.twist 0) Unit) = .inner (W (hv v)) (s v k) := fun v k => by
    rw [show (⟨.inner (hv v) k, G.inner_mem (hv v) 0 k (hv v).2⟩ : G.ends) =
      he (Sum.inl (v, k)) from Subtype.ext rfl, hT, hW, hs]
    rfl
  let f : GraphIso G G :=
    { toEquiv := T
      vertexEquiv := W
      map_pair := fun x y h => by
        obtain ⟨a, rfl⟩ := he.surjective x
        obtain ⟨b, rfl⟩ := he.surjective y
        have hab : D.pair a = b := ι.injective ((ofGraph_pair_apply _ D a).symm.trans h)
        rw [hT, hT, ← hab, ← φ.pair_onHalfEdge]
        exact ofGraph_pair_apply _ D _
      map_inner := fun v k => by
        obtain ⟨v, rfl⟩ := hv.surjective v
        exact ⟨_, hinner v k⟩
      map_leg := fun x y p h => by
        obtain ⟨a, rfl⟩ := he.surjective x
        rcases a with ⟨v, i⟩ | l
        · cases h
        rcases hx : φ.onHalfEdge (Sum.inr l) with ⟨v, i⟩ | l'
        · obtain ⟨u, hu⟩ := Finite.surjective_of_injective hwinj v
          have h1 := φ.vertexOf_onHalfEdge (Sum.inr l)
          rw [hx] at h1
          have h2 : φ.onVertex (Sum.inr l) = φ.onVertex (Sum.inl u) :=
            h1.symm.trans ((hw u).trans (congrArg Sum.inl hu)).symm
          cases φ.onVertex.injective h2
        · exact ⟨l', by rw [hT, hx]; rfl⟩ }
  refine ⟨f, fun a => congrArg Subtype.val (hT a), ?_⟩
  have hrev : ∀ v, ¬ f.KeepsOrder (hv v) ↔ φ.ReversesAt v := fun v => by
    have hinj : Function.Injective (s v) := fun i j h => by
      have := φ.onHalfEdge.injective ((hs v i).trans (h ▸ (hs v j).symm))
      simpa using this
    have hk : f.KeepsOrder (hv v) ↔ ∃ r, ∀ k, s v k = k + r := by
      refine exists_congr fun r => forall_congr' fun k => ?_
      rw [show (f.toEquiv ⟨.inner (hv v) k, G.inner_mem (hv v) 0 k (hv v).2⟩ :
        JacobiDiagram.HalfEdge (.twist 0) Unit) = .inner (W (hv v)) (s v k) from hinner v k]
      simp [f]
    rw [hk, ← reverses_iff_not_rotation _ hinj]
    refine forall_congr' fun i => ?_
    rw [hs, hs]
    simp [Jacobi.Diagram.next]
  unfold GraphIso.IsAntiAutomorphism Jacobi.Diagram.Automorphism.IsAnti
  rw [← Nat.card_coe_set_eq]
  exact Eq.to_iff (congrArg Odd
    (Nat.card_congr (hv.subtypeEquiv fun v => (hrev v).symm)).symm)

end TwinNotion

end JacobiDiagram.OpenSanity
