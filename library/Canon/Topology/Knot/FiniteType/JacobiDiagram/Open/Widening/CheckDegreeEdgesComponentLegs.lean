import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Mathlib.Data.Fin.Tuple.Sort

namespace JacobiDiagram.OpenWidening.DegreeEdgesComponentLegs

open JacobiDiagram

theorem reach_subset {D : JacobiDiagram (.twist 0) Unit} {e₀ b : HalfEdge (.twist 0) Unit}
    (h₀ : e₀ ∈ D.ends) (h : Relation.ReflTransGen D.Adj e₀ b) : b ∈ D.ends := by
  induction h with
  | refl => exact h₀
  | tail _ hab ih =>
    rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
    · by_contra hn
      exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) ih
    · exact D.inner_mem v k k' ih

theorem adj_symm {D : JacobiDiagram (.twist 0) Unit} {a b : HalfEdge (.twist 0) Unit}
    (h : D.Adj a b) : D.Adj b a := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact Or.inl (D.pair_pair a).symm
  · exact Or.inr ⟨v, k', k, rfl, rfl⟩

theorem hasComponentLegs_of_reach {D : JacobiDiagram (.twist 0) Unit}
    {e₀ : HalfEdge (.twist 0) Unit} (h₀ : e₀ ∈ D.ends)
    (hr : ∀ e ∈ D.ends, Relation.ReflTransGen D.Adj e₀ e) :
    D.HasComponentLegs {D.legs.card} ∧
      (∀ ℓ ∈ D.ends, ℓ.isInner = false → D.IsBoundaryConnected) := by
  have hsymm : ∀ {a b}, Relation.ReflTransGen D.Adj a b → Relation.ReflTransGen D.Adj b a :=
    fun h => by
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.head (adj_symm hab)
  have hback : ∀ e ∈ D.ends, Relation.ReflTransGen D.Adj e e₀ := fun e he => hsymm (hr e he)
  have hC : D.components = {(D.ends : Set (HalfEdge (.twist 0) Unit))} := by
    ext S
    simp only [components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact Set.ext fun b => ⟨fun hb => reach_subset he hb,
        fun hb => (hback e he).trans (hr b hb)⟩
    · rintro rfl
      exact ⟨e₀, h₀, Set.ext fun b => ⟨fun hb => hr b hb, fun hb => reach_subset h₀ hb⟩⟩
  refine ⟨?_, fun ℓ hℓ hi e he => ⟨ℓ, hi, (hback e he).trans (hr ℓ hℓ)⟩⟩
  have hmem : (D.ends : Set (HalfEdge (.twist 0) Unit)) ∈ D.components := by
    rw [hC]; exact Set.mem_singleton _
  have hT : ∀ T, T ∈ D.components → T = (D.ends : Set (HalfEdge (.twist 0) Unit)) :=
    fun T h => by rw [hC] at h; exact h
  change ∃ c : Fin 1 ≃ D.components,
    Finset.univ.val.map
      (fun i => ((c i : Set (HalfEdge (.twist 0) Unit)) ∩ ↑D.legs).ncard) = {D.legs.card}
  refine ⟨⟨fun _ => ⟨_, hmem⟩, fun _ => 0, fun i => Subsingleton.elim _ _,
    fun S => Subtype.ext (hT S.1 S.2).symm⟩, ?_⟩
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  show {((D.ends : Set (HalfEdge (.twist 0) Unit)) ∩ ↑D.legs).ncard} =
    ({D.legs.card} : Multiset ℕ)
  rw [← Finset.coe_inter, Set.ncard_coe_finset,
    Finset.inter_eq_right.2 (show D.legs ⊆ D.ends from Finset.filter_subset _ _)]

theorem tripod_reach : ∀ e ∈ (tripod fun _ : Fin 3 => ()).ends,
    Relation.ReflTransGen (tripod fun _ : Fin 3 => ()).Adj (.inner 0 0) e := by
  intro e he
  have a : ∀ k, Relation.ReflTransGen (tripod fun _ : Fin 3 => ()).Adj (.inner 0 0)
      (.inner 0 k) := fun k => .single (Or.inr ⟨0, 0, k, rfl, rfl⟩)
  simp only [tripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a 0
  · exact a 1
  · exact a 2
  · exact (a 0).tail (Or.inl (by decide))
  · exact (a 1).tail (Or.inl (by decide))
  · exact (a 2).tail (Or.inl (by decide))

theorem wheel_three_reach : ∀ e ∈ (wheel 3).ends,
    Relation.ReflTransGen (wheel 3).Adj (.inner 0 0) e := by
  intro e he
  have hE : (wheel 3).ends = {.inner 0 0, .inner 0 1, .inner 0 2, .leg () 0, .inner 1 0,
      .inner 1 1, .inner 1 2, .leg () 1, .inner 2 0, .inner 2 1, .inner 2 2, .leg () 2} := by
    decide
  have a0 : ∀ k, Relation.ReflTransGen (wheel 3).Adj (.inner 0 0) (.inner 0 k) :=
    fun k => .single (Or.inr ⟨0, 0, k, rfl, rfl⟩)
  have a1 : ∀ k, Relation.ReflTransGen (wheel 3).Adj (.inner 0 0) (.inner 1 k) :=
    fun k => ((a0 1).tail (c := .inner 1 2) (Or.inl (by decide))).tail
      (Or.inr ⟨1, 2, k, rfl, rfl⟩)
  have a2 : ∀ k, Relation.ReflTransGen (wheel 3).Adj (.inner 0 0) (.inner 2 k) :=
    fun k => ((a1 1).tail (c := .inner 2 2) (Or.inl (by decide))).tail
      (Or.inr ⟨2, 2, k, rfl, rfl⟩)
  rw [hE] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a0 0
  · exact a0 1
  · exact a0 2
  · exact (a0 0).tail (Or.inl (by decide))
  · exact a1 0
  · exact a1 1
  · exact a1 2
  · exact (a1 0).tail (Or.inl (by decide))
  · exact a2 0
  · exact a2 1
  · exact a2 2
  · exact (a2 0).tail (Or.inl (by decide))

theorem tripod_vertices_degree_edges :
    ((tripod fun _ : Fin 3 => ()).ends.filter (·.isInner)).card / 3 +
        (tripod fun _ : Fin 3 => ()).legs.card = 4 ∧
      (tripod fun _ : Fin 3 => ()).degree = 2 ∧
      (tripod fun _ : Fin 3 => ()).ends.card / 2 = 3 ∧
      (tripod fun _ : Fin 3 => ()).degree ≠ (tripod fun _ : Fin 3 => ()).ends.card / 2 := by
  decide

theorem wheel_three_vertices_degree_edges :
    ((wheel 3).ends.filter (·.isInner)).card / 3 + (wheel 3).legs.card = 6 ∧
      (wheel 3).degree = 3 ∧ (wheel 3).ends.card / 2 = 6 ∧
      (wheel 3).degree ≠ (wheel 3).ends.card / 2 := by
  decide

theorem tripod_hasComponentLegs :
    (tripod fun _ : Fin 3 => ()).HasComponentLegs {3} ∧
      ¬ (tripod fun _ : Fin 3 => ()).HasComponentLegs {1, 2} := by
  have h := (hasComponentLegs_of_reach (by decide) tripod_reach).1
  rw [show (tripod fun _ : Fin 3 => ()).legs.card = 3 by decide] at h
  refine ⟨h, ?_⟩
  rintro ⟨c, -⟩
  obtain ⟨d, -⟩ := h
  have h2 := Nat.card_congr (c.trans d.symm)
  simp at h2

theorem wheel_three_hasComponentLegs :
    (wheel 3).HasComponentLegs {3} ∧ ¬ (wheel 3).HasComponentLegs {1, 1, 1} := by
  have h := (hasComponentLegs_of_reach (by decide) wheel_three_reach).1
  rw [show (wheel 3).legs.card = 3 by decide] at h
  refine ⟨h, ?_⟩
  rintro ⟨c, -⟩
  obtain ⟨d, -⟩ := h
  have h2 := Nat.card_congr (c.trans d.symm)
  simp at h2

theorem tripod_mem_gradedParts :
    RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ (tripod fun _ : Fin 3 => ())) ∈
        JacobiAlgebra.legGradedPart ℚ Unit 2 3 ∧
      RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ (tripod fun _ : Fin 3 => ())) ∈
        JacobiAlgebra.componentGradedPart ℚ Unit 2 {3} := by
  have hbc := (hasComponentLegs_of_reach (by decide) tripod_reach).2 (.leg () 0) (by decide) rfl
  exact ⟨Submodule.subset_span ⟨_, ⟨hbc, by decide, by decide⟩, rfl⟩,
    Submodule.subset_span ⟨_, ⟨hbc, by decide, tripod_hasComponentLegs.1⟩, rfl⟩⟩

theorem wheel_three_mem_gradedParts :
    RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ (wheel 3)) ∈
        JacobiAlgebra.legGradedPart ℚ Unit 3 3 ∧
      RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ (wheel 3)) ∈
        JacobiAlgebra.componentGradedPart ℚ Unit 3 {3} := by
  have hbc :=
    (hasComponentLegs_of_reach (by decide) wheel_three_reach).2 (.leg () 0) (by decide) rfl
  exact ⟨Submodule.subset_span ⟨_, ⟨hbc, by decide, by decide⟩, rfl⟩,
    Submodule.subset_span ⟨_, ⟨hbc, by decide, wheel_three_hasComponentLegs.1⟩, rfl⟩⟩

theorem foot_mem_legs {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) (h : HalfEdge.foot j t ∈ D.ends) :
    HalfEdge.foot j t ∈ D.legs :=
  Finset.mem_filter.2 ⟨h, rfl⟩

theorem hasComponentLegs_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (κ : Multiset ℕ) :
    D.HasComponentLegs κ ↔ ∃ c : Fin (Multiset.card κ) ≃ D.components,
      Monotone (fun i => ((c i : Set (HalfEdge X Y)) ∩ ↑D.legs).ncard) ∧
        Finset.univ.val.map (fun i => ((c i : Set (HalfEdge X Y)) ∩ ↑D.legs).ncard) = κ := by
  constructor
  · rintro ⟨c, hc⟩
    let f : Fin (Multiset.card κ) → ℕ := fun i => ((c i : Set (HalfEdge X Y)) ∩ ↑D.legs).ncard
    refine ⟨(Tuple.sort f).trans c, Tuple.monotone_sort f, Eq.trans ?_ hc⟩
    show Multiset.map (f ∘ Tuple.sort f) Finset.univ.val = Multiset.map f Finset.univ.val
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc⟩

end JacobiDiagram.OpenWidening.DegreeEdgesComponentLegs
