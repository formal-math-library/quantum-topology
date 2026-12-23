/-
Tests for disconnected simplicial complexes.
-/
import Canon.Published.SimplicialComplex.Disconnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for disconnected simplicial complexes

* A complex is disconnected if and only if a set of points contains one of its vertices, misses
  another one, and contains every simplex that it meets.
* It is disconnected if and only if two of its vertices are not joined by a path of edges.
* A finite complex in a topological vector space is disconnected if and only if its polyhedron is a
  disconnected space.
* Two points form a disconnected complex; a segment, a full simplex and the empty complex are not
  disconnected.
-/

namespace Published.SimplicialComplex

namespace DisconnectedSanity

open Relation

section Abstract

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- Non-example. The complex without simplices is not disconnected. -/
theorem not_isDisconnected_bot : ¬ IsDisconnected (⊥ : PreAbstractSimplicialComplex V) := by
  rintro ⟨L, M, hL, -, -, h⟩
  exact hL (le_bot_iff.1 (h ▸ le_sup_left))

/-- A non-empty complex has a vertex. -/
theorem exists_vertex (hK : K ≠ ⊥) : ∃ v, {v} ∈ K.faces := by
  by_contra! h
  refine hK (PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem fun s hs => ?_))
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  exact h v ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))

/-- Property. A complex is disconnected as soon as its simplices fall into two non-empty classes
such that every face of a simplex lies in the class of the simplex. -/
theorem isDisconnected_of_forall_subset {p : Finset V → Prop}
    (hp : ∀ s ∈ K.faces, ∀ t ∈ K.faces, t ⊆ s → (p t ↔ p s))
    (h₁ : ∃ s ∈ K.faces, p s) (h₂ : ∃ s ∈ K.faces, ¬ p s) : IsDisconnected K := by
  have low : ∀ {s t : Finset V}, s ∈ K.faces → t ⊆ s → t.Nonempty → t ∈ K.faces :=
    fun hs hts ht => (K.isRelLowerSet_faces hs).2 hts ht
  refine ⟨⟨{s | s ∈ K.faces ∧ p s}, fun s hs => ⟨(K.isRelLowerSet_faces hs.1).1,
      fun t hts ht => ⟨low hs.1 hts ht, (hp s hs.1 t (low hs.1 hts ht) hts).2 hs.2⟩⟩⟩,
    ⟨{s | s ∈ K.faces ∧ ¬ p s}, fun s hs => ⟨(K.isRelLowerSet_faces hs.1).1,
      fun t hts ht => ⟨low hs.1 hts ht, fun h => hs.2 ((hp s hs.1 t (low hs.1 hts ht) hts).1 h)⟩⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := h₁
    exact fun h => (congrArg (s ∈ ·.faces) h).mp hs
  · obtain ⟨s, hs⟩ := h₂
    exact fun h => (congrArg (s ∈ ·.faces) h).mp hs
  · exact PreAbstractSimplicialComplex.ext
      (Set.eq_empty_of_forall_notMem fun s hs => hs.2.2 hs.1.2)
  · exact PreAbstractSimplicialComplex.ext (Set.ext fun s =>
      ⟨fun hs => hs.elim And.left And.left, fun hs => (em (p s)).imp (⟨hs, ·⟩) (⟨hs, ·⟩)⟩)

/-- Property. The complex `K` is disconnected if and only if some set of points contains a vertex of
`K`, misses a vertex of `K`, and contains each simplex of `K` that it meets. -/
theorem isDisconnected_iff_exists_set :
    IsDisconnected K ↔ ∃ S : Set V, (∃ v ∈ S, {v} ∈ K.faces) ∧ (∃ v ∉ S, {v} ∈ K.faces) ∧
      ∀ s ∈ K.faces, (∃ v ∈ s, v ∈ S) → ↑s ⊆ S := by
  constructor
  · rintro ⟨L, M, hL, hM, h, rfl⟩
    have hLM : ∀ {s : Finset V}, s ∈ L.faces → s ∉ M.faces := fun {s} hs hs' => by
      have hs : s ∈ (L ⊓ M).faces := ⟨hs, hs'⟩
      rwa [h] at hs
    have low : ∀ (N : PreAbstractSimplicialComplex V) {s : Finset V} {v : V}, s ∈ N.faces → v ∈ s →
        {v} ∈ N.faces := fun N s v hs hv => (N.isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨v, hv⟩ := exists_vertex hL
    obtain ⟨w, hw⟩ := exists_vertex hM
    refine ⟨{v : V | ({v} : Finset V) ∈ L.faces}, ⟨v, hv, Or.inl hv⟩,
      ⟨w, fun h => hLM h hw, Or.inr hw⟩, ?_⟩
    rintro s (hs | hs) ⟨x, hxs, hx⟩ y hy
    · exact low L hs hy
    · exact absurd (low M hs hxs) (hLM hx)
  · rintro ⟨S, ⟨v, hv, hvK⟩, ⟨w, hw, hwK⟩, hS⟩
    refine isDisconnected_of_forall_subset (p := fun s => ↑s ⊆ S) (fun s hs t ht hts =>
      ⟨fun h => ?_, fun h => (Finset.coe_subset.2 hts).trans h⟩) ⟨{v}, hvK, by simpa using hv⟩
      ⟨{w}, hwK, by simpa using hw⟩
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces ht).1
    exact hS s hs ⟨x, hts hx, h hx⟩

/-- Property. The complex `K` is disconnected if and only if it has two vertices that are not joined
by a path of edges. -/
theorem isDisconnected_iff_exists_not_reflTransGen [DecidableEq V] :
    IsDisconnected K ↔ ∃ v w, {v} ∈ K.faces ∧ {w} ∈ K.faces ∧
      ¬ ReflTransGen (fun a b => {a, b} ∈ K.faces) v w := by
  rw [isDisconnected_iff_exists_set]
  constructor
  · rintro ⟨S, ⟨v, hv, hvK⟩, ⟨w, hw, hwK⟩, hS⟩
    refine ⟨v, w, hvK, hwK, fun h => hw ?_⟩
    clear hw hwK
    induction h with
    | refl => exact hv
    | @tail b c _ hbc ih => exact hS _ hbc ⟨b, by simp, ih⟩ (by simp)
  · rintro ⟨v, w, hv, hw, h⟩
    refine ⟨{x : V | ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K.faces) v x},
      ⟨v, .refl, hv⟩, ⟨w, h, hw⟩, ?_⟩
    rintro s hs ⟨x, hxs, hx⟩ y hy
    refine ReflTransGen.tail hx ((K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _))
    exact Finset.insert_subset hxs (Finset.singleton_subset_iff.2 hy)

/-- Non-example. The complex of all non-empty finite sets of points is not disconnected. -/
theorem not_isDisconnected_top : ¬ IsDisconnected (⊤ : PreAbstractSimplicialComplex V) := by
  classical
  rw [isDisconnected_iff_exists_not_reflTransGen]
  rintro ⟨v, w, -, -, h⟩
  exact h (.single (Finset.insert_nonempty _ _))

/-- Example. Two points form a disconnected complex. -/
theorem isDisconnected_two_points {K : PreAbstractSimplicialComplex (Fin 2)}
    (hK : K.faces = {{0}, {1}}) : IsDisconnected K := by
  rw [isDisconnected_iff_exists_set]
  exact ⟨{0}, ⟨0, rfl, by simp [hK]⟩, ⟨1, by simp, by simp [hK]⟩, by simp [hK]⟩

end Abstract

section Geometric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : Geometry.SimplicialComplex ℝ E}

/-- Property. A finite simplicial complex in a topological vector space is disconnected if and only
if its polyhedron is a disconnected space. -/
theorem isDisconnected_iff_not_isPreconnected_space (hK : K.faces.Finite) :
    IsDisconnected K.toPreAbstractSimplicialComplex ↔ ¬ IsPreconnected K.space := by
  classical
  constructor
  · rintro ⟨L, M, hL, hM, h, hLM⟩ hc
    have hf : ∀ s, s ∈ K.faces ↔ s ∈ L.faces ∨ s ∈ M.faces := fun s =>
      (Set.ext_iff.1 (congrArg PreAbstractSimplicialComplex.faces hLM) s).symm
    have closed : ∀ N : PreAbstractSimplicialComplex E, N.faces ⊆ K.faces →
        IsClosed (⋃ s ∈ N.faces, convexHull ℝ (s : Set E)) := fun N hN =>
      (hK.subset hN).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
    have meets : ∀ N : PreAbstractSimplicialComplex E, N.faces ⊆ K.faces → N ≠ ⊥ →
        (K.space ∩ ⋃ s ∈ N.faces, convexHull ℝ (s : Set E)).Nonempty := fun N hN h0 => by
      obtain ⟨v, hv⟩ := exists_vertex h0
      exact ⟨v, K.vertices_subset_space (hN hv), Set.mem_biUnion hv (by simp)⟩
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hc _ _
      (closed L fun s hs => (hf s).2 (Or.inl hs)) (closed M fun s hs => (hf s).2 (Or.inr hs))
      (Set.iUnion₂_subset fun s hs x hx => ((hf s).1 hs).imp (Set.mem_biUnion · hx)
        (Set.mem_biUnion · hx))
      (meets L (fun s hs => (hf s).2 (Or.inl hs)) hL)
      (meets M (fun s hs => (hf s).2 (Or.inr hs)) hM)
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx'
    have hst := K.inter_subset_convexHull ((hf s).2 (Or.inl hs)) ((hf t).2 (Or.inr ht)) ⟨hxs, hxt⟩
    obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.1 ⟨x, hst⟩
    have hv : {v} ∈ (L ⊓ M).faces :=
      ⟨(L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hvs)
          (Finset.singleton_nonempty v),
        (M.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hvt)
          (Finset.singleton_nonempty v)⟩
    rwa [h] at hv
  · contrapose!
    intro h
    refine IsPreconnected.biUnion_of_reflTransGen
      (fun s _ => (convex_convexHull ℝ _).isPreconnected) fun s hs t ht => ?_
    by_contra hst
    refine h (isDisconnected_of_forall_subset (K := K.toPreAbstractSimplicialComplex)
      (p := ReflTransGen (fun i j : Finset E => (convexHull ℝ (i : Set E) ∩ convexHull ℝ j).Nonempty
        ∧ i ∈ K.faces) s) (fun a ha b hb hba => ?_) ⟨s, hs, .refl⟩ ⟨t, ht, hst⟩)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hb
    have hab : v ∈ convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E) :=
      ⟨subset_convexHull ℝ _ (hba hv), subset_convexHull ℝ _ hv⟩
    exact ⟨fun h => h.tail ⟨⟨v, hab.2, hab.1⟩, hb⟩, fun h => h.tail ⟨⟨v, hab⟩, ha⟩⟩

end Geometric

end DisconnectedSanity

end Published.SimplicialComplex
