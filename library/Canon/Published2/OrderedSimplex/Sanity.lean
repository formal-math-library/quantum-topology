/-
Tests for ordered simplices, their vertex sets and their faces.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Lemmas.Links2.OrderedComplex
import Canon.Published2.OrderedSimplex
import Mathlib.Data.Fintype.Sort

/-!
# Tests for ordered simplices

The vertex set determines an ordered simplex, every simplex of the complex comes from one, the
faces satisfy the simplicial identity, and for totally ordered vertices the faces are those of the
simplicial chain complex.  The examples are the standard tetrahedron and the boundary of a triangle
whose edges are oriented in a circle.
-/

namespace Published2.OrderedSimplex.Sanity

variable {V : Type*} {K : OrderedSimplicialComplex V} {n : ℕ}

/-! ### The vertex set -/

/-- A vertex of an ordered simplex is one of the entries of its list. -/
theorem mem_vertices (σ : K.OrderedSimplex n) (v : V) : v ∈ vertices σ ↔ ∃ i, σ.1 i = v := by
  simp [vertices]

/-- The vertex set of an ordered simplex is a simplex of the complex. -/
theorem vertices_mem_faces (σ : K.OrderedSimplex n) : vertices σ ∈ K.faces := by
  obtain ⟨s, hs, h⟩ := σ.2.2
  refine (K.isRelLowerSet_faces hs).2 (fun v hv => ?_) ⟨σ.1 0, (mem_vertices σ _).2 ⟨0, rfl⟩⟩
  obtain ⟨i, rfl⟩ := (mem_vertices σ v).1 hv
  exact h i

/-- An ordered `n`-simplex has `n + 1` vertices. -/
theorem card_vertices (σ : K.OrderedSimplex n) : (vertices σ).card = n + 1 := by
  simp [vertices]

/-- The ordered simplex with a given increasing list of vertices. -/
def ofVertices (t : Fin (n + 1) → V) (h : ∀ i j, i < j → K.lt (t i) (t j))
    (ht : ∃ s ∈ K.faces, ∀ i, t i ∈ s) : K.OrderedSimplex n :=
  ⟨t, h, ht⟩

/-- Every simplex of the complex with `n + 1` vertices is the vertex set of exactly one ordered
`n`-simplex: there is one way to list its vertices in increasing order. -/
theorem existsUnique_vertices_eq {s : Finset V} (hs : s ∈ K.faces) (hn : s.card = n + 1) :
    ∃! σ : K.OrderedSimplex n, vertices σ = s := by
  classical
  let r : s → s → Prop := fun a b => K.lt a b
  have : IsStrictTotalOrder s r :=
    { trichotomous := fun a b hab hba => by
        by_contra hne
        rcases K.total s hs a a.2 b b.2 (fun e => hne (Subtype.ext e)) with h | h
        exacts [hab h, hba h]
      irrefl := fun a => K.irrefl a
      trans := fun a b c => K.trans s hs a a.2 b b.2 c c.2 }
  let : LinearOrder s := linearOrderOfSTO r
  have hcard : Fintype.card s = n + 1 := by rw [Fintype.card_coe, hn]
  let e : Fin (n + 1) ≃o s := Fintype.orderIsoFinOfCardEq s hcard
  have he : ∀ i j, i < j → K.lt (e i) (e j) := fun i j h => e.lt_iff_lt.2 h
  refine ⟨ofVertices (fun i => e i) he ⟨s, hs, fun i => (e i).2⟩, ?_, ?_⟩
  · ext v
    rw [mem_vertices]
    refine ⟨?_, fun hv => ⟨e.symm ⟨v, hv⟩, by simp [ofVertices]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  · rintro τ hτ
    have hmem : ∀ i, τ.1 i ∈ s := fun i => hτ ▸ (mem_vertices τ _).2 ⟨i, rfl⟩
    let f : Fin (n + 1) ↪o s := OrderEmbedding.ofStrictMono (fun i => ⟨τ.1 i, hmem i⟩)
      fun i j h => τ.2.1 i j h
    have hf : f = e.toOrderEmbedding := by
      refine DFunLike.coe_injective ?_
      refine (f.strictMono.range_inj e.strictMono).1 ?_
      rw [show Set.range e = Set.univ from e.surjective.range_eq]
      refine Set.eq_univ_of_forall fun v => ?_
      obtain ⟨i, hi⟩ := (mem_vertices τ v).1 (hτ ▸ v.2)
      exact ⟨i, Subtype.ext hi⟩
    refine Subtype.ext (funext fun i => ?_)
    exact congrArg (fun g : Fin (n + 1) ↪o s => (g i : V)) hf

/-! ### The faces -/

/-- The face is the one used for the state spaces of labelled complexes. -/
theorem face_eq : face (K := K) (n := n) = OrderedSimplicialComplex.OrderedSimplex.face :=
  rfl

/-- The face opposite to a vertex has all the other vertices. -/
theorem vertices_face [DecidableEq V] (σ : K.OrderedSimplex (n + 1)) (i : Fin (n + 2)) :
    vertices (face σ i) = (vertices σ).erase (σ.1 i) := by
  ext v
  simp only [mem_vertices, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨fun h => i.succAbove_ne j (injective σ h), _, rfl⟩
  · rintro ⟨hv, j, rfl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = i => hv (h ▸ rfl))
    exact ⟨k, rfl⟩

/-- The simplicial identity `∂ᵢ∂ⱼσ = ∂ⱼ₋₁∂ᵢσ` for `i < j`. -/
theorem face_face (σ : K.OrderedSimplex (n + 2)) {i j : Fin (n + 2)} (h : i ≤ j) :
    face (face σ j.succ) i = face (face σ i.castSucc) j := by
  refine Subtype.ext (funext fun k => congrArg σ.1 (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def, Fin.le_def] at h ⊢
  split_ifs <;> simp_all <;> omega

/-- The vertex omitted in the face `∂ᵢσ` is the one with exactly `i` smaller vertices: the vertex
set of this face is the one that the library computes from the vertex set of `σ`. -/
theorem vertices_face_eq_faceMap (σ : K.OrderedSimplex (n + 1)) (i : Fin (n + 2)) :
    vertices (face σ i) = K.faceMap (vertices σ) i := by
  classical
  have hcard : ∀ j : Fin (n + 2), ((vertices σ).filter fun w => K.lt w (σ.1 j)).card = j := by
    intro j
    have : ((vertices σ).filter fun w => K.lt w (σ.1 j)) =
        (Finset.Iio j).map ⟨σ.1, injective σ⟩ := by
      ext w
      simp only [Finset.mem_filter, mem_vertices, Finset.mem_map, Finset.mem_Iio,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        refine ⟨k, lt_of_not_ge fun hjk => ?_, rfl⟩
        rcases hjk.eq_or_lt with rfl | hjk
        · exact K.irrefl _ hk
        · have hs := vertices_mem_faces σ
          have hm : ∀ l, σ.1 l ∈ vertices σ := fun l => (mem_vertices σ _).2 ⟨l, rfl⟩
          exact K.irrefl _ (K.trans _ hs _ (hm k) _ (hm j) _ (hm k) hk (σ.2.1 j k hjk))
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, σ.2.1 k j hk⟩
    rw [this, Finset.card_map, Fin.card_Iio]
  ext v
  rw [vertices_face, OrderedSimplicialComplex.faceMap, Finset.mem_filter, Finset.mem_erase,
    and_comm]
  refine and_congr_right fun hv => ?_
  obtain ⟨j, rfl⟩ := (mem_vertices σ v).1 hv
  have := hcard j
  simp only [ne_eq, (injective σ).eq_iff]
  rw [← Fin.val_inj, ← this]

/-- An ordered simplex is determined by its vertex set. -/
theorem vertices_injective : Function.Injective (vertices (K := K) (n := n)) := fun _ τ h =>
  (existsUnique_vertices_eq (vertices_mem_faces τ) (card_vertices τ)).unique h rfl

/-! ### Totally ordered vertices -/

section LinearOrder

variable [LinearOrder V] {L : AbstractSimplicialComplex V} {q : ℕ}

/-- The ordered simplex of a `q`-simplex of a complex with totally ordered vertices. -/
def ofSimplex (s : L.Simplex q) :
    (OrderedComplex.ofLinearOrder L.toPreAbstractSimplicialComplex).OrderedSimplex q :=
  ofVertices s.vertex (fun i j h => ⟨s.vertex.strictMono h, s.vertices, s.mem, s.vertex_mem i,
    s.vertex_mem j⟩) ⟨s.vertices, s.mem, s.vertex_mem⟩

/-- It has the same vertices. -/
theorem vertices_ofSimplex (s : L.Simplex q) : vertices (ofSimplex s) = s.vertices := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨i, rfl⟩ := (mem_vertices _ v).1 hv
    exact s.vertex_mem i
  · rw [card_vertices, s.card_eq]

/-- These are all the ordered simplices of the complex. -/
theorem bijective_ofSimplex : Function.Bijective (ofSimplex (L := L) (q := q)) := by
  refine ⟨fun s t h => AbstractSimplicialComplex.Simplex.ext ?_, fun σ => ?_⟩
  · rw [← vertices_ofSimplex, h, vertices_ofSimplex]
  · exact ⟨⟨vertices σ, vertices_mem_faces σ, card_vertices σ⟩,
      vertices_injective (vertices_ofSimplex _)⟩

/-- Their faces are the ones that appear in the simplicial chain complex. -/
theorem face_ofSimplex (s : L.Simplex (q + 1)) (m : Fin (q + 2)) :
    face (ofSimplex s) m = ofSimplex (s.deleteVertex m) := by
  refine vertices_injective ?_
  rw [vertices_face, vertices_ofSimplex, vertices_ofSimplex]
  rfl

end LinearOrder

/-! ### Examples -/

/-- The standard tetrahedron, all of whose sets of vertices are simplices. -/
def fullTetrahedron : OrderedSimplicialComplex (Fin 4) :=
  OrderedComplex.ofLinearOrder ⊤

/-- The standard ordered tetrahedron `(0123)`. -/
def tetrahedron : fullTetrahedron.OrderedSimplex 3 :=
  ofVertices id (fun i j h => ⟨h, {i, j}, Finset.insert_nonempty _ _, by simp, by simp⟩)
    ⟨Finset.univ, Finset.univ_nonempty, fun i => Finset.mem_univ i⟩

/-- Its faces are `(123)`, `(023)`, `(013)` and `(012)`. -/
theorem face_tetrahedron :
    (face tetrahedron 0).1 = ![1, 2, 3] ∧ (face tetrahedron 1).1 = ![0, 2, 3] ∧
      (face tetrahedron 2).1 = ![0, 1, 3] ∧ (face tetrahedron 3).1 = ![0, 1, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- The boundary of a triangle with its edges oriented in a circle, `0 < 1`, `1 < 2` and `2 < 0`:
the three orders agree on the common vertices although no order of all vertices induces them. -/
def cyclicTriangle : OrderedSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht =>
    ⟨ht, (Finset.card_le_card hts).trans hs.2⟩⟩
  lt v w := w = v + 1
  exists_mem_of_lt {v w} _ := ⟨{v, w}, ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩,
    by simp, by simp⟩
  irrefl := by decide
  trans s hs u hu v hv w hw h h' := by
    subst h h'
    have key : ∀ u : Fin 3, 2 < ({u, u + 1, u + 1 + 1} : Finset (Fin 3)).card := by decide
    exact absurd (Finset.card_le_card (s := {u, u + 1, u + 1 + 1}) (t := s) (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hv, hw⟩)) (not_le.2 (hs.2.trans_lt (key u)))
  total _ _ v _ w _ := by
    have key : ∀ v w : Fin 3, v ≠ w → w = v + 1 ∨ v = w + 1 := by decide
    exact key v w

/-- The edge between `2` and `0` starts at `2`. -/
theorem vertices_cyclicTriangle (σ : cyclicTriangle.OrderedSimplex 1)
    (h : vertices σ = {0, 2}) : σ.1 = ![2, 0] := by
  have h01 : σ.1 1 = σ.1 0 + 1 := σ.2.1 0 1 (by decide)
  have h0 : σ.1 0 ∈ vertices σ := (mem_vertices σ _).2 ⟨0, rfl⟩
  have h1 : σ.1 1 ∈ vertices σ := (mem_vertices σ _).2 ⟨1, rfl⟩
  rw [h] at h0 h1
  have key : ∀ a : Fin 3, a ∈ ({0, 2} : Finset (Fin 3)) → a + 1 ∈ ({0, 2} : Finset (Fin 3)) →
      a = 2 := by decide
  have h2 : σ.1 0 = 2 := key _ h0 (h01 ▸ h1)
  funext i
  fin_cases i
  · exact h2
  · exact h01.trans (by rw [h2]; rfl)

/-- There is no triangle. -/
theorem isEmpty_cyclicTriangle : IsEmpty (cyclicTriangle.OrderedSimplex 2) :=
  ⟨fun σ => absurd (vertices_mem_faces σ).2 (by rw [card_vertices]; decide)⟩

end Published2.OrderedSimplex.Sanity
