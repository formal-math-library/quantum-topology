import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.FatSubdivision
import Canon.Published2.FatGraph.Subdivision

/-!
# Tests for the subdivision of a fat graph

* The subdivision has the same faces, with the same marks, and the same Euler characteristic.
* The identity cuts no edge and gives the fat graph back.
* The rose with two petals on the torus, subdivided along `a ↦ b a b⁻¹ a`, `b ↦ a`.
-/

namespace Published2.FatGraph.SubdivisionSanity

section

variable {V L W K : Type*} (Γ : FatGraph V L) {Δ : LinkGraph W K} (f : GraphMap Γ.toLinkGraph Δ)
  (hf : ∀ e, f.onEdge e ≠ [])

/-- Property. After the last piece of a link comes, at its end, the last piece of the next link. -/
theorem next_last (s : f.Strand) (h : s.index + 1 = (f.onEdge s.edge).length) :
    ((subdivision Γ f hf).next s).edge = Γ.next s.edge ∧
      ((subdivision Γ f hf).next s).index + 1 = (f.onEdge (Γ.next s.edge)).length := by
  have := List.length_pos_iff.2 (hf (Γ.next s.edge))
  rw [← f.eq_lastStrand hf s (by omega), next_lastStrand]
  refine ⟨rfl, ?_⟩
  dsimp only [GraphMap.lastStrand]
  omega

/-- Property. At a cut two pieces of an edge end, one from each side. -/
theorem next_cut (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    ((subdivision Γ f hf).next s).edge = Γ.reverse s.edge ∧
      (subdivision Γ f hf).next ((subdivision Γ f hf).next s) = s := by
  rw [next_of_lt Γ f hf s h, next_of_lt Γ f hf _ (f.otherStrand_lt s h)]
  exact ⟨rfl, f.otherStrand_otherStrand s h⟩

/-- Property. The faces stay the same: the face of a piece is that of its edge, and the same faces
are marked. -/
theorem exists_faceEquiv : ∃ φ : Face (subdivision Γ f hf) ≃ Face Γ,
    (∀ s, φ (faceOf (subdivision Γ f hf) s) = faceOf Γ s.edge) ∧
      ∀ p, φ p ∈ Γ.markedPlaquette ↔ p ∈ (subdivision Γ f hf).markedPlaquette :=
  ⟨faceEquiv Γ f hf, fun _ => rfl, faceEquiv_mem_markedPlaquette Γ f hf⟩

/-- Property. The surface keeps its Euler characteristic. -/
theorem eulerChar_eq : eulerChar (subdivision Γ f hf) = eulerChar Γ :=
  eulerChar_subdivision Γ f hf

/-- Give-back. The identity cuts no edge: each link is its own piece. -/
theorem subdivision_id (e : L) :
    let Γ' := subdivision Γ (GraphMap.id Γ.toLinkGraph) fun _ => List.cons_ne_nil _ _
    Γ'.next ⟨e, 0, Nat.one_pos⟩ = ⟨Γ.next e, 0, Nat.one_pos⟩ ∧
      Γ'.reverse ⟨e, 0, Nat.one_pos⟩ = ⟨Γ.reverse e, 0, Nat.one_pos⟩ ∧
        Γ'.target ⟨e, 0, Nat.one_pos⟩ = .inl (Γ.target e) :=
  ⟨rfl, rfl, rfl⟩

end

/-- The rose with two petals on the torus: the ends of the petals alternate. -/
def torusRose : FatGraph Unit (Bool × Bool) where
  toLinkGraph := Graph.rose Bool
  next :=
    { toFun := fun e => (!e.1, e.1 ^^ e.2)
      invFun := fun e => (!e.1, e.1 == e.2)
      left_inv := by decide
      right_inv := by decide }
  target_next _ := rfl
  sameCycle i j _ := by revert i j; decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- Value. The rose on the torus has one face, and the Euler characteristic `0`. -/
theorem eulerChar_torusRose : eulerChar torusRose = 0 := by
  have h : Nat.card torusRose.Plaquette = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨torusRose.plaquetteOf (false, true)⟩⟩
    have h : ∀ i j, torusRose.facePerm.SameCycle i j := by decide
    rintro (i | x) (j | y)
    · exact congrArg Sum.inl (Quotient.inductionOn₂ i j fun i j => Quotient.sound (h i j))
    · exact absurd rfl (y.2 (false, true))
    · exact absurd rfl (x.2 (false, true))
    · exact absurd rfl (x.2 (false, true))
  rw [eulerChar, _root_.FatGraph.eulerChar, h]
  simp

/-- No petal is taken to the vertex. -/
theorem exampleMap_ne_nil (e : Bool × Bool) : GraphMap.exampleMap.onEdge e ≠ [] := by
  obtain ⟨_ | _, _ | _⟩ := e <;> exact List.cons_ne_nil _ _

/-- Example. On the torus the petal `a` is cut into four pieces. The last one is followed, at the
vertex of the rose, by the petal `b`, and the first one, at the first cut, by the third piece of
`a⁻¹`. -/
theorem next_torusRose :
    (subdivision torusRose GraphMap.exampleMap exampleMap_ne_nil).next
        ⟨(false, true), 3, by decide⟩ = ⟨(true, true), 0, by decide⟩ ∧
      (subdivision torusRose GraphMap.exampleMap exampleMap_ne_nil).next
        ⟨(false, true), 0, by decide⟩ = ⟨(false, false), 2, by decide⟩ :=
  ⟨rfl, rfl⟩

end Published2.FatGraph.SubdivisionSanity
