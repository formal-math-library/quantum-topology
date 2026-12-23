/-
Tests for the union of two disjoint graph claspers.
-/
import Canon.Published2.GraphClasper.Union
import Canon.Lemmas.Clasper.StackedTrees

/-!
# Tests for unions of graph claspers

The pieces of the union are those of the two claspers, those of the first one coming first, and
solid tori around the framed links of the two form solid tori around the framed link of the union.
Maps that realise surgery on the two claspers, each in a neighbourhood of its own, have a composite
that realises surgery on the union.  A union of two claspers that are not empty is not connected.
The example is an edge between two disk-leaves together with a Y-tree above it.
-/

namespace Published2.GraphClasper.UnionSanity

open Clasper Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} [T2Space M]
  {G₁ G₂ : Clasper.GraphClasper o γ} (h : Disjoint G₁.carrier G₂.carrier)

/-- The surface of the union is the union of the surfaces. -/
theorem carrier_union : (union G₁ G₂ h).carrier = G₁.carrier ∪ G₂.carrier :=
  Clasper.GraphClasper.carrier_sum _

omit [TopologicalSpace M] in
/-- The members of two families in one list are those of the first and those of the second. -/
theorem range_append {m n : ℕ} (u : Fin m → Set M) (v : Fin n → Set M) :
    range (Fin.append u v) = range u ∪ range v := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left u v i).symm⟩
    | right i => exact Or.inr ⟨i, (Fin.append_right u v i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, Fin.append_left u v i⟩
    · exact ⟨_, Fin.append_right u v i⟩

/-- The leaves, the disk-leaves, the nodes and the edges of the union are those of the two
claspers. -/
theorem range_union :
    range (union G₁ G₂ h).leaf = range G₁.leaf ∪ range G₂.leaf ∧
      range (union G₁ G₂ h).diskLeaf = range G₁.diskLeaf ∪ range G₂.diskLeaf ∧
      range (union G₁ G₂ h).node = range G₁.node ∪ range G₂.node ∧
      range (union G₁ G₂ h).edge = range G₁.edge ∪ range G₂.edge :=
  ⟨range_append _ _, range_append _ _, range_append _ _, range_append _ _⟩

/-- The edges of the first clasper come first. -/
theorem edge_union_castAdd (e : Fin G₁.numEdges) :
    (union G₁ G₂ h).edge (Fin.castAdd G₂.numEdges e) = G₁.edge e :=
  Fin.append_left _ _ e

/-- The disk-leaf of a given number is that of the first clasper, if this has so many. -/
theorem diskLeaf_union (i : Fin (union G₁ G₂ h).numDiskLeaves) (d : Fin G₁.numDiskLeaves)
    (hi : (i : ℕ) = d) : (union G₁ G₂ h).diskLeaf i = G₁.diskLeaf d := by
  obtain rfl : i = Fin.castAdd G₂.numDiskLeaves d := Fin.ext hi
  exact Fin.append_left _ _ d

/-- Solid tori around the framed links of the two claspers, in disjoint neighbourhoods, are solid
tori around the framed link of the union. -/
theorem isSurgeryTube_union {N₁ N₂ : Set M} {κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M}
    {κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M} (h₁ : G₁.IsSurgeryTube N₁ κ₁)
    (h₂ : G₂.IsSurgeryTube N₂ κ₂) (hd : Disjoint N₁ N₂) :
    (union G₁ G₂ h).IsSurgeryTube (N₁ ∪ N₂) (sumTube κ₁ κ₂) :=
  h₁.sum _ h₂ hd

/-- Surgery on the union is surgery on the first clasper followed by surgery on the second one, if
the two surgeries take place in disjoint neighbourhoods. -/
theorem isSurgeryMap_union {N₁ N₂ K₁ K₂ : Set M} {f₁ f₂ : M → M}
    {κ₁ ν₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M} {κ₂ ν₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M}
    (hκ₁ : G₁.IsSurgeryTube N₁ κ₁) (hκ₂ : G₂.IsSurgeryTube N₂ κ₂) (hd : Disjoint N₁ N₂)
    (hK₁ : IsCompact K₁) (hN₁ : K₁ ⊆ N₁) (hf₁ : ∀ p, p ∉ K₁ → f₁ p = p)
    (hK₂ : IsCompact K₂) (hN₂ : K₂ ⊆ N₂) (hf₂ : ∀ p, p ∉ K₂ → f₂ p = p)
    (h₁ : IsFramedSurgery o κ₁ o f₁ ν₁) (h₂ : IsFramedSurgery o κ₂ o f₂ ν₂) :
    (union G₁ G₂ h).IsSurgeryMap (f₂ ∘ f₁) :=
  Clasper.GraphClasper.isSurgeryMap_sum _ hκ₁ hκ₂ hd hK₁ hN₁ hf₁ hK₂ hN₂ hf₂ h₁.2 h₂.2

/-- The union is simple exactly when both claspers are. -/
theorem isSimple_union_iff : (union G₁ G₂ h).IsSimple ↔ G₁.IsSimple ∧ G₂.IsSimple := by
  have key (G : Clasper.GraphClasper o γ) :
      G.IsSimple ↔ ∀ D ∈ range G.diskLeaf, ∃ x, D ∩ γ = {x} :=
    (forall_mem_range (p := fun D => ∃ x, D ∩ γ = {x})).symm
  rw [key, key, key, (range_union h).2.1]
  simp only [mem_union, or_imp, forall_and]

/-- The union of two graph claspers that are not empty is not connected, so that it is no tree
clasper. -/
theorem not_isTree_union (h₁ : G₁.carrier.Nonempty) (h₂ : G₂.carrier.Nonempty) :
    ¬ (union G₁ G₂ h).IsTree := fun ht => by
  have hc := ht.1.isPreconnected
  rw [carrier_union] at hc
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_carrier G₁) (isCompact_carrier G₂) h
  obtain ⟨x, -, hx₁, hx₂⟩ := hc U₁ U₂ hU₁ hU₂ (union_subset_union hs₁ hs₂)
    (h₁.mono fun x hx => ⟨Or.inl hx, hs₁ hx⟩) (h₂.mono fun x hx => ⟨Or.inr hx, hs₂ hx⟩)
  exact disjoint_left.1 hd hx₁ hx₂

/-- An edge between two disk-leaves and, above it, a Y-tree with three disk-leaves have a union with
five disk-leaves, one node and four edges. -/
theorem exists_union_edge_yTree :
    ∃ h : Disjoint TreeClasper.freeEdge.carrier (TreeClasper.freeY.raise raiseMap_mem_empty).carrier,
      (union _ _ h).numLeaves = 0 ∧ (union _ _ h).numDiskLeaves = 5 ∧ (union _ _ h).numNodes = 1 ∧
        (union _ _ h).numEdges = 4 :=
  ⟨TreeClasper.apart_freeEdge_raise_freeY.disjoint_carrier, rfl, rfl, rfl, rfl⟩

end Published2.GraphClasper.UnionSanity
