/-
Developments modelled on systems of lifted tetrahedra.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Moved
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Pairing

/-!
# Developments over systems of tetrahedra

A system of tetrahedra with vertices among the sites is a set of nodes, carried along by the
group, in which each triangle of each node has at most one mate.  A development is modelled on it
when its lifted tetrahedra are the nodes and neighbours are mates.  Two developments modelled on
one system correspond.

## Main definitions

* `SpineCalculus.CellFlips.IsNodeSystem`, `SpineCalculus.CellFlips.IsNodeModel`

## Main results

* `SpineCalculus.CellFlips.isNodeSystem_layout`: an equivariant layout gives a system.
* `SpineCalculus.CellFlips.exists_isLiftIso_of_isNodeModel`: models of one system correspond.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open Hyperbolic Hyperbolic.SiteCells
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]

/-- A node is solid if a translate is. -/
theorem isLeft_of_moveNode (g : G) (u : Node ι) (h : (moveNode g u).isLeft) :
    u.isLeft := by
  rcases u with x | x <;> simp_all [moveNode]

variable (G) in
/-- The nodes in `ok` with the vertices `vs` form a system for the relation `R` of mates. -/
structure IsNodeSystem (ok : Node ι → Prop) (vs : Node ι → Finset ι)
    (R : Node ι → Node ι → Finset ι → Prop) : Prop where
  ok_move : ∀ (g : G) u, ok u → ok (moveNode g u) ∧ vs (moveNode g u) = (vs u).image (g • ·)
  rel_move : ∀ (g : G) u v t, R u v t → R (moveNode g u) (moveNode g v) (t.image (g • ·))
  unique : ∀ u v v' t, ok u → t ⊆ vs u → t.card = 3 → R u v t → R u v' t → v = v'

variable {M : Type*} [TopologicalSpace M] {T T' : GluedTetrahedra M}

/-- The lifted tetrahedra of the development are the nodes of the system, neighbours being
mates. -/
structure IsNodeModel (D : Development T G ι) (node : T.Tet → Node ι) (ok : Node ι → Prop)
    (vs : Node ι → Finset ι) (R : Node ι → Node ι → Finset ι → Prop) : Prop where
  injective : ∀ t, Function.Injective (D.vertex t)
  ok_node : ∀ t, ok (node t)
  verts : ∀ t, vs (node t) = Finset.univ.image (D.vertex t)
  existsUnique : ∀ u, ok u → ∃! z : G × T.Tet, moveNode z.1 (node z.2) = u
  mate : ∀ t b, R (node t) (moveNode (D.deck t b) (node (T.neighbourSide t b).1))
    ((Finset.univ.erase b).image (D.vertex t))

/-- An equivariant layout gives a system. -/
theorem isNodeSystem_layout {S : Sites ι} {ρ : S.Action G} {L : Layout ι} (hL : IsLayout S L)
    (hE : L.IsEquivariant ρ) : IsNodeSystem G (L.IsTet S) L.verts (L.Mate S) :=
  ⟨fun g _ hu => hE.isTet hu g, fun g _ _ _ h => hE.mate hL h g,
    fun _ _ _ _ hu ht h3 h h' => (hL.existsUnique_mate hu ht h3).unique h h'⟩

variable {ok : Node ι → Prop} {vs : Node ι → Finset ι} {R : Node ι → Node ι → Finset ι → Prop}
  {D : Development T G ι} {D' : Development T' G ι} {node : T.Tet → Node ι}
  {node' : T'.Tet → Node ι}

/-- The vertices of the node of a lifted tetrahedron. -/
theorem IsNodeModel.node_spec (hR : IsNodeSystem G ok vs R) (hD : IsNodeModel D node ok vs R)
    (z : G × T.Tet) : ok (moveNode z.1 (node z.2)) ∧
      vs (moveNode z.1 (node z.2)) = PolygonFlips.tetVerts D.liftVert z := by
  obtain ⟨h1, h2⟩ := hR.ok_move z.1 _ (hD.ok_node z.2)
  refine ⟨h1, ?_⟩
  rw [h2, hD.verts, Finset.image_image]
  rfl

/-- **Models of one system correspond**: an equivariant isomorphism of lifted tetrahedra keeps
the nodes. -/
theorem exists_isLiftIso_of_isNodeModel (hR : IsNodeSystem G ok vs R)
    (hD : IsNodeModel D node ok vs R) (hD' : IsNodeModel D' node' ok vs R) :
    ∃ Φ : G × T.Tet ≃ G × T'.Tet, Development.IsLiftIso D D' Φ ∧
      (∀ (γ : G) z, Φ (γ * z.1, z.2) = (γ * (Φ z).1, (Φ z).2)) ∧
      ∀ z, moveNode (Φ z).1 (node' (Φ z).2) = moveNode z.1 (node z.2) := by
  choose f hf huniq using fun z : G × T.Tet => hD'.existsUnique _ (hD.node_spec hR z).1
  choose f' hf' huniq' using fun z : G × T'.Tet => hD.existsUnique _ (hD'.node_spec hR z).1
  let Φ : G × T.Tet ≃ G × T'.Tet :=
    { toFun := f
      invFun := f'
      left_inv := fun z => (huniq' (f z) z (hf z).symm).symm
      right_inv := fun z => (huniq (f' z) z (hf' z).symm).symm }
  have hverts : ∀ z, PolygonFlips.tetVerts D'.liftVert (Φ z) = PolygonFlips.tetVerts D.liftVert z :=
    fun z => (hD'.node_spec hR (Φ z)).2.symm.trans
      ((congrArg vs (hf z)).trans (hD.node_spec hR z).2)
  refine ⟨Φ, ⟨hD.injective, hD'.injective, hverts, ?_⟩, fun γ z => (huniq (γ * z.1, z.2) _ ?_).symm,
    hf⟩
  · rintro ⟨z, b⟩ ⟨z', b'⟩ (rfl : Φ z = z') he
    refine (huniq _ _ ?_).symm
    show moveNode (_ * _) _ = moveNode (_ * _) _
    rw [moveNode_mul, moveNode_mul]
    have m := hR.rel_move z.1 _ _ _ (hD.mate z.2 b)
    have m' := hR.rel_move (Φ z).1 _ _ _ (hD'.mate (Φ z).2 b')
    rw [Finset.image_image] at m m'
    rw [show moveNode (Φ z).1 (node' (Φ z).2) = _ from hf z] at m'
    refine hR.unique _ _ _ _ (hD.node_spec hR z).1 ?_ ?_
      (show R _ _ (PolygonFlips.sideVerts D.liftVert (z, b)) from he ▸ m') m
    · rw [(hD.node_spec hR z).2]
      exact Finset.image_subset_image (Finset.erase_subset _ _)
    · show (Finset.image (fun a => z.1 • D.vertex z.2 a) _).card = 3
      rw [Finset.card_image_of_injective (f := fun a => z.1 • D.vertex z.2 a) _
        ((MulAction.injective z.1).comp (hD.injective z.2)),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      rfl
  · show moveNode (γ * _) _ = moveNode (γ * _) _
    rw [moveNode_mul, moveNode_mul]
    exact congrArg (moveNode γ) (hf z)

end SpineCalculus.CellFlips

end
