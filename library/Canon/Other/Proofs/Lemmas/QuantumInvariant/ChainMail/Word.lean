import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Block
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# The chain mail of a triangulation

For an oriented singular three-manifold with ordered simplices the chain mail is drawn as a sliced
word. A row of blocks, one for each tetrahedron, puts out one bundle for each of its faces; the
bundles are sorted so that the two of each triangle are side by side; there a meridian goes round
one of them and the two are closed by caps. The components are one circle for each edge of the
triangulation and one meridian for each triangle.

## Main definitions

* `Canon.ChainMail.word`: the chain mail, coloured by colours of the edges and of the triangles.
-/

noncomputable section

namespace Canon.ChainMail

open SlicedTangle OrientedSingularManifold

universe u v w

variable {V : Type u} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  {κ : Type v} (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w}

/-- A face of a tetrahedron as a side of its triangle: `true` where the induced sign is `+`. -/
def side (p : T.Simplex 3 × Fin 4) : T.Simplex 2 × Bool :=
  (p.1.face p.2, decide (T.inducedSign p = 1))

/-- The faces of a tetrahedron in the order in which its block puts out their bundles. -/
def blockOrder (τ : T.Simplex 3) : List (Fin 4) :=
  if T.sign τ = 1 then [2, 1, 3, 0] else [2, 0, 3, 1]

/-- The bundle at a side of a triangle. -/
def sideEnds (x : T.Simplex 2 × Bool) : List (TangleEnd κ) :=
  if x.2 then bundle (ec (x.1.edge 1 2 (by decide))) (ec (x.1.edge 0 2 (by decide)))
      (ec (x.1.edge 0 1 (by decide)))
  else dualBundle (ec (x.1.edge 1 2 (by decide))) (ec (x.1.edge 0 2 (by decide)))
      (ec (x.1.edge 0 1 (by decide)))

/-- The sides put out by the block of a tetrahedron. -/
def blockSides (τ : T.Simplex 3) : List (T.Simplex 2 × Bool) :=
  (blockOrder T τ).map fun i => side T (τ, i)

theorem flatMap_blockSides_pos {τ : T.Simplex 3} (h : T.sign τ = 1) :
    (blockSides T τ).flatMap (sideEnds T ec) =
      bundle (ec (τ.edge 1 3 (by decide))) (ec (τ.edge 0 3 (by decide)))
          (ec (τ.edge 0 1 (by decide))) ++
        (dualBundle (ec (τ.edge 2 3 (by decide))) (ec (τ.edge 0 3 (by decide)))
            (ec (τ.edge 0 2 (by decide))) ++
          (dualBundle (ec (τ.edge 1 2 (by decide))) (ec (τ.edge 0 2 (by decide)))
              (ec (τ.edge 0 1 (by decide))) ++
            bundle (ec (τ.edge 2 3 (by decide))) (ec (τ.edge 1 3 (by decide)))
              (ec (τ.edge 1 2 (by decide))))) := by
  simp [blockSides, blockOrder, side, sideEnds, inducedSign, h, pow_succ]
  repeat' constructor


theorem flatMap_blockSides_neg {τ : T.Simplex 3} (h : T.sign τ ≠ 1) :
    (blockSides T τ).flatMap (sideEnds T ec) =
      dualBundle (ec (τ.edge 1 3 (by decide))) (ec (τ.edge 0 3 (by decide)))
          (ec (τ.edge 0 1 (by decide))) ++
        (dualBundle (ec (τ.edge 2 3 (by decide))) (ec (τ.edge 1 3 (by decide)))
            (ec (τ.edge 1 2 (by decide))) ++
          (bundle (ec (τ.edge 1 2 (by decide))) (ec (τ.edge 0 2 (by decide)))
              (ec (τ.edge 0 1 (by decide))) ++
            bundle (ec (τ.edge 2 3 (by decide))) (ec (τ.edge 0 3 (by decide)))
              (ec (τ.edge 0 2 (by decide))))) := by
  have h' : T.sign τ = -1 := (Int.units_eq_one_or _).resolve_left h
  simp [blockSides, blockOrder, side, sideEnds, inducedSign, h', pow_succ]
  repeat' constructor


/-- The block of a tetrahedron, positive or negative as the tetrahedron is. -/
def block (τ : T.Simplex 3) :
    SlicedTangle κ Coupon [] ((blockSides T τ).flatMap (sideEnds T ec)) :=
  if h : T.sign τ = 1 then
    (positiveBlock (ec (τ.edge 0 1 (by decide))) (ec (τ.edge 0 2 (by decide)))
      (ec (τ.edge 1 2 (by decide))) (ec (τ.edge 2 3 (by decide)))
      (ec (τ.edge 1 3 (by decide))) (ec (τ.edge 0 3 (by decide)))).copy rfl
      (flatMap_blockSides_pos T ec h).symm
  else
    (negativeBlock (ec (τ.edge 0 1 (by decide))) (ec (τ.edge 0 2 (by decide)))
      (ec (τ.edge 1 2 (by decide))) (ec (τ.edge 2 3 (by decide)))
      (ec (τ.edge 1 3 (by decide))) (ec (τ.edge 0 3 (by decide)))).copy rfl
      (flatMap_blockSides_neg T ec h).symm

/-- The blocks of a list of tetrahedra side by side. -/
def blocks : ∀ ts : List (T.Simplex 3),
    SlicedTangle κ Coupon [] ((ts.flatMap (blockSides T)).flatMap (sideEnds T ec))
  | [] => SlicedTangle.id []
  | τ :: ts => ((block T ec τ).tensor (blocks ts)).copy rfl (by simp [List.flatMap_append])

/-- The two sides of a triangle, the side of positive sign first. -/
def triangleSides (s : T.Simplex 2) : List (T.Simplex 2 × Bool) := [(s, true), (s, false)]

/-- The two bundles of a triangle closed, with its meridian round the first. -/
def triangleCaps (s : T.Simplex 2) :
    SlicedTangle κ Coupon ((triangleSides T s).flatMap (sideEnds T ec)) [] :=
  (((meridian (sideEnds T ec (s, true)) (dc s)).whiskerRight (sideEnds T ec (s, false))).comp
    (bundleCaps (ec (s.edge 1 2 (by decide))) (ec (s.edge 0 2 (by decide)))
      (ec (s.edge 0 1 (by decide))))).copy (by simp [triangleSides]) rfl

/-- The closed bundles of a list of triangles side by side. -/
def caps : ∀ ts : List (T.Simplex 2),
    SlicedTangle κ Coupon ((ts.flatMap (triangleSides T)).flatMap (sideEnds T ec)) []
  | [] => SlicedTangle.id []
  | s :: ts => ((triangleCaps T ec dc s).tensor (caps ts)).copy (by simp [List.flatMap_append]) rfl

/-- The sides as they leave the blocks. -/
def blockRow : List (T.Simplex 2 × Bool) :=
  Finset.univ.toList.flatMap (blockSides T)

/-- The sides as they are capped. -/
def capRow : List (T.Simplex 2 × Bool) :=
  Finset.univ.toList.flatMap (triangleSides T)

theorem side_bijective : Function.Bijective (side T) := by
  have key : ∀ ε : ℤˣ, ∀ b, decide (ε = 1) = b ↔ ε = if b then 1 else -1 := by
    intro ε b
    rcases Int.units_eq_one_or ε with rfl | rfl <;> cases b <;> simp
  refine ⟨fun p q h => ?_, fun ⟨s, b⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact (T.existsUnique_coface (q.1.face q.2) (T.inducedSign q)).unique
      ⟨h₁, ((key _ _).1 h₂).trans ((key _ _).1 rfl).symm⟩ ⟨rfl, rfl⟩
  · obtain ⟨p, ⟨hp, hs⟩, -⟩ := T.existsUnique_coface s (if b then 1 else -1)
    exact ⟨p, Prod.ext hp ((key _ _).2 hs)⟩

/-- Every side of a triangle leaves exactly one block. -/
theorem blockRow_perm_capRow : (blockRow T).Perm (capRow T) := by
  have hord : ∀ τ, (blockOrder T τ).Nodup ∧ ∀ i, i ∈ blockOrder T τ := fun τ => by
    unfold blockOrder
    split_ifs <;> exact ⟨by decide, by decide⟩
  have he : blockRow T =
      (Finset.univ.toList.flatMap fun τ => (blockOrder T τ).map (Prod.mk τ)).map (side T) := by
    simp only [blockRow, List.map_flatMap, List.map_map]
    rfl
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
  · rw [he]
    refine List.Nodup.map (side_bijective T).1 (List.nodup_flatMap.2 ⟨fun τ _ => ?_, ?_⟩)
    · exact (hord τ).1.map fun i j h => (Prod.mk.inj h).2
    · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
      intro p hp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hq
      exact hab (Prod.mk.inj hj).1.symm
  · refine List.nodup_flatMap.2 ⟨fun s _ => by simp [triangleSides], ?_⟩
    refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hq
    simp only [triangleSides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with hq | hq <;> exact hab (congrArg Prod.fst hq)
  · obtain ⟨⟨τ, i⟩, rfl⟩ := (side_bijective T).2 x
    refine iff_of_true ?_ ?_
    · rw [he]
      exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨τ, by simp, List.mem_map.2 ⟨i, (hord τ).2 i, rfl⟩⟩,
        rfl⟩
    · exact List.mem_flatMap.2 ⟨(side T (τ, i)).1, by simp, by
        generalize side T (τ, i) = x
        obtain ⟨s, _ | _⟩ := x <;> simp [triangleSides]⟩

/-- The chain mail of the manifold: the row of blocks, the bundles sorted, each pair closed round
a meridian; edge `e` has the colour `ec e` and the meridian of the triangle `s` the colour `dc s`. -/
def word : SlicedTangle κ Coupon [] [] :=
  (blocks T ec Finset.univ.toList).comp
    ((sortBundles (sideEnds T ec) (blockRow T) (capRow T) (blockRow_perm_capRow T)).comp
      (caps T ec dc Finset.univ.toList))

end Canon.ChainMail
