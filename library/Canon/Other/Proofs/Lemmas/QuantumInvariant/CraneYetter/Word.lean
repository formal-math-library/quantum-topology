import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Block

/-!
# The word of a combinatorial 4-manifold

For an oriented combinatorial 4-manifold with ordered simplices a link is drawn as a sliced word.
A row of blocks, one for each 4-simplex, puts out one bundle for each of its five tetrahedra; the
bundles are sorted so that the two of each tetrahedron are side by side; there a meridian goes
round the one of positive induced sign and the two are closed by caps. The components are one
circle for each triangle and one meridian for each tetrahedron.

The bundle at a side of positive sign of a tetrahedron `abcd` is that of `abd`, `bcd`, `acd`,
`abc`, the last two pointing up, so it takes a map from `acd ⊗ abc` to `bcd ⊗ abd`; the other
bundle is it reversed and flipped and takes a map in the other direction.

## Main definitions

* `Canon.CraneYetter.word`: the word, coloured by colours of the triangles and of the tetrahedra.
-/

noncomputable section

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (crossBundles sortBundles meridian)

universe u v w

variable {V : Type u} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {κ : Type v} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w}

/-- A face of a 4-simplex as a side of its tetrahedron: `true` where the induced sign is `+`. -/
def side (p : W.Simplex 4 × Fin 5) : W.Simplex 3 × Bool :=
  (p.1.face p.2, decide (W.sign p.1 * (-1) ^ (p.2 : ℕ) = 1))

/-- The faces of a 4-simplex in the order in which its block puts out their bundles. -/
def blockOrder (ξ : W.Simplex 4) : List (Fin 5) :=
  if W.sign ξ = 1 then [4, 1, 3, 0, 2] else [2, 0, 3, 1, 4]

/-- The bundle at a side of a tetrahedron. -/
def sideEnds (x : W.Simplex 3 × Bool) : List (TangleEnd κ) :=
  if x.2 then bundle (ec (x.1.triangle 0 1 3 (by decide))) (ec (x.1.triangle 1 2 3 (by decide)))
      (ec (x.1.triangle 0 2 3 (by decide))) (ec (x.1.triangle 0 1 2 (by decide)))
  else bundle (ec (x.1.triangle 0 1 2 (by decide))) (ec (x.1.triangle 0 2 3 (by decide)))
      (ec (x.1.triangle 1 2 3 (by decide))) (ec (x.1.triangle 0 1 3 (by decide)))

/-- The sides put out by the block of a 4-simplex. -/
def blockSides (ξ : W.Simplex 4) : List (W.Simplex 3 × Bool) :=
  (blockOrder W ξ).map fun i => side W (ξ, i)

theorem flatMap_blockSides_pos {ξ : W.Simplex 4} (h : W.sign ξ = 1) :
    (blockSides W ξ).flatMap (sideEnds W ec) =
      bundle (ec (ξ.triangle 0 1 3 (by decide))) (ec (ξ.triangle 1 2 3 (by decide)))
          (ec (ξ.triangle 0 2 3 (by decide))) (ec (ξ.triangle 0 1 2 (by decide))) ++
        (bundle (ec (ξ.triangle 0 2 3 (by decide))) (ec (ξ.triangle 0 3 4 (by decide)))
            (ec (ξ.triangle 2 3 4 (by decide))) (ec (ξ.triangle 0 2 4 (by decide))) ++
          (bundle (ec (ξ.triangle 0 1 2 (by decide))) (ec (ξ.triangle 0 2 4 (by decide)))
              (ec (ξ.triangle 1 2 4 (by decide))) (ec (ξ.triangle 0 1 4 (by decide))) ++
            (bundle (ec (ξ.triangle 1 2 4 (by decide))) (ec (ξ.triangle 2 3 4 (by decide)))
                (ec (ξ.triangle 1 3 4 (by decide))) (ec (ξ.triangle 1 2 3 (by decide))) ++
              (bundle (ec (ξ.triangle 0 1 4 (by decide))) (ec (ξ.triangle 1 3 4 (by decide)))
                  (ec (ξ.triangle 0 3 4 (by decide))) (ec (ξ.triangle 0 1 3 (by decide))))))) := by
  simp [blockSides, blockOrder, side, sideEnds, h, pow_succ,
    OrderedSimplicialComplex.Simplex.triangle_face]
  repeat' constructor

theorem flatMap_blockSides_neg {ξ : W.Simplex 4} (h : W.sign ξ ≠ 1) :
    (blockSides W ξ).flatMap (sideEnds W ec) =
      bundle (ec (ξ.triangle 0 1 3 (by decide))) (ec (ξ.triangle 0 3 4 (by decide)))
          (ec (ξ.triangle 1 3 4 (by decide))) (ec (ξ.triangle 0 1 4 (by decide))) ++
        (bundle (ec (ξ.triangle 1 2 3 (by decide))) (ec (ξ.triangle 1 3 4 (by decide)))
            (ec (ξ.triangle 2 3 4 (by decide))) (ec (ξ.triangle 1 2 4 (by decide))) ++
          (bundle (ec (ξ.triangle 0 1 4 (by decide))) (ec (ξ.triangle 1 2 4 (by decide)))
              (ec (ξ.triangle 0 2 4 (by decide))) (ec (ξ.triangle 0 1 2 (by decide))) ++
            (bundle (ec (ξ.triangle 0 2 4 (by decide))) (ec (ξ.triangle 2 3 4 (by decide)))
                (ec (ξ.triangle 0 3 4 (by decide))) (ec (ξ.triangle 0 2 3 (by decide))) ++
              (bundle (ec (ξ.triangle 0 1 2 (by decide))) (ec (ξ.triangle 0 2 3 (by decide)))
                  (ec (ξ.triangle 1 2 3 (by decide))) (ec (ξ.triangle 0 1 3 (by decide))))))) := by
  have h' : W.sign ξ = -1 := (Int.units_eq_one_or _).resolve_left h
  simp [blockSides, blockOrder, side, sideEnds, h', pow_succ,
    OrderedSimplicialComplex.Simplex.triangle_face]
  repeat' constructor

/-- The block of a 4-simplex, positive or negative as the simplex is. -/
def block (ξ : W.Simplex 4) :
    SlicedTangle κ Coupon [] ((blockSides W ξ).flatMap (sideEnds W ec)) :=
  if h : W.sign ξ = 1 then
    (positiveBlock (ec (ξ.triangle 0 1 2 (by decide))) (ec (ξ.triangle 0 1 3 (by decide)))
      (ec (ξ.triangle 0 1 4 (by decide))) (ec (ξ.triangle 0 2 3 (by decide)))
      (ec (ξ.triangle 0 2 4 (by decide))) (ec (ξ.triangle 0 3 4 (by decide)))
      (ec (ξ.triangle 1 2 3 (by decide))) (ec (ξ.triangle 1 2 4 (by decide)))
      (ec (ξ.triangle 1 3 4 (by decide))) (ec (ξ.triangle 2 3 4 (by decide)))).copy rfl
      (flatMap_blockSides_pos W ec h).symm
  else
    (negativeBlock (ec (ξ.triangle 0 1 2 (by decide))) (ec (ξ.triangle 0 1 3 (by decide)))
      (ec (ξ.triangle 0 1 4 (by decide))) (ec (ξ.triangle 0 2 3 (by decide)))
      (ec (ξ.triangle 0 2 4 (by decide))) (ec (ξ.triangle 0 3 4 (by decide)))
      (ec (ξ.triangle 1 2 3 (by decide))) (ec (ξ.triangle 1 2 4 (by decide)))
      (ec (ξ.triangle 1 3 4 (by decide))) (ec (ξ.triangle 2 3 4 (by decide)))).copy rfl
      (flatMap_blockSides_neg W ec h).symm

/-- The blocks of a list of 4-simplices side by side. -/
def blocks : ∀ xs : List (W.Simplex 4),
    SlicedTangle κ Coupon [] ((xs.flatMap (blockSides W)).flatMap (sideEnds W ec))
  | [] => SlicedTangle.id []
  | ξ :: xs => ((block W ec ξ).tensor (blocks xs)).copy rfl (by simp [List.flatMap_append])

/-- The two sides of a tetrahedron, the side of positive sign first. -/
def tetrahedronSides (τ : W.Simplex 3) : List (W.Simplex 3 × Bool) := [(τ, true), (τ, false)]

/-- The two bundles of a tetrahedron closed, with its meridian round the first. -/
def tetrahedronCaps (τ : W.Simplex 3) :
    SlicedTangle κ Coupon ((tetrahedronSides W τ).flatMap (sideEnds W ec)) [] :=
  (((meridian (sideEnds W ec (τ, true)) (dc τ)).whiskerRight (sideEnds W ec (τ, false))).comp
    (bundleCaps (ec (τ.triangle 0 1 3 (by decide))) (ec (τ.triangle 1 2 3 (by decide)))
      (ec (τ.triangle 0 2 3 (by decide))) (ec (τ.triangle 0 1 2 (by decide))))).copy
    (by simp [tetrahedronSides]) rfl

/-- The closed bundles of a list of tetrahedra side by side. -/
def caps : ∀ ts : List (W.Simplex 3),
    SlicedTangle κ Coupon ((ts.flatMap (tetrahedronSides W)).flatMap (sideEnds W ec)) []
  | [] => SlicedTangle.id []
  | τ :: ts =>
    ((tetrahedronCaps W ec dc τ).tensor (caps ts)).copy (by simp [List.flatMap_append]) rfl

/-- The sides as they leave the blocks. -/
def blockRow : List (W.Simplex 3 × Bool) :=
  Finset.univ.toList.flatMap (blockSides W)

/-- The sides as they are capped. -/
def capRow : List (W.Simplex 3 × Bool) :=
  Finset.univ.toList.flatMap (tetrahedronSides W)

theorem side_bijective : Function.Bijective (side W) := by
  have key : ∀ ε : ℤˣ, ∀ b, decide (ε = 1) = b ↔ ε = if b then 1 else -1 := by
    intro ε b
    rcases Int.units_eq_one_or ε with rfl | rfl <;> cases b <;> simp
  refine ⟨fun p q h => ?_, fun ⟨τ, b⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact (W.existsUnique_coface (q.1.face q.2) _).unique
      ⟨h₁, ((key _ _).1 h₂).trans ((key _ _).1 rfl).symm⟩ ⟨rfl, rfl⟩
  · obtain ⟨p, ⟨hp, hs⟩, -⟩ := W.existsUnique_coface τ (if b then 1 else -1)
    exact ⟨p, Prod.ext hp ((key _ _).2 hs)⟩

theorem blockOrder_nodup (ξ : W.Simplex 4) : (blockOrder W ξ).Nodup := by
  unfold blockOrder
  split_ifs <;> decide

theorem mem_blockOrder (ξ : W.Simplex 4) (i : Fin 5) : i ∈ blockOrder W ξ := by
  unfold blockOrder
  split_ifs <;> revert i <;> decide

/-- Every side of a tetrahedron leaves exactly one block. -/
theorem blockRow_perm_capRow : (blockRow W).Perm (capRow W) := by
  have he : blockRow W =
      (Finset.univ.toList.flatMap fun ξ => (blockOrder W ξ).map (Prod.mk ξ)).map (side W) := by
    simp only [blockRow, List.map_flatMap, List.map_map]
    rfl
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
  · rw [he]
    refine List.Nodup.map (side_bijective W).1 (List.nodup_flatMap.2 ⟨fun ξ _ => ?_, ?_⟩)
    · exact (blockOrder_nodup W ξ).map fun i j h => (Prod.mk.inj h).2
    · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
      intro p hp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hq
      exact hab (Prod.mk.inj hj).1.symm
  · refine List.nodup_flatMap.2 ⟨fun τ _ => by simp [tetrahedronSides], ?_⟩
    refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hq
    simp only [tetrahedronSides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with hq | hq <;> exact hab (congrArg Prod.fst hq)
  · obtain ⟨⟨ξ, i⟩, rfl⟩ := (side_bijective W).2 x
    refine iff_of_true ?_ ?_
    · rw [he]
      exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨ξ, by simp,
        List.mem_map.2 ⟨i, mem_blockOrder W ξ i, rfl⟩⟩, rfl⟩
    · exact List.mem_flatMap.2 ⟨(side W (ξ, i)).1, by simp, by
        generalize side W (ξ, i) = x
        obtain ⟨τ, _ | _⟩ := x <;> simp [tetrahedronSides]⟩

/-- The word of the manifold: the row of blocks, the bundles sorted, each pair closed round a
meridian; the triangle `s` has the colour `ec s` and the meridian of the tetrahedron `τ` the
colour `dc τ`. -/
def word : SlicedTangle κ Coupon [] [] :=
  (blocks W ec Finset.univ.toList).comp
    ((sortBundles (sideEnds W ec) (blockRow W) (capRow W) (blockRow_perm_capRow W)).comp
      (caps W ec dc Finset.univ.toList))

end Canon.CraneYetter
