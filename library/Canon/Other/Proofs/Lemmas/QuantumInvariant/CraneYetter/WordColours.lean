import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.WordColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word

/-!
# The Crane–Yetter word with new colours

Recolouring the word of a combinatorial 4-manifold gives the word of the composed colours of the
triangles and tetrahedra.

## Main result

* `Canon.CraneYetter.colourStrands_word`
-/

noncomputable section

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (colourStrands_map_whisker colourStrands_braidWord colourStrands_sortBundles
  colourStrands_meridian)

universe t u u' v

variable {κ : Type u} {κ' : Type u'}
  {Coupon : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (φ : κ → κ')
  {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ)

/-- The bundle at a side with new colours. -/
theorem map_sideEnds (x : W.Simplex 3 × Bool) :
    (sideEnds W ec x).map (Prod.map φ _root_.id) = sideEnds W (φ ∘ ec) x := by
  obtain ⟨τ, _ | _⟩ := x <;> rfl

/-- A row of sides with new colours. -/
theorem map_flatMap_sideEnds (L : List (W.Simplex 3 × Bool)) :
    (L.flatMap (sideEnds W ec)).map (Prod.map φ _root_.id) =
      L.flatMap (sideEnds W (φ ∘ ec)) := by
  simp [List.map_flatMap, map_sideEnds]

/-- The block of a 4-simplex with new colours. -/
theorem colourStrands_block (ξ : W.Simplex 4) :
    (block W ec ξ : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (block W (φ ∘ ec) ξ : SlicedTangle κ' Coupon _ _).slices := by
  unfold block
  split_ifs <;> rfl

/-- The row of blocks with new colours. -/
theorem colourStrands_blocks : ∀ xs : List (W.Simplex 4),
    (blocks W ec xs : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (blocks W (φ ∘ ec) xs : SlicedTangle κ' Coupon _ _).slices
  | [] => rfl
  | ξ :: xs => by
    simp only [blocks, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, List.map_append,
      colourStrands_map_whisker, List.map_nil,
      colourStrands_block, colourStrands_blocks xs, map_flatMap_sideEnds]

/-- The closed bundles of a tetrahedron with new colours. -/
theorem colourStrands_tetrahedronCaps (τ : W.Simplex 3) :
    (tetrahedronCaps W ec dc τ : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (tetrahedronCaps W (φ ∘ ec) (φ ∘ dc) τ : SlicedTangle κ' Coupon _ _).slices := by
  simp only [tetrahedronCaps, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerRight,
    List.map_append, colourStrands_map_whisker, List.map_nil, colourStrands_meridian, map_sideEnds]
  rfl

/-- The row of caps with new colours. -/
theorem colourStrands_caps : ∀ ts : List (W.Simplex 3),
    (caps W ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (caps W (φ ∘ ec) (φ ∘ dc) ts : SlicedTangle κ' Coupon _ _).slices
  | [] => rfl
  | τ :: ts => by
    simp only [caps, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, List.map_append,
      colourStrands_map_whisker, List.map_nil,
      colourStrands_tetrahedronCaps, colourStrands_caps ts, map_flatMap_sideEnds]

/-- **The word with new colours** is the word of the composed colours. -/
theorem colourStrands_word :
    ((word W ec dc : SlicedTangle κ (NoCoupon κ) [] []).colourStrands φ :
        SlicedTangle κ' Coupon [] []) = word W (φ ∘ ec) (φ ∘ dc) := by
  apply SlicedTangle.ext
  simp [SlicedTangle.colourStrands, word, SlicedTangle.comp, colourStrands_blocks,
    colourStrands_sortBundles, colourStrands_caps]
  rw [funext (map_sideEnds φ W ec)]

end Canon.CraneYetter
