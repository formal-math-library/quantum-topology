import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word

/-!
# The chain mail with new colours

Recolouring the chain mail gives the chain mail of the composed colours of edges and triangles.

## Main result

* `Canon.ChainMail.colourStrands_word`
-/

noncomputable section

namespace Canon.ChainMail

open SlicedTangle

universe t u u' v

variable {κ : Type u} {κ' : Type u'}
  {Coupon : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (φ : κ → κ')

/-- Recolouring commutes with carrying a strand across a bundle. -/
theorem colourStrands_passRight (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passRight x o s).map (Slice.colourStrands (Coupon := Coupon) φ) =
      passRight (Prod.map φ _root_.id x) o (s.map (Prod.map φ _root_.id))
  | [] => rfl
  | a :: s => by
    simp [passRight, ← colourStrands_passRight x o s, Slice.colourStrands,
      Generator.colourStrands, Slice.whisker, Function.comp_def]

/-- Recolouring commutes with carrying a bundle across a bundle. -/
theorem colourStrands_braidWord (o : Bool) : ∀ s t : List (TangleEnd κ),
    (braidWord o s t).map (Slice.colourStrands (Coupon := Coupon) φ) =
      braidWord o (s.map (Prod.map φ _root_.id)) (t.map (Prod.map φ _root_.id))
  | [], _ => rfl
  | a :: s, t => by
    simp [braidWord, ← colourStrands_braidWord o s t, ← colourStrands_passRight φ a o t,
      Slice.colourStrands_whisker, Function.comp_def]

/-- Recolouring commutes with vertical strands beside a word. -/
theorem colourStrands_map_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l r)).map (Slice.colourStrands (Coupon := Coupon) φ) =
      (w.map (Slice.colourStrands φ)).map
        (Slice.whisker · (l.map (Prod.map φ _root_.id)) (r.map (Prod.map φ _root_.id))) := by
  simp [Slice.colourStrands_whisker, Function.comp_def]

/-- Recolouring commutes with sorting a row of bundles. -/
theorem colourStrands_sortBundles {β : Type*} [DecidableEq β] (ends : β → List (TangleEnd κ)) :
    ∀ (L L' : List β) (h : L.Perm L'),
    (sortBundles ends L L' h : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (sortBundles (fun x => (ends x).map (Prod.map φ _root_.id)) L L' h :
        SlicedTangle κ' Coupon _ _).slices
  | L, [], h => by
    simp [sortBundles, SlicedTangle.copy, SlicedTangle.id]
  | L, x :: L', h => by
    simp only [sortBundles, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft,
      SlicedTangle.whiskerRight, List.map_append, colourStrands_map_whisker, List.map_nil,
      colourStrands_braidWord, colourStrands_sortBundles, List.map_flatMap]

/-- A meridian with new colours. -/
theorem colourStrands_meridian (s : List (TangleEnd κ)) (δ : κ) :
    (meridian s δ : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (meridian (s.map (Prod.map φ _root_.id)) (φ δ) : SlicedTangle κ' Coupon _ _).slices := by
  simp only [meridian, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, SlicedTangle.ofGenerator, List.map_append,
    colourStrands_map_whisker, List.map_nil,
    colourStrands_braidWord, List.map_cons, Slice.colourStrands_whisker]
  rfl

variable {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)

/-- The bundle at a side with new colours. -/
theorem map_sideEnds (x : T.Simplex 2 × Bool) :
    (sideEnds T ec x).map (Prod.map φ _root_.id) = sideEnds T (φ ∘ ec) x := by
  obtain ⟨s, _ | _⟩ := x <;> rfl

/-- A row of sides with new colours. -/
theorem map_flatMap_sideEnds (L : List (T.Simplex 2 × Bool)) :
    (L.flatMap (sideEnds T ec)).map (Prod.map φ _root_.id) =
      L.flatMap (sideEnds T (φ ∘ ec)) := by
  simp [List.map_flatMap, map_sideEnds]

/-- The block of a tetrahedron with new colours. -/
theorem colourStrands_block (τ : T.Simplex 3) :
    (block T ec τ : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (block T (φ ∘ ec) τ : SlicedTangle κ' Coupon _ _).slices := by
  unfold block
  split_ifs <;> rfl

/-- The row of blocks with new colours. -/
theorem colourStrands_blocks : ∀ ts : List (T.Simplex 3),
    (blocks T ec ts : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (blocks T (φ ∘ ec) ts : SlicedTangle κ' Coupon _ _).slices
  | [] => rfl
  | τ :: ts => by
    simp only [blocks, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, List.map_append,
      colourStrands_map_whisker, List.map_nil,
      colourStrands_block, colourStrands_blocks ts, map_flatMap_sideEnds]

/-- The closed bundles of a triangle with new colours. -/
theorem colourStrands_triangleCaps (s : T.Simplex 2) :
    (triangleCaps T ec dc s : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (triangleCaps T (φ ∘ ec) (φ ∘ dc) s : SlicedTangle κ' Coupon _ _).slices := by
  simp only [triangleCaps, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerRight,
    List.map_append, colourStrands_map_whisker, List.map_nil, colourStrands_meridian, map_sideEnds]
  rfl

/-- The row of caps with new colours. -/
theorem colourStrands_caps : ∀ ts : List (T.Simplex 2),
    (caps T ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon) φ) =
      (caps T (φ ∘ ec) (φ ∘ dc) ts : SlicedTangle κ' Coupon _ _).slices
  | [] => rfl
  | s :: ts => by
    simp only [caps, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, List.map_append,
      colourStrands_map_whisker, List.map_nil,
      colourStrands_triangleCaps, colourStrands_caps ts, map_flatMap_sideEnds]

/-- **The chain mail with new colours** is the chain mail of the composed colours. -/
theorem colourStrands_word :
    ((word T ec dc : SlicedTangle κ (NoCoupon κ) [] []).colourStrands φ :
        SlicedTangle κ' Coupon [] []) = word T (φ ∘ ec) (φ ∘ dc) := by
  apply SlicedTangle.ext
  simp [SlicedTangle.colourStrands, word, SlicedTangle.comp, colourStrands_blocks,
    colourStrands_sortBundles, colourStrands_caps]
  rw [funext (map_sideEnds φ T ec)]

end Canon.ChainMail
