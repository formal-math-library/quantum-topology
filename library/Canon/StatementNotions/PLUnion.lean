/-
Two manifolds glued along a part of their boundaries.
-/
import Canon.StatementNotions.PLCollar
import Canon.StatementNotions.PLFields

/-!
# Unions of two manifolds along a part of the boundary

Two compact piecewise-linear manifolds `M` and `M'` are glued along a manifold `Y` that is a part of
the boundary of both.  The boundary of the union consists of the rest of the boundary of `M` and the
rest of the boundary of `M'`, which meet in the boundary of `Y`.

## Main definitions

* `PLBlob.GluedAlong M M' Y W`: the manifold `W` is `M` and `M'` glued along `Y`.
* `PLBlob.SystemOfFields.SplitBoundaryValue S G`: the boundary conditions on `W` that split along
  the boundary of `Y`.
-/

open Set

noncomputable section

namespace PLBlob

variable {k n : ℕ}

/-- The manifold `W` is the union of `M` and `M'`, **glued along** the manifold `Y`, which is
embedded as a part of the boundary of both.

See more: morrison-walker-blob-complex p.14
See more: morrison-walker-blob-complex p.98
See more: morrison-walker-blob-complex p.72
See more: morrison-walker-blob-complex p.19
Convention: `W = M ∪_Y M'` as on p.72, with `Y` a codimension `0` submanifold of both boundaries; the manifold that p.14 glues to itself is the disjoint union of `M` and `M'`, as on p.98; `PLBlob.Gluing` glues any manifold to itself. -/
structure GluedAlong (M M' : Manifold (k + 1)) (Y : Manifold k) (W : Manifold (k + 1)) where
  left : BoundaryPart M Y
  right : BoundaryPart M' Y
  inl : M → W
  inr : M' → W
  isPL_inl : IsPL inl
  isPL_inr : IsPL inr
  inl_injective : Function.Injective inl
  inr_injective : Function.Injective inr
  mem_or_mem : ∀ w, w ∈ range inl ∨ w ∈ range inr
  inl_eq_inr_iff : ∀ x x', inl x = inr x' ↔
    ∃ y, x = M.incl (left.incl y) ∧ x' = M'.incl (right.incl y)

namespace SystemOfFields

variable (S : SystemOfFields n) {M M' X X' W : Manifold (k + 1)} {Y : Manifold k}

/-- The field `c` on the boundary of `X` restricts to `z` along the map `f : Z → X`, whose image
lies in the boundary. -/
def RestrictsBd {l : ℕ} {Z : Manifold l} (f : Z → X) (c : S.Field X.boundary) (z : S.Field Z) :
    Prop :=
  ∃ g : Z → X.boundary, X.incl ∘ g = f ∧ S.Restricts g c z

/-- A **boundary condition on a union** of `M` and `M'` along `Y` that splits along the boundary of
`Y`: a field on the boundary of the union that restricts to fields on the boundary of `Y` and on the
rest of the boundaries of `M` and of `M'`.

See more: morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.98
Convention: the manifold that p.15 glues to itself is the disjoint union of `M` and `M'`, as on p.98; in a system of fields, being glued from fields on two pieces is the same as restricting to them, so `value` is the gluing of `left` and `right`, which are the field cut open. -/
structure SplitBoundaryValue (G : GluedAlong M M' Y W) where
  /-- The field on the boundary of the union. -/
  value : S.Field W.boundary
  /-- The field on the boundary of `Y`. -/
  corner : S.Field Y.bdry
  /-- The field on the rest of the boundary of `M`. -/
  left : S.Field G.left.rest
  /-- The field on the rest of the boundary of `M'`. -/
  right : S.Field G.right.rest
  restricts_corner : S.RestrictsBd (G.inl ∘ M.incl ∘ G.left.incl ∘ Y.bdryIncl) value corner
  restricts_left : S.RestrictsBd (G.inl ∘ M.incl ∘ G.left.restIncl) value left
  restricts_right : S.RestrictsBd (G.inr ∘ M'.incl ∘ G.right.restIncl) value right

variable {S}

theorem RestrictsBd.map {l : ℕ} {Z : Manifold l} {f : Z → X} {c : S.Field X.boundary}
    {z : S.Field Z} (h : S.RestrictsBd f c z) (e : X.Homeo X') :
    S.RestrictsBd (e ∘ f) (S.map e.boundary c) z := by
  obtain ⟨g, rfl, hg⟩ := h
  exact ⟨e.boundary ∘ g, rfl, S.restricts_comp (S.restricts_map e.boundary c) hg⟩

end SystemOfFields

end PLBlob

end
