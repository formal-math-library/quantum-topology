/-
The value of a union of isomorphisms between pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Value

/-!
# The value of a union of isomorphisms

The state sum of the disjoint union of two isomorphisms between pieces sends the union of two
vectors to the union of their images.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion.value_sum`: the value of a union.
-/

universe w v u

open Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

open TwoBordism (Class)

variable {M N M' N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {f g : BordismB M N} {f' g' : BordismB M' N'}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {P : Piece A B f} {Q : Piece A' B' f'}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {V : Piece (A.sum A') (B.sum B') (g.sum g')} {P' : Piece A B g} {Q' : Piece A' B' g'}
  {i₁' : Fin P'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {i₂' : Fin Q'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}

/-- **The value of a union of isomorphisms is the union of their values.** -/
theorem value_sum (hD₀ : D.1 ≠ 0) (h : IsUnion U P Q i₁ i₂) (h' : IsUnion V P' Q' i₁' i₂')
    (p : CollarDiffeo f g) (q : CollarDiffeo f' g') (Y : B.Letter → Center C)
    (Y' : B'.Letter → Center C) (X : A.Letter → Center C) (X' : A'.Letter → Center C)
    (a : P.space k ⟨r.1, r.2.1⟩ Y X) (b : Q.space k ⟨r.1, r.2.1⟩ Y' X') :
    U.value k r D V (Sum.elim Y Y') (Sum.elim X X') (Class.ofDiffeo (p.sum q))
        (h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (a ⊗ₜ b)) =
      h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
        (P.value k r D P' Y X (Class.ofDiffeo p) a ⊗ₜ
          Q.value k r D Q' Y' X' (Class.ofDiffeo q) b) := by
  obtain ⟨W₁, hW₁⟩ := (Class.ofDiffeo p).exists_rep
  obtain ⟨W₂, hW₂⟩ := (Class.ofDiffeo q).exists_rep
  have hK₁ := Piece.nonempty_triangulation P P' (bendTwo (S := f) (T := g) W₁)
  refine hK₁.elim fun K₁ => ?_
  have hK₂ := Piece.nonempty_triangulation Q Q' (bendTwo (S := f') (T := g') W₂)
  refine hK₂.elim fun K₂ => ?_
  refine (IsUnion.exists_rangeValue (W₁ := W₁) (W₂ := W₂) r D h h' K₁ K₂).elim fun K hK => ?_
  have hsum : Class.mk (W₁.sum W₂) = Class.ofDiffeo (p.sum q) :=
    (congrArg₂ Class.sum hW₁ hW₂).trans (Class.sum_ofDiffeo p q)
  have e := LinearMap.congr_fun
    (U.value_ofDiffeo k r D (Q := V) (Sum.elim Y Y') (Sum.elim X X') hD₀
      (mk_bendTwo_eq_ofDiffeo hsum) K) (h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (a ⊗ₜ b))
  have e₁ := LinearMap.congr_fun
    (P.value_ofDiffeo k r D (Q := P') Y X hD₀ (mk_bendTwo_eq_ofDiffeo hW₁) K₁) a
  have e₂ := LinearMap.congr_fun
    (Q.value_ofDiffeo k r D (Q := Q') Y' X' hD₀ (mk_bendTwo_eq_ofDiffeo hW₂) K₂) b
  exact (e.trans (hK Y Y' X X' a b)).trans
    (congrArg₂ (fun u v => h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (u ⊗ₜ v)) e₁.symm e₂.symm)

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

end
