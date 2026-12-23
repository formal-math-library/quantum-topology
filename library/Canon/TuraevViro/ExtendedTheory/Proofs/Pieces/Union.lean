/-
The union of two pieces and the space of a union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.BendUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionPieces
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.MergedSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece

/-!
# Unions of pieces

Two pieces have a union: a piece of the disjoint union of the surfaces whose triangulated surface
is the disjoint union of theirs, with the vertices before the first incoming one of either first.
Its space is the tensor product of theirs, and the value of a union of cobordisms with corners is
the tensor product of the values.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion`: the unions.
* `Piece.IsUnion.unionEquiv`: the space of a union.

## Main results

* `exists_isUnion`: two pieces have a union.
* `Piece.IsUnion.exists_rangeValue`: the value of a union.
-/

universe w v u

open Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open ShortProofs.TuraevViro (IsSumSurface bendTwo circleKey endLabel rangeValue)

variable {M N M' N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'}

/-- The letters of a piece among those of a union with it on the left. -/
def leftLetter : (B.sum A.reverse).Letter → ((B.sum B').sum (A.sum A').reverse).Letter :=
  Sum.map Sum.inl Sum.inl

/-- The letters of a piece among those of a union with it on the right. -/
def rightLetter : (B'.sum A'.reverse).Letter → ((B.sum B').sum (A.sum A').reverse).Letter :=
  Sum.map Sum.inr Sum.inr

/-- The letters of a union are those of the two pieces. -/
theorem bijective_letters : Bijective (Sum.elim (leftLetter (A := A) (B := B) (A' := A') (B' := B'))
    (rightLetter (A := A) (B := B) (A' := A') (B' := B'))) :=
  ⟨((Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩).sumElim
      (Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩)
      fun a b h => by rcases a with a | a <;> rcases b with b | b <;> cases h),
    ShortProofs.TuraevViro.surjective_regroup _ _ _ _⟩

variable {f g : BordismB M N} {f' g' : BordismB M' N'}

namespace Piece

/-- The piece `U` is the union of `P` and `Q` on the vertices merged by `i₁` and `i₂`, in which
those before the first incoming one of either come first. -/
structure IsUnion (U : Piece (A.sum A') (B.sum B') (f.sum f')) (P : Piece A B f)
    (Q : Piece A' B' f')
    (i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices)
    (i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices) :
    Prop where
  isSumSurface : IsSumSurface U.surface P.surface Q.surface
    (Diffeomorph.refl (𝓡∂ 2) (f.carrier ⊕ f'.carrier) ∞) i₁ i₂ leftLetter rightLetter
  lt_iff : ∀ x y, i₁ x < i₂ y ↔
    circleKey P.surface endLabel x ≤ circleKey Q.surface endLabel y

/-- **Two pieces have a union.** -/
theorem exists_isUnion (P : Piece A B f) (Q : Piece A' B' f') :
    ∃ U : Piece (A.sum A') (B.sum B') (f.sum f'), ∃ i₁ i₂, IsUnion U P Q i₁ i₂ := by
  obtain ⟨U, hU, h⟩ := ShortProofs.TuraevViro.exists_mergedSum_surfaces
    (A := P.toFullEndsTriangulation) (B := Q.toFullEndsTriangulation) (T := P.surface)
    (T' := Q.surface) (p'' := ((B.sum B').sum (A.sum A').reverse).point)
    (fun a b => P.out_lt_in b a) (fun a b => Q.out_lt_in b a) P.surface_triangulation
    Q.surface_triangulation bijective_letters
    (fun a => by rcases a with a | a <;> rfl) (fun b => by rcases b with b | b <;> rfl)
  let U' : Piece (A.sum A') (B.sum B') (f.sum f') := ⟨U, fun u x => hU x u⟩
  obtain ⟨i₁, i₂, h₁, h₂⟩ := h U'.surface U'.surface_triangulation
  exact ⟨U', i₁, i₂, h₁, h₂⟩

/-- The colours of the left piece in a union. -/
theorem colours_left {α : Type*} (Y : B.Letter → α) (Y' : B'.Letter → α)
    (X : A.Letter → α) (X' : A'.Letter → α) :
    Sum.elim Y X = Sum.elim (Sum.elim Y Y') (Sum.elim X X') ∘
      (leftLetter (A := A) (B := B) (A' := A') (B' := B')) :=
  funext fun a => by rcases a with a | a <;> rfl

/-- The colours of the right piece in a union. -/
theorem colours_right {α : Type*} (Y : B.Letter → α) (Y' : B'.Letter → α)
    (X : A.Letter → α) (X' : A'.Letter → α) :
    Sum.elim Y' X' = Sum.elim (Sum.elim Y Y') (Sum.elim X X') ∘
      (rightLetter (A := A) (B := B) (A' := A') (B' := B')) :=
  funext fun a => by rcases a with a | a <;> rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Equal colours give the same image. -/
def rangeCast {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {Y Y' : ι → Center C} (h : Y = Y') :
    LinearMap.range (S.projector k Y r) ≃ₗ[k] LinearMap.range (S.projector k Y' r) :=
  LinearEquiv.ofBijective
    ((Excision.spaceCast k S h).restrict fun _ hx => (Excision.bijOn_spaceCast k r S h).mapsTo hx)
    (Excision.bijective_restrict_spaceCast k r S h)

namespace IsUnion

variable {k} {U : Piece (A.sum A') (B.sum B') (f.sum f')} {P : Piece A B f}
  {Q : Piece A' B' f'}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {V : Piece (A.sum A') (B.sum B') (g.sum g')} {P' : Piece A B g} {Q' : Piece A' B' g'}
  {i₁' : Fin P'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {i₂' : Fin Q'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}

variable (k) in
/-- **The space of a union is the tensor product of the spaces.** -/
def unionEquiv (h : IsUnion U P Q i₁ i₂)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (Y : B.Letter → Center C) (Y' : B'.Letter → Center C) (X : A.Letter → Center C)
    (X' : A'.Letter → Center C) :
    P.space k r Y X ⊗[k] Q.space k r Y' X' ≃ₗ[k]
      U.space k r (Sum.elim Y Y') (Sum.elim X X') :=
  (TensorProduct.congr (rangeCast k P.surface.closure r (colours_left Y Y' X X'))
      (rangeCast k Q.surface.closure r (colours_right Y Y' X X'))).trans
    (h.isSumSurface.closure.rangeUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X')) r)

/-- The union of two vectors. -/
theorem unionEquiv_tmul (h : IsUnion U P Q i₁ i₂)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (Y : B.Letter → Center C) (Y' : B'.Letter → Center C) (X : A.Letter → Center C)
    (X' : A'.Letter → Center C) (a : P.space k r Y X) (b : Q.space k r Y' X') :
    h.unionEquiv k r Y Y' X X' (a ⊗ₜ b) =
      h.isSumSurface.closure.rangeUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X')) r
        (rangeCast k P.surface.closure r (colours_left Y Y' X X') a ⊗ₜ
          rangeCast k Q.surface.closure r (colours_right Y Y' X X') b) :=
  rfl

section Value

variable (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- A value that respects the unions respects them after passing to equal colours. -/
theorem rangeValue_rangeUnion_cast {L L₁ L₂ : BordismB.ClosedOrientedManifold 1}
    {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L}
    {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L₁}
    {S₂ S₂' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L₂} {W : TwoBordism S S'}
    {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'} {ι ι₁ ι₂ : Type} {p : ι → L.carrier}
    {p₁ : ι₁ → L₁.carrier} {p₂ : ι₂ → L₂.carrier} {T : SurfaceTriangulation false S p}
    {T' : SurfaceTriangulation false S' p} {T₁ : SurfaceTriangulation false S₁ p₁}
    {T₁' : SurfaceTriangulation false S₁' p₁} {T₂ : SurfaceTriangulation false S₂ p₂}
    {T₂' : SurfaceTriangulation false S₂' p₂} (K : CobordismTriangulation W T T')
    (K₁ : CobordismTriangulation W₁ T₁ T₁') (K₂ : CobordismTriangulation W₂ T₂ T₂')
    {e₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
    {e₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
    {e₁' : Fin T₁'.triangulation.numVertices → Fin T'.triangulation.numVertices}
    {e₂' : Fin T₂'.triangulation.numVertices → Fin T'.triangulation.numVertices}
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (hS : ShortProofs.TuraevViro.IsDisjointUnion T.closure T₁.closure T₂.closure e₁ e₂ j₁ j₂)
    (hS' : ShortProofs.TuraevViro.IsDisjointUnion T'.closure T₁'.closure T₂'.closure e₁' e₂'
      j₁ j₂) (Z : ι → Center C)
    (hK : rangeValue k r D K Z ∘ₗ (hS.rangeUnion k Z ⟨r.1, r.2.1⟩).toLinearMap =
      (hS'.rangeUnion k Z ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
        TensorProduct.map (rangeValue k r D K₁ (Z ∘ j₁)) (rangeValue k r D K₂ (Z ∘ j₂)))
    {Z₁ : ι₁ → Center C} {Z₂ : ι₂ → Center C} (h₁ : Z₁ = Z ∘ j₁) (h₂ : Z₂ = Z ∘ j₂)
    (a : LinearMap.range (T₁.closure.projector k Z₁ ⟨r.1, r.2.1⟩))
    (b : LinearMap.range (T₂.closure.projector k Z₂ ⟨r.1, r.2.1⟩)) :
    rangeValue k r D K Z (hS.rangeUnion k Z ⟨r.1, r.2.1⟩
        (rangeCast k T₁.closure ⟨r.1, r.2.1⟩ h₁ a ⊗ₜ rangeCast k T₂.closure ⟨r.1, r.2.1⟩ h₂ b)) =
      hS'.rangeUnion k Z ⟨r.1, r.2.1⟩
        (rangeCast k T₁'.closure ⟨r.1, r.2.1⟩ h₁ (rangeValue k r D K₁ Z₁ a) ⊗ₜ
          rangeCast k T₂'.closure ⟨r.1, r.2.1⟩ h₂ (rangeValue k r D K₂ Z₂ b)) := by
  subst h₁ h₂
  exact LinearMap.congr_fun hK (a ⊗ₜ b)

/-- A value that respects the unions sends the union of two vectors to that of their values. -/
theorem rangeValue_unionEquiv (h : IsUnion U P Q i₁ i₂) (h' : IsUnion V P' Q' i₁' i₂')
    {W : TwoBordism (f.sum f').bendIn (g.sum g').bendIn} {W₁ : TwoBordism f.bendIn g.bendIn}
    {W₂ : TwoBordism f'.bendIn g'.bendIn} (K : CobordismTriangulation W U.surface V.surface)
    (K₁ : CobordismTriangulation W₁ P.surface P'.surface)
    (K₂ : CobordismTriangulation W₂ Q.surface Q'.surface) (Y : B.Letter → Center C)
    (Y' : B'.Letter → Center C) (X : A.Letter → Center C) (X' : A'.Letter → Center C)
    (hK : rangeValue k r D K (Sum.elim (Sum.elim Y Y') (Sum.elim X X')) ∘ₗ
        (h.isSumSurface.closure.rangeUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
          ⟨r.1, r.2.1⟩).toLinearMap =
      (h'.isSumSurface.closure.rangeUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
          ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
        TensorProduct.map
          (rangeValue k r D K₁ (Sum.elim (Sum.elim Y Y') (Sum.elim X X') ∘ leftLetter))
          (rangeValue k r D K₂ (Sum.elim (Sum.elim Y Y') (Sum.elim X X') ∘ rightLetter)))
    (a : P.space k ⟨r.1, r.2.1⟩ Y X) (b : Q.space k ⟨r.1, r.2.1⟩ Y' X') :
    rangeValue k r D K (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
        (h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (a ⊗ₜ b)) =
      h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
        (rangeValue k r D K₁ (Sum.elim Y X) a ⊗ₜ rangeValue k r D K₂ (Sum.elim Y' X') b) :=
  (congrArg (rangeValue k r D K _) (h.unionEquiv_tmul ⟨r.1, r.2.1⟩ Y Y' X X' a b)).trans
    (rangeValue_rangeUnion_cast r D K K₁ K₂ h.isSumSurface.closure h'.isSumSurface.closure _ hK
      (colours_left Y Y' X X') (colours_right Y Y' X X') a b)

/-- **The value of a union of cobordisms with corners is the tensor product of the values.** -/
theorem exists_rangeValue (h : IsUnion U P Q i₁ i₂) (h' : IsUnion V P' Q' i₁' i₂')
    {W₁ : TwoBordism f g} {W₂ : TwoBordism f' g'}
    (K₁ : CobordismTriangulation (bendTwo W₁) P.surface P'.surface)
    (K₂ : CobordismTriangulation (bendTwo W₂) Q.surface Q'.surface) :
    ∃ K : CobordismTriangulation (bendTwo (W₁.sum W₂)) U.surface V.surface,
      ∀ (Y : B.Letter → Center C) (Y' : B'.Letter → Center C) (X : A.Letter → Center C)
        (X' : A'.Letter → Center C) (a : P.space k ⟨r.1, r.2.1⟩ Y X)
        (b : Q.space k ⟨r.1, r.2.1⟩ Y' X'),
        rangeValue k r D K (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
            (h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (a ⊗ₜ b)) =
          h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
            (rangeValue k r D K₁ (Sum.elim Y X) a ⊗ₜ rangeValue k r D K₂ (Sum.elim Y' X') b) := by
  obtain ⟨K, hK⟩ := ShortProofs.TuraevViro.exists_bendTwo_rangeValue_union k r D h.isSumSurface
    h'.isSumSurface K₁ K₂ endLabel endLabel h.lt_iff h'.lt_iff
  exact ⟨K, fun Y Y' X X' => h.rangeValue_unionEquiv r D h' K K₁ K₂ Y Y' X X' (hK _)⟩

end Value

end IsUnion

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
