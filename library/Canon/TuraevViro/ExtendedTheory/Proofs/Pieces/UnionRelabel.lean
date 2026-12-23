/-
Relabelled pieces and their unions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelRange
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union

/-!
# Relabelled pieces

A relabelling of the surfaces of two pieces carries the space of one to that of the other, at
colours which agree letter by letter.  Relabellings of two pieces have a relabelling of their
unions, and the union of two moved vectors is the moved union.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.moveVector`: the map of the spaces.

## Main results

* `Piece.IsUnion.exists_moveVector`: **the union of moved vectors is the moved union.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f : BordismB M N} {f₁ : BordismB M₁ N₁}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁}
  {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter}

/-- Colours which agree letter by letter. -/
theorem colours_sumCongr {α : Type*} {Y₀ : B.Letter → α} {X₀ : A.Letter → α} {Y : B₁.Letter → α}
    {X : A₁.Letter → α} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) :
    Sum.elim Y₀ X₀ = Sum.elim Y X ∘ eb.sumCongr ea := by
  subst hY hX
  exact funext fun c => by cases c <;> rfl

/-- **The vectors of a piece, moved to a relabelled piece.** -/
def moveVector (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C} {Y : B₁.Letter → Center C}
    {X : A₁.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) :
    P.space k r Y₀ X₀ ≃ₗ[k] P₁.space k r Y X :=
  (rangeCast k P.surface.closure r (colours_sumCongr hY hX)).trans
    (R.rangeRelabel k r (Sum.elim Y X))

/-- A moved vector is the relabelled vector at equal colours. -/
theorem moveVector_apply
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C} {Y : B₁.Letter → Center C}
    {X : A₁.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) (x : P.space k r Y₀ X₀) :
    moveVector k r R hY hX x = R.rangeRelabel k r (Sum.elim Y X)
      (rangeCast k P.surface.closure r (colours_sumCongr hY hX) x) :=
  rfl

section Cast

variable {n n' n₁ n₁' n₂ n₂' : ℕ} {ι ι' ι₁ ι₁' ι₂ ι₂' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {O' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {O₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {O₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁' → Fin n₁'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {O₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {O₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂' → Fin n₂'}
  {S : DiscClosure K O v} {S' : DiscClosure K' O' v'} {S₁ : DiscClosure K₁ O₁ v₁}
  {S₁' : DiscClosure K₁' O₁' v₁'} {S₂ : DiscClosure K₂ O₂ v₂} {S₂' : DiscClosure K₂' O₂' v₂'}
  {π : Fin n ≃ Fin n'} {e : ι ≃ ι'} {π₁ : Fin n₁ ≃ Fin n₁'} {π₂ : Fin n₂ ≃ Fin n₂'}
  {e₁ : ι₁ ≃ ι₁'} {e₂ : ι₂ ≃ ι₂'} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι}
  {j₂ : ι₂ → ι} {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'} {j₁' : ι₁' → ι'}
  {j₂' : ι₂' → ι'}

/-- The union commutes with the relabellings, at equal colours. -/
theorem rangeRelabel_rangeUnion_cast (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : ShortProofs.TuraevViro.IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
    (h' : ShortProofs.TuraevViro.IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁' j₂')
    (hπ₁ : ∀ x, π (i₁ x) = i₁' (π₁ x)) (hπ₂ : ∀ x, π (i₂ x) = i₂' (π₂ x))
    (he₁ : ∀ c, e (j₁ c) = j₁' (e₁ c)) (he₂ : ∀ c, e (j₂ c) = j₂' (e₂ c))
    (R : IsRelabelling S S' π e) (R₁ : IsRelabelling S₁ S₁' π₁ e₁)
    (R₂ : IsRelabelling S₂ S₂' π₂ e₂) {Z₀ : ι → Center C} {Z : ι' → Center C}
    (hZ : Z₀ = Z ∘ e) {A₀ : ι₁ → Center C} {A : ι₁' → Center C} {B₀ : ι₂ → Center C}
    {B : ι₂' → Center C} (hA₀ : A₀ = Z₀ ∘ j₁) (hB₀ : B₀ = Z₀ ∘ j₂) (hA : A = Z ∘ j₁')
    (hB : B = Z ∘ j₂') (ha : A₀ = A ∘ e₁) (hb : B₀ = B ∘ e₂)
    (a : LinearMap.range (S₁.projector k A₀ r)) (b : LinearMap.range (S₂.projector k B₀ r)) :
    R.rangeRelabel k r Z (rangeCast k S r hZ (h.rangeUnion k Z₀ r
        (rangeCast k S₁ r hA₀ a ⊗ₜ rangeCast k S₂ r hB₀ b))) =
      h'.rangeUnion k Z r
        (rangeCast k S₁' r hA (R₁.rangeRelabel k r A (rangeCast k S₁ r ha a)) ⊗ₜ
          rangeCast k S₂' r hB (R₂.rangeRelabel k r B (rangeCast k S₂ r hb b))) := by
  subst hA₀ hB₀ hA hB hZ
  exact IsRelabelling.rangeRelabel_rangeUnion k r hr h h' hπ₁ hπ₂ he₁ he₂ R R₁ R₂ Z a b

end Cast

namespace IsUnion

variable {M' N' M₁' N₁' : BordismB.ClosedOrientedManifold 1} {A' : MarkedCurve M'}
  {B' : MarkedCurve N'} {A₁' : MarkedCurve M₁'} {B₁' : MarkedCurve N₁'} {f' : BordismB M' N'}
  {f₁' : BordismB M₁' N₁'} {Q : Piece A' B' f'} {Q₁ : Piece A₁' B₁' f₁'}
  {τ : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {ea' : A'.Letter ≃ A₁'.Letter} {eb' : B'.Letter ≃ B₁'.Letter}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {V : Piece (A₁.sum A₁') (B₁.sum B₁') (f₁.sum f₁')}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {j₁ : Fin P₁.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {j₂ : Fin Q₁.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}

set_option maxHeartbeats 1000000 in
-- the colours of the letters of the unions are compared through the two relabellings
/-- **The union of moved vectors is the moved union.** -/
theorem exists_moveVector (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : IsUnion U P Q i₁ i₂) (h₁ : IsUnion V P₁ Q₁ j₁ j₂)
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    (R' : IsRelabelling Q.surface.closure Q₁.surface.closure τ (eb'.sumCongr ea')) :
    ∃ (ω : Fin U.surface.triangulation.numVertices ≃ Fin V.surface.triangulation.numVertices)
      (S : IsRelabelling U.surface.closure V.surface.closure ω
        ((eb.sumCongr eb').sumCongr (ea.sumCongr ea'))),
      ∀ {Y₀ : B.Letter → Center C} {Y₀' : B'.Letter → Center C} {X₀ : A.Letter → Center C}
        {X₀' : A'.Letter → Center C} {Y : B₁.Letter → Center C} {Y' : B₁'.Letter → Center C}
        {X : A₁.Letter → Center C} {X' : A₁'.Letter → Center C} (hY : Y₀ = Y ∘ eb)
        (hY' : Y₀' = Y' ∘ eb') (hX : X₀ = X ∘ ea) (hX' : X₀' = X' ∘ ea')
        (hU : Sum.elim Y₀ Y₀' = Sum.elim Y Y' ∘ eb.sumCongr eb')
        (hU' : Sum.elim X₀ X₀' = Sum.elim X X' ∘ ea.sumCongr ea')
        (a : P.space k r Y₀ X₀) (b : Q.space k r Y₀' X₀'),
        moveVector k r S hU hU' (h.unionEquiv k r Y₀ Y₀' X₀ X₀' (a ⊗ₜ b)) =
          h₁.unionEquiv k r Y Y' X X'
            (moveVector k r R hY hX a ⊗ₜ moveVector k r R' hY' hX' b) := by
  obtain ⟨ω, e, S, hω₁, hω₂, he₁, he₂⟩ :=
    IsRelabelling.exists_union h.isSumSurface.closure h₁.isSumSurface.closure R R'
  have he : e = (eb.sumCongr eb').sumCongr (ea.sumCongr ea') := by
    refine Equiv.ext fun c => ?_
    obtain ⟨d | d, rfl⟩ := (bijective_letters (A := A) (B := B) (A' := A') (B' := B')).2 c
    · exact (he₁ d).trans (by cases d <;> rfl)
    · exact (he₂ d).trans (by cases d <;> rfl)
  have S' : IsRelabelling U.surface.closure V.surface.closure ω
      ((eb.sumCongr eb').sumCongr (ea.sumCongr ea')) :=
    @Eq.subst _ (fun e' => IsRelabelling U.surface.closure V.surface.closure ω e') _ _ he S
  refine ⟨ω, S', fun hY hY' hX hX' hU hU' a b => ?_⟩
  have key := rangeRelabel_rangeUnion_cast k r hr h.isSumSurface.closure h₁.isSumSurface.closure
    hω₁ hω₂ (fun c => (Equiv.congr_fun he.symm _).trans (he₁ c))
    (fun c => (Equiv.congr_fun he.symm _).trans (he₂ c)) S' R R' (colours_sumCongr hU hU')
    (colours_left _ _ _ _) (colours_right _ _ _ _) (colours_left _ _ _ _) (colours_right _ _ _ _)
    (colours_sumCongr hY hX) (colours_sumCongr hY' hX') a b
  rw [unionEquiv_tmul, unionEquiv_tmul, moveVector_apply, moveVector_apply]
  refine (moveVector_apply k r S' hU hU' _).trans ?_
  convert key using 1 <;> congr 3

end IsUnion

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
