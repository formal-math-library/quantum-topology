/-
Pieces moved twice.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ExchangedSurface

/-!
# Pieces moved twice

A vector of a piece moved twice is moved along the composite of the two relabellings.

## Main results

* `Piece.moveVector_trans`: **the composite of two moves is a move.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open _root_.TuraevViro.Excision (spaceCast)

namespace Piece

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
  {M N M₁ N₁ M₂ N₂ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {A₂ : MarkedCurve M₂} {B₂ : MarkedCurve N₂}
  {f : BordismB M N} {f₁ : BordismB M₁ N₁} {f₂ : BordismB M₂ N₂}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁} {P₂ : Piece A₂ B₂ f₂}
  {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {σ₁ : Fin P₁.surface.triangulation.numVertices ≃ Fin P₂.surface.triangulation.numVertices}
  {σ₂ : Fin P.surface.triangulation.numVertices ≃ Fin P₂.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter} {ea₁ : A₁.Letter ≃ A₂.Letter}
  {eb₁ : B₁.Letter ≃ B₂.Letter} {ea₂ : A.Letter ≃ A₂.Letter} {eb₂ : B.Letter ≃ B₂.Letter}

include hr in
/-- Two relabellings of the images in a row, at equal colours. -/
theorem rangeRelabel_trans {n n' n'' : ℕ} {ι ι' ι'' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {K' : PreAbstractSimplicialComplex (Fin n')}
    {K'' : PreAbstractSimplicialComplex (Fin n'')} {O : Set (Fin 3 → Fin n)}
    {O' : Set (Fin 3 → Fin n')} {O'' : Set (Fin 3 → Fin n'')} {v : ι → Fin n} {v' : ι' → Fin n'}
    {v'' : ι'' → Fin n''} {S : DiscClosure K O v} {S' : DiscClosure K' O' v'}
    {S'' : DiscClosure K'' O'' v''} {τ : Fin n ≃ Fin n'} {τ' : Fin n' ≃ Fin n''}
    {τ'' : Fin n ≃ Fin n''} {e : ι ≃ ι'} {e' : ι' ≃ ι''} {e'' : ι ≃ ι''}
    (h : IsRelabelling S S' τ e) (h' : IsRelabelling S' S'' τ' e')
    (h'' : IsRelabelling S S'' τ'' e'') (hτ : ∀ a, τ'' a = τ' (τ a))
    (he : ∀ a, e'' a = e' (e a)) {Y₀ : ι → Center C} {Y₁ : ι' → Center C} (Y : ι'' → Center C)
    (hY₀ : Y₀ = Y₁ ∘ e) (hY₁ : Y₁ = Y ∘ e') (hY : Y₀ = Y ∘ e'')
    (x : LinearMap.range (S.projector k Y₀ r)) {z : LinearMap.range (S'.projector k Y₁ r)}
    (hz : z = h.rangeRelabel k r Y₁ (rangeCast k S r hY₀ x)) :
    h'.rangeRelabel k r Y (rangeCast k S' r hY₁ z) =
      h''.rangeRelabel k r Y (rangeCast k S r hY x) := by
  subst hz
  have hc : ∀ {m : ℕ} {κ : Type} {L : PreAbstractSimplicialComplex (Fin m)}
      {Q : Set (Fin 3 → Fin m)} {w : κ → Fin m} (T : DiscClosure L Q w) {Z Z' : κ → Center C}
      (hZ : Z = Z') (z : LinearMap.range (T.projector k Z r)),
      (rangeCast k T r hZ z).1 = spaceCast k T hZ z.1 := fun T _ _ hZ z => rfl
  apply Subtype.ext
  rw [IsRelabelling.coe_rangeRelabel, IsRelabelling.coe_rangeRelabel, hc, hc,
    IsRelabelling.coe_rangeRelabel, hc]
  exact IsRelabelling.relabel_trans k r hr h h' h'' hτ he Y hY₀ hY₁ hY x.1

include hr in
/-- **A vector moved twice** is moved along the composite. -/
theorem moveVector_trans
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    (R₁ : IsRelabelling P₁.surface.closure P₂.surface.closure σ₁ (eb₁.sumCongr ea₁))
    (R₂ : IsRelabelling P.surface.closure P₂.surface.closure σ₂ (eb₂.sumCongr ea₂))
    (hσ : ∀ u, σ₂ u = σ₁ (σ u)) (hea : ∀ a, ea₂ a = ea₁ (ea a))
    (heb : ∀ b, eb₂ b = eb₁ (eb b)) {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C}
    {Y : B₁.Letter → Center C} {X : A₁.Letter → Center C} {Y' : B₂.Letter → Center C}
    {X' : A₂.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) (hY₁ : Y = Y' ∘ eb₁)
    (hX₁ : X = X' ∘ ea₁) (hY₂ : Y₀ = Y' ∘ eb₂) (hX₂ : X₀ = X' ∘ ea₂) (x : P.space k r Y₀ X₀) :
    moveVector k r R₁ hY₁ hX₁ (moveVector k r R hY hX x) = moveVector k r R₂ hY₂ hX₂ x := by
  have he : ∀ c : B.Letter ⊕ A.Letter,
      eb₂.sumCongr ea₂ c = eb₁.sumCongr ea₁ (eb.sumCongr ea c) := by
    rintro (c | c)
    · exact congrArg Sum.inl (heb c)
    · exact congrArg Sum.inr (hea c)
  have key := rangeRelabel_trans k r hr R R₁ R₂ hσ he (Sum.elim Y' X') (colours_sumCongr hY hX)
    (colours_sumCongr hY₁ hX₁) (colours_sumCongr hY₂ hX₂) x
    (z := moveVector k r R hY hX x) (moveVector_apply k r R hY hX x)
  exact (moveVector_apply k r R₁ hY₁ hX₁ _).trans
    (key.trans (moveVector_apply k r R₂ hY₂ hX₂ x).symm)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
