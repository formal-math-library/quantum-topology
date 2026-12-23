/-
Images of the operators of the cylinders and the names of the positive orderings.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelRange
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Copy

/-!
# Images of the operators of copies

A closure by discs, read with an equal set of positive orderings, has the same image of the operator
of the cylinder, with the same relabellings and unions.

## Main definitions

* `ShortProofs.TuraevViroExtended.copyRange`: the identification of the images.

## Main results

* `ShortProofs.TuraevViroExtended.copyRange_symm_rangeRelabel`: relabellings.
* `ShortProofs.TuraevViroExtended.copyRange_symm_rangeUnion`: disjoint unions.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat _root_.TuraevViro
open _root_.ShortProofs.TuraevViro (IsDisjointUnion)
open Pieces (IsRelabelling)
open scoped TensorProduct

variable {n n' n₁ n₂ : ℕ} {ι ι' ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P Q : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' Q' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ Q₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ Q₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁}
  {S₂ : DiscClosure K₂ P₂ v₂} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- A relabelling of closures is one of their copies. -/
theorem isRelabelling_copy (h : IsRelabelling S S' σ e) (hP : P = Q) (hP' : P' = Q') :
    IsRelabelling (copyClosure hP S) (copyClosure hP' S') σ e := by
  subst hP hP'
  exact h

/-- A disjoint union of closures is one of their copies. -/
theorem isDisjointUnion_copy (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (hP : P = Q)
    (hP₁ : P₁ = Q₁) (hP₂ : P₂ = Q₂) :
    IsDisjointUnion (copyClosure hP S) (copyClosure hP₁ S₁) (copyClosure hP₂ S₂) i₁ i₂ j₁ j₂ := by
  subst hP hP₁ hP₂
  exact h

/-- The sides of the discs of a copy. -/
theorem walk_copyClosure (hP : P = Q) (S : DiscClosure K P v) (j : ι) :
    StringNet.walk (copyClosure hP S).toMap ((copyClosure hP S).base.1 (Sum.inr j)) =
      StringNet.walk S.toMap (S.base.1 (Sum.inr j)) := by
  subst hP
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The image of the operator of the cylinder of a closure is that of its copy. -/
def copyRange (hP : P = Q) (S : DiscClosure K P v) (Y : ι → Center C) :
    LinearMap.range (S.projector k Y r) ≃ₗ[k]
      LinearMap.range ((copyClosure hP S).projector k Y r) := by
  subst hP
  exact LinearEquiv.refl k _

theorem coe_copyRange (hP : P = Q) (S : DiscClosure K P v) (Y : ι → Center C)
    (x : LinearMap.range (S.projector k Y r)) :
    (copyRange k r hP S Y x : (copyClosure hP S).space k Y) = copyEquiv k hP S Y x.1 := by
  subst hP
  rfl

variable {k r}

/-- **Relabellings of copies.** -/
theorem copyRange_symm_rangeRelabel (h : IsRelabelling S S' σ e) (hP : P = Q) (hP' : P' = Q')
    (h' : IsRelabelling (copyClosure hP S) (copyClosure hP' S') σ e) (Y : ι' → Center C)
    (x : LinearMap.range ((copyClosure hP S).projector k (Y ∘ e) r)) :
    (copyRange k r hP' S' Y).symm (h'.rangeRelabel k r Y x) =
      h.rangeRelabel k r Y ((copyRange k r hP S (Y ∘ e)).symm x) := by
  subst hP hP'
  dsimp only [copyRange, copyClosure] at *
  rfl

/-- **Disjoint unions of copies.** -/
theorem copyRange_symm_rangeUnion (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (hP : P = Q)
    (hP₁ : P₁ = Q₁) (hP₂ : P₂ = Q₂)
    (h' : IsDisjointUnion (copyClosure hP S) (copyClosure hP₁ S₁) (copyClosure hP₂ S₂) i₁ i₂ j₁ j₂)
    (Y : ι → Center C) (x : LinearMap.range ((copyClosure hP₁ S₁).projector k (Y ∘ j₁) r))
    (y : LinearMap.range ((copyClosure hP₂ S₂).projector k (Y ∘ j₂) r)) :
    (copyRange k r hP S Y).symm (h'.rangeUnion k Y r (x ⊗ₜ y)) =
      h.rangeUnion k Y r ((copyRange k r hP₁ S₁ (Y ∘ j₁)).symm x ⊗ₜ
        (copyRange k r hP₂ S₂ (Y ∘ j₂)).symm y) := by
  subst hP hP₁ hP₂
  dsimp only [copyRange, copyClosure] at *
  rfl

end ShortProofs.TuraevViroExtended
