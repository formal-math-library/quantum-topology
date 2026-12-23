/-
The canonical insertions of banded surfaces follow replacements of the parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedFamilySquare
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertion

/-!
# Canonical insertions and replacements

When two banded surfaces with one successor on their rims differ by a replacement under which
their parts and rims agree, so do the parts closed by discs, and the canonical insertions
intertwine the maps of the two replacements.

## Main results

* `TuraevViro.Surfaces.IsBandedReplacement.exists_insertion_square`: **the insertions intertwine
  the maps.**
-/

universe w v u

open PreAbstractSimplicialComplex Function TuraevViro.Excision
open CategoryTheory MonoidalCategory TensorCat
open ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces.IsBandedReplacement

variable {n n' nS nS' mW mM N : ℕ} {J ιS ι : Type} [DecidableEq J] [Fintype J]
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ιS → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ιS → Fin nS'}
  {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex SS SS' LW QW}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)}
  {gA gR : Fin N → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {K₀' : PreAbstractSimplicialComplex (Fin n')}
  {P₀' : Set (Fin 3 → Fin n')} {gA' gR' : Fin N → Fin n'} {col : Fin N → J}
  {nxt : Equiv.Perm (Fin N)} {v : ι → Fin n} {v' : ι → Fin n'} {mk : J → Fin N}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (hb : IsBandedReplacement KS KS' e e' q q' K P K₀ gA gR K' P' K₀' gA' gR')
  (h : IsBanded K P K₀ P₀ gA gR col nxt) (h' : IsBanded K' P' K₀' P₀' gA' gR' col nxt)
  (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v) (T' : DiscClosure K' P' v')
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (U' : DiscClosure (bandComplex K' K₀' gA' gR' col ∅) (bandOrientation K' P' K₀' gA' gR' col ∅)
    (bandMarked v' gA' gR' mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))

include hb in
/-- **The insertions intertwine the maps of the replacements.** -/
theorem exists_insertion_square {M : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement W T T' M e e' q q' g) :
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
      (h₀ : IsReplacement W U U' M₀ e e' q q' g),
      ∀ (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
        (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C)),
        hrep.partialMap k (Y ∘ Sum.inl) r D ∘ₗ
            h.insertion k ⟨r.1, r.2.1⟩ hmk T U sh o hsh Y π =
          h'.insertion k ⟨r.1, r.2.1⟩ hmk T' U' sh o hsh Y π ∘ₗ h₀.partialMap k Y r D := by
  classical
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  -- the last stages, the first stages, and the parts
  obtain ⟨h₁, hsq₁⟩ := hrep.exists_partialMap_relabel
    (h.isRelabelling_univ T ((h.stages hmk T sh o hsh).closure Finset.univ))
    (h'.isRelabelling_univ T' ((h'.stages hmk T' sh o hsh).closure Finset.univ))
    (by rw [Finset.coe_univ]; exact h.bandComplex_univ.1.symm)
    (by rw [Finset.coe_univ]; exact h.bandComplex_univ.2.symm)
    (by rw [Finset.coe_univ]; exact h'.bandComplex_univ.1.symm)
    (by rw [Finset.coe_univ]; exact h'.bandComplex_univ.2.symm) k r D
  obtain ⟨M₀, h₂, hsq₂⟩ := hb.exists_family_square k r D h h' hmk T T' sh o hsh Finset.univ h₁
  have h₃ : IsReplacement W U U' M₀ e e' q q' g :=
    h₂.relabel (h.isRelabelling_empty hmk T U sh o hsh) (h'.isRelabelling_empty hmk T' U' sh o hsh)
      (congrArg (bandComplex K K₀ gA gR col) Finset.coe_empty.symm)
      (congrArg (bandOrientation K P K₀ gA gR col) Finset.coe_empty.symm)
      (congrArg (bandComplex K' K₀' gA' gR' col) Finset.coe_empty.symm)
      (congrArg (bandOrientation K' P' K₀' gA' gR' col) Finset.coe_empty.symm)
  obtain ⟨h₂', hsq₀⟩ := h₃.exists_partialMap_relabel
    (h.isRelabelling_empty hmk T U sh o hsh) (h'.isRelabelling_empty hmk T' U' sh o hsh)
    (congrArg (bandComplex K K₀ gA gR col) Finset.coe_empty.symm)
    (congrArg (bandOrientation K P K₀ gA gR col) Finset.coe_empty.symm)
    (congrArg (bandComplex K' K₀' gA' gR' col) Finset.coe_empty.symm)
    (congrArg (bandOrientation K' P' K₀' gA' gR' col) Finset.coe_empty.symm) k r D
  refine ⟨M₀, h₃, fun Y π => LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ :=
    ((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y ⟨r.1, r.2.1⟩).surjective x
  simp only [IsBanded.insertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (hsq₁ _ _).trans (congrArg _ ?_)
  refine (h₁.partialMap_spaceCast k r D _ _).trans (congrArg _ ?_)
  exact ((congrArg _ (congrArg _ (LinearEquiv.symm_apply_apply _ x))).trans
    (LinearMap.congr_fun (hsq₂ Y π) x)).trans (congrArg _
      ((congrArg _ (hsq₀ Y x)).trans (LinearEquiv.symm_apply_apply _ _)).symm)

end TuraevViro.Surfaces.IsBandedReplacement
