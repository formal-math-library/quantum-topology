/-
The law of the associator in systems of pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.RegroupDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AlphaAct
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AssocAbsorption
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutPieces
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.LeftTreeChoice
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PieceChoiceExists
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.RightTreeChosen
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeReadings

/-!
# The law of the associator

On a circle in sufficiently many steps, coloured by the simple objects of the centre, the vectors
of two glued pants of a choice of pieces with moved units have values on which the generator `α` is
the associator of the centre, up to scalars of the outer legs.  Pieces of the two trees are glued
from cut pants and a cut cylinder, and their readings in the rows of their discs agree.

## Main results

* `exists_scaledTreeValues`: **the law of the associator.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Set Function Bicategory BordismB DefectTQFT TuraevViro StringNet TuraevViro.Surfaces
open BordismPresentation BordismPresentation.Model
open Oriented Oriented.CobBicat

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {I : BuildInput} (κ : CircleColours k C)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
-- the spaces of the system are unfolded to those of the pieces
/-- **The law of the associator.**  For all large numbers of steps the generator `α` is the
associator on the values of two glued pants, up to scalars of the outer legs. -/
theorem exists_scaledTreeValues (hD₀ : D.1 ≠ 0) :
    ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
      (P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
      (U : UnitVectors (steppedCircle (n + 1) hN) r κ), UnitVectors.IsUnit D hD₀ U →
      ∀ (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
      (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
      (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)),
      (∀ i, κ.pairing i = (show κ.dual i ⊗ κ.obj i ⟶ 𝟙_ (Center C) from
        (eqToHom (hdual i) ⊗ₘ eqToHom (hobj i)) ≫ ε_ ((σ₀ i).out : DrinfeldCenter C)
          (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))) →
      (∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
        (X : WordColour κ.Colour a),
        P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X) →
      (pieceSystem D P hD₀).IsCoherent →
      ∀ Φ, IsPiecePantsValues D P σ₀ Φ →
      let S := pieceSystem D P hD₀
      let z : κ.Colour → DrinfeldCenter C := fun i => (σ₀ i).out
      let W : κ.Colour → DrinfeldCenter C := fun i => HasRightDual.rightDual (σ₀ i).out
      ∃ γ : κ.Colour → k, (∀ i, γ i ≠ 0) ∧
        ∃ R : ∀ i j l y : κ.Colour, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one
            RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
              (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
          (∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (j, l) x)
            (w : S.space RibbonGen₁.m (i, x) y), R i j l y (S.rightTree v w) =
              Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
          ∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) x)
            (w : S.space RibbonGen₁.m (x, l) y),
            R i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
              (γ l / γ i) • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
                (α_ (W i) (W j) (W l)).hom)) := by
  classical
  obtain ⟨N₀, hcyl⟩ := exists_cutCylinderPiece (r := r) (κ := κ) (I := I) D hD₀
  refine ⟨N₀, fun n hn hN P U hU σ₀ hobj hdual hpair hsym hS Φ hΦ => ?_⟩
  intro S z W
  obtain ⟨hobj', hdual', ι, γ, hN', P₀, φ, v, zP, Q, ⟨hs, ⟨κ₀, hcells⟩, hγ, hends⟩,
    ⟨hcut, hup, -⟩, ⟨hQ, -⟩, hval⟩ := hΦ.exists_cutPiece D hD₀
  have hne : ∀ i, P.symVec (.id RibbonGen₁.A) i ≠ 0 := fun i =>
    (hsym (.id RibbonGen₁.A) i).symm ▸ P.structuralVec_ne_zero U D hD₀ _ _ i (hU.ne_zero _ i)
  obtain ⟨γ', hN'', P₂, φ', v', zC, ⟨hγ', hends'⟩, ⟨hcut', -, -, -, hup'⟩, hann⟩ :=
    hcyl n hn hN P σ₀ hobj hdual hne
  choose QA c₀ hQA₀ hQA₁ _ hc₀ hannV using hann
  obtain ⟨ιC, ιL, ιR, G, F, hM, hF, hG, hα⟩ := exists_regroup_alpha.{0} hcells
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  have : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  let o : κ.Colour := σ₀.symm (TensorCat.SimpleClass.unit k (DrinfeldCenter C))
  obtain ⟨Φ₀, hΦ₀, -⟩ := hval o o o
  obtain ⟨L, PL, i₁, i₂, gA, gR, Γ, R, PR, i₁', i₂', gA', gR', Γ', R', τ, hτ, ⟨hUL, hL, hΓ⟩,
    ⟨hUR, hR, hΓ'⟩, ⟨hτm, hfaces, hpt⟩, hread⟩ := Piece.exists_treeReadings D hD₀ hM hF hG hs hcut
      hγ hends hup hcut' hγ' hends' hup' hΦ₀ (fun a => ⟨(hQ a).2.2.2.2.1, (hQ a).2.2.2.1⟩)
      (hannV o) (hQA₀ o)
  refine ⟨c₀, hc₀, exists_scaledTreeValues_of_readings D hD₀ P z (L := L)
    (fun i j y => (Φ i j y).toLinearMap) hα
    (fun RQ hf hp i j l y g => P.value_absorb_glue_assoc D U hD₀ _ hsym
      (fun X Y v => hS.rightUnitComp _ X Y v) RQ hf hp i j l y g)
    hτ hfaces hpt c₀ hc₀ fun i j l y => ?_⟩
  obtain ⟨ΨL, ΨR, hΨL, hΨR, hΨ⟩ := hread (κ.obj ∘ letterColour RibbonGen₁.A y)
    (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l))
  let legs : discRow (Sum.elim (κ.obj ∘ letterColour (A₀ := steppedCircle (n + 1) hN)
        RibbonGen₁.A y) (κ.dual ∘ letterColour (A₀ := steppedCircle (n + 1) hN)
          ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)))
      [Sum.inl ⟨⟩, Sum.inr (Sum.inl (Sum.inl ⟨⟩)), Sum.inr (Sum.inl (Sum.inr ⟨⟩)),
        Sum.inr (Sum.inr ⟨⟩)] ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l)) :=
    rowLegs (eqToHom (hobj y)) (eqToHom (hdual i)) (eqToHom (hdual j)) (eqToHom (hdual l))
  have hD : D.1⁻¹ ≠ 0 := inv_ne_zero hD₀
  have hlen : ∀ i, (QA i 1).length - 1 = n := fun i => by
    rw [← List.length_map (fun d => d.1), hQA₁ i, List.length_ofFn, Nat.add_sub_cancel]
  refine ⟨(D.1⁻¹ ^ (n + n) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
      (D.1⁻¹ ^ (n + n) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)),
    Linear.rightComp k _ legs ∘ₗ ΨR,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD) hdim) (mul_ne_zero (pow_ne_zero _ hD) hdim),
    fun x v w => ?_, fun x v w => ?_⟩
  · have key := P.rightTree_reading D hD₀ hdim (fun i j y => (Φ i j y).toLinearMap) hobj hdual hpair
      (Piece.isPantsSpine hs hcut hγ hends) (Piece.isCylinderSpine hcut' hγ' hends')
      (by omega : n ≠ 0) (A₀ := steppedCircle (n + 1) hN) (b := PUnit.unit) hval (hannV i) hUR hR
      hτm hτ hΓ' hΨR x v w
    rw [hlen i] at key
    refine Eq.trans ?_ key
    refine congrArg (fun t => ΨR t ≫ legs) ?_
    refine congrArg (Piece.moveVector k _ hτ rfl _) ?_
    refine congrArg (Piece.value k r D _ _ _ _ _) ?_
    rfl
  · have key := P.leftTree_reading D hD₀ (fun i j y => (Φ i j y).toLinearMap) hobj hdual hpair
      (Piece.isPantsSpine hs hcut hγ hends) (Piece.isCylinderSpine hcut' hγ' hends')
      (by omega : n ≠ 0) (A₀ := steppedCircle (n + 1) hN) (b := PUnit.unit) hval (hannV l) hUL hL
      hΓ hΨL x v w
    rw [hlen l] at key
    exact (congrArg (· ≫ legs) (hΨ _).symm).trans key

end ShortProofs.TuraevViroExtended.Pieces

end
