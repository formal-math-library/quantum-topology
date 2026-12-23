import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.CellEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.ModelTransfer

/-!
# The family to a small model is an equivalence of cells

A family that factors as a levelwise weak equivalence of complete spaces followed by a bijective
family is an equivalence of cells; in particular the family to a small model is one.

## Main results

* `BraidedDualizability.BrTensModel.Small.isHomotopyDiscrete_of_bijective`
* `BraidedDualizability.BrTensModel.Small.UTrans.isCellEquivalence_ofDown`
-/

universe a b w v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat (IsHomotopyDiscrete)

namespace BraidedDualizability.BrTensModel.Small

open Transport

/-- A simplicial set of a smaller universe in bijection with a homotopy discrete Kan complex is
homotopy discrete. -/
theorem isHomotopyDiscrete_of_bijective {Z : SSet.{a}} {Y : SSet.{b}} [SSet.KanComplex Z]
    (D : UHom Z Y) (hD : ∀ m, Function.Bijective (D.app m)) (h : IsHomotopyDiscrete Z) :
    IsHomotopyDiscrete Y := by
  obtain ⟨S, φ, hφ⟩ := h
  have hs : Function.Surjective fun y : Y _⦋0⦌ => φ.app _ ((D.inv hD).app (op ⦋0⦌) y) := by
    intro s
    obtain ⟨c, hc⟩ := hφ.bijective_mapπ₀.2
      (SSet.π₀.mk (s : ((SimplicialObject.const (Type a)).obj S : SSet.{a}) _⦋0⦌))
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨D.app _ z, (congrArg (φ.app (op ⦋0⦌)) ?_).trans
      (InfinityCat.π₀_mk_const_injective S ((SSet.mapπ₀_mk φ z).symm.trans hc))⟩
    exact (hD _).1 (D.app_inv hD _ _)
  have : _root_.Small.{b} S := small_of_surjective hs
  have : SSet.KanComplex ((SimplicialObject.const (Type a)).obj S : SSet.{a}) :=
    SSet.kanComplex_const S
  let e := equivShrink.{b} S
  refine ⟨Shrink.{b} S, (D.inv hD).conj (UHom.ofMap e) φ,
    FFTEngine.isWeakEquivalence_of_bijective (S := D) (T := UHom.ofMap e) hD
      (fun _ => e.bijective) (fun m x => ?_) hφ⟩
  change e (φ.app m x) = e (φ.app m ((D.inv hD).app m (D.app m x)))
  rw [(hD m).1 (D.app_inv hD m (D.app m x))]

namespace UTrans

/-- A family that factors as a levelwise weak equivalence of complete spaces followed by a
bijective family is an equivalence of cells. -/
theorem isCellEquivalence_of_factor {n : ℕ} {X Z : NUpleSimplicialSpace.{max w v} n}
    {Y : NUpleSimplicialSpace.{w} n} {T : UTrans X Y} {D : UTrans Z Y} {f : X ⟶ Z}
    (hT : T.Commutes D f (𝟙 Y)) (hD : D.IsBijective) (hf : IsCompleteEquivalence f) :
    IsCellEquivalence T := by
  induction n with
  | zero =>
    refine ⟨exists_isEquivalentObj_of_factor hT hD hf,
      fun _ _ h => isEquivalentObj_of_factor hT hD hf h, fun h => ?_⟩
    have : SSet.KanComplex (Z.obj (op (zeroIndex 0))) := hf.2.1.2.1 (zeroIndex 0)
    exact isHomotopyDiscrete_of_bijective (D.app _) (hD _)
      (isHomotopyDiscrete_of_source (hf.2.2 _) h)
  | succ n ih =>
    exact ⟨exists_isEquivalentObj_of_factor hT hD hf,
      fun _ _ h => isEquivalentObj_of_factor hT hD hf h, fun x x' =>
        ih (commutes_homSpace_factor hT rfl rfl) (isBijective_homSpace _ hD _ _)
          (hf.homSpaceMap x x')⟩

/-- The family of a levelwise weak equivalence of complete spaces to a lift is an equivalence of
cells. -/
theorem isCellEquivalence_ofDown {n : ℕ} {X : NUpleSimplicialSpace.{max w v} n}
    {Y : NUpleSimplicialSpace.{w} n} (r : X ⟶ Y ⋙ SSet.uliftFunctor.{v})
    (hr : IsCompleteEquivalence r) :
    IsCellEquivalence (ofDown r) :=
  isCellEquivalence_of_factor (commutes_ofDown r) (isBijective_down Y) hr

end UTrans

end BraidedDualizability.BrTensModel.Small
