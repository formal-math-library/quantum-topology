import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Levels
import Canon.TensorCat.TC.Presentation

/-!
# Small classes of cells from small families

An n-uple simplicial space has small classes of cells if a small family of objects meets all path
components and the spaces of arrows between its members have. In the last step a homotopy discrete
Kan complex with a small set of path components is homotopically small.

## Main results

* `BraidedDualizability.BrTensModel.Small.hasSmallClasses_of_family`
* `BraidedDualizability.BrTensModel.Small.isHoSmall_of_isHomotopyDiscrete`
-/

universe w v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.BrTensModel.Small

/-- An n-uple simplicial space has small classes of cells if a small family of objects meets all
path components and the spaces of arrows between its members have. -/
theorem hasSmallClasses_of_family {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} {ι : Type*}
    [_root_.Small.{w} ι] (f : ι → X.Obj) (hf : ∀ x, ∃ i, SSet.π₀.mk (f i) = SSet.π₀.mk x)
    (h : ∀ i j, HasSmallClasses.{w} (X.homSpace (f i) (f j))) : HasSmallClasses.{w} X := by
  refine ⟨small_of_surjective (f := fun i => SSet.π₀.mk (f i)) fun c => ?_, fun x y => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact hf x
  · obtain ⟨i, hi⟩ := hf x
    obtain ⟨j, hj⟩ := hf y
    exact ⟨f i, f j, hi, hj, h i j⟩

/-- A homotopy discrete Kan complex with a small set of path components is homotopically
small. -/
theorem isHoSmall_of_isHomotopyDiscrete {K : SSet.{v}} [SSet.KanComplex K]
    (hK : TensorCat.IsHomotopyDiscrete K) [_root_.Small.{w} (SSet.π₀ K)] : IsHoSmall.{w} K := by
  obtain ⟨S, φ, hφ⟩ := hK
  have : _root_.Small.{w} (SSet.π₀ ((SimplicialObject.const (Type v)).obj S : SSet.{v})) :=
    small_of_surjective (IsWeakEquivalence.bijective_mapπ₀ hφ).2
  have : _root_.Small.{w} S := small_of_injective (InfinityCat.π₀_mk_const_injective S)
  have : SSet.KanComplex ((SimplicialObject.const (Type v)).obj S : SSet.{v}) :=
    SSet.kanComplex_const S
  exact (isHoSmall_congr hφ).2 (isHoSmall_discrete S)

end BraidedDualizability.BrTensModel.Small
