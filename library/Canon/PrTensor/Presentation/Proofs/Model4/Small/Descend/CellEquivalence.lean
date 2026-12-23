import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Cells

/-!
# Families of maps that are equivalences of cells

A natural family of maps, possibly between two universes, is an equivalence of cells when it is
surjective and injective on cells of every dimension up to equivalence. Labels that exhaust the
cells of the source then exhaust those of a complete target.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UTrans.IsCellEquivalence`
* `BraidedDualizability.BrTensModel.Small.UTrans.exists_label`
-/

universe a b

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat (IsHomotopyDiscrete)

namespace BraidedDualizability.BrTensModel.Small.UTrans

/-- A family is an equivalence of cells when it is surjective on objects up to equivalence,
reflects their equivalence, is one on all spaces of arrows and at the last depth carries homotopy
discrete spaces to homotopy discrete ones. -/
def IsCellEquivalence : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{a} n}
    {Y : NUpleSimplicialSpace.{b} n}, UTrans X Y → Prop
  | 0, X, Y, T =>
    (∀ y, ∃ x, IsEquivalentObj Y (T.obj x) y) ∧
      (∀ x x', IsEquivalentObj Y (T.obj x) (T.obj x') → IsEquivalentObj X x x') ∧
        (IsHomotopyDiscrete X.core → IsHomotopyDiscrete Y.core)
  | _ + 1, X, Y, T =>
    (∀ y, ∃ x, IsEquivalentObj Y (T.obj x) y) ∧
      (∀ x x', IsEquivalentObj Y (T.obj x) (T.obj x') → IsEquivalentObj X x x') ∧
        ∀ x y, IsCellEquivalence (T.homSpace (x := x) (y := y) rfl rfl)

/-- An equivalence of cells is surjective on objects up to equivalence. -/
theorem IsCellEquivalence.exists_obj : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{a} n}
    {Y : NUpleSimplicialSpace.{b} n} {T : UTrans X Y}, IsCellEquivalence T →
      ∀ y, ∃ x, IsEquivalentObj Y (T.obj x) y
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, h => h.1

/-- An equivalence of cells reflects equivalence of objects. -/
theorem IsCellEquivalence.isEquivalentObj_of_obj : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{a} n}
    {Y : NUpleSimplicialSpace.{b} n} {T : UTrans X Y}, IsCellEquivalence T →
      ∀ x x', IsEquivalentObj Y (T.obj x) (T.obj x') → IsEquivalentObj X x x'
  | 0, _, _, _, h => h.2.1
  | _ + 1, _, _, _, h => h.2.1

/-- An equivalence of cells is one on every space of arrows. -/
theorem IsCellEquivalence.homSpace {n : ℕ} {X : NUpleSimplicialSpace.{a} (n + 1)}
    {Y : NUpleSimplicialSpace.{b} (n + 1)} {T : UTrans X Y} (h : IsCellEquivalence T)
    (x y : X.Obj) :
    IsCellEquivalence (T.homSpace (x := x) (y := y) rfl rfl) :=
  h.2.2 x y

/-- An equivalence of cells carries homotopy discrete spaces of last cells to such spaces. -/
theorem IsCellEquivalence.isHomotopyDiscrete {X : NUpleSimplicialSpace.{a} 0}
    {Y : NUpleSimplicialSpace.{b} 0} {T : UTrans X Y} (h : IsCellEquivalence T)
    (hX : IsHomotopyDiscrete X.core) : IsHomotopyDiscrete Y.core :=
  h.2.2 hX

/-- Labels that exhaust the objects of the source up to equivalence give labels that exhaust those
of a complete target. -/
theorem exists_label {n : ℕ} {X : NUpleSimplicialSpace.{a} n} {Y : NUpleSimplicialSpace.{b} n}
    (T : UTrans X Y) (hY : IsCompleteNFoldSegal Y) {ι : Sort*} {lab : ι → X.Obj}
    {lab₁ : ι → Y.Obj} (hlab : ∀ i, T.obj (lab i) = lab₁ i)
    (h : ∀ x, ∃ i, IsEquivalentObj X (lab i) x)
    (hT : ∀ y, ∃ x, IsEquivalentObj Y (T.obj x) y) (y : Y.Obj) :
    ∃ i, IsEquivalentObj Y (lab₁ i) y := by
  obtain ⟨x, hx⟩ := hT y
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, isEquivalentObj_trans_of_isCompleteNFoldSegal hY
    (T.isEquivalentObj (hlab i) rfl hi) hx⟩

end BraidedDualizability.BrTensModel.Small.UTrans
