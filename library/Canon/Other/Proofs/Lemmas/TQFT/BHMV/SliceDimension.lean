import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPathSlice
import Canon.Other.Proofs.Lemmas.LinearAlgebra.DiagonalEigenspace
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlice
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceDimension

/-!
# The dimension of the slice of a coloured point

If the colourings of the petals of genus `g + 1` with paths of colours from `0` to `0` give
independent vectors, each multiplied by the chord curve by the value of the colour behind the first
petal and by the curve across the first hole by that of the first petal, they are as many as the
dimension, so the slice of colour `j` is as large as the multiplicities of `j` in the rows of `g`
petals add up to.

## Main results

* `Canon.BHMVPlanar.finrank_petalSlice`
-/

noncomputable section

open Finset Module
open Canon.Skein.Encircling (loopEigen)
open Canon.TL (colourPaths petalMultiplicity slicePaths)

namespace Canon.BHMVPlanar

/-- The colourings of `g` petals below `m` with paths from `0` to `0` at level `k`. -/
abbrev ColouredPath (k m g : ℕ) : Type :=
  {x : (Fin g → Fin m) × (Fin (2 * g + 1) → Fin (k + 1)) //
    x.2 ∈ colourPaths k (fun t : Fin (2 * g) => (x.1 ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) 0}

/-- The coloured paths are as many as the multiplicities of the vacuum add up to. -/
theorem card_colouredPath (k m g : ℕ) : Fintype.card (ColouredPath k m g) =
    ∑ a : Fin g → Fin m, petalMultiplicity k (fun i => (a i : ℕ)) 0 := by
  simp only [TL.petalMultiplicity_eq_card_colourPaths _ (Nat.zero_le k)]
  rw [← card_sigma, Fintype.card_subtype]
  exact card_bij' (fun x _ => ⟨x.1, x.2⟩) (fun y _ => (y.1, y.2))
    (fun x hx => by simpa using hx) (fun y hy => by simpa using hy)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coloured paths through a first petal of colour `j / 2` that leave it in `j`. -/
abbrev SlicePath (k m g j : ℕ) : Type :=
  {x : ColouredPath k m (g + 1) // (x.1.1 0 : ℕ) = j / 2 ∧ (x.1.2 ⟨2, by omega⟩ : ℕ) = j}

/-- These paths are as many as the multiplicities of `j` in the other petals add up to. -/
theorem card_slicePath {k m g j : ℕ} (hj : Even j) (hjk : j ≤ k) (hjm : j / 2 < m) :
    Fintype.card (SlicePath k m g j) =
      ∑ a : Fin g → Fin m, petalMultiplicity k (fun i => (a i : ℕ)) j := by
  rw [TL.sum_petalMultiplicity_eq_card_slice hj hjk hjm, slicePaths, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {g j r : ℕ} {A : ℂˣ}

/-- The slice of colour `j`, from a diagonal family of coloured paths that spans. -/
theorem finrank_petalSlice (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r)) (hj : Even j)
    (hjr : j ≤ r - 2) (e : ColouredPath (r - 2) (r - 1) (g + 1) → bhmvStateSpace ℂ A [g + 1])
    (hli : LinearIndependent ℂ e)
    (hchord : ∀ x, bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ ℂ A (StandardSurface.chordCurve (g + 1) g.succ_pos).flatLift) (e x) =
        loopEigen A (x.1.2 ⟨2, by omega⟩ : ℕ) • e x)
    (harc : ∀ x, bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve (g + 1) true g.succ_pos).flatLift) (e x) =
        loopEigen A (x.1.1 0 : ℕ) • e x) :
    finrank ℂ (petalSlice A g j) =
      ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j := by
  have := finite_bhmvStateSpace (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * r, by omega, hA.pow_eq_one⟩)
    (hA.pow_ne_one_of_pos_of_lt (by omega) (by omega)) [g + 1]
  rw [← card_slicePath hj hjr (by omega), petalSlice,
    Module.End.finrank_inf_eigenspace hli
      ((finrank_bhmvStateSpace_eq_sum_petalMultiplicity hr
        (IsPrimitiveRoot.coe_units_iff.2 hA)).le.trans (card_colouredPath _ _ _).ge)
      hchord harc, ← Nat.card_eq_fintype_card]
  have hinj := Skein.injOn_loopEigen hA
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun h => ⟨hinj ?_ ?_ h.2, hinj ?_ ?_ h.1⟩,
    fun h => ⟨congrArg (loopEigen A) h.2, congrArg (loopEigen A) h.1⟩⟩) <;>
    simp only [coe_range, Set.mem_Iio] <;> omega

end Canon.BHMVPlanar

end
