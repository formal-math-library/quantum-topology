/-
The Rokhlin invariant of the sphere reglued by a closed word of twists.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LinkMatrix
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.RokhlinBridge
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Gluing

/-!
# The sphere reglued by a closed word

Cutting the sphere along a collared surface and gluing by the inverse of a word of twists is
surgery on the layered link of the word. When the classes of the cores are written through a
family with a given linking pairing and the word is closed, with cores of odd self-pairing, the
Rokhlin invariant of the result is the residue of the word.

## Main results

* `StableMappingClass.linkingMatrix_eq_wordMatrix`;
* `StableMappingClass.isRokhlinInvariantMod2_of_word`.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : Canon.LayerCollar F) {m : Type*} [Fintype m] (e : m → loopLattice F)
  {S : Matrix m m ℤ} (hS : ∀ a b, S a b = levelPairing c (e a) (e b))
  {w : List (Canon.SignedBand F)} {C : Matrix m (Fin w.length) ℤ}
  (hC : ∀ i, (coreLoop w[i]).latticeClass = ∑ a, C a i • e a)

include hS hC in
/-- Read through a family, the pairing of two cores is an entry of a congruent matrix. -/
theorem levelPairing_core (i j : Fin w.length) :
    levelPairing c (coreLoop w[i]).latticeClass (coreLoop w[j]).latticeClass =
      (Cᵀ * S * C) i j := by
  simp only [hC, map_sum, map_zsmul, AddMonoidHom.coe_finsetSum, Finset.sum_apply,
    AddMonoidHom.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul, hS]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

include hS hC in
/-- The linking matrix of a layered link is the matrix of the word. -/
theorem linkingMatrix_eq_wordMatrix :
    (c.layeredLink w).linkingMatrix =
      BirmanCraggs.wordMatrix S C fun i => letterSign c w[i] := by
  ext i j
  refine (linkingMatrix_layeredLink c w i j).trans ?_
  rw [levelPairing_core c e hS hC i j, levelPairing_core c e hS hC j i,
    levelPairing_core c e hS hC i i]
  rfl

variable [T2Space F] [CompactSpace F]

include hS hC in
/-- Regluing by a closed word along cores of odd self-pairing has the residue of the word as
Rokhlin invariant. -/
theorem isRokhlinInvariantMod2_of_word {V : Set Canon.SphereThree}
    (hV : Canon.IsSideCollar (X := Canon.orientedSphereThree.carrier)
      (Canon.toSphereThree ∘ c.toFun) V)
    {N : Canon.ClosedOrientedManifold 3} {jA : hV.lowPiece → N.carrier}
    {jB : hV.highPiece → N.carrier}
    (g : Canon.IsGlueData (Canon.orientedSphereThree.orientation.restrict hV.lowPiece)
      (Canon.orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
      ((Canon.TwistWord.toDiffeomorph w).symm : F → F) jA jB)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hw : BirmanCraggs.IsClosedWord S C fun i => letterSign c w[i])
    (hq : ∀ i, Odd ((Cᵀ * S * C) i i)) :
    Manifold3.IsRokhlinInvariantMod2 (Manifold.Orientation.ofOther N.orientation)
      (BirmanCraggs.wordResidue S C fun i => letterSign c w[i]) := by
  refine StableMappingClass.isRokhlinInvariantMod2_of_isRokhlinInvariant hN
    ⟨c.layeredLink w, c.isIntegralSurgery_layeredLink hV w g, ?_⟩
  rw [linkingMatrix_eq_wordMatrix c e hS hC]
  exact hw.hasRokhlinValue hq

end StableMappingClass
