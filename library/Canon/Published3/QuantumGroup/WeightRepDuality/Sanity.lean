import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.WeightRepDuality

/-!
# The dualities of weight representations, tested

* The evaluation and the coevaluation are those of the module: in a basis the coevaluation is the
  sum of the basis vectors tensored with the coordinates.
* Every right dual object of a finitely generated projective weight representation is isomorphic to
  its dual, and every left dual object to its dual on the other side.
-/

namespace Published3.QuantumGroup.WeightRepDualityTest

universe u

open _root_.QuantumGroup WeightRep CategoryTheory MonoidalCategory TensorProduct

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)

variable [Module.Finite k M.V] [Module.Projective k M.V]

/-- The evaluation and the coevaluation of the duality with the dual. In a basis the coevaluation is
the sum of the basis vectors tensored with the coordinates. -/
theorem exactPairing_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι k M.V) :
    (exactPairing M).evaluation'.1 = contractLeft k M.V ∧
      (exactPairing M).coevaluation'.1 (1 : k) = ∑ i, b i ⊗ₜ[k] b.coord i := by
  refine ⟨rfl, ?_⟩
  change (1 : k) • TensorProduct.comm k _ _ (canonicalTensor k M.V) = _
  rw [one_smul, canonicalTensor_eq_sum b, map_sum]
  rfl

/-- The evaluation and the coevaluation of the duality with the dual on the other side. -/
theorem leftExactPairing_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι k M.V) :
    (leftExactPairing M).evaluation'.1 = contractRight k M.V ∧
      (leftExactPairing M).coevaluation'.1 (1 : k) = ∑ i, b.coord i ⊗ₜ[k] b i :=
  ⟨rfl, (one_smul k (canonicalTensor k M.V)).trans (canonicalTensor_eq_sum b)⟩

/-- Every right dual object is isomorphic to the dual, and every left dual object to the dual on the
other side. -/
theorem nonempty_iso_dual (N : WeightRep D k q) :
    (Nonempty (ExactPairing M N) → Nonempty (N ≅ M.dual)) ∧
      (Nonempty (ExactPairing N M) → Nonempty (N ≅ M.leftDual)) :=
  ⟨fun ⟨p⟩ => ⟨rightDualIso p (exactPairing M)⟩, fun ⟨p⟩ => ⟨leftDualIso p (leftExactPairing M)⟩⟩

end General

/-- In the duality of the vector representation the first coordinate has the value `1` at the first
basis vector. -/
theorem exactPairing_vector (k : Type u) [CommRing k] (q : kˣ) :
    (exactPairing (vectorRep k q)).evaluation'.1 (firstCoord k q ⊗ₜ[k] (![1, 0] : Fin 2 → k)) =
      (1 : k) :=
  rfl

/-- In the duality on the other side the first coordinate has the value `1` at the first basis
vector. -/
theorem leftExactPairing_vector (k : Type u) [CommRing k] (q : kˣ) :
    (leftExactPairing (vectorRep k q)).evaluation'.1 ((![1, 0] : Fin 2 → k) ⊗ₜ[k] firstCoord k q) =
      (1 : k) :=
  rfl

end Published3.QuantumGroup.WeightRepDualityTest
