/-
Tests of the pivotal structures of the weight representations of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.WeightRepBidual.Sanity
import Canon.Published3.QuantumGroup.WeightRepDuality.Sanity
import Canon.Published3.QuantumGroup.WeightRepPivotal

/-!
# The pivotal structures of the weight representations, tested

* The dimension of a representation with a basis of weight vectors is the sum of the values of the
  character at their weights; for the vector representation of quantum `sl₂` it is `q + q⁻¹`.
* For the trivial character of a torus the isomorphisms with the double duals are the evaluations.
-/

noncomputable section

namespace Published3.QuantumGroup.WeightRepPivotalSanity

universe u

open _root_.QuantumGroup CategoryTheory MonoidalCategory TensorProduct WeightRep ProjectiveWeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- Value: the dimension of a representation with a basis of weight vectors is the sum of the values
of the character at their weights. -/
theorem rightTrace_id (χ : AddChar X kˣ) (hχ : ∀ i, χ (α i) = q ^ (2 * C.d i))
    (M : ProjectiveWeightRep D k q) {ι : Type*} [Fintype ι] (b : Module.Basis ι k M.obj.V)
    {w : ι → X} (hb : ∀ i, b i ∈ M.obj.weight (w i)) :
    letI := pivotalOfCharacter (D := D) χ hχ
    (PivotalCategoryB.rightTrace (𝟙 M)).hom.1 (1 : k) = ∑ i, (χ (w i) : k) := by
  let _ := pivotalOfCharacter (D := D) χ hχ
  let T : M.obj.V ⊗[k] Module.Dual k M.obj.V →ₗ[k] k :=
    (ε_ (Mᘁ) ((Mᘁ)ᘁ)).hom.1 ∘ₗ ((PivotalCategoryB.pivotalIso M).hom ▷ Mᘁ).hom.1
  have hT (v : M.obj.V) (f : Module.Dual k M.obj.V) :
      T (v ⊗ₜ f) = f (M.obj.characterAction χ v) := rfl
  rw [PivotalCategoryB.rightTrace, Category.id_comp]
  refine (congrArg T (WeightRepDualityTest.exactPairing_eq M.obj b).2).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT, M.obj.characterAction_apply χ (hb i), map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end General

/-- Value: for the character `x ↦ q ^ x` the dimension of the vector representation of quantum `sl₂`
is `q + q⁻¹`. -/
theorem rightTrace_vectorRep (k : Type u) [CommRing k] (q : kˣ) :
    letI := pivotalOfCharacter (D := slTwo_pairing) (twoRhoCharacter ReductiveDatum.sl2 q)
      fun _ => StandardPivotalSanity.sl2_twoRhoCharacter q 2
    (PivotalCategoryB.rightTrace (𝟙 (⟨vectorRep k q, inferInstanceAs (Module.Finite k (Fin 2 → k)),
      inferInstanceAs (Module.Projective k (Fin 2 → k))⟩ :
        ProjectiveWeightRep slTwo_pairing k q))).hom.1 (1 : k) = (q : k) + ((q⁻¹ : kˣ) : k) := by
  have hb (i : Fin 2) : Pi.basisFun k (Fin 2) i ∈ coordDegree k ![(1 : ℤ), -1] (![1, -1] i) := by
    rw [Pi.basisFun_apply]
    exact single_mem_coordDegree k ![1, -1] i 1
  refine (rightTrace_id _ _ _ (Pi.basisFun k (Fin 2)) hb).trans ?_
  rw [Fin.sum_univ_two, StandardPivotalSanity.sl2_twoRhoCharacter,
    StandardPivotalSanity.sl2_twoRhoCharacter]
  exact congrArg₂ (fun a b : kˣ => (a : k) + b) (zpow_one q) (zpow_neg_one q)

/-- Value: for a torus and the trivial character the isomorphisms with the double duals are the
evaluations. -/
theorem pivotalIso_torus (M : ProjectiveWeightRep (C := noRoots)
    (α := fun i : Empty => (i.elim : ℤ)) (h := fun i => i.elim) (fun i => i.elim) ℚ 1)
    (v : M.obj.V) (f : Module.Dual ℚ M.obj.V) :
    (show Module.Dual ℚ (Module.Dual ℚ M.obj.V) from
      ((pivotalOfCharacter 1 fun i => i.elim).pivotalIso M).hom.hom.1 v) f = f v :=
  WeightRepBidualSanity.bidualIso_torus M v f

end Published3.QuantumGroup.WeightRepPivotalSanity

end
