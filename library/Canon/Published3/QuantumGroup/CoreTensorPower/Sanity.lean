/-
Tests for the completed tensor powers of the core subalgebra.
-/
import Canon.Published3.QuantumGroup.CoreTensorPower
import Canon.Lemmas.Hadic.TensorPower
import Canon.Lemmas.Links3.Hadic.MultilinearSum
import Canon.QuantumGroup.UhCore.Sanity

/-!
# Tests for the completed tensor powers of the core subalgebra

* In order `0` the power is the whole ground ring, in order `1` it is the core subalgebra `X_h`, and
  in order `2` its members are tensors `x ⊗̂ y` of scaled monomials.
* The tensors of elements of `X_h` lie in the power; in rank one those of `E` and of `H` do not.
* For a subalgebra `B` with the scaled monomials as a topological basis, the power is the range of
  the map `B^{⊗̂ m} → U_√h^{⊗̂ m}` given by the inclusion.
-/

noncomputable section

namespace Published3.DrinfeldJimbo.Test

open PowerSeries QuantumGroup TensorProduct

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (w : List I)

/-- The tensors of elements of `X_h` lie in the completed tensor power of `X_h`. -/
theorem tprod_mem_coreTensorPower {m : ℕ} {x : Fin m → UhSqrt k C}
    (hx : ∀ i, x i ∈ UhSqrt.coreSubmodule k C w) :
    (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x) :
      Hadic.completedPower k (UhSqrt k C) m) ∈ coreTensorPower k C w m :=
  Hadic.toCompletion_tprod_mem_convergentSpan k (A := UhSqrt k C)
    (b := fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
      (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ e => e) + ∑ r, n.2.2 r) : k⟦X⟧) •
        (UhB.pbwElement k C (UhSqrt.parameter k) w n : UhSqrt k C)) hx

/-- In order `0` the completed tensor power of `X_h` is the ground ring. -/
theorem coreTensorPower_zero : coreTensorPower k C w 0 = ⊤ := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (⨂[k⟦X⟧] _ : Fin 0, UhSqrt k C) :=
    Hadic.isAdicComplete_of_linearEquiv X
      (PiTensorProduct.isEmptyEquiv (R := k⟦X⟧) (s := fun _ : Fin 0 => UhSqrt k C) (Fin 0)).symm
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨s, rfl⟩ := Hadic.toCompletion_surjective k (S := ⨂[k⟦X⟧] _ : Fin 0, UhSqrt k C) z
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ (tprod_mem_coreTensorPower k C w fun i => i.elim0)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ (hx trivial) (hy trivial)

/-- In order `1` the completed tensor power of `X_h` is `X_h`. -/
theorem coreTensorPower_one (e : Hadic.completedPower k (UhSqrt k C) 1 ≃ₐ[k⟦X⟧] UhSqrt k C)
    (he : ∀ x : Fin 1 → UhSqrt k C,
      e (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = x 0) :
    (coreTensorPower k C w 1).map e.toLinearEquiv.toLinearMap = UhSqrt.coreSubmodule k C w := by
  rw [coreTensorPower, Hadic.map_convergentSpan]
  exact UhCoreSanity.convergentSpan_comp_equiv k (Equiv.funUnique (Fin 1) _) fun n =>
    (he fun i => (X ^ (∑ r, (n i).1 r + ((n i).2.1.sum fun _ e => e) + ∑ r, (n i).2.2 r) : k⟦X⟧) •
      (UhB.pbwElement k C (UhSqrt.parameter k) w (n i) : UhSqrt k C)).symm

/-- In order `2` the members of the family are the tensors of two scaled monomials. -/
theorem coreTensor_two (e : Hadic.completedPower k (UhSqrt k C) 2 ≃ₐ[k⟦X⟧]
      Hadic.completedTensor k (UhSqrt k C) (UhSqrt k C))
    (he : ∀ x : Fin 2 → UhSqrt k C,
      e (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = Hadic.tmul k (x 0) (x 1))
    (n : Fin 2 → (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    e (coreTensor k C w n) = Hadic.tmul k
      ((X ^ (∑ r, (n 0).1 r + ((n 0).2.1.sum fun _ e => e) + ∑ r, (n 0).2.2 r) : k⟦X⟧) •
        (UhB.pbwElement k C (UhSqrt.parameter k) w (n 0) : UhSqrt k C))
      ((X ^ (∑ r, (n 1).1 r + ((n 1).2.1.sum fun _ e => e) + ∑ r, (n 1).2.2 r) : k⟦X⟧) •
        (UhB.pbwElement k C (UhSqrt.parameter k) w (n 1) : UhSqrt k C)) :=
  he _

/-- In order `1` an element of `U_√h` lies in the completed tensor power of `X_h` when it lies in
`X_h`. -/
theorem tprod_mem_coreTensorPower_one_iff (x : UhSqrt k C) :
    (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ => x) :
      Hadic.completedPower k (UhSqrt k C) 1) ∈ coreTensorPower k C w 1 ↔
        x ∈ UhSqrt.coreSubmodule k C w := by
  have he : ∀ x : Fin 1 → UhSqrt k C, ((Hadic.completionPiTensorOneEquiv k (UhSqrt k C)).trans
      (Hadic.toCompletionEquiv k (UhSqrt k C)).symm)
        (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = x 0 := fun x => by
    rw [AlgEquiv.trans_apply, Hadic.completionPiTensorOneEquiv_tprod]
    exact (Hadic.toCompletionEquiv k (UhSqrt k C)).symm_apply_apply (x 0)
  generalize (Hadic.completionPiTensorOneEquiv k (UhSqrt k C)).trans
    (Hadic.toCompletionEquiv k (UhSqrt k C)).symm = e at he
  rw [← coreTensorPower_one k C w e he]
  refine ⟨fun h => ⟨_, h, he fun _ => x⟩, ?_⟩
  rintro ⟨z, hz, hx⟩
  have h : z = Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ => x) :=
    e.injective (hx.trans (he fun _ => x).symm)
  exact h ▸ hz

/-- In rank one the generator `E` does not lie in the completed tensor power of order `1`. -/
theorem E_notMem_coreTensorPower [Subsingleton I] [Nontrivial k] (i : I) :
    (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ =>
        (UhB.E k C (UhSqrt.parameter k) i : UhSqrt k C)) :
      Hadic.completedPower k (UhSqrt k C) 1) ∉ coreTensorPower k C w 1 := fun h =>
  UhCoreSanity.E_notMem k C w i ((tprod_mem_coreTensorPower_one_iff k C w _).1 h)

/-- In rank one the Cartan generator `H` does not lie in the completed tensor power of order `1`. -/
theorem H_notMem_coreTensorPower [Subsingleton I] [Nontrivial k] (i : I) :
    (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ =>
        (UhB.H k C (UhSqrt.parameter k) i : UhSqrt k C)) :
      Hadic.completedPower k (UhSqrt k C) 1) ∉ coreTensorPower k C w 1 := fun h =>
  UhCoreSanity.H_notMem k C w i ((tprod_mem_coreTensorPower_one_iff k C w _).1 h)

/-- For a subalgebra `B` of `U_√h` that has the scaled monomials as a topological basis, the
completed tensor power of `X_h` is the image of `B^{⊗̂ m}`. -/
theorem coreTensorPower_eq_range (m : ℕ) (B : Subalgebra k⟦X⟧ (UhSqrt k C))
    (b : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) → B) (hb : Hadic.IsTopologicalBasis k b)
    (h : ∀ n, (b n : UhSqrt k C) =
      (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ e => e) + ∑ r, n.2.2 r) : k⟦X⟧) •
        (UhB.pbwElement k C (UhSqrt.parameter k) w n : UhSqrt k C)) :
    coreTensorPower k C w m = LinearMap.range (Hadic.completedPowerMap k m B.val.toLinearMap) := by
  rw [Hadic.range_completedPowerMap k hb]
  simp only [AlgHom.toLinearMap_apply, Subalgebra.coe_val, h]
  rfl

end Published3.DrinfeldJimbo.Test

end
