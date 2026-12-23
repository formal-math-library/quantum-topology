/-
Tests for the conditional expectations of the local observables of a quantum spin system.
-/
import Canon.Lemmas.Links3.SpinSystem.ConditionalExpectation
import Canon.Published3.SpinSystem.ConditionalExpectation
import Canon.Quantum.Lattice.PlanarPath

/-!
# Tests for the conditional expectations

* On a product `⊗ u x` of matrices the map is `id ⊗ τ`, and on the operators of a finite set of
  sites it is the partial trace, divided by the dimension.
* The values lie in the algebra of `X`, exactly its elements are fixed, and they can be taken out on
  both sides. The trace and the star are kept.
* The trace pairings with the algebra of `X` determine the value, so that on a quasi-local algebra
  this is the conditional expectation with respect to the trace state.
* The expectations onto the algebras of `X` and `Y` commute, with product that of `X ∩ Y`, and the
  one onto the scalars is the trace.
* A value for two qubits, and an example where the map is not multiplicative.
-/

namespace Published3.LocalObservables.CondExpSanity

open Quantum Quantum.Lattice SpinSystem

variable {V : Type*} [DecidableEq V] {d : V → ℕ} [∀ x, NeZero (d x)] {X Y : Finset V}

/-- Value. On a product of matrices the map is the identity on the factors in `X`, and takes the
normalised traces of the others. -/
theorem condExp_product (h : X ⊆ Y) (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    condExp X (of Y (productOp fun x : Y => u x)) =
      (∏ x ∈ Y \ X, (d x : ℂ)⁻¹ * (u x).trace) • of X (productOp fun x : X => u x) :=
  condExp_elementary_of_subset h u

/-- Property. On the operators of a finite set `Y` of sites the map is the partial trace over the
sites outside `X`, divided by the dimension of the space of these sites. -/
theorem condExp_eq_partialTraceOut (X Y : Finset V) (a : VolumeOp d Y) :
    condExp X (of Y a) = (∏ x ∈ Y \ X, (d x : ℂ))⁻¹ •
      of Y (localOpOn {x : Y | (x : V) ∈ X} (partialTraceOut {x : Y | (x : V) ∈ X} a)) :=
  condExp_of X Y a

/-- Property. The map is a projection onto the algebra of `X`. -/
theorem condExp_eq_self_iff (a : LocalObservables d) :
    condExp X a ∈ supportedOn X ∧ (condExp X a = a ↔ a ∈ supportedOn X) :=
  ⟨condExp_mem X a, fun h => h ▸ condExp_mem X a, condExp_of_mem⟩

/-- Property. The map is linear over the algebra of `X` on both sides. -/
theorem condExp_mul_mul {b c : LocalObservables d} (hb : b ∈ supportedOn X) (hc : c ∈ supportedOn X)
    (a : LocalObservables d) : condExp X (b * a * c) = b * condExp X a * c := by
  rw [condExp_mul_right hc, condExp_mul_left hb]

/-- Property. The map keeps the trace and the star. -/
theorem normalizedTrace_condExp_and_condExp_star (a : LocalObservables d) :
    normalizedTrace (condExp X a) = normalizedTrace a ∧ condExp X (star a) = star (condExp X a) :=
  ⟨normalizedTrace_condExp X a, condExp_star X a⟩

/-- Property. The value at `a` is the only element of the algebra of `X` with the trace pairings of
`a`. -/
theorem eq_condExp_iff_trace (a b : LocalObservables d) :
    b = condExp X a ↔ b ∈ supportedOn X ∧
      ∀ c ∈ supportedOn X, normalizedTrace (b * c) = normalizedTrace (a * c) :=
  eq_condExp_iff a b

/-- Property. In a quasi-local algebra of the spin system the map is the conditional expectation
with respect to the trace state. -/
theorem isTraceExpectation_condExp {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    (a : LocalObservables d) :
    hι.IsTraceExpectation X (lift ι (fun _ _ h x => hι.apply_includeOp h x) a)
      (lift ι (fun _ _ h x => hι.apply_includeOp h x) (condExp X a)) := by
  set φ := lift ι fun _ _ h x => hι.apply_includeOp h x
  refine ⟨?_, fun τ hτ hc b => ?_⟩
  · obtain ⟨b, hb⟩ := condExp_mem X a
    exact ⟨b, congrArg φ hb⟩
  · have key : τ.comp φ.toAlgHom.toLinearMap = normalizedTrace := linearMap_ext fun Y y =>
      DFunLike.congr_fun (volumeTrace_unique (τ.comp (ι Y).toAlgHom.toLinearMap)
        ((congrArg τ (map_one (ι Y))).trans hτ.apply_one) fun p q =>
          (congrArg τ (map_mul (ι Y) p q)).trans
            ((hc _ _).trans (congrArg τ (map_mul (ι Y) q p).symm))) y
    have h := ((eq_condExp_iff a _).1 rfl).2 (of X b) ⟨b, rfl⟩
    rw [← key] at h
    exact (congrArg τ (map_mul φ (condExp X a) (of X b)).symm).trans
      (h.trans (congrArg τ (map_mul φ a (of X b))))

/-- Property. The expectations onto the algebras of `X` and `Y` make a commuting square. -/
theorem condExp_comm (a : LocalObservables d) :
    condExp X (condExp Y a) = condExp (X ∩ Y) a ∧ condExp Y (condExp X a) = condExp (X ∩ Y) a :=
  ⟨condExp_condExp X Y a, by rw [condExp_condExp, Finset.inter_comm]⟩

/-- Value. The expectation onto the scalars is the trace. -/
theorem condExp_scalars (a : LocalObservables d) : condExp ∅ a = normalizedTrace a • 1 :=
  condExp_empty a

/-- Example. Two qubits: for the matrix unit `E` with the entry `1` in the first row and the second
column and the projection `p` onto the first basis vector, the expectation of `E ⊗ p` onto the first
site is `E / 2`. -/
theorem condExp_qubits :
    condExp {0} (of {0, 1} (productOp (d := fun _ : ℕ => 2) fun x =>
      if x = (0 : ℕ) then Matrix.single 0 1 1 else Matrix.single 0 0 1)) =
      (2 : ℂ)⁻¹ • of {0} (productOp (d := fun _ : ℕ => 2) fun _ => Matrix.single 0 1 1) := by
  have h := condExp_product (d := fun _ : ℕ => 2) (X := {0}) (Y := {0, 1}) (by simp)
    fun x => if x = 0 then Matrix.single 0 1 1 else Matrix.single 0 0 1
  rw [show ({0, 1} : Finset ℕ) \ {0} = {1} by decide, Finset.prod_singleton] at h
  have h0 : (fun x : ({0} : Finset ℕ) => if (x : ℕ) = 0 then Matrix.single 0 1 1 else
      Matrix.single 0 0 1) = fun _ => (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun x => if_pos (Finset.mem_singleton.1 x.2)
  rw [h0] at h
  simpa using h

/-- Non-example. The map is not multiplicative: for the projection `p` onto the first basis vector
of a qubit the expectation of `p ^ 2 = p` onto the scalars is `1 / 2`. -/
theorem condExp_not_multiplicative :
    ∃ a b : LocalObservables fun _ : ℕ => 2, condExp ∅ (a * b) ≠ condExp ∅ a * condExp ∅ b := by
  refine ⟨elementary {0} fun _ => Matrix.single 0 0 1, elementary {0} fun _ => Matrix.single 0 0 1,
    fun h => ?_⟩
  have h0 : normalizedTrace (1 : LocalObservables fun _ : ℕ => 2) = 1 := by
    rw [← elementary_one ∅, normalizedTrace_elementary, Finset.prod_empty]
  have h1 := congrArg normalizedTrace h
  simp only [condExp_empty, elementary_mul, smul_mul_smul_comm, mul_one, map_smul,
    normalizedTrace_elementary, Finset.prod_singleton, h0] at h1
  norm_num at h1

end Published3.LocalObservables.CondExpSanity
