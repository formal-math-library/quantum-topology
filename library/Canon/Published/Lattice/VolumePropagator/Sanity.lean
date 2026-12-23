/-
Tests for the propagators of time-dependent interactions in finite volumes.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.SpectralFlowBasics
import Canon.Published.Lattice.BoundedPath
import Canon.Published.Lattice.VolumePropagator
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for propagators in finite volumes

* An interaction with self-adjoint terms that are continuous in time has a propagator in every
  finite volume, and only one; so has a path of bounded `F`-norm.
* A propagator is a cocycle: `U t s * U s r = U t r`.
* Interactions that do not depend on the time have the propagator `exp (-i (t - s) H)`.
* A field on every site that grows linearly in time has the propagator `exp (-i n (t² - s²) / 2)` in
  a volume of `n` sites. The inverse operators, with the two times exchanged, are no propagator.
-/

namespace Published.Lattice

namespace VolumePropagatorSanity

open Quantum Quantum.Lattice Set

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}
  {Λ : Finset V} {U W : ℝ → ℝ → VolumeOp d Λ}

/-- The Hamiltonian of self-adjoint terms is self-adjoint. -/
theorem isSelfAdjoint_volumeHamiltonian {Ψ : ∀ X : Finset V, VolumeOp d X}
    (h : ∀ X, IsSelfAdjoint (Ψ X)) (Λ : Finset V) : IsSelfAdjoint (volumeHamiltonian Ψ Λ) := by
  refine isSelfAdjoint_sum (R := VolumeOp d Λ) _ fun X _ => ?_
  rw [← includeHom_apply]
  exact (h X).map (includeHom (Finset.mem_powerset.1 X.2))

/-- The Hamiltonian of continuous terms is continuous. -/
theorem continuousOn_volumeHamiltonian {S : Set ℝ} (h : ∀ X, ContinuousOn (fun t => Φ t X) S)
    (Λ : Finset V) : ContinuousOn (fun t => volumeHamiltonian (Φ t) Λ) S := by
  refine continuousOn_finsetSum _ fun X _ => ?_
  simp_rw [← includeHom_apply]
  exact (includeHom (d := d) (Finset.mem_powerset.1 X.2)).toAlgHom.toLinearMap
    |>.continuous_of_finiteDimensional.comp_continuousOn (h X)

/-- Property. An interaction whose terms are self-adjoint and continuous in time has a propagator in
every finite volume, and only one. -/
theorem exists_isVolumePropagator (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ t X))
    (h2 : ∀ X, ContinuousOn (fun t => Φ t X) (Icc 0 1)) (Λ : Finset V) :
    ∃ U, IsVolumePropagator Φ Λ U ∧ ∀ W, IsVolumePropagator Φ Λ W →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, W t s = U t s := by
  choose! u hu _ hu' using fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) =>
    SpectralFlow.exists_isPropagator (continuousOn_volumeHamiltonian h2 Λ)
      (fun t ht => isSelfAdjoint_volumeHamiltonian (h1 t ht) Λ) hs
  exact ⟨fun t s => u s t, hu, fun W hW s hs => hu' s hs _ (hW s hs)⟩

/-- Property. A path of bounded `F`-norm has a propagator in every finite volume. -/
theorem exists_isVolumePropagator_of_isBoundedPath {V : Type*} [MetricSpace V] [DecidableEq V]
    {d : V → ℕ} {F : ℝ → ℝ} {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} (h : IsBoundedPath F Φ)
    (Λ : Finset V) : ∃ U, IsVolumePropagator Φ Λ U :=
  (exists_isVolumePropagator h.isSelfAdjoint h.continuousOn Λ).imp fun _ => And.left

/-- Property. Unitarity is automatic: a solution of the differential equation with `W s s = 1` is the
propagator, if there is one. -/
theorem eq_of_hasDerivWithinAt (hU : IsVolumePropagator Φ Λ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h1 : W s s = 1) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => W t s)
      (-Complex.I • (volumeHamiltonian (Φ t) Λ * W t s)) (Icc 0 1) t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : U t s = W t s :=
  (hU s hs).eqOn_solution (V := fun t => W t s) h1 h2 ht

/-- Property. The evolution from `r` to `s` followed by that from `s` to `t` is the evolution from
`r` to `t`. -/
theorem mul_eq (hU : IsVolumePropagator Φ Λ U) {r s t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : U t s * U s r = U t r := by
  have hu := (hU r hr).mem_unitary s hs
  have h := (hU s hs).eqOn_solution (V := fun t => U t r * star (U s r))
    (Unitary.mul_star_self_of_mem hu) (fun t ht => by
      refine (((hU r hr).hasDerivWithinAt t ht).mul_const (star (U s r))).congr_deriv ?_
      rw [smul_mul_assoc, mul_assoc]) ht
  simp only at h
  rw [h, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]

/-- Property. Exchanging the two times gives the inverse operator. -/
theorem star_eq (hU : IsVolumePropagator Φ Λ U) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : star (U t s) = U s t := by
  have h := mul_eq hU hs ht hs
  rw [(hU s hs).apply_self] at h
  have h1 := congrArg (· * star (U t s)) h
  simp only [mul_assoc, one_mul] at h1
  rw [← h1, Unitary.mul_star_self_of_mem ((hU s hs).mem_unitary t ht), mul_one]

/-- The propagator of a constant path. -/
theorem isPropagator_exp {A : Type*} [CStarAlgebra A] {H : A} (hH : IsSelfAdjoint H) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : SpectralFlow.IsPropagator (fun _ => H) s fun t =>
      NormedSpace.exp (-(Complex.I * (t - s)) • H) := by
  refine ⟨hs, fun t _ => ?_, by simp, fun t _ => ?_⟩
  · have h := (selfAdjoint.expUnitary
      ⟨(-(t - s) : ℝ) • H, IsSelfAdjoint.smul (IsSelfAdjoint.all _) hH⟩).2
    rw [selfAdjoint.expUnitary_coe] at h
    convert h using 2
    simp only
    rw [← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf
  · have h : HasDerivAt (fun t : ℝ => -(Complex.I * ((t : ℂ) - s))) (-Complex.I) t := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (s : ℂ)).const_mul Complex.I |>.fun_neg
    exact ((hasDerivAt_exp_smul_const' H (-(Complex.I * ((t : ℂ) - s)))).scomp t h).hasDerivWithinAt

/-- Example. Self-adjoint terms that do not depend on the time have the propagator
`exp (-i (t - s) H)`. -/
theorem isVolumePropagator_exp {Ψ : ∀ X : Finset V, VolumeOp d X} (h : ∀ X, IsSelfAdjoint (Ψ X))
    (Λ : Finset V) : IsVolumePropagator (fun _ => Ψ) Λ fun t s =>
      NormedSpace.exp (-(Complex.I * (t - s)) • volumeHamiltonian Ψ Λ) :=
  fun _ => isPropagator_exp (isSelfAdjoint_volumeHamiltonian h Λ)

/-- The Hamiltonian of an interaction with a multiple of the identity at every site. -/
theorem volumeHamiltonian_sites (d : V → ℕ) (c : ℂ) (Λ : Finset V) :
    volumeHamiltonian (d := d) (fun X => if X.card = 1 then c • 1 else 0) Λ = (Λ.card * c) • 1 := by
  have h (X : Λ.powerset) : includeOp (d := d) (Finset.mem_powerset.1 X.2)
      (if X.1.card = 1 then c • 1 else 0) = if X.1.card = 1 then c • 1 else 0 := by
    rw [← includeHom_apply]
    split_ifs
    · rw [map_smul, map_one]
    · rw [map_zero]
  rw [volumeHamiltonian, Finset.sum_congr rfl fun X _ => h X, Finset.sum_coe_sort Λ.powerset
    (fun X => if X.card = 1 then c • (1 : VolumeOp d Λ) else 0), ← Finset.sum_filter,
    Finset.sum_const, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
    Nat.choose_one_right, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- The propagator of a path of multiples of the identity. -/
theorem isPropagator_smul_one {A : Type*} [CStarAlgebra A] {f h : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (h t) (Icc 0 1) t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : SpectralFlow.IsPropagator (fun t => (h t : ℂ) • (1 : A)) s fun t =>
      Complex.exp (-(Complex.I * (f t - f s))) • 1 := by
  refine ⟨hs, fun t _ => ?_, by simp, fun t ht => ?_⟩
  · rw [Unitary.mem_iff]
    simp only [star_smul, star_one, smul_mul_smul, one_mul, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    simp
  · have h1 := ((hf t ht).ofReal_comp.sub_const (f s : ℂ)).const_mul Complex.I |>.fun_neg
    refine (h1.cexp.smul_const (1 : A)).congr_deriv ?_
    rw [smul_mul_smul, one_mul, smul_smul]
    ring_nf

/-- Example. For a single site with the term `1` the propagator is `exp (-i (t - s))`. -/
theorem isVolumePropagator_site : IsVolumePropagator (V := Unit) (d := fun _ => 2)
    (fun _ X => if X.card = 1 then 1 else 0) {()} fun t s =>
      Complex.exp (-(Complex.I * (t - s))) • 1 := by
  intro s hs
  have h := volumeHamiltonian_sites (V := Unit) (fun _ => 2) 1 {()}
  simp only [one_smul ℂ, Finset.card_singleton, Nat.cast_one, one_mul] at h
  simp only [h]
  have h1 := isPropagator_smul_one (A := VolumeOp (fun _ : Unit => 2) {()}) (f := id)
    (fun t _ => hasDerivWithinAt_id t _) hs
  simpa using h1

/-- The evolution of the single site from the time `0` to the time `1`. -/
theorem exp_eq_of_isVolumePropagator {u : ℝ → ℝ → ℂ} (h : IsVolumePropagator (V := Unit)
    (d := fun _ => 2) (fun _ X => if X.card = 1 then 1 else 0) {()} fun t s => u t s • 1) :
    Complex.exp (-Complex.I) = u 1 0 := by
  have h1 := (isVolumePropagator_site 0 (by simp)).eqOn (h 0 (by simp)) (x := 1) (by simp)
  have h2 := smul_left_injective ℂ (one_ne_zero (α := VolumeOp (fun _ : Unit => 2) {()})) h1
  simpa using h2

/-- Non-example. The inverse operators, with the two times exchanged, are no propagator. -/
theorem not_isVolumePropagator_inverse : ¬ IsVolumePropagator (V := Unit) (d := fun _ => 2)
    (fun _ X => if X.card = 1 then 1 else 0) {()} fun t s =>
      Complex.exp (Complex.I * (t - s)) • 1 := by
  intro h
  have h1 := congrArg Complex.im
    (exp_eq_of_isVolumePropagator (u := fun t s => Complex.exp (Complex.I * (t - s))) h)
  have := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
  simp [Complex.exp_im] at h1
  linarith

/-- Non-example. Without any change in time the differential equation fails. -/
theorem not_isVolumePropagator_one : ¬ IsVolumePropagator (V := Unit) (d := fun _ => 2)
    (fun _ X => if X.card = 1 then 1 else 0) {()} fun _ _ => 1 := by
  intro h
  have h1 := congrArg Complex.im
    (exp_eq_of_isVolumePropagator (u := fun _ _ => 1) (by simpa using h))
  have := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
  simp [Complex.exp_im] at h1
  linarith

/-- Example. In a field that grows linearly in time, with the term `t` at every site, the propagator
of a volume of `n` sites is `exp (-i n (t² - s²) / 2)`. -/
theorem isVolumePropagator_linear (d : V → ℕ) (Λ : Finset V) :
    IsVolumePropagator (d := d) (fun t X => if X.card = 1 then (t : ℂ) • 1 else 0) Λ fun t s =>
      Complex.exp (-(Complex.I * (Λ.card * t ^ 2 / 2 - Λ.card * s ^ 2 / 2))) • 1 := by
  intro s hs
  simp only [volumeHamiltonian_sites]
  have h := isPropagator_smul_one (A := VolumeOp d Λ) (f := fun t => Λ.card * t ^ 2 / 2)
    (h := fun t => Λ.card * t) (fun t _ => ?_) hs
  · simpa using h
  · refine ((((hasDerivAt_id t).fun_pow 2).const_mul (Λ.card : ℝ)).div_const 2
      |>.congr_deriv ?_).hasDerivWithinAt
    simp
    ring

end VolumePropagatorSanity

end Published.Lattice
