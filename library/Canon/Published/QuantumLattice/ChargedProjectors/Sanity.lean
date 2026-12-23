/-
Tests for commuting projector Hamiltonians with a charge.
-/
import Canon.Published.QuantumLattice.ChargedProjectors
import Canon.Quantum.Lattice.KuboHall.Sanity

/-!
# Tests for commuting projector Hamiltonians with a charge

The qubits of the square lattice with their excitation numbers as charges carry the examples.

* The projections on one excitation, spread evenly over three sites, for disjoint triples of sites
  all over the plane are such a Hamiltonian of range two, and of no range up to one.
* One projection on the even superposition of the states of a site is such a Hamiltonian without
  charges, but not with the excitation numbers.
* No such Hamiltonian: half-integer charges; an excitation number together with a projection that
  moves it; twice a projection.
* Each term commutes with the charge of its sites in the algebra of these sites, and with the charge
  of every larger volume; the action of `U(1)` fixes it; its norm is at most one.
* The energies of the finite volumes are natural numbers.
* On a finite lattice the notion is the source's.
-/

namespace Published.QuantumLattice.ChargedProjectorsSanity

open Quantum.Lattice Quantum.Lattice.KuboHallSanity Quantum.Lattice.QuasiLocalSanity
open Quantum.Lattice.TwoSiteResponse (siteHom numberMatrix plusMatrix)
open FurtherTheory (SingleTerm.interaction ThreeSites.uniform)

section General

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {Q : ∀ j : V, VolumeOp d {j}} {R : ℝ}

/-- A term commutes with the charge of its sites, in the algebra of these sites. -/
theorem commute_sum_includeOp (h : IsChargedProjectorHamiltonian ι Φ Q R) (X : Finset V) :
    Commute (Φ X) (∑ j : X, includeOp (Finset.singleton_subset_iff.2 j.2) (Q (j : V))) := by
  refine h.isQuasiLocalAlgebra.injective X ?_
  rw [map_mul, map_mul, ← regionCharge_eq_apply]
  exact h.commute_charge X

/-- It commutes with the charge of every larger volume. -/
theorem commute_regionCharge (h : IsChargedProjectorHamiltonian ι Φ Q R) {X Λ : Finset V}
    (hX : X ⊆ Λ) : Commute (ι X (Φ X)) (regionCharge h.isQuasiLocalAlgebra Q Λ) := by
  rw [← Finset.union_sdiff_of_subset hX, regionCharge_union Finset.disjoint_sdiff]
  refine (h.commute_charge X).add_right (Commute.sum_right _ _ _ fun j hj => ?_)
  exact h.isQuasiLocalAlgebra.commute_apply
    (Finset.disjoint_singleton_right.2 (Finset.mem_sdiff.1 hj).2) _ _

/-- The action of the charges fixes the terms. -/
theorem apply_charge_action (h : IsChargedProjectorHamiltonian ι Φ Q R) {ρ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hρ : IsChargeAction h.isQuasiLocalAlgebra Q ρ) (φ : ℝ) (X : Finset V) :
    ρ φ (ι X (Φ X)) = ι X (Φ X) :=
  IsChargeAction.apply_conserved hρ (h.commute_charge X).symm φ

/-- A sum of commuting projections has natural numbers as its spectrum. -/
theorem exists_nat_of_mem_spectrum_sum {α : Type*} (s : Finset α) {p : α → A}
    (hp : ∀ x ∈ s, IsIdempotentElem (p x)) (hc : ∀ x y, Commute (p x) (p y)) {z : ℂ}
    (hz : z ∈ spectrum ℂ (∑ x ∈ s, p x)) : ∃ n : ℕ, z = n := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    by_contra h
    refine hz ?_
    rw [Finset.sum_empty, spectrum.mem_resolventSet_iff, sub_zero]
    exact (IsUnit.mk0 z fun h0 => h ⟨0, by simpa using h0⟩).map (algebraMap ℂ A)
  | insert i s hi ih =>
    by_contra h
    have hs := fun x hx => hp x (Finset.mem_insert_of_mem hx)
    set u := algebraMap ℂ A z - ∑ x ∈ s, p x with hu
    have h1 : IsUnit u := by
      by_contra h1
      exact h (ih hs h1)
    have h2 : IsUnit (u - 1) := by
      by_contra h2
      obtain ⟨n, hn⟩ := ih (z := z - 1) hs fun h3 => h2 <| by
        rwa [spectrum.mem_resolventSet_iff, map_sub, map_one, sub_right_comm] at h3
      exact h ⟨n + 1, by push_cast; rw [← hn]; ring⟩
    have hi' : p i * p i = p i := hp i (Finset.mem_insert_self i s)
    have hpu : Commute (p i) u :=
      (Algebra.commute_algebraMap_right z (p i)).sub_right (Commute.sum_right _ _ _ fun x _ => hc i x)
    have h3 : (u - p i) * (u - 1 + p i) = u * (u - 1) := by
      simp only [sub_mul, mul_add, mul_sub, mul_one, hi', hpu.eq]
      abel
    have h4 : Commute (u - p i) (u - 1 + p i) :=
      (((Commute.refl u).sub_right (Commute.one_right u)).add_right hpu.symm).sub_left
        ((hpu.sub_right (Commute.one_right _)).add_right (Commute.refl _))
    refine hz ?_
    rw [spectrum.mem_resolventSet_iff, Finset.sum_insert hi, add_comm, ← sub_sub]
    exact (h4.isUnit_mul_iff.1 (h3 ▸ h1.mul h2)).1

/-- The energies of the finite volumes are natural numbers. -/
theorem exists_nat_of_mem_spectrum (h : IsChargedProjectorHamiltonian ι Φ Q R) (Λ : Finset V)
    {z : ℂ} (hz : z ∈ spectrum ℂ (ι Λ (volumeHamiltonian Φ Λ))) : ∃ n : ℕ, z = n := by
  rw [h.isQuasiLocalAlgebra.apply_volumeHamiltonian] at hz
  exact exists_nat_of_mem_spectrum_sum _
    (fun X _ => ((h.isStarProjection X).isIdempotentElem.map (ι X))) h.commute hz

/-- The terms are bounded by one. -/
theorem norm_le_one (h : IsChargedProjectorHamiltonian ι Φ Q R) (X : Finset V) : ‖Φ X‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := Φ X)
  rw [(h.isStarProjection X).isSelfAdjoint.star_eq, (h.isStarProjection X).isIdempotentElem.eq] at h1
  nlinarith [norm_nonneg (Φ X)]

/-- The source's notion given back. On a finite lattice the algebra of all the sites is the
quasi-local one, and the terms and charges are given by the lines of the source. -/
theorem isChargedProjectorHamiltonian_intoAll_iff [Fintype V] (hd : ∀ x, 0 < d x) :
    IsChargedProjectorHamiltonian (intoAll (d := d)) Φ Q R ↔
      (∀ X, star (Φ X) = Φ X ∧ Φ X * Φ X = Φ X ∧ (R ≤ Metric.diam (X : Set V) → Φ X = 0) ∧
        Φ X * ∑ j : X, includeOp (Finset.singleton_subset_iff.2 j.2) (Q (j : V)) =
          (∑ j : X, includeOp (Finset.singleton_subset_iff.2 j.2) (Q (j : V))) * Φ X) ∧
      (∀ X Y, includeOp (Finset.subset_univ X) (Φ X) * includeOp (Finset.subset_univ Y) (Φ Y) =
        includeOp (Finset.subset_univ Y) (Φ Y) * includeOp (Finset.subset_univ X) (Φ X)) ∧
      ∀ j, star (Q j) = Q j ∧ ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n := by
  constructor
  · intro h
    refine ⟨fun X => ⟨(h.isStarProjection X).isSelfAdjoint, (h.isStarProjection X).isIdempotentElem,
      fun hR => ?_, (commute_sum_includeOp h X).eq⟩, fun X Y => ?_,
      fun j => ⟨h.isSelfAdjoint_charge j, h.spectrum_charge j⟩⟩
    · by_contra h0
      exact (h.diam_lt X h0).not_ge hR
    · have h1 := (h.commute X Y).eq
      rwa [intoAll, includeHom_apply, intoAll, includeHom_apply] at h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨isQuasiLocalAlgebra_intoAll hd, fun X => ⟨(h1 X).2.1, (h1 X).1⟩, fun X hX => ?_,
      fun X Y => ?_, fun j => (h3 j).1, fun j => (h3 j).2, fun X => ?_⟩
    · by_contra h0
      exact hX ((h1 X).2.2.1 (not_lt.1 h0))
    · rw [intoAll, includeHom_apply, intoAll, includeHom_apply]
      exact h2 X Y
    · rw [regionCharge_eq_apply]
      exact Commute.map (show Commute (Φ X) _ from (h1 X).2.2.2) (intoAll X)

end General

section Scalar

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- Example. The constant energy one, on the empty set of sites, has every positive range. -/
theorem isChargedProjectorHamiltonian_one (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    IsChargedProjectorHamiltonian ι (fun X => if X = ∅ then 1 else 0) 0 1 := by
  refine ⟨hι, fun X => ?_, fun X hX => ?_, fun X Y => ?_,
    fun j => star_zero (VolumeOp (fun _ => 2) {j}), fun j z hz => ?_, fun X => ?_⟩
  · split_ifs
    exacts [.one _, .zero _]
  · rcases eq_or_ne X ∅ with rfl | h
    · simp
    · exact absurd (if_neg h) hX
  · split_ifs <;> simp
  · by_contra h
    refine hz ?_
    rw [spectrum.mem_resolventSet_iff, Pi.zero_apply, sub_zero]
    exact (IsUnit.mk0 z fun h0 => h ⟨0, by simpa using h0⟩).map (algebraMap ℂ _)
  · simp only [regionCharge, Pi.zero_apply, map_zero, Finset.sum_const_zero]
    exact Commute.zero_right _

/-- Non-example. The constant energy two is no projection. -/
theorem not_isChargedProjectorHamiltonian_two :
    ¬ IsChargedProjectorHamiltonian ι (fun X => if X = ∅ then 2 else 0) 0 1 := by
  intro h
  have h1 : algebraMap ℂ (VolumeOp (fun _ : ℤ => 2) ∅) (2 * 2) = algebraMap ℂ _ 2 := by
    rw [map_mul, map_ofNat]
    simpa using (h.isStarProjection ∅).isIdempotentElem.eq
  have h2 := FaithfulSMul.algebraMap_injective ℂ _ h1
  norm_num at h2

end Scalar

section Plane

variable {A : Type} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

open scoped Classical in
/-- On a triple of sites around every second corner the projection on one excitation, spread evenly
over the three sites. -/
noncomputable def trimers (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  if ∃ k : Fin 2 → ℤ, Z = triangle (2 • k) then ThreeSites.uniform Z else 0

/-- The triples of different corners are disjoint. -/
theorem disjoint_triangle {k l : Fin 2 → ℤ} (h : k ≠ l) :
    Disjoint (triangle (2 • k)) (triangle (2 • l)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton, Pi.smul_apply, nsmul_eq_mul] at hx hy
  refine h (funext fun i => ?_)
  have h0 : k 0 = l 0 := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;>
      have := congrFun hy 0 <;> simp at this <;> omega
  have h1 : k 1 = l 1 := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;>
      have := congrFun hy 1 <;> simp at this <;> omega
  fin_cases i
  exacts [h0, h1]

/-- Different sites of a triple have the distance one. -/
theorem dist_triangle_le (c : Fin 2 → ℤ) {x y : Fin 2 → ℤ} (hx : x ∈ triangle c)
    (hy : y ∈ triangle c) : dist x y ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hx hy
  intro i
  rw [Int.dist_eq']
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> fin_cases i <;> simp

/-- The excitation numbers have the eigenvalues zero and one. -/
theorem isStarProjection_qubitNumber (j : Fin 2 → ℤ) : IsStarProjection (qubitNumber j) := by
  refine IsStarProjection.map ⟨?_, ?_⟩ (siteHom j) <;>
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [numberMatrix, Matrix.mul_apply]

/-- So they are integers. -/
theorem exists_int_of_mem_spectrum_qubitNumber (j : Fin 2 → ℤ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (qubitNumber j)) : ∃ n : ℤ, z = n := by
  rcases (isStarProjection_qubitNumber j).isIdempotentElem.spectrum_subset ℂ hz with rfl | rfl
  exacts [⟨0, by simp⟩, ⟨1, by simp⟩]

/-- The value of the terms at a triple. -/
theorem trimers_triangle (k : Fin 2 → ℤ) :
    trimers (triangle (2 • k)) = ThreeSites.uniform (triangle (2 • k)) :=
  if_pos ⟨k, rfl⟩

/-- Elsewhere there is no term. -/
theorem trimers_of_forall_ne {Z : Finset (Fin 2 → ℤ)} (h : ∀ k : Fin 2 → ℤ, Z ≠ triangle (2 • k)) :
    trimers Z = 0 :=
  if_neg fun ⟨k, hk⟩ => h k hk

/-- Example of the source's kind. Disjoint triples of sites all over the plane, each with the
projection on an excitation spread evenly over its sites, have the range two. -/
theorem isChargedProjectorHamiltonian_trimers (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    IsChargedProjectorHamiltonian ι trimers qubitNumber 2 := by
  have key (X : Finset (Fin 2 → ℤ)) : (∃ k : Fin 2 → ℤ, X = triangle (2 • k)) ∨ trimers X = 0 :=
    or_iff_not_imp_left.2 fun h => if_neg h
  refine ⟨hι, fun X => ?_, fun X hX => ?_, fun X Y => ?_, isSelfAdjoint_qubitNumber,
    fun j _ hz => exists_int_of_mem_spectrum_qubitNumber j hz, fun X => ?_⟩
  · rcases key X with ⟨k, rfl⟩ | h
    · rw [trimers_triangle]
      exact FurtherTheory.ThreeSites.isStarProjection_uniform (card_triangle _)
    · rw [h]
      exact .zero _
  · obtain ⟨k, rfl⟩ := (key X).resolve_right hX
    exact (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy =>
      dist_triangle_le _ hx hy).trans_lt one_lt_two
  · rcases key X with ⟨k, rfl⟩ | h
    · rcases key Y with ⟨l, rfl⟩ | h
      · rcases eq_or_ne k l with rfl | hkl
        · exact Commute.refl _
        · exact hι.commute_apply (disjoint_triangle hkl) _ _
      · rw [h, map_zero]
        exact Commute.zero_right _
    · rw [h, map_zero]
      exact Commute.zero_left _
  · rcases key X with ⟨k, rfl⟩ | h
    · rw [trimers_triangle, regionCharge_eq_apply]
      exact FurtherTheory.ThreeSites.commute_total.symm.map (ι _)
    · rw [h, map_zero]
      exact Commute.zero_left _

/-- Example. One excitation spread evenly over any three sites conserves the excitation number of
all of them, though not of each. -/
theorem isChargedProjectorHamiltonian_uniform (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {Z : Finset (Fin 2 → ℤ)} (h3 : Z.card = 3) :
    IsChargedProjectorHamiltonian ι (SingleTerm.interaction Z (ThreeSites.uniform Z))
      (fun j => siteHom j numberMatrix) (Metric.diam (Z : Set (Fin 2 → ℤ)) + 1) := by
  have key (X : Finset (Fin 2 → ℤ)) :
      X = Z ∨ SingleTerm.interaction Z (ThreeSites.uniform Z) X = 0 :=
    or_iff_not_imp_left.2 fun h => FurtherTheory.SingleTerm.interaction_of_ne h
  refine ⟨hι, fun X => ?_, fun X hX => ?_, fun X Y => ?_, isSelfAdjoint_qubitNumber,
    fun j _ hz => exists_int_of_mem_spectrum_qubitNumber j hz, fun X => ?_⟩
  · rcases key X with rfl | h
    · rw [FurtherTheory.SingleTerm.interaction_self]
      exact FurtherTheory.ThreeSites.isStarProjection_uniform h3
    · rw [h]
      exact .zero _
  · rw [(key X).resolve_right hX]
    exact lt_add_one _
  · rcases key X with rfl | h
    · rcases key Y with rfl | h
      · exact Commute.refl _
      · rw [h, map_zero]
        exact Commute.zero_right _
    · rw [h, map_zero]
      exact Commute.zero_left _
  · rcases key X with rfl | h
    · rw [FurtherTheory.SingleTerm.interaction_self, regionCharge_eq_apply]
      exact FurtherTheory.ThreeSites.commute_total.symm.map (ι _)
    · rw [h, map_zero]
      exact Commute.zero_left _

/-- The entries of the projection on an evenly spread excitation between two excited sites. -/
theorem opMatrix_uniform {Z : Finset (Fin 2 → ℤ)} (s t : Z) :
    opMatrix (ThreeSites.uniform Z) (FurtherTheory.ThreeSites.excited s)
      (FurtherTheory.ThreeSites.excited t) = 3⁻¹ := by
  rw [ThreeSites.uniform, FurtherTheory.ThreeSites.opMatrix_toEuclideanCLM]
  simp [FurtherTheory.ThreeSites.uniformMatrix, Matrix.vecMulVec_apply,
    FurtherTheory.ThreeSites.oneExcitation_excited]

/-- That projection is not zero. -/
theorem uniform_ne_zero {Z : Finset (Fin 2 → ℤ)} (h : Z.Nonempty) : ThreeSites.uniform Z ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  intro h0
  have h1 := opMatrix_uniform (⟨s, hs⟩ : Z) ⟨s, hs⟩
  rw [h0, show opMatrix (0 : VolumeOp (fun _ => 2) Z) = 0 from map_zero _] at h1
  norm_num at h1

/-- Non-example. Its range is more than one, the distance of the sites of a triple. -/
theorem not_isChargedProjectorHamiltonian_range {R : ℝ} (hR : R ≤ 1) :
    ¬ IsChargedProjectorHamiltonian ι trimers qubitNumber R := by
  intro h
  have h0 : trimers (triangle (2 • 0)) ≠ 0 := by
    rw [trimers_triangle]
    exact uniform_ne_zero (Finset.card_pos.1 (by rw [card_triangle]; norm_num))
  refine absurd ((h.diam_lt _ h0).trans_le hR) (not_lt.2 ?_)
  refine le_trans ?_ (Metric.dist_le_diam_of_mem (triangle (2 • 0)).finite_toSet.isBounded
    (x := ![0, -1]) (y := ![-1, -1]) (by simp [triangle]) (by simp [triangle]))
  refine le_trans ?_ (dist_le_pi_dist _ _ 0)
  simp [Int.dist_eq']

/-- Non-example. The charges must be integers, not halves. -/
theorem not_isChargedProjectorHamiltonian_half {R : ℝ} :
    ¬ IsChargedProjectorHamiltonian ι trimers (fun j => (2 : ℂ)⁻¹ • qubitNumber j) R := by
  intro h
  have hP := (isStarProjection_qubitNumber 0).isIdempotentElem.eq
  obtain ⟨n, hn⟩ := h.spectrum_charge 0 2⁻¹ fun hu => by
    have h0 : qubitNumber (0 : Fin 2 → ℤ) = 0 := (IsUnit.mul_right_eq_zero hu).1 <| by
      rw [sub_mul, smul_mul_assoc, hP, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        sub_self]
    have h1 := congrFun (congrFun (TwoSiteResponse.siteHom_injective (0 : Fin 2 → ℤ)
      (h0.trans (map_zero _).symm)) 1) 1
    simp [numberMatrix] at h1
  have h2 : (1 : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- Example. Without charges the projection of one site on the even superposition of its two states
is such a Hamiltonian, of any range. -/
theorem isChargedProjectorHamiltonian_plus (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {R : ℝ}
    (hR : 0 < R) :
    IsChargedProjectorHamiltonian ι (SingleTerm.interaction {0} (siteHom 0 plusMatrix)) 0 R := by
  have key (X : Finset (Fin 2 → ℤ)) :
      X = {0} ∨ SingleTerm.interaction {0} (siteHom 0 plusMatrix) X = 0 :=
    or_iff_not_imp_left.2 fun h => FurtherTheory.SingleTerm.interaction_of_ne h
  refine ⟨hι, fun X => ?_, fun X hX => ?_, fun X Y => ?_,
    fun j => star_zero (VolumeOp (fun _ => 2) {j}), fun j z hz => ?_, fun X => ?_⟩
  · rcases key X with rfl | h
    · rw [FurtherTheory.SingleTerm.interaction_self]
      exact IsStarProjection.map ⟨TwoSiteResponse.plus_mul_plus,
        TwoSiteResponse.isSelfAdjoint_plus⟩ _
    · rw [h]
      exact .zero _
  · rw [(key X).resolve_right hX]
    simpa using hR
  · rcases key X with rfl | h
    · rcases key Y with rfl | h
      · exact Commute.refl _
      · rw [h, map_zero]
        exact Commute.zero_right _
    · rw [h, map_zero]
      exact Commute.zero_left _
  · by_contra h
    refine hz ?_
    rw [spectrum.mem_resolventSet_iff, Pi.zero_apply, sub_zero]
    exact (IsUnit.mk0 z fun h0 => h ⟨0, by simpa using h0⟩).map (algebraMap ℂ _)
  · simp only [regionCharge, Pi.zero_apply, map_zero, Finset.sum_const_zero]
    exact Commute.zero_right _

/-- Non-example. That projection does not conserve the excitation number. -/
theorem not_isChargedProjectorHamiltonian_plus :
    ¬ IsChargedProjectorHamiltonian ι (SingleTerm.interaction {0} (siteHom 0 plusMatrix))
      (fun j => siteHom j numberMatrix) 1 := by
  intro h
  have h1 := h.commute_charge {0}
  rw [regionCharge_singleton, FurtherTheory.SingleTerm.interaction_self] at h1
  have h2 : plusMatrix * numberMatrix = numberMatrix * plusMatrix :=
    TwoSiteResponse.siteHom_injective (0 : Fin 2 → ℤ) (h.isQuasiLocalAlgebra.injective _ (by
      rw [map_mul, map_mul, map_mul, map_mul]
      exact h1))
  have h3 := congrFun (congrFun h2 0) 1
  simp [plusMatrix, numberMatrix] at h3

/-- The terms of the example and the excitation number of one site of a triple. -/
noncomputable def clash (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  trimers Z + SingleTerm.interaction {![0, -1]} (qubitNumber ![0, -1]) Z

/-- Non-example. The excitation number of a site conserves the charge, but it does not commute with
the projection on an excitation spread over this site and others. -/
theorem not_isChargedProjectorHamiltonian_clash {R : ℝ} :
    ¬ IsChargedProjectorHamiltonian ι clash qubitNumber R := by
  intro h
  have hp : ![0, -1] ∈ triangle (2 • 0) := by simp [triangle]
  have hq : ![-1, -1] ∈ triangle (2 • 0) := by simp [triangle]
  have hcard : ∀ k : Fin 2 → ℤ, ({![0, -1]} : Finset (Fin 2 → ℤ)) ≠ triangle (2 • k) :=
    fun k hk => by simpa [card_triangle] using congrArg Finset.card hk
  have h1 := h.commute {![0, -1]} (triangle (2 • 0))
  rw [clash, clash, trimers_of_forall_ne hcard, zero_add, FurtherTheory.SingleTerm.interaction_self,
    trimers_triangle, FurtherTheory.SingleTerm.interaction_of_ne (hcard 0).symm, add_zero,
    ← h.isQuasiLocalAlgebra.apply_includeOp (Finset.singleton_subset_iff.2 hp)] at h1
  have h2 := h.isQuasiLocalAlgebra.injective _ (((map_mul _ _ _).trans h1).trans (map_mul _ _ _).symm)
  have h3 := congrFun (congrFun (congrArg opMatrix h2)
    (FurtherTheory.ThreeSites.excited ⟨_, hp⟩)) (FurtherTheory.ThreeSites.excited ⟨_, hq⟩)
  rw [FurtherTheory.ThreeSites.opMatrix_mul, FurtherTheory.ThreeSites.opMatrix_mul, qubitNumber,
    FurtherTheory.ThreeSites.opMatrix_number hp, Matrix.diagonal_mul, Matrix.mul_diagonal,
    opMatrix_uniform] at h3
  simp [FurtherTheory.ThreeSites.excited] at h3

end Plane

end Published.QuantumLattice.ChargedProjectorsSanity
