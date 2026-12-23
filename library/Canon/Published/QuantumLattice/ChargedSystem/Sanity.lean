/-
Tests of lattice systems with an on-site charge.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Published.QuantumLattice.ChargedProjectors
import Canon.Published.QuantumLattice.ChargedSystem
import Canon.Quantum.Lattice.KuboHall

/-!
# Tests of lattice systems with an on-site charge

The charge of a volume is the official charge of a region of the quasi-local algebra, and the
Hamiltonian of every finite volume conserves it. A system of finitely many sites whose terms mix
all configurations with the same number of particles is an example. A term that creates a
particle, a term of a large set and a charge with a half-integer eigenvalue are excluded. Local
commuting projector Hamiltonians with a charge are such systems.
-/

namespace Published.QuantumLattice.Sanity

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The charge of a volume, seen in the quasi-local algebra, is the charge of the region. -/
theorem apply_volumeCharge {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    (Q : ∀ j : V, VolumeOp d {j}) (Γ : Finset V) :
    ι Γ (volumeCharge Q Γ) = regionCharge hι Q Γ := by
  rw [volumeCharge, map_sum, regionCharge, ← Finset.sum_coe_sort Γ]
  exact Finset.sum_congr rfl fun j _ => hι.apply_includeOp _ _

/-- The empty volume has no charge. -/
theorem volumeCharge_empty (Q : ∀ j : V, VolumeOp d {j}) : volumeCharge Q ∅ = 0 :=
  Finset.sum_of_isEmpty _

/-- The matrix of a product. -/
theorem opMatrix_mul {Γ : Finset V} (a b : VolumeOp d Γ) :
    opMatrix (a * b) = opMatrix a * opMatrix b :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a b

/-- The number of particles of a configuration, at a site of dimension `d j` at most `d j - 1`. -/
def count {Γ : Finset V} (a : ∀ x : Γ, Fin (d x)) : ℕ :=
  ∑ x, (a x : ℕ)

/-- The number operator of a site. -/
noncomputable def number (d : V → ℕ) (j : V) : VolumeOp d {j} :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun u => (count u : ℂ))

/-- The number operator of a site of a volume is diagonal. -/
theorem opMatrix_includeOp_number {Γ : Finset V} (j : Γ) :
    opMatrix (includeOp (Finset.singleton_subset_iff.2 j.2) (number d j)) =
      Matrix.diagonal fun u => ((u j : ℕ) : ℂ) := by
  ext a b
  rw [opMatrix_includeOp, number, opMatrix, StarAlgEquiv.symm_apply_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp [count]
  · rw [if_neg hab]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) hab
      by_cases hi : (i : V) = j
      · obtain rfl : i = j := Subtype.ext hi
        exact congrFun h2 ⟨i, Finset.mem_singleton_self _⟩
      · exact h1 i (by simpa using hi)
    all_goals rfl

/-- The charge of a volume for the number operators of the sites is diagonal and counts the
particles. -/
theorem opMatrix_volumeCharge (Γ : Finset V) :
    opMatrix (volumeCharge (number d) Γ) = Matrix.diagonal fun u => (count u : ℂ) := by
  refine (map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm _ _).trans
    ((Finset.sum_congr rfl fun j _ => opMatrix_includeOp_number j).trans ?_)
  ext a b
  simp [Matrix.sum_apply, Matrix.diagonal_apply, count]

/-- The operator mixing all configurations with the same number of particles. -/
noncomputable def mixing (d : V → ℕ) (Γ : Finset V) : VolumeOp d Γ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b => if count a = count b then 1 else 0)

/-- The mixing operators conserve the number of particles. -/
theorem commute_mixing (Γ : Finset V) : Commute (mixing d Γ) (volumeCharge (number d) Γ) := by
  refine opMatrix_injective ?_
  rw [opMatrix_mul, opMatrix_mul, opMatrix_volumeCharge, mixing, opMatrix,
    StarAlgEquiv.symm_apply_apply]
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h
  · rw [h, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

/-- The mixing operators need not conserve the charges of the single sites: they move particles. -/
theorem not_commute_mixing {Γ : Finset V} {x y : Γ} (h : x ≠ y) :
    ¬ Commute (mixing (fun _ : V => 2) Γ)
      (includeOp (Finset.singleton_subset_iff.2 x.2) (number (fun _ : V => 2) x)) := by
  intro hc
  have hm := congrArg opMatrix hc.eq
  rw [opMatrix_mul, opMatrix_mul, opMatrix_includeOp_number, mixing, opMatrix,
    StarAlgEquiv.symm_apply_apply] at hm
  have he := congrFun (congrFun hm (Pi.single x 1)) (Pi.single y 1)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, if_pos] at he
  · simp [h] at he
  · simp [count, Pi.single_apply, apply_ite Fin.val]

/-- The number operators are self-adjoint. -/
theorem isSelfAdjoint_number (j : V) : IsSelfAdjoint (number d j) := by
  rw [IsSelfAdjoint, number, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  ext u
  simp

/-- The mixing operators are self-adjoint. -/
theorem isSelfAdjoint_mixing (Γ : Finset V) : IsSelfAdjoint (mixing d Γ) := by
  rw [IsSelfAdjoint, mixing, ← map_star]
  congr 1
  ext a b
  simp [Matrix.star_apply, apply_ite, eq_comm]

/-- The eigenvalues of a number operator are integers. -/
theorem spectrum_number (j : V) : ∀ z ∈ spectrum ℂ (number d j), ∃ n : ℤ, z = n := by
  intro z hz
  rw [number, AlgEquiv.spectrum_eq, spectrum_diagonal] at hz
  obtain ⟨u, rfl⟩ := hz
  exact ⟨count u, by simp⟩

/-- Over finitely many sites the mixing operators of the sets of diameter less than `R`, with the
number operators as charges, are a system. -/
theorem exists_mixing [Finite V] [PseudoMetricSpace V] (d : V → ℕ) (R : ℝ) :
    ∃ S : ChargedSystem d, S.range = R ∧ S.charge = number d ∧
      ∀ Γ : Finset V, Metric.diam (Γ : Set V) < R → S.interaction Γ = mixing d Γ := by
  have := Fintype.ofFinite V
  refine ⟨{
    interaction := fun Γ => if Metric.diam (Γ : Set V) < R then mixing d Γ else 0
    isSelfAdjoint_interaction := fun Γ => ?_
    range := R
    interaction_eq_zero := fun Γ h => if_neg h.not_gt
    bounded := ?_
    charge := number d
    isSelfAdjoint_charge := isSelfAdjoint_number
    spectrum_charge := spectrum_number
    commute := fun Γ => ?_ }, rfl, rfl, fun Γ h => if_pos h⟩
  · split_ifs
    exacts [isSelfAdjoint_mixing Γ, IsSelfAdjoint.zero (VolumeOp d Γ)]
  · obtain ⟨C, hC⟩ := (Set.finite_range fun Γ : Finset V =>
      ‖if Metric.diam (Γ : Set V) < R then mixing d Γ else 0‖).bddAbove
    exact ⟨C, fun Γ => hC ⟨Γ, rfl⟩⟩
  · split_ifs
    exacts [commute_mixing Γ, Commute.zero_left _]

/-- A local commuting projector Hamiltonian with a charge is a system with these terms, this charge
and this range. -/
theorem exists_of_isChargedProjectorHamiltonian [PseudoMetricSpace V] {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
    {Q : ∀ j : V, VolumeOp d {j}} {R : ℝ} (h : IsChargedProjectorHamiltonian ι Φ Q R) :
    ∃ S : ChargedSystem d, S.interaction = Φ ∧ S.charge = Q ∧ S.range = R := by
  refine ⟨{
    interaction := Φ
    isSelfAdjoint_interaction := fun Γ => (h.isStarProjection Γ).isSelfAdjoint
    range := R
    interaction_eq_zero := fun Γ hΓ => by
      by_contra h0
      exact (h.diam_lt Γ h0).not_ge hΓ
    bounded := ⟨1, fun Γ => (h.isStarProjection Γ).norm_le⟩
    charge := Q
    isSelfAdjoint_charge := h.isSelfAdjoint_charge
    spectrum_charge := h.spectrum_charge
    commute := fun Γ => h.isQuasiLocalAlgebra.injective Γ ?_ }, rfl, rfl, rfl⟩
  have hc := (h.commute_charge Γ).eq
  rw [← apply_volumeCharge] at hc
  rwa [map_mul, map_mul]

/-- There are systems with terms on single sites. -/
theorem exists_interaction_ne_zero :
    ∃ S : ChargedSystem (fun _ : Unit => 1), S.range = 1 ∧ S.interaction {()} ≠ 0 := by
  obtain ⟨S, hR, -, hS⟩ := exists_mixing (fun _ : Unit => 1) 1
  refine ⟨S, hR, fun h => ?_⟩
  have he := congrFun (congrFun (congrArg opMatrix h) 0) 0
  rw [hS {()} (by simp), mixing, opMatrix, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    if_pos rfl, opMatrix, map_zero, Matrix.zero_apply] at he
  exact one_ne_zero he

/-- A term that is not self-adjoint is excluded. -/
theorem interaction_ne_I (S : ChargedSystem fun _ : Unit => 1) :
    S.interaction {()} ≠ algebraMap ℂ _ Complex.I := by
  intro h
  have hs := S.isSelfAdjoint_interaction {()}
  rw [h, IsSelfAdjoint, ← algebraMap_star_comm] at hs
  have := (algebraMap ℂ (VolumeOp (fun _ : Unit => 1) {()})).injective hs
  norm_num [Complex.ext_iff] at this

/-- Terms that grow along the sites are excluded. -/
theorem not_forall_interaction_eq (S : ChargedSystem fun _ : ℕ => 1) :
    ¬ ∀ n : ℕ, S.interaction {n} = algebraMap ℂ _ n := by
  intro h
  obtain ⟨C, hC⟩ := S.bounded
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine (hC {n}).not_gt ?_
  rw [h, norm_algebraMap']
  simpa using hn

/-- Terms that couple one site with sites at every distance are excluded. -/
theorem not_forall_interaction_pair_eq (S : ChargedSystem fun _ : ℕ => 1) :
    ¬ ∀ n : ℕ, S.interaction {0, n} = 1 := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt S.range
  refine one_ne_zero ((h n).symm.trans (S.interaction_eq_zero _ ?_))
  rw [Finset.coe_pair, Metric.diam_pair, Nat.dist_eq]
  simpa using hn.le

variable [PseudoMetricSpace V] (S : ChargedSystem d)

/-- Two sites whose distance is at least the range are not coupled. -/
theorem interaction_pair_eq_zero {x y : V} (h : S.range ≤ dist x y) : S.interaction {x, y} = 0 :=
  S.interaction_eq_zero _ (by rwa [Finset.coe_pair, Metric.diam_pair])

/-- The Hamiltonian of every finite volume conserves the charge of the volume. -/
theorem commute_volumeHamiltonian {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) (Λ : Finset V) :
    Commute (ι Λ (volumeHamiltonian S.interaction Λ)) (regionCharge hι S.charge Λ) := by
  rw [volumeHamiltonian, map_sum]
  refine Commute.sum_left _ _ _ fun X _ => ?_
  have hX := Finset.mem_powerset.1 X.2
  rw [hι.apply_includeOp, regionCharge, ← Finset.sum_sdiff hX]
  refine Commute.add_right (Commute.sum_right _ _ _ fun j hj => hι.commute_apply
    (Finset.disjoint_singleton_right.2 (Finset.mem_sdiff.1 hj).2) _ _) ?_
  have h := (S.commute X).map (ι X)
  rwa [apply_volumeCharge hι] at h

/-- The terms of a system whose charge is the number of particles do not change this number. -/
theorem opMatrix_interaction_eq_zero (hS : S.charge = number d) {Γ : Finset V}
    {a b : ∀ x : Γ, Fin (d x)} (h : count a ≠ count b) : opMatrix (S.interaction Γ) a b = 0 := by
  have hc := congrArg opMatrix (S.commute Γ).eq
  rw [opMatrix_mul, opMatrix_mul, hS, opMatrix_volumeCharge] at hc
  have he := congrFun (congrFun hc a) b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul,
    mul_eq_zero, sub_eq_zero, Nat.cast_inj] at he
  exact he.resolve_left (Ne.symm h)

/-- A charge with the eigenvalue `1 / 2` is excluded. -/
theorem charge_ne {j : V} (hj : d j ≠ 0) : S.charge j ≠ algebraMap ℂ _ (1 / 2) := by
  intro h
  have : Nonempty (∀ x : ({j} : Finset V), Fin (d x)) :=
    ⟨fun x => ⟨0, Nat.pos_of_ne_zero (by rwa [Finset.mem_singleton.1 x.2])⟩⟩
  obtain ⟨n, hn⟩ := S.spectrum_charge j (1 / 2) (by rw [h, spectrum.scalar_eq]; rfl)
  have h2 : (2 * n : ℤ) = 1 := by
    exact_mod_cast (by rw [← hn]; norm_num : (2 * n : ℂ) = 1)
  omega

end Published.QuantumLattice.Sanity
