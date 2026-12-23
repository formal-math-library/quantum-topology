/-
Tests for the Kubo formula on quasi-local algebras.
-/
import Canon.Lemmas.FurtherTheory.ChargeAction
import Canon.Lemmas.FurtherTheory.FilterIndependence
import Canon.Lemmas.FurtherTheory.FluxFormula
import Canon.Lemmas.FurtherTheory.GapFilterWeights
import Canon.Lemmas.FurtherTheory.HallConductance.HalfPlanes
import Canon.Lemmas.FurtherTheory.HallConductance.OnlyInSector
import Canon.Lemmas.FurtherTheory.HallConductance.TimeReversal
import Canon.Lemmas.FurtherTheory.HallConductance.UniqueGap
import Canon.Lemmas.FurtherTheory.SingleTermModel
import Canon.Lemmas.FurtherTheory.TailFilter
import Canon.Lemmas.Quantum.Lattice.FiniteRangeDynamics
import Canon.Lemmas.Quantum.Lattice.IsingSector
import Canon.Lemmas.Quantum.Lattice.PlanarModel
import Canon.Lemmas.Quantum.Lattice.Stabilizer.ClusterState
import Canon.Lemmas.Quantum.Lattice.Stabilizer.ToricPlane
import Canon.Lemmas.Quantum.Lattice.TwoSiteResponse
import Canon.Lemmas.Quantum.Lattice.Weights
import Canon.Quantum.Lattice.KuboHall
import Canon.Quantum.Lattice.QuasiLocal.Sanity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the Kubo formula

Two qubits, whose algebra of all the sites is a quasi-local algebra, carry the examples.

* The charge of a region: sums, disjoint regions, the numbers of excited sites.
* The action of `U(1)`: it exists for excitation numbers on the plane, is unique and continuous,
  turns a raising unit by `exp (i φ)`, fixes conserved terms; half-integer charges have none.
* Dynamics: trivial without interaction and then only that; for a diagonal energy the phases
  `exp (i t (E u - E v))` on matrix units; unique on a quasi-local algebra.
* A bounded interaction of finite range on the square lattice has a dynamics.
* Gaps: the configuration `00` of the number of excited sites is the only ground state, with the gap
  one and not two; without interaction there is no gap; the configuration `11` is no ground state;
  the vacuum of the Ising interaction has the inequality but is not the only ground state;
  the cluster state on the square lattice is entangled and has the gap one; on the plane the toric
  code has several ground states with a bulk gap, so none is a gapped ground state.
* Bulk gaps: a unique gapped ground state has one, and for bounded terms of finite range the only
  ground state with a bulk gap is gapped; a degenerate ground state of one projection has the bulk
  gap one, no larger one, and is no gapped ground state; nothing lies between zero and a bulk gap;
  fields that tend to zero have a ground state without bulk gap.
* Filters: the tail integrals of the weights of the spectral flow are filters, so they exist at
  every gap; zero, the negative of a filter and a function decaying like `1 / |t|` on the integers
  are none; times `-i` they have the transform `1 / ω`, which no real function has.
* The cited form: times `i` a filter has the smooth transform `-1 / ω` outside the gap, and its
  odd part is again one, so odd filters exist.
* The width of the notion: the tail integrals of `w` are a filter exactly when `w` is a weight and
  they decay, and every filter is such a function plus a band-limited one, unseen outside the gap.
* The source's functions given back: a filter is almost everywhere the function of tail integrals
  of a weight with all moments, and each such function is a filter; an admissible weight without
  moments can give a function that is not integrable.
* The filtered evolution takes a matrix unit of energy `1` to `i` times itself and the current
  `i [H, a]` of an excitation `a` to `-a`.
* Currents vanish away from the boundary and have the stated sign; the response of a pair of terms
  is antisymmetric.
* One projection on two qubits has a dynamics and a ground state with the response `-1/4`.
* The double series: exchanging the half planes, or taking the complement of one, changes its sign.
  For finitely many terms it converges and is the Kubo formula of the energy and the charges of the
  two half planes: the time averages of `i [H, Q₁]` and `i [H, Q₂]`.  So only the energy counts, not
  its division into terms.  In a ground state with a bulk gap it is then the flux formula
  `2 Im ⟨∂₂ Ψ, (1 - P) ∂₁ Ψ⟩` of the ground vectors of the energy twisted along each axis, `P` the
  projection onto the ground vectors.
* One projection on three sites around a corner conserves the number of excitations. In one
  excitation spread over these sites with amplitudes `f`, a degenerate ground state with a bulk gap,
  the series at the corner has the sum `-2/3` times the imaginary part of `conj (f r) * f u`, for
  example `-1/6`; at another corner it is zero. So the ground state must be the only one in its
  sector, which says that the eigenvalue `0` of its Hamiltonian is simple: then the bulk gap bounds
  the energy by the variance.
* The Hall conductance: the series converges for all pairs of cuts along the axes, straight or bent,
  to one real value, which does not depend on the corner, on the dynamics given, on the gap and on
  the function of the time averages. It is zero where no term crosses some vertical line, and where
  terms, charges and state are invariant under a time reversal.
* The unit field on the plane has a dynamics and a unique gapped ground state, of Hall conductance
  zero.  So has the vacuum of the Ising interaction, which is not the only ground state, but the
  only one in its sector.
-/

namespace Quantum.Lattice.KuboHallSanity

open Filter Topology MeasureTheory Asymptotics ComplexOrder
open scoped FourierTransform
open QuasiLocalSanity
open CStarAlgebra (IsState)
open FurtherTheory (IsTailFilter)

/-- The algebra of two qubits. -/
abbrev Pair : Type := VolumeOp Two (Finset.univ : Finset Bool)

/-- The configurations of two qubits. -/
abbrev Conf : Type := ∀ x : (Finset.univ : Finset Bool), Fin (Two x)

/-- A configuration from the states of the two sites. -/
def conf (f t : Fin 2) : Conf := fun x => if (x : Bool) = false then f else t

/-- The matrix entry of an operator of two qubits. -/
noncomputable def coef (a : Pair) (u v : Conf) : ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a u v

theorem coef_ext {a b : Pair} (h : ∀ u v, coef a u v = coef b u v) : a = b :=
  EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext h)

/-- The matrix unit at a pair of configurations. -/
noncomputable def matrixUnit (u v : Conf) : Pair :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1)

theorem coef_mul (a b : Pair) (u v : Conf) : coef (a * b) u v = ∑ x, coef a u x * coef b x v := by
  simp only [coef, map_mul, Matrix.mul_apply]

theorem coef_diag_mul (E : Conf → ℂ) (a : Pair) (u v : Conf) :
    coef (diag E * a) u v = E u * coef a u v := by
  simp only [coef, diag, map_mul, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_mul]

theorem coef_mul_diag (E : Conf → ℂ) (a : Pair) (u v : Conf) :
    coef (a * diag E) u v = coef a u v * E v := by
  simp only [coef, diag, map_mul, StarAlgEquiv.symm_apply_apply, Matrix.mul_diagonal]

theorem coef_matrixUnit (u v x y : Conf) :
    coef (matrixUnit u v) x y = if u = x ∧ v = y then 1 else 0 := by
  simp only [coef, matrixUnit, StarAlgEquiv.symm_apply_apply, Matrix.single_apply]

theorem coef_add (a b : Pair) (u v : Conf) : coef (a + b) u v = coef a u v + coef b u v :=
  congrFun (congrFun (map_add (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).symm a b) u) v

theorem coef_sub (a b : Pair) (u v : Conf) : coef (a - b) u v = coef a u v - coef b u v :=
  congrFun (congrFun (map_sub (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).symm a b) u) v

theorem coef_smul (z : ℂ) (a : Pair) (u v : Conf) : coef (z • a) u v = z * coef a u v :=
  congrFun (congrFun (map_smul (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).symm z a) u) v

theorem coef_toEuclideanCLM (M : Matrix Conf Conf ℂ) (u v : Conf) :
    coef (Matrix.toEuclideanCLM (𝕜 := ℂ) M) u v = M u v :=
  congrFun (congrFun ((Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).symm_apply_apply M) u) v

theorem coef_diag (E : Conf → ℂ) (u v : Conf) : coef (diag E) u v = if u = v then E u else 0 :=
  (coef_toEuclideanCLM _ u v).trans (Matrix.diagonal_apply _ u v)

theorem coef_one (u v : Conf) : coef (1 : Pair) u v = if u = v then 1 else 0 :=
  (congrFun (congrFun (map_one (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).symm) u) v).trans
    Matrix.one_apply

theorem star_diag (E : Conf → ℂ) : star (diag E) = diag (star E) := by
  rw [diag, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  rfl

/-- A function of the volume tends to its value at all the sites. -/
theorem tendsto_apply_univ {B : Type*} [TopologicalSpace B] (f : Finset Bool → B) :
    Tendsto f atTop (𝓝 (f Finset.univ)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop Finset.univ).mono fun Λ hΛ => by
    rw [(le_antisymm (Finset.subset_univ Λ) hΛ : Λ = Finset.univ)])

/-! ### The charge of a region -/

section Charge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {Q : ∀ j : V, VolumeOp d {j}}

/-- The charge of a volume is the image of the operator of the charges of its sites. -/
theorem regionCharge_eq_apply (X : Finset V) :
    regionCharge hι Q X =
      ι X (∑ j : X, includeOp (Finset.singleton_subset_iff.2 j.2) (Q (j : V))) := by
  rw [map_sum, regionCharge, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => (hι.apply_includeOp _ _).symm

/-- The empty region has no charge. -/
theorem regionCharge_empty : regionCharge hι Q ∅ = 0 := Finset.sum_empty

/-- One site has its charge. -/
theorem regionCharge_singleton (j : V) : regionCharge hι Q {j} = ι {j} (Q j) :=
  Finset.sum_singleton _ _

/-- Charges of disjoint regions add. -/
theorem regionCharge_union {X Y : Finset V} (h : Disjoint X Y) :
    regionCharge hι Q (X ∪ Y) = regionCharge hι Q X + regionCharge hι Q Y :=
  Finset.sum_union h

/-- Self-adjoint charges of the sites give self-adjoint charges of the regions. -/
theorem isSelfAdjoint_regionCharge (hQ : ∀ j, IsSelfAdjoint (Q j)) (X : Finset V) :
    IsSelfAdjoint (regionCharge hι Q X) := by
  simp only [IsSelfAdjoint, regionCharge, star_sum, ← map_star, (hQ _).star_eq]

end Charge

/-- The number of excitations of one site. -/
noncomputable def number (j : Bool) : VolumeOp Two ({j} : Finset Bool) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x => ((x ⟨j, Finset.mem_singleton_self j⟩ : ℕ) : ℂ))

/-- It is diagonal on two sites. -/
theorem intoAll_number (j : Bool) :
    intoAll (d := Two) {j} (number j) =
      diag fun x => ((x ⟨j, Finset.mem_univ j⟩ : ℕ) : ℂ) := by
  refine coef_ext fun u v => ?_
  rw [intoAll, includeHom_apply]
  simp only [coef, includeOp, localOpOn, number, diag, StarAlgEquiv.symm_apply_apply,
    Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp only [if_true]; split_ifs <;> simp_all
  · rw [if_neg huv]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) huv
      by_cases hi : (i : Bool) ∈ ({j} : Finset Bool)
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rfl
    · rfl

/-- The two qubits are a quasi-local algebra. -/
theorem quasiLocalTwo : IsQuasiLocalAlgebra Two (intoAll (d := Two)) :=
  isQuasiLocalAlgebra_intoAll fun _ => two_pos

/-- Value. The charge of both sites counts the excited sites. -/
theorem regionCharge_number_univ :
    regionCharge quasiLocalTwo number Finset.univ = diag fun x => (count x : ℂ) := by
  rw [regionCharge, Fintype.sum_bool, intoAll_number, intoAll_number]
  refine coef_ext fun u v => ?_
  simp only [coef_add, coef_diag, count]
  split_ifs <;> push_cast <;> ring

/-- Value. The charge of the site `true` at the configuration `01`. -/
theorem regionCharge_number_true :
    coef (regionCharge quasiLocalTwo number {true}) (conf 0 1) (conf 0 1) = 1 ∧
      coef (regionCharge quasiLocalTwo number {true}) (conf 1 0) (conf 1 0) = 0 := by
  rw [regionCharge_singleton, intoAll_number]
  rw [coef_diag, coef_diag, if_pos rfl, if_pos rfl]
  simp [conf]

/-! ### Dynamics -/

section Dynamics

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- Without terms every finite volume has the energy zero. -/
theorem volumeHamiltonian_zero (Λ : Finset V) :
    volumeHamiltonian (0 : ∀ X : Finset V, VolumeOp d X) Λ = 0 := by
  refine Finset.sum_eq_zero fun X _ => ?_
  rw [← includeHom_apply]
  exact map_zero _

/-- Example. Without interaction nothing moves. -/
theorem isDynamics_zero (hι : IsQuasiLocalAlgebra d ι) :
    IsDynamics ι (0 : ∀ X : Finset V, VolumeOp d X) (fun _ => (StarAlgEquiv.refl ℂ A)) := by
  refine ⟨hι, fun X => star_zero (VolumeOp d X), fun _ _ _ => rfl, fun _ => continuous_const,
    fun t X a => ?_⟩
  simp [volumeHamiltonian_zero]

/-- Without interaction only the trivial group is a dynamics, on local elements. -/
theorem IsDynamics.apply_zero {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (h : IsDynamics ι (0 : ∀ X : Finset V, VolumeOp d X) τ) (t : ℝ) (X : Finset V)
    (a : VolumeOp d X) : τ t (ι X a) = ι X a :=
  tendsto_nhds_unique (h.tendsto t X a) ((isDynamics_zero h.isQuasiLocalAlgebra).tendsto t X a)

/-- Over a short time an element moves little. -/
theorem IsDynamics.tendsto_time_zero {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (h : IsDynamics ι Φ τ) (a : A) : Tendsto (fun t => τ t a) (𝓝 0) (𝓝 a) := by
  have h0 := h.apply_add 0 0 a
  rw [add_zero] at h0
  conv => arg 3; arg 1; rw [← ((τ 0).injective h0).symm]
  exact (h.continuous a).tendsto 0

/-- An interaction has at most one dynamics. -/
theorem IsDynamics.unique
    {Φ : ∀ X : Finset V, VolumeOp d X} {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} (h : IsDynamics ι Φ τ)
    (h' : IsDynamics ι Φ τ') (t : ℝ) (a : A) : τ t a = τ' t a := by
  refine congrFun (Continuous.ext_on h.isQuasiLocalAlgebra.dense
    (StarAlgEquiv.isometry (τ t)).continuous
    (StarAlgEquiv.isometry (τ' t)).continuous ?_) a
  intro x hx
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  exact tendsto_nhds_unique (h.tendsto t X a) (h'.tendsto t X a)

/-- The sign of the generator. An element that the energies of the large volumes take to `E` times
itself by the commutator `[H, ·]` turns with the phase `exp (i E t)`. -/
theorem IsDynamics.apply_eigen {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (h : IsDynamics ι Φ τ) {X : Finset V} {a : VolumeOp d X} {E : ℂ}
    (ha : ∀ᶠ Λ in atTop, ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ) = E • ι X a) (t : ℝ) :
    τ t (ι X a) = Complex.exp (Complex.I * t * E) • ι X a := by
  refine tendsto_nhds_unique (h.tendsto t X a) (tendsto_const_nhds.congr' (ha.mono fun Λ hΛ => ?_))
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  beta_reduce
  generalize ι Λ (volumeHamiltonian Φ Λ) = H at hΛ ⊢
  generalize ι X a = B at hΛ ⊢
  generalize Complex.I * (t : ℂ) = c
  have hs : SemiconjBy B (-(c • H) + algebraMap ℂ A (-(c * E))) (-(c • H)) := by
    have hHB : H * B = E • B + B * H := eq_add_of_sub_eq hΛ
    simp only [SemiconjBy, mul_add, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hHB,
      Algebra.algebraMap_eq_smul_one, mul_one]
    module
  have hx := hs.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, mul_smul_comm] at hx
  rw [← hx, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul, hx]

/-- The finite-volume evolutions of a dynamics are unitary, so each of them is an automorphism. -/
theorem IsDynamics.exp_mem_unitary {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (h : IsDynamics ι Φ τ) (Λ : Finset V) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • ι Λ (volumeHamiltonian Φ Λ)) ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  have hH : IsSelfAdjoint (ι Λ (volumeHamiltonian Φ Λ)) := by
    rw [h.isQuasiLocalAlgebra.apply_volumeHamiltonian]
    exact Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
      fun X _ => (h.isSelfAdjoint X).map (ι X)
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq]
  simp [Complex.conj_I]

/-- The time zero is the identity. -/
theorem IsDynamics.apply_time_zero {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (h : IsDynamics ι Φ τ) (a : A) : τ 0 a = a := by
  have := h.apply_add 0 0 a
  rw [add_zero] at this
  exact ((τ 0).injective this).symm

end Dynamics

/-- The diagonal operators as a homomorphism from the functions. -/
noncomputable def diagHom : (Conf → ℂ) →ₐ[ℂ] Pair :=
  (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)

theorem diagHom_apply (E : Conf → ℂ) : diagHom E = diag E := rfl

/-- The exponential of a diagonal operator. -/
theorem exp_smul_diag (z : ℂ) (E : Conf → ℂ) :
    NormedSpace.exp (z • diag E) = diag fun u => Complex.exp (z * E u) := by
  rw [← diagHom_apply, ← map_smul]
  rw [← NormedSpace.map_exp diagHom (diagHom.toLinearMap.continuous_of_finiteDimensional),
    diagHom_apply]
  congr 1
  funext u
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rfl

/-- The phase unitary of a real energy. -/
noncomputable def phase (E : Conf → ℝ) (t : ℝ) : unitary Pair :=
  ⟨diag fun u => Complex.exp (Complex.I * t * E u), by
    rw [Unitary.mem_iff, star_diag]
    constructor <;> refine coef_ext fun u v => ?_ <;>
      rw [coef_diag_mul, coef_diag, coef_one, mul_ite, mul_zero] <;>
      refine if_ctx_congr Iff.rfl (fun _ => ?_) (fun _ => rfl) <;>
      simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add] <;>
      simp⟩

/-- The evolution by a diagonal energy. -/
noncomputable def phaseEvolution (E : Conf → ℝ) (t : ℝ) : Pair ≃⋆ₐ[ℂ] Pair :=
  Unitary.conjStarAlgAut ℂ Pair (phase E t)

/-- Its matrix entries. -/
theorem coef_phaseEvolution (E : Conf → ℝ) (t : ℝ) (a : Pair) (u v : Conf) :
    coef (phaseEvolution E t a) u v =
      Complex.exp (Complex.I * t * (E u - E v)) * coef a u v := by
  rw [phaseEvolution, Unitary.conjStarAlgAut_apply]
  change coef (diag _ * a * star (diag _)) u v = _
  rw [star_diag, coef_mul_diag, coef_diag_mul, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
    mul_sub, sub_eq_add_neg, Complex.exp_add]
  simp
  ring

/-- Example. A diagonal energy moves by phases. -/
theorem isDynamics_phaseEvolution (E : Conf → ℝ) :
    IsDynamics (intoAll (d := Two)) (term (diag fun u => (E u : ℂ))) (phaseEvolution E) := by
  refine ⟨quasiLocalTwo, isSelfAdjoint_term E, fun s t a => coef_ext fun u v => ?_, fun a => ?_,
    fun t X a => ?_⟩
  · rw [coef_phaseEvolution, coef_phaseEvolution, coef_phaseEvolution, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hform : ∀ t, phaseEvolution E t a = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun u v => Complex.exp (Complex.I * t * (E u - E v)) * coef a u v) := fun t =>
      coef_ext fun u v => by
        rw [coef_phaseEvolution, coef_toEuclideanCLM]
        rfl
    simp only [hform]
    refine (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp ?_
    exact continuous_matrix fun u v => by fun_prop
  · have h := tendsto_apply_univ fun Λ : Finset Bool =>
      NormedSpace.exp ((Complex.I * t) •
          intoAll (d := Two) Λ (volumeHamiltonian (term (diag fun u => (E u : ℂ))) Λ)) *
        intoAll (d := Two) X a *
      NormedSpace.exp (-((Complex.I * t) •
          intoAll (d := Two) Λ (volumeHamiltonian (term (diag fun u => (E u : ℂ))) Λ)))
    simp only [volumeHamiltonian_term, intoAll_univ] at h
    rw [exp_smul_diag, show -((Complex.I * (t : ℂ)) • diag fun u => ((E u : ℝ) : ℂ)) =
      (-(Complex.I * (t : ℂ))) • diag fun u => ((E u : ℝ) : ℂ) from (neg_smul _ _).symm,
      exp_smul_diag] at h
    suffices hv : phaseEvolution E t (intoAll (d := Two) X a) =
        diag (fun u => Complex.exp (Complex.I * t * E u)) * intoAll (d := Two) X a *
          diag (fun u => Complex.exp (-(Complex.I * t) * E u)) by rw [hv]; exact h
    refine coef_ext fun u v => ?_
    rw [coef_phaseEvolution, coef_mul_diag, coef_diag_mul, mul_sub, sub_eq_add_neg,
      Complex.exp_add]
    ring_nf

/-- Value. Raising the number of excitations turns with the phase `exp (i t)`. -/
theorem phaseEvolution_raise {τ : ℝ → (Pair ≃⋆ₐ[ℂ] Pair)}
    (h : IsDynamics (intoAll (d := Two)) (term (diag fun u => (count u : ℂ))) τ) (t : ℝ) :
    τ t (matrixUnit (conf 1 0) (conf 0 0)) =
      Complex.exp (Complex.I * t) • matrixUnit (conf 1 0) (conf 0 0) := by
  rw [IsDynamics.unique h (isDynamics_phaseEvolution count)]
  refine coef_ext fun u v => ?_
  rw [coef_phaseEvolution, coef_smul, coef_matrixUnit]
  split_ifs with huv
  · obtain ⟨rfl, rfl⟩ := huv
    simp [count, conf]
  · simp

/-- Non-example. A group that turns an element is no dynamics without interaction. -/
theorem not_isDynamics_zero :
    ¬ IsDynamics (intoAll (d := Two)) (0 : ∀ X : Finset Bool, VolumeOp Two X)
      (phaseEvolution count) := by
  intro h
  have h1 := IsDynamics.apply_zero h Real.pi Finset.univ (matrixUnit (conf 1 0) (conf 0 0))
  rw [intoAll_univ] at h1
  have h2 := congrArg (fun a => coef a (conf 1 0) (conf 0 0)) h1
  simp only [coef_phaseEvolution, coef_matrixUnit, and_self, if_true, mul_one] at h2
  rw [show Complex.I * (Real.pi : ℂ) * ((count (conf 1 0) : ℂ) - count (conf 0 0)) =
    Real.pi * Complex.I by simp [count, conf]; ring, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The source's case. A bounded self-adjoint interaction of finite range on the square lattice has
a dynamics. -/
theorem exists_isDynamics_plane {d : (Fin 2 → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {R : ℕ} {M : ℝ} (hι : IsQuasiLocalAlgebra d ι)
    (hsa : ∀ X, IsSelfAdjoint (Φ X))
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R)
    (hM : ∀ X, ‖Φ X‖ ≤ M) : ∃ τ, IsDynamics ι Φ τ :=
  hι.exists_isDynamics_intLattice R hM hR hsa

/-- Non-example. Embeddings that are not injective make no algebra for a dynamics. -/
theorem not_isDynamics_of_not_injective {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {X : Finset V}
    (hX : ¬ Function.Injective (ι X)) : ¬ IsDynamics ι Φ τ :=
  fun h => hX (h.isQuasiLocalAlgebra.injective X)

/-! ### Gaps -/

/-- The commutator with a diagonal energy at the limit. -/
theorem limit_eq {E : Conf → ℂ} {X : Finset Bool} {a : VolumeOp Two X} {b : Pair}
    (hb : Tendsto (fun Λ => intoAll (d := Two) Λ (volumeHamiltonian (term (diag E)) Λ) *
      intoAll (d := Two) X a - intoAll (d := Two) X a *
        intoAll (d := Two) Λ (volumeHamiltonian (term (diag E)) Λ)) atTop (𝓝 b)) :
    b = diag E * intoAll (d := Two) X a - intoAll (d := Two) X a * diag E := by
  have h := tendsto_nhds_unique hb (tendsto_apply_univ _)
  rwa [volumeHamiltonian_term, intoAll_univ] at h

/-- A strict least energy has no other ground state than its configuration. -/
theorem eq_entry_of_isGroundState {E : Conf → ℝ} {u : Conf} (hu : ∀ x, x ≠ u → E u < E x)
    {φ : Pair →ₗ[ℂ] ℂ}
    (hφ : IsGroundState (intoAll (d := Two)) (term (diag fun x => (E x : ℂ))) φ) :
    φ = entry u := by
  have hmul : ∀ x, star (matrixUnit u x) * matrixUnit u x = matrixUnit x x := fun x => by
    simp only [matrixUnit, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  have hpos : ∀ x, 0 ≤ φ (matrixUnit x x) := fun x =>
    hmul x ▸ hφ.isState.apply_star_mul_self_nonneg _
  have hzero : ∀ x, x ≠ u → φ (matrixUnit x x) = 0 := fun x hx => by
    obtain ⟨b, hb, hb0⟩ := hφ.nonneg Finset.univ (matrixUnit u x)
    have hbe : b = ((E u - E x : ℝ) : ℂ) • matrixUnit u x := by
      rw [limit_eq hb, intoAll_univ]
      refine coef_ext fun y z => ?_
      rw [coef_sub, coef_diag_mul, coef_mul_diag, coef_smul, coef_matrixUnit]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        push_cast
        ring
      · ring
    rw [hbe, intoAll_univ, mul_smul_comm, map_smul, hmul, smul_eq_mul] at hb0
    refine le_antisymm ?_ (hpos x)
    have h1 := Complex.le_def.1 (hpos x)
    have h2 := Complex.le_def.1 hb0
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, add_zero] at h1 h2
    refine Complex.le_def.2 ⟨?_, h1.2.symm⟩
    rw [Complex.zero_re]
    nlinarith [sub_neg.2 (hu x hx), h2.1]
  have hsum : ∑ x, matrixUnit x x = 1 := by
    simp only [matrixUnit, ← map_sum]
    rw [← map_one (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ))]
    congr 1
    refine Matrix.ext fun a b => ?_
    erw [Matrix.sum_apply]
    rw [Matrix.one_apply]
    simp only [Matrix.single_apply, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hone : φ (matrixUnit u u) = 1 := by
    have h := congrArg φ hsum
    rwa [map_sum, Finset.sum_eq_single u (fun x _ hx => hzero x hx) (by simp),
      hφ.isState.apply_one] at h
  have hp : IsStarProjection (matrixUnit u u) := by
    refine ⟨?_, ?_⟩
    · simp only [IsIdempotentElem, matrixUnit, ← map_mul, Matrix.single_mul_single_same, one_mul]
    · simp only [IsSelfAdjoint, matrixUnit, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, star_one]
  refine LinearMap.ext fun a => ?_
  have hc := fun y => hφ.isState.apply_compress hp hone y
  have hpap : matrixUnit u u * a * matrixUnit u u = coef a u u • matrixUnit u u := by
    refine coef_ext fun y z => ?_
    simp only [coef_mul, coef_smul, coef_matrixUnit, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero]
    split_ifs <;> simp_all
  rw [← (hc a).2, ← (hc (a * matrixUnit u u)).1, ← mul_assoc, hpap, map_smul, hone, smul_eq_mul,
    mul_one]
  rfl

/-- Example. The configuration `00` of the number of excited sites has the gap one. -/
theorem isGappedGroundState_count :
    IsGappedGroundState (intoAll (d := Two)) (term (diag fun x => (count x : ℂ)))
      (entry fun _ => 0) 1 := by
  refine ⟨isGroundState_count, one_pos, fun φ hφ => eq_entry_of_isGroundState (fun x hx => ?_) hφ,
    fun X a b hb => ?_⟩
  · have h0 : count (fun _ => 0 : Conf) = 0 := by simp [count]
    rw [h0]
    refine lt_of_le_of_ne (by rw [count]; positivity) fun h => hx (funext fun i => Fin.ext ?_)
    have h' : (x ⟨false, Finset.mem_univ _⟩ : ℕ) + (x ⟨true, Finset.mem_univ _⟩ : ℕ) = 0 := by
      have h2 := h.symm
      rw [count] at h2
      exact_mod_cast h2
    rcases i with ⟨_ | _, hi⟩ <;> show (x _ : ℕ) = 0 <;> omega
  rw [limit_eq hb, one_mul, entry_commutator_diag, entry_star_mul]
  set u : Conf := fun _ => 0
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (intoAll (d := Two) X a)
  have he : entry u (intoAll (d := Two) X a) = M u u := rfl
  rw [he, Complex.re_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), sub_self, mul_zero, Complex.zero_re, zero_add,
    show ‖M u u‖ ^ 2 = (star (M u u) * M u u).re by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast, add_sub_cancel_left]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  refine le_mul_of_one_le_right (sq_nonneg _) ?_
  have hu : count u = 0 := by simp [count, u]
  have hne := Finset.ne_of_mem_erase hx
  rw [hu, sub_zero, count]
  by_contra hlt
  push Not at hlt
  have hf : (x ⟨false, Finset.mem_univ _⟩ : ℕ) + (x ⟨true, Finset.mem_univ _⟩ : ℕ) < 1 := by
    exact_mod_cast hlt
  refine hne (funext fun i => Fin.ext ?_)
  rcases i with ⟨_ | _, hi⟩ <;> show (x _ : ℕ) = 0 <;> omega

/-- The value of the inequality at the unit that raises one site. -/
theorem gap_test {E : Conf → ℂ} {γ : ℝ}
    (h : IsGappedGroundState (intoAll (d := Two)) (term (diag E)) (entry (conf 0 0)) γ) :
    γ ≤ (E (conf 1 0) - E (conf 0 0)).re := by
  have hb := tendsto_apply_univ fun Λ : Finset Bool =>
    intoAll (d := Two) Λ (volumeHamiltonian (term (diag E)) Λ) *
        intoAll (d := Two) Finset.univ (matrixUnit (conf 1 0) (conf 0 0)) -
      intoAll (d := Two) Finset.univ (matrixUnit (conf 1 0) (conf 0 0)) *
        intoAll (d := Two) Λ (volumeHamiltonian (term (diag E)) Λ)
  have h1 := h.le_apply Finset.univ _ _ hb
  rw [volumeHamiltonian_term, intoAll_univ, intoAll_univ, entry_commutator_diag,
    entry_star_mul] at h1
  have hd : (conf 1 0 : Conf) ≠ conf 0 0 := fun e => by
    simpa [conf] using congrFun e ⟨false, Finset.mem_univ _⟩
  rw [show entry (conf 0 0) (matrixUnit (conf 1 0) (conf 0 0)) =
    coef (matrixUnit (conf 1 0) (conf 0 0)) (conf 0 0) (conf 0 0) from rfl, coef_matrixUnit,
    if_neg fun e => hd e.1] at h1
  have hc : ∀ x, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (matrixUnit (conf 1 0) (conf 0 0)) x
      (conf 0 0) = if conf 1 0 = x then 1 else 0 := fun x => by
    rw [← coef, coef_matrixUnit]
    simp
  simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
  rw [show (∑ x, star (if conf 1 0 = x then (1 : ℂ) else 0) * if conf 1 0 = x then 1 else 0) = 1
      by simp,
    show (∑ x, (star (if conf 1 0 = x then (1 : ℂ) else 0) * if conf 1 0 = x then 1 else 0) *
      (E x - E (conf 0 0))) = E (conf 1 0) - E (conf 0 0) by simp] at h1
  simpa using h1

/-- Non-example. Its gap is not two. -/
theorem not_isGappedGroundState_two :
    ¬ IsGappedGroundState (intoAll (d := Two)) (term (diag fun x => (count x : ℂ)))
      (entry (conf 0 0)) 2 := fun h => by
  have := gap_test h
  norm_num [count, conf] at this

/-- Non-example. Without energy there is no gap. -/
theorem not_isGappedGroundState_flat (γ : ℝ) :
    ¬ IsGappedGroundState (intoAll (d := Two)) (term (diag fun _ => 0))
      (entry (conf 0 0)) γ := fun h => by
  have := gap_test h
  have := h.pos
  simp only [sub_self, Complex.zero_re] at *
  linarith

/-- Non-example. The configuration `11` is no ground state, whatever the gap. -/
theorem not_isGappedGroundState_excited (γ : ℝ) :
    ¬ IsGappedGroundState (intoAll (d := Two)) (term (diag fun x => (count x : ℂ)))
      (entry fun _ => 1) γ := fun h =>
  not_isGroundState_count h.isGroundState

/-- Non-example. No number below zero, nor zero, is a gap. -/
theorem not_isGappedGroundState_of_nonpos {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {ω : A →ₗ[ℂ] ℂ} {γ : ℝ} (hγ : γ ≤ 0) :
    ¬ IsGappedGroundState ι Φ ω γ :=
  fun h => absurd h.pos (not_lt.2 hγ)

/-- Example of the source's kind: interacting sites. On the square lattice the cluster interaction,
commuting terms on five sites each, has a unique gapped ground state, of gap one. Every site is
entangled with the others: the state vanishes at the Pauli matrices of a single site. -/
theorem exists_isGappedGroundState_cluster : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (ψ : A →ₗ[ℂ] ℂ),
    IsQuasiLocalAlgebra (fun _ => 2) ι ∧
      IsGappedGroundState ι (stabilizerInteraction (clusterWord squareNeighbours)) ψ 1 ∧
      (∀ x, ψ (pauliWord ι (clusterWord squareNeighbours x)) = 1) ∧
      ∀ x, ∀ p ≠ 0, ψ (pauliWord ι (Finsupp.single x p)) = 0 := by
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := Fin 2 → ℤ) (fun _ => 2) fun _ => one_le_two
  obtain ⟨ψ, hψ⟩ := exists_isGappedGroundState_square hι
  exact ⟨A, _, ι, ψ, hι, hψ⟩

/-- Non-example. The classical Ising interaction on the plane has the gap inequality in the
vacuum, but a second ground state: the vacuum is not its gapped ground state. -/
theorem exists_gap_inequality_not_isGappedGroundState {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsGroundState ι PlanarModel.ising ω ∧
      (∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X) (b : A),
        Tendsto (fun Λ => ι Λ (volumeHamiltonian PlanarModel.ising Λ) * ι X a -
          ι X a * ι Λ (volumeHamiltonian PlanarModel.ising Λ)) atTop (𝓝 b) →
        1 * ((ω (star (ι X a) * ι X a)).re - ‖ω (ι X a)‖ ^ 2) ≤ (ω (star (ι X a) * b)).re) ∧
      ∀ γ, ¬ IsGappedGroundState ι PlanarModel.ising ω γ := by
  obtain ⟨ω, φ, hne, hv, hω, hφ⟩ := PlanarModel.ising_two_groundStates hι
  exact ⟨ω, hω, (PlanarModel.ising_vacuum hι hv).2, fun γ h => hne (h.unique φ hφ).symm⟩

/-- Non-example. On the plane the toric code has no unique ground state: the state with the value
one at all stabilizers has the bulk gap two, but so has a state with one anyon. -/
theorem exists_hasBulkGap_toric : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (ℤ × ℤ × Fin 2), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (ψ φ : A →ₗ[ℂ] ℂ),
    IsQuasiLocalAlgebra (fun _ => 2) ι ∧
      (∀ a, ψ (pauliWord ι (toricWord a)) = 1) ∧ φ (pauliWord ι (toricWord (.inl 0))) = -1 ∧
      HasBulkGap ι (stabilizerInteraction toricWord) ψ 2 ∧
      HasBulkGap ι (stabilizerInteraction toricWord) φ 2 ∧
      ∀ ω γ, ¬ IsGappedGroundState ι (stabilizerInteraction toricWord) ω γ := by
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := ℤ × ℤ × Fin 2) (fun _ => 2) fun _ => one_le_two
  obtain ⟨ψ, h1, hψ⟩ := exists_hasBulkGap_toricWord hι (.inl 0) (one_mul 1)
  obtain ⟨φ, h2, hφ⟩ := exists_hasBulkGap_toricWord hι (.inl 0) (c := -1) (by norm_num)
  refine ⟨A, _, ι, ψ, φ, hι, fun a => ?_, ?_, hψ, hφ, not_isGappedGroundState_toricWord⟩
  · rw [h1.apply_word, Function.update_apply, Pi.one_apply, ite_self, Complex.ofReal_one]
  · rw [h2.apply_word, Function.update_self, Complex.ofReal_neg, Complex.ofReal_one]

/-- An excitation of energy `E` has at least the energy of the gap. -/
theorem gap_le_excitation {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {ω : A →ₗ[ℂ] ℂ} {γ : ℝ}
    (h : IsGappedGroundState ι Φ ω γ) {X : Finset V} {a : VolumeOp d X} {E : ℝ}
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 ((E : ℂ) • ι X a)))
    (h0 : ω (ι X a) = 0) (h1 : ω (star (ι X a) * ι X a) = 1) : γ ≤ E := by
  have h2 := h.le_apply X a _ hb
  rw [mul_smul_comm, map_smul, h0, h1] at h2
  simpa using h2

/-! ### Bulk gaps -/

section BulkGap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}

/-- The unique case: a gapped ground state has its gap as bulk gap. -/
theorem hasBulkGap_of_isGappedGroundState (h : IsGappedGroundState ι Φ ψ γ) :
    HasBulkGap ι Φ ψ γ :=
  h.hasBulkGap

/-- Example. The configuration `00` of the number of excited sites has the bulk gap one. -/
theorem hasBulkGap_count :
    HasBulkGap (intoAll (d := Two)) (term (diag fun x => (count x : ℂ))) (entry fun _ => 0) 1 :=
  isGappedGroundState_count.hasBulkGap

/-- A smaller positive number is again a bulk gap. -/
theorem HasBulkGap.mono (h : HasBulkGap ι Φ ψ γ) {γ' : ℝ} (h0 : 0 < γ') (hle : γ' ≤ γ) :
    HasBulkGap ι Φ ψ γ' := by
  refine ⟨h.isGroundState, h0, fun X a b hb => le_trans ?_ (h.mul_re_le X a b hb)⟩
  obtain ⟨c, hc, hc0⟩ := h.isGroundState.nonneg X a
  rw [tendsto_nhds_unique hc hb] at hc0
  exact mul_le_mul_of_nonneg_right hle (Complex.nonneg_iff.1 hc0).1

/-- Nothing lies between zero and a bulk gap: an element of energy `E` strictly between does not
act on the state. -/
theorem HasBulkGap.apply_star_mul_self_eq_zero (h : HasBulkGap ι Φ ψ γ) {X : Finset V}
    {a : VolumeOp d X} {E : ℝ} (h0 : 0 < E) (hE : E < γ)
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 ((E : ℂ) • ι X a))) :
    ψ (star (ι X a) * ι X a) = 0 := by
  have h1 := h.mul_re_le X a _ hb
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul] at h1
  obtain ⟨hre, him⟩ :=
    Complex.nonneg_iff.1 (h.isGroundState.isState.apply_star_mul_self_nonneg (ι X a))
  refine Complex.ext (le_antisymm ?_ hre) him.symm
  show _ ≤ (0 : ℝ)
  nlinarith [mul_pos h0 (sub_pos.2 hE)]

/-- Example, degenerate. Without interaction every state has every positive number as bulk gap. -/
theorem hasBulkGap_zero (hι : IsQuasiLocalAlgebra d ι) (hψ : IsState ψ) (hγ : 0 < γ) :
    HasBulkGap ι 0 ψ γ := by
  have h0 : ∀ (X : Finset V) (a : VolumeOp d X),
      Tendsto (fun Λ => ι Λ (volumeHamiltonian (0 : ∀ Y : Finset V, VolumeOp d Y) Λ) * ι X a -
        ι X a * ι Λ (volumeHamiltonian (0 : ∀ Y : Finset V, VolumeOp d Y) Λ)) atTop (𝓝 0) :=
    fun X a => tendsto_const_nhds.congr fun Λ => by simp [hι.apply_volumeHamiltonian]
  have hsa : ∀ X : Finset V, IsSelfAdjoint ((0 : ∀ Y : Finset V, VolumeOp d Y) X) := fun X => by
    refine hι.injective X ?_
    exact congrArg (ι X) (star_zero (VolumeOp d X))
  refine ⟨⟨hι, hψ, hsa, fun X a => ⟨0, h0 X a, by simp⟩⟩, hγ, fun X a b hb => ?_⟩
  rw [tendsto_nhds_unique hb (h0 X a)]
  simp

/-- Non-example. No number below zero, nor zero, is a bulk gap. -/
theorem not_hasBulkGap_of_nonpos (hγ : γ ≤ 0) : ¬ HasBulkGap ι Φ ψ γ :=
  fun h => absurd h.pos (not_lt.2 hγ)

end BulkGap

/-- Non-example. The configuration `11` of the number of excited sites has no bulk gap. -/
theorem not_hasBulkGap_excited (γ : ℝ) :
    ¬ HasBulkGap (intoAll (d := Two)) (term (diag fun x => (count x : ℂ))) (entry fun _ => 1) γ :=
  fun h => not_isGroundState_count h.isGroundState

/-- The weight `1 / (|x₁| + |x₂| + 1)` of a site, which tends to zero away from the origin. -/
noncomputable def fadingWeight (Z : Finset (Fin 2 → ℤ)) : ℝ :=
  (((∑ x ∈ Z, (|x 0| + |x 1|) : ℤ) : ℝ) + 1)⁻¹

/-- Fields act on single sites alone. -/
theorem siteTerm_eq_zero (c : Finset (Fin 2 → ℤ) → ℝ) {Z : Finset (Fin 2 → ℤ)} (h : Z.card ≠ 1) :
    PlanarModel.siteTerm c Z = 0 := by
  refine opMatrix_injective ?_
  rw [PlanarModel.siteTerm, opMatrix_diagonalOp]
  ext u v
  simp [siteEnergy, h, opMatrix]

/-- The excited configuration of one site. -/
theorem apply_vacuum_excitation {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω : A →ₗ[ℂ] ℂ} (hω : IsVacuum ι ω)
    (c : Finset (Fin 2 → ℤ) → ℝ) (p : Fin 2 → ℤ) :
    Tendsto (fun Λ =>
        ι Λ (volumeHamiltonian (PlanarModel.siteTerm c) Λ) *
            ι {p} (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0) -
          ι {p} (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0) *
            ι Λ (volumeHamiltonian (PlanarModel.siteTerm c) Λ)) atTop
        (𝓝 ((c {p} : ℂ) • ι {p} (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0))) ∧
      ω (star (ι {p} (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0)) *
        ι {p} (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0)) = 1 := by
  refine ⟨?_, ?_⟩
  · have hH : volumeHamiltonian (PlanarModel.siteTerm c) {p} =
        diagonalOp {p} (siteEnergy 2 c {p}) := by
      refine opMatrix_injective ?_
      rw [opMatrix_volumeHamiltonian (Φ := PlanarModel.siteTerm c) (fun Z => siteEnergy 2 c Z)
          (fun _ => rfl),
        opMatrix_diagonalOp]
      congr 1
      funext a
      congr 1
      rw [Finset.sum_eq_single (⟨{p}, by simp⟩ : ({p} : Finset (Fin 2 → ℤ)).powerset)
        (fun Z _ hne => ?_) (by simp)]
      have : Z.1 = ∅ := (Finset.subset_singleton_iff.1
        (Finset.mem_powerset.1 Z.2)).resolve_right fun h => hne (Subtype.ext h)
      simp [siteEnergy, this]
    have hlim := Lattice.tendsto_commutator (Φ := PlanarModel.siteTerm c) hι
      (subset_refl ({p} : Finset (Fin 2 → ℤ))) (fun Z hZ hd => ?_)
      (Lattice.matrixUnit {p} (fun _ => 1) fun _ => 0)
    · rw [hH, includeOp_of_refl, commutator_diagonalOp, map_smul] at hlim
      have he : (siteEnergy 2 c {p} fun _ => 1) - (siteEnergy 2 c {p} fun _ => 0) = c {p} := by
        have hne : (fun _ : ({p} : Finset (Fin 2 → ℤ)) => (1 : Fin 2)) ≠ fun _ => 0 := fun h => by
          simpa using congrFun h ⟨p, Finset.mem_singleton_self p⟩
        simp [siteEnergy, hne]
      rwa [he] at hlim
    · have h1 : Z.card = 1 := by
        by_contra h
        refine hZ ?_
        exact siteTerm_eq_zero c h
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
      simpa using hd
  · rw [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl, hω.apply_local,
      opMatrix_matrixUnit, Matrix.single_apply_same]

/-- Non-example. Fields of weight tending to zero have the vacuum as ground state and no bulk gap
at all. -/
theorem exists_isGroundState_not_hasBulkGap {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsGroundState ι (PlanarModel.siteTerm fadingWeight) ω ∧
      ∀ γ, ¬ HasBulkGap ι (PlanarModel.siteTerm fadingWeight) ω γ := by
  classical
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hc : ∀ Z, 0 < fadingWeight Z := fun Z => by
    have : (0 : ℤ) ≤ ∑ x ∈ Z, (|x 0| + |x 1|) := Finset.sum_nonneg fun x _ => by positivity
    have h' : (0 : ℝ) ≤ ((∑ x ∈ Z, (|x 0| + |x 1|) : ℤ) : ℝ) := by exact_mod_cast this
    rw [fadingWeight]
    positivity
  have hzero : ∀ c : Finset (Fin 2 → ℤ) → ℝ, ∀ Z : Finset (Fin 2 → ℤ), Z.card ≠ 1 →
      PlanarModel.siteTerm c Z = 0 := fun c _ => siteTerm_eq_zero c
  refine ⟨ω, ⟨hι, hω.isState, fun Z => isSelfAdjoint_diagonalOp Z _, fun X a => ?_⟩,
    fun γ h => ?_⟩
  · -- near `X` the weights are bounded below, and the other terms do not matter
    set μ : ℝ := X.fold min 1 (fun p => fadingWeight {p})
    set c' : Finset (Fin 2 → ℤ) → ℝ := fun Z =>
      if Z ⊆ X then fadingWeight Z else 1 with hc'
    have hμ : 0 < μ := (Finset.lt_fold_min _).2 ⟨one_pos, fun p _ => hc {p}⟩
    have hle : ∀ p, μ ≤ c' {p} := fun p => by
      simp only [hc', Finset.singleton_subset_iff]
      split_ifs with hp
      · exact (Finset.fold_min_le _).2 (.inr ⟨p, hp, le_rfl⟩)
      · exact (Finset.fold_min_le _).2 (.inl le_rfl)
    obtain ⟨b, hb, hb0⟩ :=
      (PlanarModel.field_groundState hι hω hμ hle).1.isGroundState.nonneg X a
    refine ⟨b, hb.congr' ((eventually_ge_atTop X).mono fun Λ _ => ?_), hb0⟩
    simp only [hι.apply_volumeHamiltonian, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases hd : Disjoint Z X
    · rw [(hι.commute_apply hd _ _).eq, (hι.commute_apply hd _ _).eq, sub_self, sub_self]
    by_cases h1 : Z.card = 1
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
      rw [PlanarModel.siteTerm_eq_smul c', PlanarModel.siteTerm_eq_smul fadingWeight]
      simp [hc', show q ∈ X by simpa using hd]
    · rw [hzero c' Z h1, hzero fadingWeight Z h1]
  · obtain ⟨n, hn⟩ := exists_nat_gt γ⁻¹
    set p : Fin 2 → ℤ := ![(n : ℤ), 0] with hp
    obtain ⟨hb, h1⟩ := apply_vacuum_excitation hι hω fadingWeight p
    have hlt : fadingWeight {p} < γ := by
      have hn0 : (0 : ℝ) < n := (inv_pos.2 h.pos).trans hn
      simp only [fadingWeight, Finset.sum_singleton, hp, Matrix.cons_val_zero, Matrix.cons_val_one,
        abs_zero, add_zero, Nat.abs_cast, Int.cast_natCast]
      rw [inv_lt_comm₀ (by linarith) h.pos]
      linarith
    have := HasBulkGap.apply_star_mul_self_eq_zero h (hc {p}) hlt hb
    rw [h1] at this
    exact one_ne_zero this

/-! ### Filters -/

/-- The source's function for a weight with all moments is a filter: it is integrable and decays
faster than every inverse power of itself. -/
theorem isGapFilter_filter_of_moments {γ : ℝ} (hγ : 0 < γ) {w : ℝ → ℝ}
    (hw : SpectralFlow.IsWeight γ w) (hmom : ∀ n : ℕ, Integrable fun t => |t| ^ n * |w t|) :
    IsGapFilter γ (SpectralFlow.filter w) := by
  obtain ⟨hint, hdec⟩ := FurtherTheory.integrable_filter_of_moments hw.integrable hmom
  exact ⟨hint, hdec, fun ω hω => FurtherTheory.integral_filter_mul_exp_of_isWeight hγ hw hint hω⟩

/-- The source's case. The function of tail integrals of a weight of stretched exponential decay at
the gap `γ` is a filter at this gap. -/
theorem isGapFilter_filter {γ : ℝ} (hγ : 0 < γ) {w : ℝ → ℝ} (hw : SpectralFlow.IsWeight γ w)
    {K η : ℝ} (hη : 0 < η)
    (hdec : ∀ t, |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) :
    IsGapFilter γ (SpectralFlow.filter w) :=
  isGapFilter_filter_of_moments hγ hw (LatticeDynamics.integrable_pow_mul_of_abs_le_exp hη
    hw.integrable.aestronglyMeasurable fun t => SpectralFlow.exp_neg_mul_div_log_sq η |t| ▸ hdec t)

/-- Example. Every gap has a filter. -/
theorem exists_isGapFilter {γ : ℝ} (hγ : 0 < γ) : ∃ W, IsGapFilter γ W := by
  obtain ⟨w, hw, hm⟩ := FurtherTheory.exists_isWeight_moments hγ
  exact ⟨_, isGapFilter_filter_of_moments hγ hw hm⟩

/-- The source's notion given back. At a positive gap `W` is a filter exactly when it is almost
everywhere the function `W_γ` of a weight and decays faster than every inverse power. -/
theorem isGapFilter_iff_isTailFilter {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} :
    IsGapFilter γ W ↔ IsTailFilter γ W := by
  rw [FurtherTheory.isTailFilter_iff hγ]
  exact ⟨fun h => ⟨h.integrable, h.decay, h.transform⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

open Set in
/-- The source's notion given back. For an integrable `w` the function of its tail integrals is a
filter at `γ` exactly when `w` is a weight at `γ` and that function decays faster than every
inverse power. -/
theorem isGapFilter_filter_iff {γ : ℝ} (hγ : 0 < γ) {w : ℝ → ℝ} (hw : Integrable w) :
    IsGapFilter γ (SpectralFlow.filter w) ↔ SpectralFlow.IsWeight γ w ∧
      Integrable (SpectralFlow.filter w) ∧
        ∀ n : ℕ, SpectralFlow.filter w =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹ := by
  constructor
  · intro h
    have hkey : ∀ ω : ℝ, γ ≤ |ω| →
        ∫ t, (w t : ℂ) * Complex.exp (Complex.I * ω * t) = ((∫ t, w t : ℝ) : ℂ) - 1 := by
      intro ω hω
      have hω0 : ω ≠ 0 := fun e => by rw [e, abs_zero] at hω; linarith
      have h1 := h.transform ω hω
      rw [FurtherTheory.integral_filter_mul_exp hw h.integrable hω0] at h1
      have h2 : Complex.I / (ω : ℂ) ≠ 0 :=
        div_ne_zero Complex.I_ne_zero (by exact_mod_cast hω0)
      linear_combination -(mul_right_eq_self₀.1 h1).resolve_right h2
    have hone : ∫ t, w t = 1 := by
      have hlim : Tendsto (fun ω : ℝ => ∫ t, (w t : ℂ) * Complex.exp (Complex.I * ω * t))
          atTop (𝓝 0) := by
        have h0 := (Real.tendsto_integral_exp_smul_cocompact (fun t => (w t : ℂ))).comp
          (((tendsto_id (x := atTop)).const_mul_atTop_of_neg
            (r := -(2 * Real.pi)⁻¹) (by have := Real.pi_pos; simp; positivity)).mono_right
            atBot_le_cocompact)
        refine h0.congr fun ω => ?_
        simp only [Function.comp_apply, id_eq, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        rw [mul_comm]
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp
      have h2 : Tendsto (fun _ : ℝ => ((∫ t, w t : ℝ) : ℂ) - 1) atTop (𝓝 0) :=
        hlim.congr' (by
          filter_upwards [eventually_ge_atTop γ] with ω hω
          exact hkey ω (hω.trans (le_abs_self ω)))
      have h3 := tendsto_nhds_unique tendsto_const_nhds h2
      exact_mod_cast sub_eq_zero.1 h3
    refine ⟨⟨hw, hone, fun ω hω => ?_⟩, h.integrable, h.decay⟩
    have := hkey (-ω) (by rwa [abs_neg])
    rw [hone, Complex.ofReal_one, sub_self] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp
  · rintro ⟨h, hWint, hdec⟩
    exact ⟨hWint, hdec, fun ω hω =>
      FurtherTheory.integral_filter_mul_exp_of_isWeight hγ h hWint hω⟩

/-- The class exactly. A filter is a function `W_γ` of the source that decays faster than every
power plus an integrable function that decays as fast and has no transform outside the gap. -/
theorem isGapFilter_iff_filter_add {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} :
    IsGapFilter γ W ↔ ∃ w g : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧
      IsGapFilter γ (SpectralFlow.filter w) ∧ W = SpectralFlow.filter w + g ∧ Integrable g ∧
        (∀ n : ℕ, g =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
        ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (g t : ℂ) * Complex.exp (Complex.I * ω * t) = 0 := by
  have hmul : ∀ {f : ℝ → ℝ}, Integrable f → ∀ ω : ℝ,
      Integrable fun t => (f t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hf ω =>
    (hf.ofReal (𝕜 := ℂ)).mul_bdd
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ω * t)).aestronglyMeasurable
      (.of_forall fun t => (by simp [Complex.norm_exp] : ‖Complex.exp (Complex.I * ω * t)‖ ≤ 1))
  constructor
  · intro h
    obtain ⟨w, hw, hm⟩ := FurtherTheory.exists_isWeight_moments hγ
    have hF := isGapFilter_filter_of_moments hγ hw hm
    refine ⟨w, W - SpectralFlow.filter w, hw, hF, by simp, h.integrable.sub hF.integrable,
      fun n => (h.decay n).sub (hF.decay n), fun ω hω => ?_⟩
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (hmul h.integrable ω) (hmul hF.integrable ω), h.transform ω hω,
      hF.transform ω hω, sub_self]
  · rintro ⟨w, g, -, hF, rfl, hg, hgdec, hg0⟩
    refine ⟨hF.integrable.add hg, fun n => (hF.decay n).add (hgdec n), fun ω hω => ?_⟩
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
    rw [integral_add (hmul hF.integrable ω) (hmul hg ω), hF.transform ω hω, hg0 ω hω, add_zero]

/-- With the factor `-i` a filter has the transform `1 / ω`. -/
theorem IsGapFilter.transform_neg_I_mul {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) {ω : ℝ}
    (hω : γ ≤ |ω|) :
    ∫ t, (-Complex.I * W t) * Complex.exp (Complex.I * ω * t) = 1 / ω := by
  simp only [mul_assoc, integral_const_mul]
  simp only [← mul_assoc, h.transform ω hω, neg_mul, mul_div_assoc', Complex.I_mul_I]
  ring

/-- Only the factor `i` is possible: no integrable real function has the real transform `1 / ω` on
both sides of a gap. -/
theorem not_real_transform_one_div {γ : ℝ} {W : ℝ → ℝ} :
    ¬ ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = 1 / ω := by
  intro h
  set ω : ℝ := |γ| + 1 with hω
  have h0 : 0 < ω := by positivity
  have hle : γ ≤ |ω| := by rw [abs_of_pos h0]; linarith [le_abs_self γ]
  have h1 := h ω hle
  have h2 := h (-ω) (by rwa [abs_neg])
  have h3 : ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) =
      starRingEnd ℂ (∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t)) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [← Complex.exp_conj]
  rw [h3, h1, map_div₀, map_one, Complex.conj_ofReal, Complex.ofReal_neg] at h2
  rw [div_neg, eq_neg_iff_add_eq_zero, ← two_mul] at h2
  simp [h0.ne'] at h2

/-- A filter has all moments over the region outside a compact set bounded: for every power some
constant bounds `|t| ^ n * |W t|` there, as the source's lemma on the decay of `W_γ` gives. -/
theorem IsGapFilter.eventually_moment_le {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in cocompact ℝ, |t| ^ n * |W t| ≤ C := by
  obtain ⟨C, hC⟩ := (h.decay n).bound
  refine ⟨|C|, ?_⟩
  filter_upwards [hC, (tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_gt_atTop 0)]
    with t ht h0
  rw [Real.norm_eq_abs] at h0
  rw [Real.norm_eq_abs, norm_inv, norm_pow, Real.norm_eq_abs, abs_abs] at ht
  have hp : 0 < |t| ^ n := pow_pos h0 n
  calc |t| ^ n * |W t| ≤ |t| ^ n * (C * (|t| ^ n)⁻¹) := mul_le_mul_of_nonneg_left ht hp.le
    _ = C := by field_simp
    _ ≤ |C| := le_abs_self C

/-- A filter vanishes at infinity. -/
theorem IsGapFilter.tendsto_zero {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) :
    Tendsto W (cocompact ℝ) (𝓝 0) := by
  refine (h.decay 1).trans_tendsto ?_
  refine ((tendsto_norm_cocompact_atTop (E := ℝ)).inv_tendsto_atTop).congr fun t => ?_
  simp

/-- Non-example. Changed to `1 / (1 + |t|)` at the integers, a function keeps its transform and
still vanishes at infinity, but it is no filter: first-order decay does not suffice. -/
theorem not_isGapFilter_slow (γ : ℝ) (W : ℝ → ℝ) :
    ¬ IsGapFilter γ fun t => if (⌊t⌋ : ℝ) = t then (1 + |t|)⁻¹ else W t := by
  intro h
  obtain ⟨C, hC⟩ := ((h.decay 2).comp_tendsto
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact)).bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * |C|)
  set n := max N (M + 1) with hn_def
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left 1 M) (le_max_right _ _)
  have hMn : (M : ℝ) + 1 ≤ n := by exact_mod_cast le_max_right N (M + 1)
  have hb := hN n (le_max_left _ _)
  simp only [Function.comp_apply, Int.floor_natCast, Int.cast_natCast, if_true,
    Nat.abs_cast, Real.norm_eq_abs, abs_inv, abs_pow] at hb
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + n), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← le_div_iff₀' (by positivity), div_inv_eq_mul] at hb
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ 1 + n),
    mul_le_mul_of_nonneg_left hMn (by positivity : (0 : ℝ) ≤ n)]

/-- Non-example. Zero is no filter. -/
theorem not_isGapFilter_zero (γ : ℝ) : ¬ IsGapFilter γ 0 := fun h => by
  have := h.transform (|γ| + 1) (by
    rw [abs_of_pos (a := |γ| + 1) (by positivity)]; linarith [le_abs_self γ])
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero] at this
  rcases div_eq_zero_iff.1 this.symm with h3 | h3
  · exact Complex.I_ne_zero h3
  · norm_cast at h3
    linarith [abs_nonneg γ]

/-- Non-example. The negative of a filter is none: the sign of the transform is fixed. -/
theorem IsGapFilter.not_neg {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) : ¬ IsGapFilter γ (-W) := by
  intro h'
  have hω : γ ≤ |(|γ| + 1)| := by
    rw [abs_of_pos (a := |γ| + 1) (by positivity)]; linarith [le_abs_self γ]
  have h1 := h'.transform _ hω
  simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, integral_neg, h.transform _ hω] at h1
  have h2 : Complex.I / ((|γ| + 1 : ℝ) : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h1
  rcases div_eq_zero_iff.1 h2 with h3 | h3
  · exact Complex.I_ne_zero h3
  · norm_cast at h3
    linarith [abs_nonneg γ]

/-- The source's first two properties. Times `i` a filter has the transform `-1 / ω` outside the
gap, and this transform is smooth. -/
theorem IsGapFilter.source_properties {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) :
    (∀ ω : ℝ, γ ≤ |ω| →
        ∫ t, (Complex.I * W t) * Complex.exp (Complex.I * ω * t) = -1 / ω) ∧
      ∀ n : ℕ, ContDiff ℝ n fun ω : ℝ =>
        ∫ t, (Complex.I * W t) * Complex.exp (Complex.I * ω * t) := by
  refine ⟨fun ω hω => ?_, fun n => ?_⟩
  · simp only [mul_assoc, integral_const_mul]
    simp only [← mul_assoc, h.transform ω hω, mul_div_assoc', Complex.I_mul_I]
  · have hmom : ∀ k : ℕ, Integrable fun t : ℝ => ‖t‖ ^ k * ‖(Complex.I * W t : ℂ)‖ := fun k => by
      simpa using FurtherTheory.integrable_pow_mul_of_isBigO h.integrable h.decay k
    have hF := (Real.contDiff_fourier (N := (n : ℕ∞)) fun k _ => hmom k).comp
      (contDiff_const.mul contDiff_id :
        ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) fun ω : ℝ => -(2 * Real.pi)⁻¹ * ω)
    have e : (fun ω : ℝ => ∫ t, (Complex.I * W t) * Complex.exp (Complex.I * ω * t)) =
        𝓕 (fun t : ℝ => (Complex.I * W t : ℂ)) ∘ fun ω => -(2 * Real.pi)⁻¹ * ω := ?_
    · rw [e]
      exact hF
    funext ω
    rw [Function.comp_apply, Real.fourier_real_eq]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

/-- The source's third property costs nothing: the odd part of a filter is again a filter, so
where there is a filter there is an odd one. -/
theorem IsGapFilter.odd_part {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) :
    IsGapFilter γ fun t => (W t - W (-t)) / 2 := by
  refine ⟨(h.integrable.sub h.integrable.comp_neg).div_const 2, fun n => ?_, fun ω hω => ?_⟩
  · have hneg : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.neg ℝ).map_cocompact.le
    have hn : (fun t => W (-t)) =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹ :=
      ((h.decay n).comp_tendsto hneg).congr_right fun t => by simp
    simp only [div_eq_inv_mul]
    exact ((h.decay n).sub hn).const_mul_left _
  · have hmul : ∀ {f : ℝ → ℝ}, Integrable f →
        Integrable fun t => (f t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hf =>
      (hf.ofReal (𝕜 := ℂ)).mul_bdd
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ω * t)).aestronglyMeasurable
        (.of_forall fun t => (by simp [Complex.norm_exp] : ‖Complex.exp (Complex.I * ω * t)‖ ≤ 1))
    have h1 : ∫ t, (W (-t) : ℂ) * Complex.exp (Complex.I * ω * t) = -(Complex.I / ω) := by
      rw [← integral_neg_eq_self]
      have := h.transform (-ω) (by rwa [abs_neg])
      simp only [Complex.ofReal_neg, mul_neg, div_neg] at this
      simpa using this
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_div, sub_mul,
      div_mul_eq_mul_div]
    rw [integral_sub ((hmul h.integrable).div_const 2)
      ((hmul h.integrable.comp_neg).div_const 2), integral_div, integral_div, h1,
      h.transform ω hω]
    ring

/-- Every gap has a filter with all three properties of the source. -/
theorem exists_isGapFilter_odd {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : ℝ → ℝ, IsGapFilter γ W ∧ ∀ t, W (-t) = -W t := by
  obtain ⟨W, hW⟩ := exists_isGapFilter hγ
  exact ⟨_, IsGapFilter.odd_part hW, fun t => by rw [neg_neg]; ring⟩

/-- The source's notion given back: a filter is an odd filter plus an even function with the same
decay that has no transform outside the gap, and every such sum is a filter. -/
theorem isGapFilter_iff_odd_add_even {γ : ℝ} {W : ℝ → ℝ} :
    IsGapFilter γ W ↔ ∃ F g : ℝ → ℝ, IsGapFilter γ F ∧ (∀ t, F (-t) = -F t) ∧
      (∀ t, g (-t) = g t) ∧ Integrable g ∧ (∀ n : ℕ, g =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (g t : ℂ) * Complex.exp (Complex.I * ω * t) = 0) ∧ W = F + g := by
  have hmul : ∀ {f : ℝ → ℝ}, Integrable f → ∀ ω : ℝ,
      Integrable fun t => (f t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hf ω =>
    (hf.ofReal (𝕜 := ℂ)).mul_bdd
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ω * t)).aestronglyMeasurable
      (.of_forall fun t => (by simp [Complex.norm_exp] : ‖Complex.exp (Complex.I * ω * t)‖ ≤ 1))
  constructor
  · intro h
    have hF := IsGapFilter.odd_part h
    refine ⟨_, W - fun t => (W t - W (-t)) / 2, hF, fun t => by rw [neg_neg]; ring,
      fun t => by simp only [Pi.sub_apply, neg_neg]; ring, h.integrable.sub hF.integrable,
      fun n => (h.decay n).sub (hF.decay n), fun ω hω => ?_, by simp⟩
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (hmul h.integrable ω) (hmul hF.integrable ω), h.transform ω hω,
      hF.transform ω hω, sub_self]
  · rintro ⟨F, g, hF, -, -, hg, hgdec, hg0, rfl⟩
    refine ⟨hF.integrable.add hg, fun n => (hF.decay n).add (hgdec n), fun ω hω => ?_⟩
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
    rw [integral_add (hmul hF.integrable ω) (hmul hg ω), hF.transform ω hω, hg0 ω hω, add_zero]

/-- A filter has all moments. -/
theorem IsGapFilter.integrable_moment {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) (k : ℕ) :
    Integrable fun t : ℝ => |t| ^ k * |W t| :=
  FurtherTheory.integrable_pow_mul_of_isBigO h.integrable h.decay k

/-- So its products with the powers of `1 + |t|` are integrable. -/
theorem IsGapFilter.integrable_one_add_moment {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) (k : ℕ) :
    Integrable fun t : ℝ => |W t| * (1 + |t|) ^ k := by
  simp only [add_comm (1 : ℝ), add_pow, one_pow, mul_one, Finset.mul_sum]
  refine integrable_finsetSum _ fun n _ =>
    ((IsGapFilter.integrable_moment h n).mul_const (k.choose n : ℝ)).congr (.of_forall fun t => ?_)
  simp only
  ring

/-- Non-example. An admissible weight of the spectral flow without moments can have a tail function
that is not integrable, so the decay is no consequence of the transform of the weight. -/
theorem exists_isWeight_not_isGapFilter {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧ ¬ Integrable (SpectralFlow.filter w) ∧
      ¬ IsGapFilter γ (SpectralFlow.filter w) :=
  exists_isWeight_not_integrable_filter hγ

/-- The source's notion given back for the whole class. A filter is almost everywhere the function
`W_γ` of a weight `w` of the source all of whose moments are finite. -/
theorem IsGapFilter.exists_weight {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} (h : IsGapFilter γ W) :
    ∃ w : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧ (∀ n : ℕ, Integrable fun t => |t| ^ n * |w t|) ∧
      W =ᵐ[volume] SpectralFlow.filter w :=
  FurtherTheory.exists_isWeight_ae_eq hγ h.integrable h.decay h.transform

/-! ### The filtered evolution -/

/-- Without motion the average is the integral of the filter. -/
theorem filteredEvolution_refl {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) (a : A) :
    filteredEvolution (fun _ => StarAlgEquiv.refl ℂ A) W a = (∫ t, (W t : ℂ)) • a := by
  rw [filteredEvolution]
  exact integral_smul_const _ a

/-- Value. At a gap at most one the raising unit goes to `i` times itself. -/
theorem filteredEvolution_raise {τ : ℝ → (Pair ≃⋆ₐ[ℂ] Pair)}
    (h : IsDynamics (intoAll (d := Two)) (term (diag fun u => (count u : ℂ))) τ) {γ : ℝ}
    (hγ : γ ≤ 1) {W : ℝ → ℝ} (hW : IsGapFilter γ W) :
    filteredEvolution τ W (matrixUnit (conf 1 0) (conf 0 0)) =
      Complex.I • matrixUnit (conf 1 0) (conf 0 0) := by
  simp only [filteredEvolution, phaseEvolution_raise h, smul_smul]
  rw [integral_smul_const]
  have := hW.transform 1 (by simpa using hγ)
  simp only [Complex.ofReal_one, mul_one, div_one] at this
  rw [this]

/-- Link to the inverse of the Liouvillian. On an element of energy `E` outside the gap the average
of the current `i [H, a] = i E a` is `-a`: with this filter the average inverts `-i [H, ·]`. -/
theorem filteredEvolution_current {A : Type} [CStarAlgebra A] {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {a : A}
    {E γ : ℝ} (hγ : 0 < γ) (hE : γ ≤ |E|)
    (hτ : ∀ t : ℝ, τ t a = Complex.exp (Complex.I * E * t) • a) {W : ℝ → ℝ}
    (hW : IsGapFilter γ W) : filteredEvolution τ W ((Complex.I * E) • a) = -a := by
  have hE0 : (E : ℂ) ≠ 0 := by
    norm_cast
    intro h
    rw [h, abs_zero] at hE
    linarith
  simp only [filteredEvolution, map_smul, hτ, smul_smul]
  rw [integral_smul_const]
  have h : (fun t : ℝ => (W t : ℂ) * (Complex.I * E) * Complex.exp (Complex.I * E * t)) =
      fun t : ℝ => (Complex.I * E) * ((W t : ℂ) * Complex.exp (Complex.I * E * t)) :=
    funext fun t => by ring
  simp only [mul_assoc, mul_left_comm (W _ : ℂ)] at h ⊢
  rw [integral_const_mul, integral_const_mul]
  simp only [← mul_assoc]
  rw [mul_assoc _ _ (∫ _, _), hW.transform E hE]
  field_simp
  simp

/-- An element is averaged over the times at which the filter lives: if nothing moves at those
times, it is multiplied by the weight of the filter. -/
theorem filteredEvolution_eq_self {A : Type} [CStarAlgebra A] (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (W : ℝ → ℝ)
    (a : A) (hτ : ∀ t, 0 ≤ t → τ t a = a) (hW : ∀ t, t < 0 → W t = 0)
    (h1 : ∫ t, ((W t : ℝ) : ℂ) = 1) : filteredEvolution τ W a = a := by
  have h : ∀ t, (W t : ℂ) • τ t a = (W t : ℂ) • a := fun t => by
    rcases lt_or_ge t 0 with ht | ht
    · simp [hW t ht]
    · rw [hτ t ht]
  simp only [filteredEvolution, h]
  rw [integral_smul_const, h1, one_smul]

/-- The width is invisible outside the gap: all filters average a current alike there. -/
theorem filteredEvolution_congr {A : Type*} [CStarAlgebra A] {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {a : A}
    {E γ : ℝ} (hE : γ ≤ |E|) (hτ : ∀ t : ℝ, τ t a = Complex.exp (Complex.I * E * t) • a)
    {W W' : ℝ → ℝ} (hW : IsGapFilter γ W) (hW' : IsGapFilter γ W') :
    filteredEvolution τ W a = filteredEvolution τ W' a := by
  simp only [filteredEvolution, hτ, smul_smul]
  rw [integral_smul_const, integral_smul_const, hW.transform E hE, hW'.transform E hE]

/-! ### Currents and responses -/

section Current

open scoped Classical

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {Φ : ∀ X : Finset V, VolumeOp d X} {Q : ∀ j : V, VolumeOp d {j}}

/-- A term outside the region carries no current. -/
theorem boundaryCurrent_eq_zero_of_disjoint {S : Set V} {Z : Finset V}
    (h : ∀ x ∈ Z, x ∉ S) : boundaryCurrent hι Φ Q S Z = 0 := by
  rw [boundaryCurrent, Finset.filter_false_of_mem h, regionCharge_empty]
  simp

/-- A conserving term inside the region carries no current. -/
theorem boundaryCurrent_eq_zero_of_subset {S : Set V} {Z : Finset V} (h : ∀ x ∈ Z, x ∈ S)
    (hc : Commute (regionCharge hι Q Z) (ι Z (Φ Z))) : boundaryCurrent hι Φ Q S Z = 0 := by
  rw [boundaryCurrent, Finset.filter_true_of_mem h, hc.eq, sub_self, smul_zero]

/-- A term that raises the charge of the part of its sites in the region by one has `-i` times
itself as its current. -/
theorem boundaryCurrent_of_raising {S : Set V} {Z : Finset V}
    (h : ∀ i : DecidablePred fun x => x ∈ S,
      regionCharge hι Q (@Finset.filter V _ i Z) * ι Z (Φ Z) -
        ι Z (Φ Z) * regionCharge hι Q (@Finset.filter V _ i Z) = ι Z (Φ Z)) :
    boundaryCurrent hι Φ Q S Z = -(Complex.I • ι Z (Φ Z)) := by
  classical
  rw [boundaryCurrent, ← smul_neg]
  congr 1
  rw [← neg_sub, h]

/-- Exchanging the two sides changes the sign of the response. -/
theorem kuboSummand_swap {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {W : ℝ → ℝ} {ψ : A →ₗ[ℂ] ℂ}
    (hτ : IsDynamics ι Φ τ) (S₁ S₂ : Set V)
    (Z Z' : Finset V) :
    kuboSummand hτ ψ W Q S₁ S₂ (Z, Z') = -kuboSummand hτ ψ W Q S₂ S₁ (Z', Z) := by
  simp only [kuboSummand, map_sub]
  ring

/-- The continuity equation. For finitely many terms the charge of a finite region `S` changes
under the dynamics by the sum of the currents through the boundary of `S`:
`d/dt τ t Q_S = τ t (∑_Z K_Z)`. This fixes the sign of a current by the dynamics. -/
theorem hasDerivAt_regionCharge {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    (U : Finset (Finset V)) (hU : ∀ Z, Z ∉ U → Φ Z = 0) (S : Finset V) (t : ℝ) :
    HasDerivAt (fun s => τ s (regionCharge hτ.isQuasiLocalAlgebra Q S))
      (τ t (∑ Z ∈ U, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (S : Set V) Z)) t := by
  have hι := hτ.isQuasiLocalAlgebra
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨b, hb⟩ : ∃ b, ι S b = regionCharge hι Q S := ⟨_, (regionCharge_eq_apply S).symm⟩
  set H := ∑ Z ∈ U, ι Z (Φ Z) with hHdef
  have hH : ∀ᶠ Λ in atTop, ι Λ (volumeHamiltonian Φ Λ) = H :=
    (eventually_ge_atTop (U.biUnion id)).mono fun Λ hΛ => by
      rw [hι.apply_volumeHamiltonian, hHdef]
      refine (Finset.sum_subset (fun Z hZ => Finset.mem_powerset.2
        ((Finset.subset_biUnion_of_mem id hZ).trans hΛ)) fun Z _ hZ => ?_).symm
      rw [hU Z hZ, map_zero]
  have hform : ∀ r : ℝ, τ r (regionCharge hι Q S) = NormedSpace.exp (r • (Complex.I • H)) *
      regionCharge hι Q S * NormedSpace.exp (r • -(Complex.I • H)) := fun r => by
    rw [← hb]
    refine tendsto_nhds_unique (hτ.tendsto r S b)
      (tendsto_const_nhds.congr' (hH.mono fun Λ hΛ => ?_))
    beta_reduce
    have e : (Complex.I * r) • H = r • (Complex.I • H) := by
      rw [mul_comm, ← smul_smul, Complex.coe_smul]
    rw [hΛ, e, smul_neg]
  have hsum : ∑ Z ∈ U, boundaryCurrent hι Φ Q (S : Set V) Z =
      Complex.I • H * regionCharge hι Q S - regionCharge hι Q S * Complex.I • H := by
    simp only [hHdef, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have hin : ∀ i : DecidablePred fun x => x ∈ (S : Set V),
        @Finset.filter _ _ i Z = S ∩ Z := fun i => by
      ext x
      simp [and_comm]
    have hout : Commute (ι Z (Φ Z)) (regionCharge hι Q (S \ Z)) :=
      Commute.sum_right _ _ _ fun j hj => hι.commute_apply
        (Finset.disjoint_singleton_right.2 (Finset.mem_sdiff.1 hj).2) _ _
    rw [boundaryCurrent, hin, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    conv_rhs => rw [← Finset.sdiff_union_inter S Z,
      regionCharge_union (Finset.disjoint_sdiff_inter S Z),
      mul_add, add_mul, hout.eq, add_sub_add_left_eq_sub]
  -- at the time zero
  have h0 : HasDerivAt (fun r => τ r (regionCharge hι Q S))
      (∑ Z ∈ U, boundaryCurrent hι Φ Q (S : Set V) Z) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) (0 : ℝ)
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) (0 : ℝ)
    have h3 := (h1.mul_const (regionCharge hι Q S)).mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg] at h3
    rw [hsum, sub_eq_add_neg]
    exact h3.congr_of_eventuallyEq (.of_forall hform)
  -- at any time, by the group law
  let L : A →L[ℝ] A := ((τ t).toAlgEquiv.toLinearMap.restrictScalars ℝ).mkContinuous 1 fun x => by
    rw [one_mul]
    show ‖τ t x‖ ≤ ‖x‖
    exact le_of_eq (StarAlgEquiv.norm_map (τ t) x)
  rw [← sub_self t] at h0
  have h4 := L.hasFDerivAt.comp_hasDerivAt t (h0.comp_sub_const t t)
  refine h4.congr_of_eventuallyEq (.of_forall fun s => ?_)
  show τ s _ = τ t (τ (s - t) _)
  rw [← hτ.apply_add, add_sub_cancel]

/-- What leaves a region enters its complement. -/
theorem boundaryCurrent_compl (S : Set V) {Z : Finset V}
    (hc : Commute (regionCharge hι Q Z) (ι Z (Φ Z))) :
    boundaryCurrent hι Φ Q Sᶜ Z = -boundaryCurrent hι Φ Q S Z := by
  have hfil : ∀ (i : DecidablePred fun x => x ∈ Sᶜ) (j : DecidablePred fun x => x ∈ S),
      regionCharge hι Q (@Finset.filter _ _ i Z) =
        regionCharge hι Q Z - regionCharge hι Q (@Finset.filter _ _ j Z) := fun i j => by
    rw [eq_sub_iff_add_eq, ← regionCharge_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff]
      tauto
    · exact Finset.disjoint_left.2 fun x hx hx' =>
        (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
  simp only [boundaryCurrent]
  rw [hfil, mul_sub, sub_mul, hc.eq, sub_sub_sub_cancel_left, ← smul_neg, neg_sub]

/-- The current of a self-adjoint term for self-adjoint charges is self-adjoint. -/
theorem isSelfAdjoint_boundaryCurrent (hQ : ∀ j, IsSelfAdjoint (Q j))
    (hΦ : ∀ X, IsSelfAdjoint (Φ X))
    (S : Set V) (Z : Finset V) : IsSelfAdjoint (boundaryCurrent hι Φ Q S Z) := by
  show star _ = _
  simp only [boundaryCurrent, star_smul, star_sub, star_mul, ((hΦ Z).map (ι Z)).star_eq,
    (isSelfAdjoint_regionCharge hQ _).star_eq, Complex.star_def, Complex.conj_I]
  rw [neg_smul, ← smul_neg, neg_sub]

/-- With self-adjoint charges the response is real. -/
theorem im_kuboSummand {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {W : ℝ → ℝ} {ψ : A →ₗ[ℂ] ℂ}
    (hτ : IsDynamics ι Φ τ) (hψ : IsGroundState ι Φ ψ)
    (hQ : ∀ j, IsSelfAdjoint (Q j)) (S₁ S₂ : Set V) (p : Finset V × Finset V) :
    (kuboSummand hτ ψ W Q S₁ S₂ p).im = 0 := by
  have hK : ∀ (S : Set V) (Z : Finset V), IsSelfAdjoint
      (filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z)) := fun S Z => by
    show star _ = _
    rw [filteredEvolution,
      show star (∫ t, (W t : ℂ) • τ t (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z)) =
        ∫ t, star ((W t : ℂ) • τ t (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z)) from
        ((starL' ℝ : A ≃L[ℝ] A).integral_comp_comm _).symm]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← map_star (τ t), (isSelfAdjoint_boundaryCurrent hQ hτ.isSelfAdjoint S Z).star_eq]
  simp only [kuboSummand]
  set K := filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₁ p.1)
  set L := filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₂ p.2)
  let φ : StrongDual ℂ A :=
    ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hψ.isState.norm_apply_le x
  have h := CStarAlgebra.IsState.map_star (φ := φ) hψ.isState (K * L)
  rw [star_mul, (hK _ _).star_eq, (hK _ _).star_eq] at h
  rw [map_sub, show ψ (L * K) = star (ψ (K * L)) from h]
  simp

end Current

/-- The averages of self-adjoint elements against a real filter are self-adjoint, whether or not
the filter is odd. -/
theorem isSelfAdjoint_filteredEvolution {B : Type*} [CStarAlgebra B] (τ : ℝ → (B ≃⋆ₐ[ℂ] B))
    (W : ℝ → ℝ) {a : B} (ha : IsSelfAdjoint a) : IsSelfAdjoint (filteredEvolution τ W a) := by
  show star _ = _
  simp only [filteredEvolution]
  rw [← starL'_apply ℝ, ← ContinuousLinearEquiv.integral_comp_comm]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [starL'_apply, star_smul, Complex.star_def, Complex.conj_ofReal, ← map_star, ha.star_eq]

/-- An operator with the entries one from `00` to `10` and from `01` to `00`. -/
noncomputable def hop : Pair :=
  matrixUnit (conf 1 0) (conf 0 0) + matrixUnit (conf 0 0) (conf 0 1)

theorem coef_hop (u v : Conf) :
    coef hop u v = (if conf 1 0 = u ∧ conf 0 0 = v then 1 else 0) +
      (if conf 0 0 = u ∧ conf 0 1 = v then 1 else 0) := by
  rw [← coef_matrixUnit, ← coef_matrixUnit]
  exact coef_add _ _ u v

/-- The current through the boundary of one site, entry by entry. -/
theorem coef_boundaryCurrent_hop (j : Bool) (u v : Conf) :
    coef (boundaryCurrent quasiLocalTwo (term hop) number {j} Finset.univ) u v =
      Complex.I * coef hop u v *
        (((v ⟨j, Finset.mem_univ j⟩ : ℕ) : ℂ) - ((u ⟨j, Finset.mem_univ j⟩ : ℕ) : ℂ)) := by
  classical
  have ht : intoAll (d := Two) Finset.univ (term hop Finset.univ) = hop := by
    rw [intoAll_univ]
    simp [term]
    rfl
  have hf : ∀ i : DecidablePred fun x => x ∈ ({j} : Set Bool),
      @Finset.filter Bool _ i Finset.univ = {j} := fun i => by ext x; simp
  rw [boundaryCurrent, ht, hf, regionCharge_singleton, intoAll_number]
  rw [coef_smul, coef_sub, coef_mul_diag, coef_diag_mul]
  ring

/-- Value. The sign of a current: `-i` for the entry that raises the site of the region. -/
theorem boundaryCurrent_hop :
    coef (boundaryCurrent quasiLocalTwo (term hop) number {false} Finset.univ)
      (conf 1 0) (conf 0 0) = -Complex.I := by
  have hd : (conf 0 0 : Conf) ≠ conf 1 0 := fun e => by
    simpa [conf] using congrFun e ⟨false, Finset.mem_univ _⟩
  rw [coef_boundaryCurrent_hop, coef_hop, if_pos ⟨rfl, rfl⟩, if_neg fun e => hd e.1]
  simp [conf]

/-! ### The double series -/

section Series

variable {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- Without terms the series vanishes. -/
theorem series_zero (hτ : IsDynamics ι 0 τ) (W : ℝ → ℝ) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j})
    (c : Fin 2 → ℤ) (ψ : A →ₗ[ℂ] ℂ) : hallConductance.series hτ W Q c ψ = 0 := by
  simp [hallConductance.series, kuboSummand, boundaryCurrent, filteredEvolution]

/-- Terms to the left of the corner do not contribute. -/
theorem series_eq_zero_of_left (hτ : IsDynamics ι Φ τ) (W : ℝ → ℝ)
    (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) {c : Fin 2 → ℤ} (ψ : A →ₗ[ℂ] ℂ)
    (h : ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, x 0 < c 0) : hallConductance.series hτ W Q c ψ = 0 := by
  have hz : ∀ Z, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q {x | c 0 ≤ x 0} Z = 0 := fun Z => by
    by_cases hΦ : Φ Z = 0
    · simp [boundaryCurrent, hΦ]
    · exact boundaryCurrent_eq_zero_of_disjoint fun x hx hx' =>
        (not_le.2 (h Z hΦ x hx)) hx'
  simp [hallConductance.series, kuboSummand, hz, filteredEvolution]

/-- Terms below the corner do not contribute. -/
theorem series_eq_zero_of_below (hτ : IsDynamics ι Φ τ) (W : ℝ → ℝ)
    (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) {c : Fin 2 → ℤ} (ψ : A →ₗ[ℂ] ℂ)
    (h : ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, x 1 < c 1) : hallConductance.series hτ W Q c ψ = 0 := by
  have hz : ∀ Z, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q {x | c 1 ≤ x 1} Z = 0 := fun Z => by
    by_cases hΦ : Φ Z = 0
    · simp [boundaryCurrent, hΦ]
    · exact boundaryCurrent_eq_zero_of_disjoint fun x hx hx' =>
        (not_le.2 (h Z hΦ x hx)) hx'
  simp [hallConductance.series, kuboSummand, hz, filteredEvolution]

/-- The orientation. The half plane `c 0 ≤ x 0` comes first: exchanging the two half planes, or
replacing one by its complement, changes the sign. -/
theorem series_orientation (hτ : IsDynamics ι Φ τ) (W : ℝ → ℝ)
    (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j})
    (hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z))) (c : Fin 2 → ℤ)
    (ψ : A →ₗ[ℂ] ℂ) :
    ∑' p, kuboSummand hτ ψ W Q {x | c 1 ≤ x 1} {x | c 0 ≤ x 0} p =
        -hallConductance.series hτ W Q c ψ ∧
      ∑' p, kuboSummand hτ ψ W Q {x | c 0 ≤ x 0}ᶜ {x | c 1 ≤ x 1} p =
        -hallConductance.series hτ W Q c ψ := by
  rw [hallConductance.series, ← tsum_neg]
  refine ⟨?_, tsum_congr fun p => ?_⟩
  · rw [← (Equiv.prodComm _ _).tsum_eq]
    exact tsum_congr fun p => by simp [kuboSummand, ← mul_neg]
  simp only [kuboSummand, boundaryCurrent_compl _ (hQ p.1), filteredEvolution, map_neg, smul_neg,
    integral_neg, neg_mul, mul_neg, map_sub]
  ring

end Series

/-- For a degenerate ground state of commuting projections filters of equal weight, such as two
odd ones, give the same series. -/
theorem series_congr_of_integral_eq {A : Type} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {P : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} (hP : ∀ Z, IsStarProjection (P Z))
    (hc : ∀ X Y, Commute (ι X (P X)) (ι Y (P Y)))
    (hrange : ∀ X : Finset (Fin 2 → ℤ), ∃ N, ∀ Y : Finset (Fin 2 → ℤ),
      ¬ Disjoint Y X → ¬ Y ⊆ N → P Y = 0)
    {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ γ' : ℝ} {W W' : ℝ → ℝ}
    (hτ : IsDynamics ι P τ) (hτ' : IsDynamics ι P τ') (hψ : HasBulkGap ι P ψ γ)
    (hψ' : HasBulkGap ι P ψ γ') (hW : IsTailFilter γ W) (hW' : IsTailFilter γ' W')
    (hw : ∫ t, W t = ∫ t, W' t) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) (c : Fin 2 → ℤ) :
    hallConductance.series hτ W Q c ψ = hallConductance.series hτ' W' Q c ψ :=
  tsum_congr fun p => FurtherTheory.kuboSummand_eq_of_hasBulkGap hτ.isQuasiLocalAlgebra hP hc hrange
    hτ hτ' hψ hψ' ((isGapFilter_iff_isTailFilter hψ.pos).2 hW)
    ((isGapFilter_iff_isTailFilter hψ'.pos).2 hW') hw Q _ _ p

open scoped Classical in
/-- The Kubo formula in finitely many terms. The series converges, and it is the formula of their
energy `H` and of the charges `Q₁`, `Q₂` of their sites in the two half planes:
`i ψ ([J (i [H, Q₁]), J (i [H, Q₂])])`, the current `i [H, Q]` being the derivative at angle zero of
the energy twisted by `exp (i φ Q)`. -/
theorem series_eq_of_finite {A : Type} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {W : ℝ → ℝ}
    (hτ : IsDynamics ι Φ τ) (hW : Integrable W) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j})
    (c : Fin 2 → ℤ) (ψ : A →ₗ[ℂ] ℂ) (U : Finset (Finset (Fin 2 → ℤ)))
    (hU : ∀ Z, Z ∉ U → Φ Z = 0) :
    let H := ∑ Z ∈ U, ι Z (Φ Z)
    let q := fun k : Fin 2 =>
      regionCharge hτ.isQuasiLocalAlgebra Q ((U.biUnion id).filter fun x => c k ≤ x k)
    let J := fun k : Fin 2 => filteredEvolution τ W (Complex.I • (H * q k - q k * H))
    Summable (kuboSummand hτ ψ W Q {x | c 0 ≤ x 0} {x | c 1 ≤ x 1}) ∧
      hallConductance.series hτ W Q c ψ = Complex.I * ψ (J 0 * J 1 - J 1 * J 0) := by
  intro H q J
  have hι := hτ.isQuasiLocalAlgebra
  have hint : ∀ x, Integrable fun t => (W t : ℂ) • τ t x := fun x =>
    ((hW.ofReal (𝕜 := ℂ)).smul_bdd ‖x‖ (hτ.continuous x).aestronglyMeasurable
      (.of_forall fun t => le_of_eq (StarAlgEquiv.norm_map _ _))).congr (.of_forall fun _ => rfl)
  have hK : ∀ k : Fin 2, ∑ Z ∈ U, boundaryCurrent hι Φ Q {x | c k ≤ x k} Z =
      Complex.I • (H * q k - q k * H) := fun k => by
    simp only [H, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    set Y := (U.biUnion id).filter fun x => c k ≤ x k with hY
    have hin : ∀ i : DecidablePred fun x => x ∈ {x : Fin 2 → ℤ | c k ≤ x k},
        @Finset.filter _ _ i Z = Y ∩ Z := fun i => by
      ext x
      simp only [hY, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion, id,
        Set.mem_ofPred_eq]
      symm
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨Z, hZ, h.1⟩, h.2⟩, h.1⟩⟩
    have hout : Commute (ι Z (Φ Z)) (regionCharge hι Q (Y \ Z)) :=
      Commute.sum_right _ _ _ fun j hj => hι.commute_apply
        (Finset.disjoint_singleton_right.2 (Finset.mem_sdiff.1 hj).2) _ _
    rw [show q k = regionCharge hι Q Y from rfl, boundaryCurrent, hin,
      ← Finset.sdiff_union_inter Y Z, regionCharge_union (Finset.disjoint_sdiff_inter Y Z),
      mul_add, add_mul, hout.eq, add_sub_add_left_eq_sub, Finset.sdiff_union_inter]
  have hJ : ∀ k : Fin 2, J k =
      ∑ Z ∈ U, filteredEvolution τ W (boundaryCurrent hι Φ Q {x | c k ≤ x k} Z) := fun k => by
    simp only [J, filteredEvolution, ← hK, map_sum, Finset.smul_sum]
    exact integral_finsetSum _ fun Z _ => hint _
  have hzero : ∀ p, p ∉ U ×ˢ U →
      kuboSummand hτ ψ W Q {x | c 0 ≤ x 0} {x | c 1 ≤ x 1} p = 0 := fun p hp => by
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h | h <;> simp [kuboSummand, boundaryCurrent, filteredEvolution, hU _ h]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [hallConductance.series, tsum_eq_sum hzero, Finset.sum_product, hJ, hJ]
  simp only [kuboSummand]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (γ := Finset (Fin 2 → ℤ))
    (f := fun Z Z' => filteredEvolution τ W (boundaryCurrent hι Φ Q {x | c 1 ≤ x 1} Z) * _)]
  simp only [map_sub, map_sum, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]

/-- Only the energy counts. Two divisions of one energy into finitely many terms have series with
the same sum. -/
theorem series_congr_of_sum_eq {A : Type} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ Φ' : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {W : ℝ → ℝ}
    (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ' τ) (hW : Integrable W)
    (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) (c : Fin 2 → ℤ) (ψ : A →ₗ[ℂ] ℂ)
    {U : Finset (Finset (Fin 2 → ℤ))} (hU : ∀ Z, Z ∉ U → Φ Z = 0 ∧ Φ' Z = 0)
    (hsum : ∑ Z ∈ U, ι Z (Φ Z) = ∑ Z ∈ U, ι Z (Φ' Z)) :
    hallConductance.series hτ W Q c ψ = hallConductance.series hτ' W Q c ψ := by
  rw [(series_eq_of_finite hτ hW Q c ψ U fun Z hZ => (hU Z hZ).1).2,
    (series_eq_of_finite hτ' hW Q c ψ U fun Z hZ => (hU Z hZ).2).2, hsum]

open scoped Classical in
/-- The flux formula in finitely many terms. Let `Ω` represent the state and be a ground vector of
the energy `H` of the terms, let `q k` be the charge of their sites in the half plane `c k ≤ x k`
and `Ψ k θ` ground vectors of `exp (-i θ q k) H exp (i θ q k)` through `Ω`. Then the series has the
sum `2 Im ⟨∂₂ Ψ, (1 - P) ∂₁ Ψ⟩` at zero, `P` the projection onto the ground vectors of `H`. -/
theorem series_eq_flux_formula {A : Type} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    {W : ℝ → ℝ} (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ) (hW : IsTailFilter γ W)
    (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) (hQsa : ∀ j, IsSelfAdjoint (Q j))
    {c : Fin 2 → ℤ} {U : Finset (Finset (Fin 2 → ℤ))} (hU : ∀ Z, Z ∉ U → Φ Z = 0) {H : A}
    (hH : H = ∑ Z ∈ U, ι Z (Φ Z)) {q : Fin 2 → A}
    (hq : ∀ k, q k =
      regionCharge hτ.isQuasiLocalAlgebra Q ((U.biUnion id).filter fun x => c k ≤ x k))
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : A →⋆ₐ[ℂ] (F →L[ℂ] F)) {Ω : F} (hΩ : ∀ a, ψ a = inner ℂ Ω (π a Ω)) {e : ℝ}
    (he : π H Ω = (e : ℂ) • Ω) {Ψ : Fin 2 → ℝ → F} {Ψ' : Fin 2 → F} (hΨ0 : ∀ k, Ψ k 0 = Ω)
    (hΨ' : ∀ k, HasDerivAt (Ψ k) (Ψ' k) 0)
    (hΨ : ∀ k (θ : ℝ), π (NormedSpace.exp (-(θ • Complex.I • q k)) * H *
      NormedSpace.exp (θ • Complex.I • q k)) (Ψ k θ) = (e : ℂ) • Ψ k θ)
    (P : Submodule ℂ F) [P.HasOrthogonalProjection]
    (hP : ∀ v, v ∈ P ↔ π H v = (e : ℂ) • v) :
    hallConductance.series hτ W Q c ψ =
      ((2 * (inner ℂ (Ψ' 1) (Ψ' 0 - P.starProjection (Ψ' 0))).im : ℝ) : ℂ) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hι := hτ.isQuasiLocalAlgebra
  have hUY : ∀ Z ∈ U, Z ⊆ U.biUnion id := fun Z hZ => Finset.subset_biUnion_of_mem id hZ
  have hqY : ∀ k, ∃ b, ι (U.biUnion id) b = q k := fun k => by
    rw [hq, regionCharge_eq_apply]
    exact ⟨_, hι.apply_includeOp (Finset.filter_subset _ _) _⟩
  choose b hb using hqY
  set K : Fin 2 → A := fun k => filteredEvolution τ W (Complex.I • (H * q k - q k * H)) with hK
  have hKΩ : ∀ k, (π H - (e : ℂ) • 1) (π (K k) Ω + π (q k) Ω) = 0 ∧
      ∀ v, (π H - (e : ℂ) • 1) v = 0 → inner ℂ v (π (K k) Ω) = 0 := fun k => by
    simpa only [hK, hb] using FurtherTheory.averagedCurrent_apply hU hτ hψ
      ((isGapFilter_iff_isTailFilter hψ.pos).2 hW) π hΩ hH he hUY (b k)
  -- the derivative of the eigenvalue equation
  have hker : ∀ k, Ψ' k - Complex.I • π (K k) Ω ∈ P := fun k => by
    let L : A →L[ℂ] (F →L[ℂ] F) := π.toLinearMap.mkContinuous 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π x
    let L' : A →L[ℝ] (F →L[ℝ] F) :=
      (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).comp (L.restrictScalars ℝ)
    have h1 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • Complex.I • q k))
        (Complex.I • q k) 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • q k) 0
    have h2 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(θ • Complex.I • q k)))
        (-(Complex.I • q k)) 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • q k)) 0
    have h3 := (h2.mul_const H).mul h1
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one] at h3
    have h4 := (L'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).clm_apply (hΨ' k)
    have h5 := h4.unique (((hΨ' k).const_smul (e : ℂ)).congr_of_eventuallyEq
      (.of_forall fun θ => hΨ k θ))
    simp only [Function.comp_apply, Pi.mul_apply, zero_smul, neg_zero, NormedSpace.exp_zero,
      one_mul, mul_one, hΨ0] at h5
    have h6 : π (-(Complex.I • q k) * H + H * Complex.I • q k) Ω + π H (Ψ' k) = (e : ℂ) • Ψ' k := h5
    rw [hP, ← sub_eq_zero]
    calc π H (Ψ' k - Complex.I • π (K k) Ω) - (e : ℂ) • (Ψ' k - Complex.I • π (K k) Ω)
        = (π H (Ψ' k) - (e : ℂ) • Ψ' k) + Complex.I • (π H (π (q k) Ω) - (e : ℂ) • π (q k) Ω) -
            Complex.I • (π H - (e : ℂ) • 1) (π (K k) Ω + π (q k) Ω) := by
          simp only [map_sub, map_smul, map_add, sub_apply, smul_apply, one_apply_eq_self]
          module
      _ = 0 := by
          rw [(hKΩ k).1, smul_zero, sub_zero, ← h6]
          simp only [map_add, map_neg, map_mul, map_smul, add_apply, neg_apply,
            mul_apply_eq_comp, smul_apply, he]
          module
  have hort : ∀ k, ∀ v ∈ P, inner ℂ v (π (K k) Ω) = 0 := fun k v hv => (hKΩ k).2 v (by
    simp only [sub_apply, smul_apply, one_apply_eq_self, (hP v).1 hv, sub_self])
  have hproj : P.starProjection (Ψ' 0) = Ψ' 0 - Complex.I • π (K 0) Ω :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hker 0) fun v hv => by
      rw [sub_sub_cancel, inner_eq_zero_symm, inner_smul_right, hort 0 v hv, mul_zero])
  -- the averages are self-adjoint
  have hKsa : ∀ k, star (K k) = K k := fun k => by
    have hqsa : star (q k) = q k := by rw [hq]; exact (isSelfAdjoint_regionCharge hQsa _).star_eq
    have hHsa : star H = H := by
      rw [hH, star_sum]
      exact Finset.sum_congr rfl fun Z _ => ((hτ.isSelfAdjoint Z).map (ι Z)).star_eq
    simp only [hK, filteredEvolution]
    rw [← starL'_apply ℝ, ← ContinuousLinearEquiv.integral_comp_comm]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [starL'_apply, star_smul, Complex.star_def, Complex.conj_ofReal, ← map_star, star_sub,
      star_mul, hqsa, hHsa, Complex.conj_I]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hprod : ∀ i j, ψ (K i * K j) = inner ℂ (π (K i) Ω) (π (K j) Ω) := fun i j => by
    rw [hΩ, map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hKsa]
  have hsum : hallConductance.series hτ W Q c ψ = Complex.I * ψ (K 0 * K 1 - K 1 * K 0) := by
    simpa only [hK, hq, hH] using (series_eq_of_finite hτ
      ((FurtherTheory.isTailFilter_iff hψ.pos).1 hW).1 Q c ψ U hU).2
  rw [hsum, hproj, sub_sub_cancel, map_sub]
  simp only [hprod]
  have h01 : inner ℂ (Ψ' 1) (Complex.I • π (K 0) Ω) =
      inner ℂ (π (K 1) Ω) (π (K 0) Ω) := by
    rw [show Ψ' 1 = (Ψ' 1 - Complex.I • π (K 1) Ω) + Complex.I • π (K 1) Ω by abel,
      inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right, hort 0 _ (hker 1),
      Complex.conj_I]
    linear_combination -(inner ℂ (π (K 1) Ω) (π (K 0) Ω)) * Complex.I_mul_I
  rw [h01, ← inner_conj_symm (π (K 0) Ω)]
  generalize inner ℂ (π (K 1) Ω) (π (K 0) Ω) = z
  apply Complex.ext <;> simp [two_mul]


/-! ### The Hall conductance -/

section Hall

variable {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X}

/-- The terms of finite range lie on sets whose points differ in each coordinate by a bounded
number. -/
theorem exists_natAbs_sub_le (hR : BddAbove
    ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0})) :
    ∃ R : ℕ, ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R := by
  obtain ⟨D, hD⟩ := hR
  refine ⟨⌈D⌉₊, fun X hX x hx y hy i => ?_⟩
  have h : dist (x i) (y i) ≤ ⌈D⌉₊ := (dist_le_pi_dist x y i).trans
    ((Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy).trans
      ((hD (Set.mem_image_of_mem _ hX)).trans (Nat.le_ceil D)))
  rw [Int.dist_eq', Int.abs_eq_natAbs] at h
  exact_mod_cast h

variable {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ γ' : ℝ} {W W' : ℝ → ℝ}
  {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}}

/-- The link of the two gaps. For bounded terms of finite range with a dynamics the only ground
state is gapped with the gap `γ` exactly when it has the bulk gap `γ`. -/
theorem isGappedGroundState_iff_hasBulkGap (hτ : IsDynamics ι Φ τ)
    (hu : ∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ → φ = ψ)
    (hM : BddAbove (Set.range fun Z => ‖Φ Z‖)) (hR : BddAbove
      ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0})) :
    IsGappedGroundState ι Φ ψ γ ↔ HasBulkGap ι Φ ψ γ := by
  refine ⟨fun h => h.hasBulkGap, fun h => ?_⟩
  obtain ⟨R, hR⟩ := exists_natAbs_sub_le hR
  obtain ⟨M, hM⟩ := hM
  exact FurtherTheory.isGappedGroundState_of_unique
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) 0
    (Set.forall_mem_range.1 hM) hτ h hu

/-- A simple eigenvalue. For bounded terms of finite range with a dynamics the bulk gap of the only
ground state of a sector bounds the energy above it by the variance. -/
theorem mul_variance_le (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (hu : IsOnlyInSector ι Φ ψ) (hM : BddAbove (Set.range fun Z => ‖Φ Z‖)) (hR : BddAbove
      ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0}))
    (X : Finset (Fin 2 → ℤ)) (a : VolumeOp d X) (b : A)
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b)) :
    γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re := by
  obtain ⟨R, hR⟩ := exists_natAbs_sub_le hR
  obtain ⟨M, hM⟩ := hM
  exact FurtherTheory.mul_variance_le
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) 0
    (Set.forall_mem_range.1 hM) hτ hψ hu X a b hb

/-- A simple eigenvalue, given back. For bounded terms of finite range let `U t = exp (i t H)` be
the group of the dynamics in a representation of the ground state `ψ`, with a bulk gap. No other
ground state lies in the sector of `ψ` exactly when the eigenvalue `0` of `H` is simple: only the
multiples of the cyclic vector `Ω` are fixed. -/
theorem isOnlyInSector_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {U : ℝ → H →L[ℂ] H}
    (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (hM : BddAbove (Set.range fun Z => ‖Φ Z‖)) (hR : BddAbove
      ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0}))
    (hπ : π.IsGNSTriple ψ Ω) (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) :
    IsOnlyInSector ι Φ ψ ↔ ∀ v, (∀ t, U t v = v) → ∃ c : ℂ, v = c • Ω := by
  obtain ⟨R, hR⟩ := exists_natAbs_sub_le hR
  obtain ⟨M, hM⟩ := hM
  exact FurtherTheory.isOnlyInSector_iff_fixed
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) 0
    (Set.forall_mem_range.1 hM) hτ hψ hπ hU hcov

variable (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ τ') (hψ : HasBulkGap ι Φ ψ γ)
  (hψ' : HasBulkGap ι Φ ψ γ') (h : hallConductance.Regime ι Φ ψ γ W)
  (h' : hallConductance.Regime ι Φ ψ γ' W') (hQ : BddAbove (Set.range fun j => ‖Q j‖))
  (hc : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
include hQ

/-- Any two cuts. For bounded charges the Kubo series of two regions that differ from the half
planes `0 ≤ x 0` and `0 ≤ x 1` in strips along their boundary lines converges absolutely to the Hall
conductance at every corner. -/
theorem hasSum_kuboSummand_cuts {w : ℕ} {S : Fin 2 → Set (Fin 2 → ℤ)}
    (hS : ∀ k x, w < (x k).natAbs → (x ∈ S k ↔ 0 ≤ x k)) (c : Fin 2 → ℤ) :
    HasSum (kuboSummand hτ ψ W Q (S 0) (S 1)) (hallConductance hτ hψ h Q hc c) := by
  have hv := mul_variance_le hτ hψ h.1 h.2.1 h.2.2.1
  obtain ⟨-, hM, hR, hW⟩ := h
  obtain ⟨R, hR⟩ := exists_natAbs_sub_le hR
  obtain ⟨M, hM⟩ := hM
  obtain ⟨q, hq⟩ := hQ
  rw [mem_upperBounds, Set.forall_mem_range] at hM hq
  have h := (isGapFilter_iff_isTailFilter hψ.pos).2 hW
  have hcut : ∀ k, FurtherTheory.IsCut (max w (max (c 0).natAbs (c 1).natAbs)) k (S k) :=
    fun k x hx => hS k x ((le_max_left _ _).trans_lt hx)
  have h0 := FurtherTheory.isCut_halfPlane ((le_max_left _ _).trans
    (le_max_right w (max (c 0).natAbs (c 1).natAbs))) 0
  have h1 := FurtherTheory.isCut_halfPlane ((le_max_right _ _).trans
    (le_max_right w (max (c 0).natAbs (c 1).natAbs))) 1
  unfold hallConductance hallConductance.series
  rw [FurtherTheory.tsum_kuboSummand_eq_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hv h hc
    zero_ne_one h0 (hcut 0) h1 (hcut 1)]
  exact (FurtherTheory.summable_kuboSummand_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hv h hc
    zero_ne_one (hcut 0) (hcut 1)).hasSum

/-- The source's case. Where the Hamiltonian has the simple eigenvalue `0` and a gap above it, every
filter at the gap gives a Hall conductance: for bounded charges the double series converges
absolutely to it. -/
theorem exists_hallConductance_of_simple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {U : ℝ → H →L[ℂ] H}
    (hM : BddAbove (Set.range fun Z => ‖Φ Z‖)) (hR : BddAbove
      ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0}))
    (hπ : π.IsGNSTriple ψ Ω) (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    (hfix : ∀ v, (∀ t, U t v = v) → ∃ c : ℂ, v = c • Ω) (hW : IsGapFilter γ W) :
    ∃ h : hallConductance.Regime ι Φ ψ γ W,
      HasSum (kuboSummand hτ ψ W Q {x | 0 ≤ x 0} {x | 0 ≤ x 1}) (hallConductance hτ hψ h Q hc 0) :=
  ⟨⟨(isOnlyInSector_iff hτ hψ hM hR hπ hU hcov).2 hfix, hM, hR,
      (isGapFilter_iff_isTailFilter hψ.pos).1 hW⟩,
    hasSum_kuboSummand_cuts hτ hψ _ hQ hc (S := fun k => {x | 0 ≤ x k}) (w := 0)
      (fun _ _ _ => Iff.rfl) 0⟩

/-- No choice enters. For bounded charges the value is that of `Φ`, `ψ` and `Q` alone: two dynamics,
two gaps, functions of the time averages at them and two corners of the half planes give the same
Hall conductance. -/
theorem hallConductance_congr (c c' : Fin 2 → ℤ) :
    hallConductance hτ hψ h Q hc c = hallConductance hτ' hψ' h' Q hc c' := by
  have hS : ∀ (k : Fin 2) (x : Fin 2 → ℤ), 0 < (x k).natAbs → (x ∈ {x | 0 ≤ x k} ↔ 0 ≤ x k) :=
    fun _ _ _ => Iff.rfl
  rw [← (hasSum_kuboSummand_cuts hτ hψ h hQ hc hS c).tsum_eq,
    ← (hasSum_kuboSummand_cuts hτ' hψ' h' hQ hc hS c').tsum_eq]
  have hv := fun {γ} (hψ : HasBulkGap ι Φ ψ γ) => mul_variance_le hτ hψ h.1 h.2.1 h.2.2.1
  obtain ⟨-, hM, hR, hW⟩ := h
  obtain ⟨R, hR⟩ := exists_natAbs_sub_le hR
  obtain ⟨M, hM⟩ := hM
  exact tsum_congr fun p => FurtherTheory.kuboSummand_eq_of_gap
    (LatticeDynamics.supGeometry (Fin 2)) 0 R (Set.forall_mem_range.1 hM)
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) hψ.isGroundState
    hψ.pos (hv hψ) (hv hψ') ((isGapFilter_iff_isTailFilter hψ.pos).2 hW)
    ((isGapFilter_iff_isTailFilter hψ'.pos).2 h'.2.2.2) hτ hτ' Q _ _ p

/-- The Hall conductance of bounded self-adjoint charges is real. -/
theorem im_hallConductance (hsa : ∀ j, IsSelfAdjoint (Q j)) (c : Fin 2 → ℤ) :
    (hallConductance hτ hψ h Q hc c).im = 0 := by
  have h := hasSum_kuboSummand_cuts hτ hψ h hQ hc (S := fun k => {x | 0 ≤ x k}) (w := 0)
    (fun _ _ _ => Iff.rfl) c
  rw [← h.tsum_eq, Complex.im_tsum h.summable]
  simp only [im_kuboSummand hτ hψ.isGroundState hsa, tsum_zero]

/-- A cut. Where no term crosses some vertical line, for example for finitely many terms, bounded
charges have no Hall conductance at any corner. -/
theorem hallConductance_eq_zero_of_line {a : ℤ}
    (ha : ∀ Z, Φ Z ≠ 0 → (∀ x ∈ Z, x 0 < a) ∨ ∀ x ∈ Z, a ≤ x 0) (c : Fin 2 → ℤ) :
    hallConductance hτ hψ h Q hc c = 0 := by
  have hz : ∀ Z, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q {x | a ≤ x 0} Z = 0 := fun Z => by
    by_cases h0 : Φ Z = 0
    · simp [boundaryCurrent, h0]
    rcases ha Z h0 with h | h
    · exact boundaryCurrent_eq_zero_of_disjoint fun x hx hx' => (not_le.2 (h x hx)) hx'
    · exact boundaryCurrent_eq_zero_of_subset h (hc Z)
  rw [hallConductance_congr hτ hτ hψ hψ h h hQ hc c ![a, 0]]
  simp [hallConductance, hallConductance.series, kuboSummand, hz, filteredEvolution]

/-- Time reversal. Terms, bounded self-adjoint charges and a state that some conjugate-linear
homomorphism of the algebra fixes have no Hall conductance. -/
theorem hallConductance_eq_zero_of_timeReversal (hsa : ∀ j, IsSelfAdjoint (Q j)) {Θ : A →+* A}
    (hΘ : FurtherTheory.IsTimeReversal ι Φ Q Θ) (hΘψ : ∀ a, ψ (Θ a) = star (ψ a))
    (c : Fin 2 → ℤ) : hallConductance hτ hψ h Q hc c = 0 := by
  have hWg := (isGapFilter_iff_isTailFilter hψ.pos).2 h.2.2.2
  have hr := (isGapFilter_iff_isTailFilter hψ.pos).1 (FurtherTheory.isGapFilter_neg_comp_neg hWg)
  have h1 : hallConductance hτ hψ ⟨h.1, h.2.1, h.2.2.1, hr⟩ Q hc c =
      -star (hallConductance hτ hψ h Q hc c) := by
    unfold hallConductance hallConductance.series
    rw [tsum_star, ← tsum_neg]
    exact tsum_congr fun p =>
      hΘ.kuboSummand_eq hτ hΘψ hWg.integrable _ _ p
  rw [hallConductance_congr hτ hτ hψ hψ _ h hQ hc c c] at h1
  have h2 := congrArg Complex.re h1
  refine Complex.ext ?_ (im_hallConductance hτ hψ h hQ hc hsa c)
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2
  rw [Complex.zero_re]
  linarith

/-- The only ground state is fixed by every time reversal of the terms, so it has no Hall
conductance. -/
theorem hallConductance_eq_zero_of_unique (hsa : ∀ j, IsSelfAdjoint (Q j)) {Θ : A →+* A}
    (hΘ : FurtherTheory.IsTimeReversal ι Φ Q Θ)
    (hu : ∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ → φ = ψ) (c : Fin 2 → ℤ) :
    hallConductance hτ hψ h Q hc c = 0 :=
  hallConductance_eq_zero_of_timeReversal hτ hψ h hQ hc hsa hΘ (hΘ.apply_gappedGroundState
    ((isGappedGroundState_iff_hasBulkGap hτ hu h.2.1 h.2.2.1).2 hψ)) c

end Hall

/-! ### Values of the response and of the Hall conductance -/

section Value

open TwoSiteResponse

/-- The excitation numbers as on-site charges. -/
noncomputable def qubitNumber {V : Type} [DecidableEq V] (j : V) : VolumeOp (Qubits V) {j} :=
  siteHom j numberMatrix

/-- They are self-adjoint. -/
theorem isSelfAdjoint_qubitNumber {V : Type} [DecidableEq V] (j : V) :
    IsSelfAdjoint (qubitNumber j) := by
  refine IsSelfAdjoint.map ?_ (siteHom j)
  ext i k
  fin_cases i <;> fin_cases k <;> simp [numberMatrix]

/-- Value. Two qubits with the projection on their uniform superposition as the only term, in a
functional, such as the ground state, with the value `i/4` at `responseOperator`: the pair of the
term with itself has the response `-1/4` at regions that contain the first, respectively the second
site alone. -/
theorem kuboSummand_pairTerm {V : Type} [DecidableEq V] {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (Qubits V) X →⋆ₐ[ℂ] A} {r u : V} (hru : r ≠ u)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ} {W : ℝ → ℝ}
    (hτ : IsDynamics ι (pairTerm r u) τ) (hW : IsGapFilter γ W) (hγ : γ ≤ 1)
    (hv : ψ (responseOperator ι r u) = Complex.I / 4)
    {S₁ S₂ : Set V} (h₁ : r ∈ S₁ ∧ u ∉ S₁) (h₂ : u ∈ S₂ ∧ r ∉ S₂) :
    kuboSummand hτ ψ W qubitNumber S₁ S₂ ({r, u}, {r, u}) = -1 / 4 := by
  classical
  have hf : ∀ {S : Set V} {j k : V}, j ∈ S → k ∉ S → ({r, u} : Finset V) = {j, k} →
      ∀ i : DecidablePred fun x => x ∈ S, @Finset.filter V _ i {r, u} = {j} := by
    intro S j k hj hk e i
    rw [e, Finset.filter_insert, if_pos hj, Finset.filter_singleton, if_neg hk]
    rfl
  have := response_eq hτ.isQuasiLocalAlgebra hru hτ.tendsto hv hW.integrable fun ω hω =>
    hW.transform ω (hγ.trans hω)
  simp only [kuboSummand, filteredEvolution, boundaryCurrent, regionCharge,
    hf h₁.1 h₁.2 rfl, hf h₂.1 h₂.2 (Finset.pair_comm r u), Finset.sum_singleton]
  exact this

section ThreeSites

open FurtherTheory (SingleTerm.interaction ThreeSites.uniform ThreeSites.IsSuperposition)

/-- Value. The projection on the uniform superposition of one excitation over three sites, times an
energy, is the only term. In a superposition with amplitudes `f` orthogonal to it the pair of the
term with itself has, for two regions that contain one site each, `j` and `k`, the response `-2/3`
times the imaginary part of `conj (f j) * f k`, whatever the energy. -/
theorem kuboSummand_threeSites {V : Type} [DecidableEq V] {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {Z : Finset V} (h3 : Z.card = 3) {E : ℝ}
    (hE : 0 < E) {f : V → ℂ} (hf : ∑ s ∈ Z, f s = 0) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ}
    {W : ℝ → ℝ} (hτ : IsDynamics ι (SingleTerm.interaction Z ((E : ℂ) • ThreeSites.uniform Z)) τ)
    (hψ : IsState ψ) (hv : ThreeSites.IsSuperposition ι Z f ψ) (hW : IsTailFilter E W)
    {S₁ S₂ : Set V} {j k : V} (h₁ : ∀ x, x ∈ Z ∧ x ∈ S₁ ↔ x = j)
    (h₂ : ∀ x, x ∈ Z ∧ x ∈ S₂ ↔ x = k) :
    kuboSummand hτ ψ W qubitNumber S₁ S₂ (Z, Z) =
      ((-(2 / 3) * (star (f j) * f k).im : ℝ) : ℂ) := by
  obtain ⟨hWi, -, htr⟩ := (FurtherTheory.isTailFilter_iff hE).1 hW
  have hS : ∀ {S : Set V} {j : V}, (∀ x, x ∈ Z ∧ x ∈ S ↔ x = j) →
      ∀ i : DecidablePred fun x => x ∈ S, @Finset.filter _ _ i Z = {j} := fun h i => by
    ext x
    rw [Finset.mem_filter, h, Finset.mem_singleton]
  simp only [kuboSummand, boundaryCurrent, hS h₁, hS h₂, regionCharge, Finset.sum_singleton,
    FurtherTheory.SingleTerm.interaction_self]
  exact hv.response_eq hτ.isQuasiLocalAlgebra h3 hψ hf hE hτ.tendsto hWi htr
    (K := fun i => filteredEvolution τ W (Complex.I • (ι Z ((E : ℂ) • ThreeSites.uniform Z) *
      ι {i} (qubitNumber i) - ι {i} (qubitNumber i) * ι Z ((E : ℂ) • ThreeSites.uniform Z))))
    (fun i => rfl) ((h₁ j).2 rfl).1 ((h₂ k).2 rfl).1

/-- Value. Three sites right of the corner and below it, left and above, and left and below: the
series of that state at the corner has the sum `-2/3` times the imaginary part of
`conj (f r) * f u`, for the right site `r` and the upper one `u`. -/
theorem series_threeSites {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {r u o c : Fin 2 → ℤ}
    (hr : c 0 ≤ r 0 ∧ r 1 < c 1) (hu : u 0 < c 0 ∧ c 1 ≤ u 1) (ho : o 0 < c 0 ∧ o 1 < c 1)
    {E : ℝ} (hE : 0 < E) {f : (Fin 2 → ℤ) → ℂ} (hf : f r + f u + f o = 0)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {W : ℝ → ℝ}
    (hτ : IsDynamics ι (SingleTerm.interaction {r, u, o} ((E : ℂ) • ThreeSites.uniform {r, u, o}))
      τ)
    (hψ : IsState ψ) (hv : ThreeSites.IsSuperposition ι {r, u, o} f ψ) (hW : IsTailFilter E W) :
    hallConductance.series hτ W qubitNumber c ψ =
      ((-(2 / 3) * (star (f r) * f u).im : ℝ) : ℂ) := by
  have hne : r ≠ u ∧ r ≠ o ∧ u ≠ o :=
    ⟨fun h => not_le.2 hu.1 (h ▸ hr.1), fun h => not_le.2 ho.1 (h ▸ hr.1),
      fun h => not_le.2 ho.2 (h ▸ hu.2)⟩
  rw [hallConductance.series, tsum_eq_single ({r, u, o}, {r, u, o})]
  · refine kuboSummand_threeSites ?_ hE ?_ hτ hψ hv hW (fun x => ?_) fun x => ?_
    · rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]), Finset.card_pair hne.2.2]
    · rw [Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2, ← add_assoc, hf]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩ <;> first | rfl | omega
      · rintro rfl
        simp [hr.1, hu.2]
  · rintro ⟨X, Y⟩ h
    have h0 : X ≠ {r, u, o} ∨ Y ≠ {r, u, o} := by
      by_contra! h'
      exact h (Prod.ext h'.1 h'.2)
    rcases h0 with h | h <;>
      simp [kuboSummand, boundaryCurrent, filteredEvolution,
        FurtherTheory.SingleTerm.interaction_of_ne h]

/-- The sites right of a corner and below it, left and above, and left and below. -/
def triangle (c : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  {![c 0, c 1 - 1], ![c 0 - 1, c 1], ![c 0 - 1, c 1 - 1]}

/-- The amplitudes `1/2`, `i/2` and `(-1-i)/2` at these sites. -/
noncomputable def amplitude (c s : Fin 2 → ℤ) : ℂ :=
  if s = ![c 0, c 1 - 1] then 1 / 2 else if s = ![c 0 - 1, c 1] then Complex.I / 2 else
    (-1 - Complex.I) / 2

/-- A sum over the triangle. -/
theorem sum_triangle (c : Fin 2 → ℤ) {B : Type*} [AddCommMonoid B] (g : (Fin 2 → ℤ) → B) :
    ∑ s ∈ triangle c, g s =
      g ![c 0, c 1 - 1] + (g ![c 0 - 1, c 1] + g ![c 0 - 1, c 1 - 1]) := by
  have h : ∀ x y z w : ℤ, x ≠ z ∨ y ≠ w → (![x, y] : Fin 2 → ℤ) ≠ ![z, w] := fun x y z w h h' =>
    h.elim (fun h => h (congrFun h' 0)) fun h => h (congrFun h' 1)
  rw [triangle, Finset.sum_insert, Finset.sum_pair (h _ _ _ _ (.inr (by omega)))]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h _ _ _ _ (.inl (by omega)), h _ _ _ _ (.inl (by omega))⟩

/-- The triangle has three sites. -/
theorem card_triangle (c : Fin 2 → ℤ) : (triangle c).card = 3 := by
  rw [Finset.card_eq_sum_ones, sum_triangle]
  rfl

/-- The amplitudes at its sites. -/
theorem amplitude_triangle (c : Fin 2 → ℤ) : amplitude c ![c 0, c 1 - 1] = 1 / 2 ∧
    amplitude c ![c 0 - 1, c 1] = Complex.I / 2 ∧
      amplitude c ![c 0 - 1, c 1 - 1] = (-1 - Complex.I) / 2 := by
  have h : ∀ x y z w : ℤ, x ≠ z ∨ y ≠ w → (![x, y] : Fin 2 → ℤ) ≠ ![z, w] := fun x y z w h h' =>
    h.elim (fun h => h (congrFun h' 0)) fun h => h (congrFun h' 1)
  refine ⟨if_pos rfl, ?_, ?_⟩
  · rw [amplitude, if_neg (h _ _ _ _ (.inl (by omega))), if_pos rfl]
  · rw [amplitude, if_neg (h _ _ _ _ (.inl (by omega))), if_neg (h _ _ _ _ (.inr (by omega)))]

/-- They are orthogonal to the uniform superposition. -/
theorem sum_amplitude (c : Fin 2 → ℤ) : ∑ s ∈ triangle c, amplitude c s = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := amplitude_triangle c
  rw [sum_triangle, h₁, h₂, h₃]
  ring

/-- They are those of a unit vector. -/
theorem sum_star_amplitude_mul (c : Fin 2 → ℤ) :
    ∑ s ∈ triangle c, star (amplitude c s) * amplitude c s = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := amplitude_triangle c
  rw [sum_triangle, h₁, h₂, h₃]
  apply Complex.ext <;> norm_num

/-- Example at every corner and energy. The projection on the triangle has a dynamics, and the
superposition with the given amplitudes is a ground state with its energy as bulk gap, whose series
has the sum `-1/6`. -/
theorem exists_triangle (c : Fin 2 → ℤ) {E : ℝ} (hE : 0 < E) : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (τ : ℝ → (A ≃⋆ₐ[ℂ] A))
    (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ)
    (hτ : IsDynamics ι
      (SingleTerm.interaction (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c))) τ),
      HasBulkGap ι
        (SingleTerm.interaction (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c))) ψ E ∧
      IsTailFilter E W ∧
      (∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra qubitNumber Z) (ι Z
        (SingleTerm.interaction (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c)) Z))) ∧
      ThreeSites.IsSuperposition ι (triangle c) (amplitude c) ψ ∧
      hallConductance.series hτ W qubitNumber c ψ = -1 / 6 := by
  obtain ⟨A, _, ι, τ, ψ, hι, hv, hgr, hadd, hcont, htend, hgap, hcons⟩ :=
    FurtherTheory.ThreeSites.exists_model (card_triangle c) hE (sum_amplitude c)
      (sum_star_amplitude_mul c)
  obtain ⟨W, hW⟩ := FurtherTheory.exists_isTailFilter hE
  have hτ : IsDynamics ι _ τ := ⟨hι, hgr.isSelfAdjoint, hadd, hcont, htend⟩
  have hψ : HasBulkGap ι _ ψ E := ⟨hgr, hE, fun X a b hb => (hgap X a b hb).ge⟩
  refine ⟨A, _, ι, τ, ψ, W, hτ, hψ, hW, hcons, hv, ?_⟩
  refine (series_threeSites (r := ![c 0, c 1 - 1]) (u := ![c 0 - 1, c 1])
    (o := ![c 0 - 1, c 1 - 1]) (by simp) (by simp) (by simp) hE (f := amplitude c)
    (by rw [add_assoc, ← sum_triangle, sum_amplitude]) hτ hgr.isState hv hW).trans ?_
  rw [(amplitude_triangle c).1, (amplitude_triangle c).2.1]
  apply Complex.ext <;> norm_num

/-- A degenerate ground state has no Hall conductance, even with a bulk gap and one conserving term:
its series has the sums `-1/6` and `0` at two corners. The state has the bulk gap `E` and no larger
one, and it is neither the only ground state in its sector nor a gapped ground state for any gap. -/
theorem exists_series_ne (c : Fin 2 → ℤ) {E : ℝ} (hE : 0 < E) :
    ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X)
    (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ) (hτ : IsDynamics ι Φ τ),
      HasBulkGap ι Φ ψ E ∧ IsTailFilter E W ∧ {Z | Φ Z ≠ 0}.Finite ∧
      (∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra qubitNumber Z) (ι Z (Φ Z))) ∧
      hallConductance.series hτ W qubitNumber c ψ = -1 / 6 ∧
      hallConductance.series hτ W qubitNumber (c + 1) ψ = 0 ∧
      (∀ γ, E < γ → ¬ HasBulkGap ι Φ ψ γ) ∧ ¬ IsOnlyInSector ι Φ ψ ∧
      ∀ γ, ¬ IsGappedGroundState ι Φ ψ γ := by
  obtain ⟨A, _, ι, τ, ψ, W, hτ, hψ, hW, hQ, hv, hval⟩ := exists_triangle c hE
  have hι := hτ.isQuasiLocalAlgebra
  have hP := FurtherTheory.ThreeSites.isStarProjection_uniform (card_triangle c)
  have hs := hψ.isGroundState.isState
  have h0 := hv.apply_uniform (sum_amplitude c)
  have hlim := fun (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X) =>
    FurtherTheory.SingleTerm.tendsto_commutator hι (Z := triangle c)
      (P := (E : ℂ) • ThreeSites.uniform (triangle c)) X a
  have hb : ∀ x : A, ι (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c)) * x -
      x * ι (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c)) =
        (E : ℂ) • (ι (triangle c) (ThreeSites.uniform (triangle c)) * x -
          x * ι (triangle c) (ThreeSites.uniform (triangle c))) := fun x => by
    rw [map_smul (ι (triangle c)), smul_mul_assoc, mul_smul_comm, smul_sub]
  have hΦ : ∀ Z, SingleTerm.interaction (triangle c) ((E : ℂ) • ThreeSites.uniform (triangle c)) Z ≠
      0 → Z = triangle c := fun Z hZ =>
    by_contra fun h => hZ (FurtherTheory.SingleTerm.interaction_of_ne h)
  have hf : {Z | SingleTerm.interaction (triangle c)
      ((E : ℂ) • ThreeSites.uniform (triangle c)) Z ≠ 0}.Finite :=
    (Set.finite_singleton (triangle c)).subset hΦ
  have hu : ¬ IsOnlyInSector ι (SingleTerm.interaction (triangle c)
      ((E : ℂ) • ThreeSites.uniform (triangle c))) ψ := fun h => by
    obtain ⟨a, ha0, ha1, ha2⟩ := hv.exists_annihilation (sum_star_amplitude_mul c)
    have h1 := mul_variance_le hτ hψ h ⟨‖(E : ℂ) • ThreeSites.uniform (triangle c)‖,
      Set.forall_mem_range.2 fun Z => ?_⟩ (hf.image _).bddAbove _ _ _ (hlim _ a)
    · rw [hb, mul_smul_comm, map_smul, FurtherTheory.SingleTerm.apply_star_mul_commutator hP hs h0,
        mul_assoc, ← map_mul, ha2, ha0, ha1] at h1
      simp at h1
      linarith
    · rcases eq_or_ne Z (triangle c) with rfl | h
      · rw [FurtherTheory.SingleTerm.interaction_self]
      · rw [FurtherTheory.SingleTerm.interaction_of_ne h, norm_zero]
        exact norm_nonneg _
  refine ⟨A, _, ι, _, τ, ψ, W, hτ, hψ, hW, hf, hQ, hval,
    series_eq_zero_of_left hτ W _ ψ fun Z hZ x hx => ?_, fun γ hγ h => ?_, hu,
    fun γ h => hu fun φ hφ _ => h.unique φ hφ⟩
  · rw [hΦ Z hZ, triangle, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · have hr : (![c 0, c 1 - 1] : Fin 2 → ℤ) ∈ triangle c := Finset.mem_insert_self _ _
    have h1 := h.mul_re_le _ _ _ (hlim _ (qubitNumber ![c 0, c 1 - 1]))
    have h2 := hv.apply_number_mul_number hι hr hr
    rw [hb, star_smul, mul_smul_comm, smul_mul_smul_comm, map_smul, map_smul,
      FurtherTheory.SingleTerm.apply_star_mul_commutator hP hs h0,
      FurtherTheory.SingleTerm.apply_star_commutator_mul hP hs h0,
      ((isSelfAdjoint_qubitNumber _).map (ι _)).star_eq,
      show ψ (ι _ (qubitNumber _) * _ * ι _ (qubitNumber _)) = _ from h2,
      (amplitude_triangle c).1] at h1
    norm_num at h1
    nlinarith

/-- A degenerate ground state is outside the regime of the Hall conductance, though it has a bulk
gap, a single term and a function of the time averages at the gap. -/
theorem exists_not_regime (c : Fin 2 → ℤ) {E : ℝ} (hE : 0 < E) :
    ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X)
    (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ),
      IsDynamics ι Φ τ ∧ HasBulkGap ι Φ ψ E ∧ IsTailFilter E W ∧ {Z | Φ Z ≠ 0}.Finite ∧
      ¬ hallConductance.Regime ι Φ ψ E W := by
  obtain ⟨A, _, ι, Φ, τ, ψ, W, hτ, hψ, hW, hf, -, -, -, -, hu, -⟩ := exists_series_ne c hE
  exact ⟨A, _, ι, Φ, τ, ψ, W, hτ, hψ, hW, hf, fun h => hu h.1⟩

/-- Example of the flux formula. The superposition on the triangle has a representation and ground
vectors twisted along each axis for which `2 Im ⟨∂₂ Ψ, (1 - P) ∂₁ Ψ⟩` is the sum `-1/6` of its
series. -/
theorem exists_flux_formula_value (c : Fin 2 → ℤ) : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X) (U : Finset (Finset (Fin 2 → ℤ)))
    (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ) (hτ : IsDynamics ι Φ τ)
    (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
    (π : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (Ω : F) (Ψ : Fin 2 → ℝ → F) (Ψ' : Fin 2 → F) (P : Submodule ℂ F)
    (_ : P.HasOrthogonalProjection),
      HasBulkGap ι Φ ψ 1 ∧ IsTailFilter 1 W ∧ (∀ Z, Z ∉ U → Φ Z = 0) ∧
      (∀ a, ψ a = inner ℂ Ω (π a Ω)) ∧
      (∀ v, v ∈ P ↔ π (∑ Z ∈ U, ι Z (Φ Z)) v = 0) ∧ Ω ∈ P ∧
      (∀ k, Ψ k 0 = Ω ∧ HasDerivAt (Ψ k) (Ψ' k) 0 ∧ ∀ θ : ℝ,
        let q := regionCharge hτ.isQuasiLocalAlgebra qubitNumber
          ((U.biUnion id).filter fun x => c k ≤ x k)
        π (NormedSpace.exp (-(θ • Complex.I • q)) * (∑ Z ∈ U, ι Z (Φ Z)) *
          NormedSpace.exp (θ • Complex.I • q)) (Ψ k θ) = 0) ∧
      hallConductance.series hτ W qubitNumber c ψ = -1 / 6 ∧
      2 * (inner ℂ (Ψ' 1) (Ψ' 0 - P.starProjection (Ψ' 0))).im = -1 / 6 := by
  classical
  obtain ⟨A, _, ι, τ, ψ, W, hτ, hψ, hW, -, hv, hval⟩ := exists_triangle c one_pos
  have hP := FurtherTheory.ThreeSites.isStarProjection_uniform (card_triangle c)
  obtain ⟨F, _, _, _, π, Ω, -, hΩ⟩ := hψ.isGroundState.isState.exists_gns
  set Φ := SingleTerm.interaction (triangle c) (((1 : ℝ) : ℂ) • ThreeSites.uniform (triangle c))
    with hΦ
  set H := ∑ Y ∈ ({triangle c} : Finset _), ι Y (Φ Y) with hH
  have hHP : H = ι _ (ThreeSites.uniform (triangle c)) := by
    rw [hH, Finset.sum_singleton, hΦ, FurtherTheory.SingleTerm.interaction_self, Complex.ofReal_one,
      one_smul]
  have hHΩ : π H Ω = 0 := by
    rw [hHP, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      ← mul_apply_eq_comp, ← map_mul, ((hP.map (ι _)).isSelfAdjoint).star_eq,
      (hP.map (ι _)).isIdempotentElem.eq, inner_re_symm, ← hΩ, hv.apply_uniform (sum_amplitude c),
      map_zero]
  let P := LinearMap.ker (π H : F →ₗ[ℂ] F)
  have : CompleteSpace P := (π H).isClosed_ker.completeSpace_coe
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let L : A →L[ℂ] F := (LinearMap.mkContinuous
    ((ContinuousLinearMap.apply ℂ F Ω : (F →L[ℂ] F) →ₗ[ℂ] F) ∘ₗ π.toLinearMap) ‖Ω‖ fun x => by
      rw [mul_comm]
      exact ((π x).le_opNorm Ω).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π x) (norm_nonneg _)))
  let q : Fin 2 → A := fun k => regionCharge hτ.isQuasiLocalAlgebra qubitNumber
    ((({triangle c} : Finset _).biUnion id).filter fun x => c k ≤ x k)
  have hd : ∀ k, HasDerivAt (fun θ : ℝ => L (NormedSpace.exp (-(θ • Complex.I • q k))))
      (L (-(Complex.I • q k))) 0 := fun k =>
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • q k)) 0)
  have hL : ∀ x, L x = π x Ω := fun x => rfl
  have hΨ : ∀ k (θ : ℝ), π (NormedSpace.exp (-(θ • Complex.I • q k)) * H *
      NormedSpace.exp (θ • Complex.I • q k)) (L (NormedSpace.exp (-(θ • Complex.I • q k)))) = 0 :=
    fun k θ => by
      rw [hL, ← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_assoc,
        ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero, mul_one, map_mul, mul_apply_eq_comp, hHΩ, map_zero]
  have hU : ∀ Y, Y ∉ ({triangle c} : Finset (Finset (Fin 2 → ℤ))) → Φ Y = 0 := fun Y hY =>
    FurtherTheory.SingleTerm.interaction_of_ne (Finset.notMem_singleton.1 hY)
  refine ⟨A, _, ι, Φ, {triangle c}, τ, ψ, W, hτ, F, _, _, _, π, Ω, _, _, P, inferInstance, hψ, hW,
    hU, hΩ, fun v => LinearMap.mem_ker, LinearMap.mem_ker.2 hHΩ,
    fun k => ⟨by simp [hL], hd k, hΨ k⟩, hval, ?_⟩
  have h := series_eq_flux_formula hτ hψ hW qubitNumber isSelfAdjoint_qubitNumber hU hH
    (q := q) (fun _ => rfl) π hΩ (e := 0) (by simpa using hHΩ) (fun k => by simp [hL]) hd
    (fun k θ => by simpa using hΨ k θ) P (fun v => by simp [P])
  rw [hval] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re] at h'
  rw [← h']
  norm_num

end ThreeSites

/-- The unit field at a site of the plane is its excitation number. -/
theorem field_eq_qubitNumber (p : Fin 2 → ℤ) : PlanarModel.field {p} = qubitNumber p := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [PlanarModel.field_singleton, PlanarModel.opMatrix_site]
  simp only [opMatrix, qubitNumber, siteHom, StarAlgHom.comp_apply, StarAlgHom.coe_coe,
    StarAlgHom.coe_mk', StarAlgEquiv.symm_apply_apply]
  rfl

/-- Diagonal operators of a volume and of a part of it commute. -/
theorem commute_includeOp_diagonalOp {V : Type*} [DecidableEq V] {n : ℕ} {X Z : Finset V}
    (h : X ⊆ Z) (E : (∀ _ : X, Fin n) → ℝ) (F : (∀ _ : Z, Fin n) → ℝ) :
    Commute (includeOp h (diagonalOp X E)) (diagonalOp Z F) := by
  have e : includeOp h (diagonalOp X E) = diagonalOp Z fun u => E fun i => u ⟨i, h i.2⟩ := by
    refine opMatrix_injective (Matrix.ext fun u v => ?_)
    rw [opMatrix_includeOp, opMatrix_diagonalOp, opMatrix_diagonalOp]
    by_cases huv : u = v
    · simp [huv]
    · rw [Matrix.diagonal_apply_ne _ huv]
      refine ite_eq_right_iff.2 fun hoff => Matrix.diagonal_apply_ne _ fun hon => huv ?_
      funext i
      by_cases hi : (i : V) ∈ X
      · exact congrFun hon ⟨i, hi⟩
      · exact hoff i hi
  rw [e]
  exact (Matrix.commute_diagonal _ _).map Matrix.toEuclideanCLM

/-- Example of the source's kind. The unit field on the plane has a dynamics, a unique gapped
ground state and a function of the time averages at its gap, and no Hall conductance. -/
theorem exists_hallConductance_gapped : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ)
    (hτ : IsDynamics ι PlanarModel.field τ) (hψ : IsGappedGroundState ι PlanarModel.field ψ 1)
    (h : hallConductance.Regime ι PlanarModel.field ψ 1 W)
    (hc : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra qubitNumber Z)
      (ι Z (PlanarModel.field Z))), (∀ j : Fin 2 → ℤ, IsSelfAdjoint (qubitNumber j)) ∧
      BddAbove (Set.range fun j : Fin 2 → ℤ => ‖qubitNumber j‖) ∧
      ∀ c, hallConductance hτ hψ.hasBulkGap h qubitNumber hc c = 0 := by
  classical
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := Fin 2 → ℤ) (fun _ => 2) fun _ => one_le_two
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨W, hW⟩ := FurtherTheory.exists_isTailFilter one_pos
  obtain ⟨τ, hτ⟩ := exists_isDynamics_plane (Φ := PlanarModel.field) (R := 0) (M := 1) hι
    (fun Z => isSelfAdjoint_diagonalOp Z _)
    (fun Z hZ x hx y hy i => by
      have h1 : Z.card = 1 := Classical.byContradiction fun h => hZ (PlanarModel.field_eq_zero h)
      simp [Finset.card_le_one.1 h1.le x hx y hy])
    fun Z => (PlanarModel.norm_field Z).1
  have hg : IsGappedGroundState ι PlanarModel.field ω 1 :=
    (PlanarModel.field_groundState hι hω one_pos fun _ => le_rfl).1
  refine ⟨A, _, ι, τ, ω, W, hτ, hg, ⟨fun φ hφ _ => hg.unique φ hφ,
      ⟨1, Set.forall_mem_range.2 fun Z => (PlanarModel.norm_field Z).1⟩,
      ⟨0, Set.forall_mem_image.2 fun Z hZ => ?_⟩, hW⟩, fun Z => ?_, isSelfAdjoint_qubitNumber,
    ⟨1, Set.forall_mem_range.2 fun j => ?_⟩, fun c => ?_⟩
  · have h1 : Z.card = 1 := Classical.byContradiction fun h => hZ (PlanarModel.field_eq_zero h)
    exact (Metric.diam_subsingleton fun x hx y hy => Finset.card_le_one.1 h1.le x hx y hy).le
  · rcases em (Z.card = 1) with h | h
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
      rw [regionCharge_singleton, field_eq_qubitNumber]
    · rw [PlanarModel.field_eq_zero h, map_zero]
      exact Commute.zero_right _
  · rw [← field_eq_qubitNumber]
    exact (PlanarModel.norm_field _).1
  have hz : ∀ Z, boundaryCurrent hτ.isQuasiLocalAlgebra PlanarModel.field qubitNumber
      {x | c 0 ≤ x 0} Z = 0 := fun Z => by
    rcases em (Z.card = 1) with h | h
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
      by_cases hp : p ∈ ({x | c 0 ≤ x 0} : Set (Fin 2 → ℤ))
      · refine boundaryCurrent_eq_zero_of_subset
          (fun x hx => Finset.mem_singleton.1 hx ▸ hp) ?_
        rw [regionCharge_singleton, field_eq_qubitNumber]
      · exact boundaryCurrent_eq_zero_of_disjoint fun x hx => Finset.mem_singleton.1 hx ▸ hp
    · simp [boundaryCurrent, PlanarModel.field_eq_zero h]
  simp [hallConductance, hallConductance.series, kuboSummand, hz, filteredEvolution]

/-- Example. The vacuum of the Ising interaction is the only ground state in its sector. -/
theorem isOnlyInSector_ising {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ψ : A →ₗ[ℂ] ℂ} (hψ : IsVacuum ι ψ) :
    IsOnlyInSector ι PlanarModel.ising ψ :=
  PlanarModel.isOnlyInSector_ising hι hψ

/-- Example. The Ising interaction on the plane has the ground states with all spins zero and with
all spins one. The first, the only one in its sector, has a Hall conductance, which is zero. -/
theorem exists_hallConductance_ising : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ φ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ)
    (hτ : IsDynamics ι PlanarModel.ising τ) (hψ : HasBulkGap ι PlanarModel.ising ψ 1)
    (h : hallConductance.Regime ι PlanarModel.ising ψ 1 W)
    (hc : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra qubitNumber Z)
      (ι Z (PlanarModel.ising Z))), IsGroundState ι PlanarModel.ising φ ∧ φ ≠ ψ ∧
      ∀ c, hallConductance hτ hψ h qubitNumber hc c = 0 := by
  classical
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := Fin 2 → ℤ) (fun _ => 2) fun _ => one_le_two
  obtain ⟨ψ, φ, hne, hv, -, hφ⟩ := PlanarModel.ising_two_groundStates hι
  obtain ⟨hψ, hgap⟩ := PlanarModel.ising_vacuum hι hv
  obtain ⟨W, hW⟩ := FurtherTheory.exists_isTailFilter one_pos
  have hrange : ∀ Z, PlanarModel.ising Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, (x i - y i).natAbs ≤ 1 :=
    fun Z hZ x hx y hy i => by
      obtain ⟨p, rfl⟩ := PlanarModel.exists_bond hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases i <;> simp
  have hnorm : ∀ Z, ‖PlanarModel.ising Z‖ ≤ 1 := fun Z =>
    IsStarProjection.norm_le _ ⟨by
      rw [IsIdempotentElem, PlanarModel.ising, diagonalOp, ← map_mul, Matrix.diagonal_mul_diagonal]
      congr 2
      funext u
      rw [PlanarModel.bondEnergy]
      split_ifs <;> simp, isSelfAdjoint_diagonalOp Z _⟩
  obtain ⟨τ, hτ⟩ := exists_isDynamics_plane hι (fun Z => isSelfAdjoint_diagonalOp Z _) hrange hnorm
  have hq : ∀ {X Z : Finset (Fin 2 → ℤ)}, X ⊆ Z → Commute
      (regionCharge hτ.isQuasiLocalAlgebra qubitNumber X) (ι Z (PlanarModel.ising Z)) :=
    fun {X Z} hX => Commute.sum_left _ _ _ fun j hj => by
      rw [← hι.apply_includeOp (Finset.singleton_subset_iff.2 (hX hj)), ← field_eq_qubitNumber]
      exact (commute_includeOp_diagonalOp _ _ _).map (ι Z)
  have hz : ∀ S Z, boundaryCurrent hτ.isQuasiLocalAlgebra PlanarModel.ising qubitNumber S Z = 0 :=
    fun S Z => by rw [boundaryCurrent, (hq (Finset.filter_subset _ Z)).eq, sub_self, smul_zero]
  refine ⟨A, _, ι, τ, ψ, φ, W, hτ, hψ.hasBulkGap one_pos hgap,
    ⟨isOnlyInSector_ising hι hv, ⟨1, Set.forall_mem_range.2 hnorm⟩,
      ⟨1, Set.forall_mem_image.2 fun Z hZ => ?_⟩, hW⟩,
    fun Z => hq subset_rfl, hφ, hne.symm, fun c => ?_⟩
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy =>
      (dist_pi_le_iff zero_le_one).2 fun i => ?_
    rw [Int.dist_eq', Int.abs_eq_natAbs]
    exact_mod_cast hrange Z hZ x hx y hy i
  · simp [hallConductance, hallConductance.series, kuboSummand, hz, filteredEvolution]

end Value

/-! ### The action of `U(1)` -/

section Action

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {Q : ∀ j : V, VolumeOp d {j}} {ρ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- The charges have at most one action. -/
theorem IsChargeAction.unique {ρ' : ℝ → (A ≃⋆ₐ[ℂ] A)} (h : IsChargeAction hι Q ρ)
    (h' : IsChargeAction hι Q ρ') (φ : ℝ) (a : A) : ρ φ a = ρ' φ a := by
  refine congrFun (Continuous.ext_on hι.dense (StarAlgEquiv.isometry (ρ φ)).continuous
    (StarAlgEquiv.isometry (ρ' φ)).continuous ?_) a
  intro x hx
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  rw [h.apply_local, h'.apply_local]

/-- The action is continuous on every element. -/
theorem IsChargeAction.continuous (h : IsChargeAction hι Q ρ) (a : A) :
    Continuous fun φ => ρ φ a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨b, hb, hab⟩ := hι.dense.exists_dist_lt a hε
  obtain ⟨X, c, rfl⟩ := Set.mem_iUnion.1 hb
  refine ⟨fun φ => ρ φ (ι X c), ?_, fun φ =>
    hεu (by rw [(StarAlgEquiv.isometry (ρ φ)).dist_eq]; exact hab)⟩
  simp only [h.apply_local]
  exact ((NormedSpace.exp_continuous.comp (by fun_prop)).mul continuous_const).mul
    (NormedSpace.exp_continuous.comp (by fun_prop))

/-- It is a representation of the circle on every volume: the time `2 π` is the identity, not only
up to a scalar. -/
theorem IsChargeAction.exp_two_pi (h : IsChargeAction hι Q ρ) (X : Finset V) :
    NormedSpace.exp ((Complex.I * (2 * Real.pi : ℝ)) • regionCharge hι Q X) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction X using Finset.induction_on with
  | empty => simp [regionCharge]
  | @insert i s hi ih =>
    rw [regionCharge, Finset.sum_insert hi, smul_add, NormedSpace.exp_add_of_commute,
      CommutingProjector.exp_two_pi_eq_one ((h.isSelfAdjoint i).map (ι {i}))
        (fun z hz => h.spectrum_int i z (AlgHom.spectrum_apply_subset (ι {i}) (Q i) hz)), one_mul]
    · exact ih
    · refine ((Commute.sum_right _ _ _ fun j hj => ?_).smul_left _).smul_right _
      exact hι.commute_apply (Finset.disjoint_singleton.2 fun e : i = j => hi (e ▸ hj)) _ _

/-- The sign of the action: an element that raises the charge of its volume by `E` turns with the
phase `exp (i φ E)`. -/
theorem IsChargeAction.apply_eigen (h : IsChargeAction hι Q ρ) {X : Finset V} {a : VolumeOp d X}
    {E : ℂ} (ha : regionCharge hι Q X * ι X a - ι X a * regionCharge hι Q X = E • ι X a) (φ : ℝ) :
    ρ φ (ι X a) = Complex.exp (Complex.I * φ * E) • ι X a := by
  rw [h.apply_local]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  generalize regionCharge hι Q X = H at ha ⊢
  generalize ι X a = B at ha ⊢
  generalize Complex.I * (φ : ℂ) = c
  have hs : SemiconjBy B (-(c • H) + algebraMap ℂ A (-(c * E))) (-(c • H)) := by
    have hHB : H * B = E • B + B * H := eq_add_of_sub_eq ha
    simp only [SemiconjBy, mul_add, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hHB,
      Algebra.algebraMap_eq_smul_one, mul_one]
    module
  have hx := hs.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, mul_smul_comm] at hx
  rw [← hx, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul, hx]

/-- A term that conserves the charge is fixed by the action. -/
theorem IsChargeAction.apply_conserved (h : IsChargeAction hι Q ρ) {Z : Finset V}
    {a : VolumeOp d Z} (hc : Commute (regionCharge hι Q Z) (ι Z a)) (φ : ℝ) :
    ρ φ (ι Z a) = ι Z a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [h.apply_local, ((hc.smul_left _).exp_left).eq, mul_assoc, ← NormedSpace.exp_add_of_commute
    (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero, mul_one]

end Action

/-- Example of the source's kind. The excitation numbers of the qubits of the plane act by
`U(1)`. -/
theorem exists_isChargeAction : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (ρ : ℝ → (A ≃⋆ₐ[ℂ] A)),
    IsChargeAction hι qubitNumber ρ := by
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := Fin 2 → ℤ) (fun _ => 2) fun _ => one_le_two
  have hP : ∀ j : Fin 2 → ℤ, IsStarProjection (qubitNumber j) := fun j => by
    refine IsStarProjection.map ⟨?_, ?_⟩ (TwoSiteResponse.siteHom j)
    · ext i k
      fin_cases i <;> fin_cases k <;>
        simp [TwoSiteResponse.numberMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i k
      fin_cases i <;> fin_cases k <;> simp [TwoSiteResponse.numberMatrix]
  exact ⟨A, _, ι, hι, FurtherTheory.exists_chargeAction hι (fun j => (hP j).isSelfAdjoint)
    fun j z hz => by
      rcases (hP j).isIdempotentElem.spectrum_subset ℂ hz with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩

/-- Value. The sign of the action: raising one site turns with the phase `exp (i φ)`. -/
theorem IsChargeAction.apply_raise {ρ : ℝ → (Pair ≃⋆ₐ[ℂ] Pair)}
    (h : IsChargeAction quasiLocalTwo number ρ) (φ : ℝ) :
    ρ φ (matrixUnit (conf 1 0) (conf 0 0)) =
      Complex.exp (Complex.I * φ) • matrixUnit (conf 1 0) (conf 0 0) := by
  have h1 := h.apply_local φ Finset.univ (matrixUnit (conf 1 0) (conf 0 0))
  rw [intoAll_univ, regionCharge_number_univ, exp_smul_diag,
    show -((Complex.I * (φ : ℂ)) • diag fun x : Conf => (count x : ℂ)) =
      (-(Complex.I * (φ : ℂ))) • diag fun x : Conf => (count x : ℂ) from (neg_smul _ _).symm,
    exp_smul_diag] at h1
  rw [h1]
  refine coef_ext fun u v => ?_
  rw [coef_mul_diag, coef_diag_mul, coef_smul, coef_matrixUnit]
  split_ifs with huv
  · obtain ⟨rfl, rfl⟩ := huv
    simp [count, conf]
  · simp

/-- Non-example. The trivial group is no action of the excitation numbers. -/
theorem not_isChargeAction_refl :
    ¬ IsChargeAction quasiLocalTwo number fun _ => StarAlgEquiv.refl ℂ Pair := by
  intro h
  have h1 := congrArg (fun a => coef a (conf 1 0) (conf 0 0))
    (IsChargeAction.apply_raise h Real.pi)
  rw [mul_comm Complex.I] at h1
  simp [coef_smul, coef_matrixUnit, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- Non-example. Half-integer charges turn a raising unit by `-1` over the time `2 π`, so they have
no action of `U(1)`. -/
theorem not_isChargeAction_half (ρ : ℝ → (Pair ≃⋆ₐ[ℂ] Pair)) :
    ¬ IsChargeAction quasiLocalTwo (fun j => (2 : ℂ)⁻¹ • number j) ρ := by
  intro h
  have hq : regionCharge quasiLocalTwo (fun j => (2 : ℂ)⁻¹ • number j) Finset.univ =
      (2 : ℂ)⁻¹ • diag fun x => (count x : ℂ) := by
    rw [← regionCharge_number_univ, regionCharge, regionCharge, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h0 := h.apply_local 0 Finset.univ (matrixUnit (conf 1 0) (conf 0 0))
  have h1 := h.apply_local (0 + 2 * Real.pi) Finset.univ (matrixUnit (conf 1 0) (conf 0 0))
  rw [h.periodic, intoAll_univ, hq, ← neg_smul, smul_smul, smul_smul, exp_smul_diag,
    exp_smul_diag] at h1
  rw [intoAll_univ, hq, ← neg_smul, smul_smul, smul_smul, exp_smul_diag, exp_smul_diag] at h0
  rw [h0] at h1
  have h2 := congrArg (fun a => coef a (conf 1 0) (conf 0 0)) h1
  simp only [coef_mul_diag, coef_diag_mul, coef_matrixUnit, and_self, if_true, mul_one,
    Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero] at h2
  rw [show Complex.I * ((0 + 2 * Real.pi : ℝ) : ℂ) * (2 : ℂ)⁻¹ * (count (conf 1 0) : ℂ) =
    Real.pi * Complex.I by simp [count, conf]; ring, Complex.exp_pi_mul_I] at h2
  simp [count, conf] at h2
  norm_num at h2

end Quantum.Lattice.KuboHallSanity
