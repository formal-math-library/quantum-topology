import Canon.Quantum.Lattice.SymmetricEquivalence
import Canon.Lemmas.Quantum.Lattice.ChainFlow
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.SymmetricPath
import Canon.Lemmas.Quantum.Lattice.ProductState
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for symmetric paths, time-one flows and equivalences of chain states

* Paths: the zero path, a symmetric one-site term, every bounded continuous path of finite range
  (for instance a field at all sites) and terms decaying exponentially in their diameter are
  symmetric paths; a term that is not self-adjoint, a discontinuous term, a term moved by the
  symmetry and a pair term of range without bound are not.
* Flows: the zero path gives the identity; the field `(π/4) σᶻ` at site `0` gives the automorphism
  sending `σˣ` to `σʸ` there, for the sign convention of the source; flows of symmetric paths
  commute with the symmetry; terms that are not self-adjoint have none.
* Sign: the flow of `-Φ` is the one of `U' = -i H U`, and gives the same equivalence.
* Equivalence: every functional is equivalent to itself, the state polarised along `x` at a site
  to one that is not; states only to states, invariant ones only to invariant ones.
* Asymptotically inner automorphisms: the identity and the rotation about the symmetry axis taking
  `σˣ` to `σʸ` are; they commute with the symmetry, and a rotation that does not is none.
-/

namespace Quantum.Lattice.SymmetricEquivalenceSanity

open Filter Topology Set
open scoped ComplexOrder

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The operator of a volume that is `M` at every site of it. -/
noncomputable def everySite (X : Finset ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    VolumeOp (fun _ => 2) X :=
  productOp fun _ => M

/-- The matrix `σᶻ`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1 - Matrix.single 1 1 1

/-- The matrix `σᶻ` is unitary. -/
theorem sigmaZ_mem : sigmaZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The symmetry: `σᶻ` at every site. -/
theorem exists_parity (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ β : Unit → A ≃⋆ₐ[ℂ] A, ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ)) := by
  obtain ⟨α, hα⟩ := hι.exists_siteAut fun _ => ⟨sigmaZ, sigmaZ_mem⟩
  exact ⟨fun _ => α, hα⟩

/-- The single-site term `c (|0⟩⟨0| - |1⟩⟨1|)` at the site `0` as a path of interactions. -/
noncomputable def field (c : ℂ) (_ : ℝ) (X : Finset ℤ) : VolumeOp (fun _ => 2) X :=
  if X = {0} then c • (everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1)) else 0

/-- The field at the site `0`. -/
theorem field_single (c : ℂ) (s : ℝ) : field c s {0} =
    c • (everySite {0} (Matrix.single 0 0 1) - everySite {0} (Matrix.single 1 1 1)) :=
  if_pos rfl

/-- The basis projections are self-adjoint and fixed by the parity. -/
theorem everySite_single_props (X : Finset ℤ) (k : Fin 2) :
    star (everySite X (Matrix.single k k 1)) = everySite X (Matrix.single k k 1) ∧
      everySite X sigmaZ * everySite X (Matrix.single k k 1) * star (everySite X sigmaZ) =
        everySite X (Matrix.single k k 1) := by
  simp only [everySite, star_productOp, productOp_mul]
  refine ⟨congrArg productOp (funext fun _ => ?_), congrArg productOp (funext fun _ => ?_)⟩
  · simp [Matrix.star_eq_conjTranspose]
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The zero path is symmetric. -/
theorem path_zero (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) :
    IsSymmetricChainPath hι β fun _ _ => 0 where
  isSelfAdjoint _ _ _ := by simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  continuousOn _ := continuousOn_const
  invariant _ _ _ _ := by simp
  decay := ⟨1, one_pos, 1 / 2, by norm_num, 0, fun _ _ _ _ _ _ => by simp⟩

/-- A real field along the symmetry axis is a symmetric path. -/
theorem path_field (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) (c : ℝ) :
    IsSymmetricChainPath hι β (field c) := by
  refine ⟨fun s _ X => ?_, fun X => continuousOn_const, fun _ s _ X => ?_,
    1, one_pos, 1 / 2, by norm_num, ‖field c 0 {0}‖, fun s _ x y S hS => ?_⟩
  · unfold field
    split_ifs
    · have h2 : star (everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1)) =
          everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1) := by
        rw [ContinuousLinearMap.star_eq_adjoint, map_sub, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, (everySite_single_props X 0).1,
          (everySite_single_props X 1).1]
      simp [IsSelfAdjoint, star_smul, h2, Complex.conj_ofReal]
    · simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  · unfold field
    split_ifs
    · rw [hβ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, (everySite_single_props X 0).2,
        (everySite_single_props X 1).2]
    · simp
  · by_cases h0 : {0} ∈ S
    · obtain ⟨hx, hy⟩ := hS _ h0
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy,
        Finset.sum_eq_single_of_mem _ h0 fun X _ hX => by simp [field, hX]]
      simp [field]
    · rw [Finset.sum_eq_zero fun X hX => by simp [field, show X ≠ {0} from fun h => h0 (h ▸ hX)],
        mul_zero]
      exact norm_nonneg _

/-- An imaginary scalar is not self-adjoint. -/
theorem not_isSelfAdjoint_I_smul :
    ¬ IsSelfAdjoint (Complex.I • (1 : VolumeOp (fun _ : ℤ => 2) ∅)) := fun h => by
  have h2 : Complex.I • (1 : VolumeOp (fun _ : ℤ => 2) ∅) = -(Complex.I • 1) := by
    simp [IsSelfAdjoint, star_smul] at h
    refine h.symm.trans ?_
    module
  have h3 := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 0)) h2
  simp [opMatrix] at h3
  exact Complex.I_ne_zero (by linear_combination h3 / 2)

/-- A term that is not self-adjoint gives no path. -/
theorem not_path_not_selfAdjoint (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (β : Unit → A ≃⋆ₐ[ℂ] A) :
    ¬ IsSymmetricChainPath hι β fun _ X => if X = ∅ then Complex.I • 1 else 0 := fun h => by
  have := h.isSelfAdjoint 0 (by simp) ∅
  rw [if_pos rfl] at this
  exact not_isSelfAdjoint_I_smul this

/-- A jump in the parameter gives no path. -/
theorem not_path_jump (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) :
    ¬ IsSymmetricChainPath hι β fun s X => if X = ∅ ∧ s = 0 then 1 else 0 := fun h => by
  have h1 := (h.continuousOn ∅ 0 (by simp)).tendsto
  simp only [and_self, if_true] at h1
  have hlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => ⟨by positivity, by
        rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left k.cast_nonneg⟩⟩
  have h2 : (1 : VolumeOp (fun _ : ℤ => 2) ∅) = 0 :=
    tendsto_nhds_unique (h1.comp hlim) (tendsto_const_nhds.congr fun k => by
      rw [Function.comp_apply, if_neg fun e => (show 1 / ((k : ℝ) + 1) ≠ 0 by positivity) e.2])
  have h3 := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 0)) h2
  simp [opMatrix] at h3

/-- A term moved by the symmetry gives no path. -/
theorem not_path_moved (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) :
    ¬ IsSymmetricChainPath hι β fun _ X =>
      if X = {0} then everySite X !![0, 1; 1, 0] else 0 := fun h => by
  have h1 := h.invariant () 0 (by simp) {0}
  simp only [if_true] at h1
  rw [hβ, everySite, everySite, star_productOp, productOp_mul, productOp_mul] at h1
  have h2 := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 1)) (hι.injective {0} h1)
  simp [opMatrix_productOp, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h2
  norm_num at h2

/-- Pair terms of norm one at every distance give no path. -/
theorem not_path_long_range (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (β : Unit → A ≃⋆ₐ[ℂ] A) :
    ¬ IsSymmetricChainPath hι β fun _ X => if X.card = 2 then 1 else 0 := fun h => by
  obtain ⟨a, ha, θ, hθ, C, hC⟩ := h.decay
  have hlim : Tendsto (fun k : ℕ => Real.exp (a * (k : ℝ) ^ θ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_rpow_atTop hθ.1).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  obtain ⟨k, hk, hk1⟩ := ((hlim.eventually_gt_atTop C).and (eventually_ge_atTop 1)).exists
  have := hC 0 (by simp) 0 (k : ℤ) {{0, (k : ℤ)}} fun X hX => by
    rw [Finset.mem_singleton] at hX
    simp [hX]
  rw [Finset.sum_singleton, if_pos (Finset.card_pair (by omega))] at this
  have hn : ‖(1 : VolumeOp (fun _ : ℤ => 2) ({0, (k : ℤ)} : Finset ℤ))‖ = 1 := by
    have : Nontrivial (VolumeOp (fun _ : ℤ => 2) ({0, (k : ℤ)} : Finset ℤ)) :=
      nontrivial_of_ne 1 0 fun e => by
        have := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 0)) e
        simp [opMatrix] at this
    exact norm_one
  rw [hn] at this
  simp at this
  linarith

/-- The zero path has the identity as its time-one flow. -/
theorem flow_zero (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    hι.IsTimeOneFlow (fun _ _ => 0) (StarAlgEquiv.refl ℂ A) := by
  refine ⟨fun _ _ => 1, fun _ => rfl, fun p s _ => ?_, fun a => ?_,
    fun _ _ _ => by simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]⟩
  · have : volumeHamiltonian (fun X => (0 : VolumeOp (fun _ : ℤ => 2) X))
        (Finset.Icc (-(p.1 : ℤ)) p.2) = 0 := by
      simp only [volumeHamiltonian, ← includeHom_apply, map_zero, Finset.sum_const_zero]
    rw [this, zero_mul, smul_zero]
    exact hasDerivWithinAt_const ..
  · simp

/-- The one-site rotation about the symmetry axis by the angle `t`. -/
noncomputable def rot (X : Finset ℤ) (t : ℝ) : VolumeOp (fun _ => 2) X :=
  Complex.exp (t * Complex.I) • everySite X (Matrix.single 0 0 1) +
    Complex.exp (-(t * Complex.I)) • everySite X (Matrix.single 1 1 1)

/-- The products of the basis projections of the site `0`. -/
theorem everySite_single_mul (k l : Fin 2) :
    everySite {0} (Matrix.single k k 1) * everySite {0} (Matrix.single l l 1) =
      if k = l then everySite {0} (Matrix.single k k 1) else 0 := by
  rw [everySite, everySite, productOp_mul]
  split_ifs with h
  · subst h
    simp
  · refine opMatrix_injective (Matrix.ext fun a b => ?_)
    rw [opMatrix_productOp]
    simp [h, opMatrix]

/-- The matrix of the rotation. -/
noncomputable def rotMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))]

/-- On one site the rotation is the operator of its matrix. -/
theorem rot_eq (t : ℝ) : rot {0} t = everySite {0} (rotMat t) := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  have hl : opMatrix (rot {0} t) = Complex.exp (t * Complex.I) •
      opMatrix (everySite {0} (Matrix.single 0 0 1)) +
      Complex.exp (-(t * Complex.I)) • opMatrix (everySite {0} (Matrix.single 1 1 1)) := by
    simp only [rot, opMatrix, map_add, map_smul]
  rw [hl, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, everySite, everySite, everySite,
    opMatrix_productOp, opMatrix_productOp, opMatrix_productOp]
  simp only [Fintype.prod_subsingleton _ (default : ({0} : Finset ℤ)), rotMat]
  generalize a default = i
  generalize b default = j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of the rotation by zero is the identity. -/
theorem rot_zero : rot {0} 0 = (1 : VolumeOp (fun _ : ℤ => 2) {0}) := by
  rw [rot_eq, everySite, ← productOp_one]
  refine congrArg productOp (funext fun _ => ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

/-- The derivative of the rotation. -/
theorem hasDerivWithinAt_rot (c : ℝ) (s : ℝ) :
    HasDerivWithinAt (fun r : ℝ => rot {0} (c * r))
      (Complex.I • (field (c : ℂ) s {0} * rot {0} (c * s))) (Icc 0 1) s := by
  have h1 : HasDerivAt (fun r : ℝ => ((c * r : ℝ) : ℂ) * Complex.I) (c * Complex.I) s := by
    simpa using (((hasDerivAt_id s).const_mul c).ofReal_comp).mul_const Complex.I
  refine (((h1.cexp.smul_const (everySite {0} (Matrix.single 0 0 1))).add
    (h1.neg.cexp.smul_const (everySite {0} (Matrix.single 1 1 1)))).congr_deriv ?_).hasDerivWithinAt
  rw [field_single, rot, smul_mul_assoc, smul_smul, sub_mul, mul_add, mul_add,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, everySite_single_mul,
    everySite_single_mul, everySite_single_mul, everySite_single_mul, if_pos rfl, if_pos rfl,
    if_neg (by decide), if_neg (by decide)]
  simp only [Pi.neg_apply]
  push_cast
  module

/-- The rotation is unitary. -/
theorem rot_mem_unitary (t : ℝ) : rot {0} t ∈ unitary (VolumeOp (fun _ : ℤ => 2) {0}) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    rw [rot_eq, everySite, star_productOp, productOp_mul, ← productOp_one] <;>
    refine congrArg productOp (funext fun _ => ?_) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ← Complex.exp_conj,
      ← Complex.exp_add]

/-- The constant field gives the conjugation by its rotation, with the source's sign. -/
theorem flow_field (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, hι.IsTimeOneFlow (field ((Real.pi / 4 : ℝ) : ℂ)) α ∧
      α (ι {0} (everySite {0} !![0, 1; 1, 0])) =
        ι {0} (everySite {0} !![0, -Complex.I; Complex.I, 0]) := by
  set c : ℝ := Real.pi / 4
  set u : unitary A := ⟨ι {0} (rot {0} c), Unitary.map_mem (ι {0}) (rot_mem_unitary c)⟩
  have h0 : ∀ p : ℕ × ℕ, ({0} : Finset ℤ) ⊆ Finset.Icc (-(p.1 : ℤ)) p.2 := fun p => by simp
  obtain ⟨β, hβ⟩ := exists_parity hι
  refine ⟨Unitary.conjStarAlgAut ℂ A (star u),
    ⟨fun p r => includeHom (h0 p) (rot {0} (c * r)), fun p => ?_, fun p s _ => ?_, fun a => ?_,
      (path_field hι hβ c).isSelfAdjoint⟩, ?_⟩
  · show includeHom (h0 p) (rot {0} (c * 0)) = 1
    rw [mul_zero, rot_zero, map_one]
  · have hH : volumeHamiltonian (field (c : ℂ) s) (Finset.Icc (-(p.1 : ℤ)) p.2) =
        includeHom (h0 p) (field (c : ℂ) s {0}) := by
      rw [volumeHamiltonian, Finset.sum_eq_single ⟨{0}, Finset.mem_powerset.2 (h0 p)⟩
        (fun X _ hX => ?_) (by simp), includeHom_apply]
      rw [show field (c : ℂ) s (X : Finset ℤ) = 0 from if_neg fun e => hX (Subtype.ext e),
        ← includeHom_apply, map_zero]
    rw [hH, ← map_mul, ← map_smul]
    exact ((LinearMap.toContinuousLinearMap
      (includeHom (d := fun _ : ℤ => 2) (h0 p)).toAlgHom.toLinearMap).restrictScalars ℝ
        ).hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_rot c s)
  · refine tendsto_const_nhds.congr fun p => ?_
    simp [u, includeHom_apply, hι.apply_includeOp]
  · rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
    show star (ι {0} (rot {0} c)) * _ * ι {0} (rot {0} c) = _
    rw [← map_star, ← map_mul, ← map_mul]
    congr 1
    rw [rot_eq, everySite, everySite, everySite, star_productOp, productOp_mul, productOp_mul]
    have hI : Complex.exp ((c : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I) =
        Complex.I := by
      rw [← Complex.exp_add, show (c : ℂ) * Complex.I + c * Complex.I =
        (Real.pi / 2 : ℂ) * Complex.I by simp only [c]; push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hI' : Complex.exp (-((c : ℂ) * Complex.I)) * Complex.exp (-((c : ℂ) * Complex.I)) =
        -Complex.I := by
      rw [Complex.exp_neg, ← mul_inv, hI, Complex.inv_I]
    refine congrArg productOp (funext fun _ => ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ← Complex.exp_conj, hI,
        hI']

/-- Every functional is equivalent to itself, and a state only to states. -/
theorem equivalent_refl_state (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) :
    (∀ ω, hι.AreSymmetricallyEquivalent β ω ω) ∧
      ∀ ω₀ ω₁, CStarAlgebra.IsState ω₀ → hι.AreSymmetricallyEquivalent β ω₀ ω₁ →
        CStarAlgebra.IsState ω₁ := by
  refine ⟨fun ω => ⟨_, _, path_zero hι β, flow_zero hι, fun a => rfl⟩,
    fun ω₀ ω₁ h ⟨Φ, α, _, _, he⟩ => ⟨fun a => ?_, ?_⟩⟩
  · rw [he, map_mul, map_star]
    exact h.apply_star_mul_self_nonneg _
  · rw [he, map_one, h.apply_one]

/-- The all-zero state is equivalent to no functional vanishing at the unit. -/
theorem not_equivalent (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) :
    ∃ ω, CStarAlgebra.IsState ω ∧ ¬ hι.AreSymmetricallyEquivalent β ω 0 := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  exact ⟨ω, hω.isState, fun h =>
    zero_ne_one (α := ℂ) ((equivalent_refl_state hι β).2 ω 0 hω.isState h).apply_one⟩

/-- The identity is asymptotically inner in the fixed points. -/
theorem inner_refl (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) (Γ : Set ℤ) :
    hι.IsAsymptoticallyInnerFixed Γ β (StarAlgEquiv.refl ℂ _) :=
  ⟨fun _ => 1, continuousOn_const, rfl,
    fun _ _ => ⟨one_mem _, one_mem _, fun g => map_one (β g)⟩, fun a => by
      simp⟩

/-- An asymptotically inner automorphism of the fixed points commutes with the symmetry. -/
theorem inner_commutes (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A)
    {Γ : Set ℤ} {Ξ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ}
    (h : hι.IsAsymptoticallyInnerFixed Γ β Ξ) (a b : hι.regionAlgebra Γ)
    (hab : (b : A) = β () a) : β () (Ξ a : A) = (Ξ b : A) := by
  obtain ⟨w, -, -, hw, hlim⟩ := h
  refine tendsto_nhds_unique (((StarAlgEquiv.isometry (β ())).continuous.tendsto _).comp (hlim a))
    ((hlim b).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, map_mul, map_mul, map_star, (hw t ht).2.2, hab]

/-- The conjugation by the rotation about the symmetry axis at the site `0` is asymptotically
inner in the fixed points, and it takes `σˣ` there to `σʸ`. -/
theorem inner_rot (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) :
    ∃ v : unitary (hι.regionAlgebra (Ici 0)),
      ((v : hι.regionAlgebra (Ici 0)) : A) = ι {0} (rot {0} (-(Real.pi / 4))) ∧
      hι.IsAsymptoticallyInnerFixed (Ici 0) β (Unitary.conjStarAlgAut ℂ _ v) ∧
      ∀ a : hι.regionAlgebra (Ici 0), (a : A) = ι {0} (everySite {0} !![0, 1; 1, 0]) →
        (Unitary.conjStarAlgAut ℂ _ v a : A) =
          ι {0} (everySite {0} !![0, -Complex.I; Complex.I, 0]) := by
  have hmem : ∀ x : VolumeOp (fun _ => 2) ({0} : Finset ℤ),
      ι {0} x ∈ hι.regionAlgebra (Ici 0) := fun x => hι.apply_mem_regionAlgebra (by simp) x
  set c : ℝ := -(Real.pi / 4)
  let v : unitary (hι.regionAlgebra (Ici 0)) :=
    ⟨⟨_, hmem (rot {0} c)⟩, Unitary.mem_iff.2
      ⟨Subtype.ext (Unitary.mem_iff.1 (Unitary.map_mem (ι {0}) (rot_mem_unitary c))).1,
        Subtype.ext (Unitary.mem_iff.1 (Unitary.map_mem (ι {0}) (rot_mem_unitary c))).2⟩⟩
  refine ⟨v, rfl, ⟨fun t => ι {0} (rot {0} (c * min t 1)), ?_, ?_,
    fun t _ => ⟨hmem _, Unitary.map_mem (ι {0}) (rot_mem_unitary _), fun _ => ?_⟩, fun a => ?_⟩,
    fun a ha => ?_⟩
  · refine Continuous.continuousOn ?_
    exact (AddMonoidHomClass.continuous_of_bound (ι {0}) 1 fun x => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (ι {0}) x).comp (by unfold rot; fun_prop)
  · show ι {0} (rot {0} (c * min 0 1)) = 1
    rw [min_eq_left zero_le_one, mul_zero, rot_zero, map_one]
  · rw [hβ]
    congr 1
    rw [rot, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      (everySite_single_props _ 0).2, (everySite_single_props _ 1).2]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => ?_)
    simp only [min_eq_right ht, mul_one, Unitary.conjStarAlgAut_apply]
    rfl
  · rw [Unitary.conjStarAlgAut_apply]
    show ι {0} (rot {0} c) * (a : A) * star (ι {0} (rot {0} c)) = _
    rw [ha, ← map_star, ← map_mul, ← map_mul, rot_eq]
    simp only [everySite, star_productOp, productOp_mul]
    have hI : Complex.exp ((c : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I) =
        -Complex.I := by
      rw [← Complex.exp_add, show (c : ℂ) * Complex.I + c * Complex.I =
        -((Real.pi / 2 : ℂ) * Complex.I) by simp only [c]; push_cast; ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hI' : Complex.exp (-((c : ℂ) * Complex.I)) * Complex.exp (-((c : ℂ) * Complex.I)) =
        Complex.I := by
      rw [Complex.exp_neg, ← mul_inv, hI, inv_neg, Complex.inv_I, neg_neg]
    refine congrArg (fun B => ι {0} (productOp B)) (funext fun _ => ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ← Complex.exp_conj, hI,
        hI']

/-- The rotation taking `σᶻ` out of the axis is none. -/
theorem not_inner_tilt (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) :
    ∃ Ξ : hι.regionAlgebra (Ici 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Ici 0),
      ¬ hι.IsAsymptoticallyInnerFixed (Ici 0) β Ξ := by
  have hM : (!![3 / 5, -4 / 5; 4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, map_div₀, map_ofNat]
  have hmem : ∀ x : VolumeOp (fun _ => 2) ({0} : Finset ℤ),
      ι {0} x ∈ hι.regionAlgebra (Ici 0) := fun x => hι.apply_mem_regionAlgebra (by simp) x
  have hu : everySite {0} !![3 / 5, -4 / 5; 4 / 5, 3 / 5] ∈
      unitary (VolumeOp (fun _ : ℤ => 2) {0}) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [everySite, star_productOp, productOp_mul] <;>
      simp only [Matrix.mem_unitaryGroup_iff'.1 hM, Matrix.mem_unitaryGroup_iff.1 hM,
        productOp_one]
  let v : unitary (hι.regionAlgebra (Ici 0)) :=
    ⟨⟨_, hmem (everySite {0} !![3 / 5, -4 / 5; 4 / 5, 3 / 5])⟩, Unitary.mem_iff.2
      ⟨Subtype.ext (Unitary.mem_iff.1 (Unitary.map_mem (ι {0}) hu)).1,
        Subtype.ext (Unitary.mem_iff.1 (Unitary.map_mem (ι {0}) hu)).2⟩⟩
  refine ⟨Unitary.conjStarAlgAut ℂ _ v, fun h => ?_⟩
  let z : hι.regionAlgebra (Ici 0) := ⟨_, hmem (everySite {0} sigmaZ)⟩
  have hz : (z : A) = β () z := by
    show ι {0} (everySite {0} sigmaZ) = β () (ι {0} (everySite {0} sigmaZ))
    rw [hβ, mul_assoc]
    refine congrArg (ι {0}) ?_
    have : everySite ({0} : Finset ℤ) sigmaZ * star (everySite {0} sigmaZ) = 1 := by
      rw [everySite, star_productOp, productOp_mul]
      simp only [Matrix.mem_unitaryGroup_iff.1 sigmaZ_mem, productOp_one]
    rw [this, mul_one]
  have h1 := inner_commutes hι β h z z hz
  rw [Unitary.conjStarAlgAut_apply] at h1
  change β () (ι {0} _ * ι {0} _ * star (ι {0} _)) = ι {0} _ * ι {0} _ * star (ι {0} _) at h1
  rw [← map_star, ← map_mul, ← map_mul, hβ] at h1
  have h2 := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 1)) (hι.injective {0} h1)
  simp only [everySite, star_productOp, productOp_mul, opMatrix_productOp] at h2
  norm_num [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_ofNat,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, dotProduct] at h2

/-- A scalar term on no sites that is not self-adjoint gives no path. -/
theorem not_path_imaginary : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A),
    ¬ IsSymmetricChainPath hι β (fun _ X => if X = ∅ then Complex.I • 1 else 0) :=
  fun _ _ _ hι β => not_path_not_selfAdjoint hι β

/-- A scalar term on no sites that jumps gives no path. -/
theorem not_path_step : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A),
    ¬ IsSymmetricChainPath hι β (fun s X => if X = ∅ ∧ s = 0 then 1 else 0) :=
  fun _ _ _ hι β => not_path_jump hι β

/-- Pair terms of one size at every distance give no path. -/
theorem not_path_pairs : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A),
    ¬ IsSymmetricChainPath hι β (fun _ X => if X.card = 2 then 1 else 0) :=
  fun _ _ _ hι β => not_path_long_range hι β

/-- A state is equivalent to itself. -/
theorem equivalent_self : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) (ω : A →ₗ[ℂ] ℂ),
    CStarAlgebra.IsState ω → hι.AreSymmetricallyEquivalent β ω ω :=
  fun _ _ _ hι β ω _ => (equivalent_refl_state hι β).1 ω

/-- An inner automorphism that is asymptotically inner in the fixed points keeps fixed elements
fixed. -/
theorem inner_keeps_fixed : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) (Γ : Set ℤ)
    (v : unitary (hι.regionAlgebra Γ)),
    hι.IsAsymptoticallyInnerFixed Γ β (Unitary.conjStarAlgAut ℂ (hι.regionAlgebra Γ) v) →
    ∀ a : hι.regionAlgebra Γ, β () (a : A) = a →
      β () ((v : hι.regionAlgebra Γ) * a * star (v : hι.regionAlgebra Γ) : A) =
        ((v : hι.regionAlgebra Γ) * a * star (v : hι.regionAlgebra Γ) : A) := by
  intro A _ ι hι β Γ v h a ha
  have := inner_commutes hι β h a a ha.symm
  simpa [Unitary.conjStarAlgAut_apply] using this

/-- A constant scalar term has the identity as its time-one flow. -/
theorem flow_constant : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι),
    hι.IsTimeOneFlow (fun _ X => if X = ∅ then 1 else 0) (StarAlgEquiv.refl ℂ A) := by
  intro A _ ι hι
  refine ⟨fun _ r => Complex.exp (r * Complex.I) • 1, fun _ => ?_, fun p s _ => ?_, fun a => ?_,
    fun _ _ X => by dsimp only; split_ifs <;> simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]⟩
  · simp
  · have hH : volumeHamiltonian (fun X : Finset ℤ =>
        (if X = ∅ then 1 else 0 : VolumeOp (fun _ => 2) X)) (Finset.Icc (-(p.1 : ℤ)) p.2) = 1 := by
      rw [volumeHamiltonian, Finset.sum_eq_single ⟨∅, Finset.empty_mem_powerset _⟩
        (fun X _ hX => ?_) (by simp)]
      · simp [← includeHom_apply]
      · rw [if_neg fun e => hX (Subtype.ext e), ← includeHom_apply, map_zero]
    rw [hH, one_mul, smul_smul]
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).mul_const Complex.I
    exact ((h1.cexp.smul_const
      (1 : VolumeOp (fun _ : ℤ => 2) (Finset.Icc (-(p.1 : ℤ)) p.2))).congr_deriv
        (by rw [mul_comm])).hasDerivWithinAt
  · refine tendsto_const_nhds.congr fun p => ?_
    simp [star_smul, smul_smul, ← Complex.exp_conj, ← Complex.exp_add]

/-- A term moved by the conjugation with `σᶻ` gives no path. -/
theorem not_path_flip : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A),
    (∀ (X : Finset ℤ) a, β () (ι X a) = ι X (productOp (fun _ => !![1, 0; 0, -1]) * a *
      star (productOp fun _ => !![1, 0; 0, -1]))) →
    ¬ IsSymmetricChainPath hι β (fun _ X =>
      if X = {0} then productOp (fun _ => !![0, 1; 1, 0]) else 0) := by
  intro A _ ι hι β hβ
  have hz : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = sigmaZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ]
  exact not_path_moved hι (by simpa [everySite, hz] using hβ)

/-- The field `(π/4) σᶻ` turns `σˣ` into `σʸ`. -/
theorem flow_spin : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι), ∃ α : A ≃⋆ₐ[ℂ] A,
    hι.IsTimeOneFlow (fun _ X => if X = {0} then
      ((Real.pi / 4 : ℝ) : ℂ) • productOp (fun _ => !![1, 0; 0, -1]) else 0) α ∧
    α (ι {0} (productOp fun _ => !![0, 1; 1, 0])) =
      ι {0} (productOp fun _ => !![0, -Complex.I; Complex.I, 0]) := by
  intro A _ ι hι
  obtain ⟨α, h1, h2⟩ := flow_field hι
  refine ⟨α, ?_, h2⟩
  convert h1 using 1
  funext s X
  unfold field
  split_ifs with h
  · subst h
    congr 1
    refine opMatrix_injective (Matrix.ext fun a b => ?_)
    have hl : ∀ S T : VolumeOp (fun _ : ℤ => 2) ({0} : Finset ℤ),
        opMatrix (S - T) = opMatrix S - opMatrix T := fun S T => by simp only [opMatrix, map_sub]
    rw [hl, Matrix.sub_apply, everySite, everySite, opMatrix_productOp, opMatrix_productOp,
      opMatrix_productOp]
    simp only [Fintype.prod_subsingleton _ (default : ({0} : Finset ℤ))]
    generalize a default = i
    generalize b default = j
    fin_cases i <;> fin_cases j <;> simp
  · rfl

/-- The field has only one time-one flow, so the identity is none. -/
theorem not_flow_field_refl (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ¬ hι.IsTimeOneFlow (field ((Real.pi / 4 : ℝ) : ℂ)) (StarAlgEquiv.refl ℂ A) := fun h => by
  obtain ⟨β, hβ⟩ := exists_parity hι
  obtain ⟨α, hα, hx⟩ := flow_field hι
  have he := (hι.existsUnique_isTimeOneFlow (path_field hι hβ (Real.pi / 4))).unique h hα
  rw [← he] at hx
  have h2 := congrArg (fun T => opMatrix T (fun _ => 0) (fun _ => 1)) (hι.injective {0} hx)
  simp [everySite, opMatrix_productOp] at h2
  have h3 := congrArg Complex.re h2
  simp at h3

/-- Equivalence keeps purity. -/
theorem equivalent_pure (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A)
    {ω ρ : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω)
    (h : hι.AreSymmetricallyEquivalent β ω ρ) : CStarAlgebra.IsPureState ρ := by
  obtain ⟨Φ, α, -, -, he⟩ := h
  have hs : ∀ χ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState χ →
      CStarAlgebra.IsState (χ.comp α.symm.toAlgEquiv.toLinearMap) := fun χ hχ => by
    refine ⟨fun a => ?_, ?_⟩
    · show 0 ≤ χ (α.symm (star a * a))
      rw [map_mul, map_star]
      exact hχ.apply_star_mul_self_nonneg _
    · show χ (α.symm 1) = 1
      rw [map_one, hχ.apply_one]
  refine ⟨⟨fun a => ?_, ?_⟩, fun φ hφ ψ hψ hseg => ?_⟩
  · rw [he, map_mul, map_star]
    exact hω.1.apply_star_mul_self_nonneg _
  · rw [he, map_one, hω.1.apply_one]
  · obtain ⟨s, t, hs0, ht0, hst, hsum⟩ := hseg
    have h1 := hω.2 (hs φ hφ) (hs ψ hψ) ⟨s, t, hs0, ht0, hst, LinearMap.ext fun a => by
      have h2 := LinearMap.congr_fun hsum (α.symm a)
      rw [he, α.apply_symm_apply] at h2
      simpa using h2⟩
    refine LinearMap.ext fun a => ?_
    have h2 := LinearMap.congr_fun h1 (α a)
    simp only [LinearMap.comp_apply] at h2
    rw [he, ← h2]
    exact congrArg φ (α.symm_apply_apply a).symm

/-- A mixture of two states is equivalent to no pure state. -/
theorem not_equivalent_mixture (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (β : Unit → A ≃⋆ₐ[ℂ] A) : ∃ ω ρ, CStarAlgebra.IsPureState ω ∧ CStarAlgebra.IsState ρ ∧
      ¬ hι.AreSymmetricallyEquivalent β ω ρ := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hX : everySite {0} !![0, 1; 1, 0] ∈ unitary (VolumeOp (fun _ : ℤ => 2) {0}) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
      rw [everySite, star_productOp, productOp_mul, ← productOp_one] <;>
      refine congrArg productOp (funext fun _ => ?_) <;> ext i j <;> fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  let x : unitary A := ⟨_, Unitary.map_mem (ι {0}) hX⟩
  let ω' := ω.comp (Unitary.conjStarAlgAut ℂ A x).toAlgEquiv.toLinearMap
  have hω' : CStarAlgebra.IsState ω' := by
    refine ⟨fun a => ?_, ?_⟩
    · show 0 ≤ ω (Unitary.conjStarAlgAut ℂ A x (star a * a))
      rw [map_mul, map_star]
      exact hω.isState.apply_star_mul_self_nonneg _
    · show ω (Unitary.conjStarAlgAut ℂ A x 1) = 1
      rw [map_one, hω.isState.apply_one]
  refine ⟨ω, (2⁻¹ : ℝ) • ω + (2⁻¹ : ℝ) • ω', hω.isPureState hι, ⟨fun a => ?_, ?_⟩, fun h => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact add_nonneg (smul_nonneg (by norm_num) (hω.isState.apply_star_mul_self_nonneg a))
      (smul_nonneg (by norm_num) (hω'.apply_star_mul_self_nonneg a))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hω.isState.apply_one, hω'.apply_one,
      ← add_smul]
    norm_num
  · have h1 := (equivalent_pure hι β (hω.isPureState hι) h).2 hω.isState hω'
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    have h2 := LinearMap.congr_fun h1 (ι {0} (everySite {0} (Matrix.single 0 0 1)))
    have hc : ω' (ι {0} (everySite {0} (Matrix.single 0 0 1))) =
        ω (ι {0} (everySite {0} !![0, 1; 1, 0] * everySite {0} (Matrix.single 0 0 1) *
          star (everySite {0} !![0, 1; 1, 0]))) := by
      show ω (Unitary.conjStarAlgAut ℂ A x _) = _
      rw [Unitary.conjStarAlgAut_apply, map_mul (ι {0}), map_mul (ι {0}), map_star]
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hc] at h2
    simp only [hω.apply_local, everySite,
      star_productOp, productOp_mul, opMatrix_productOp] at h2
    norm_num [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.real_smul,
      Matrix.vecMul, dotProduct, Matrix.single_apply,
      Fintype.prod_subsingleton _ (default : ({0} : Finset ℤ))] at h2

/-- Terms that are not self-adjoint generate no flow, also where they cancel in every interval. -/
theorem not_flow_imaginary : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (α : A ≃⋆ₐ[ℂ] A),
    ¬ hι.IsTimeOneFlow (fun _ X =>
      if X = ∅ then Complex.I • 1 else if X = {0} then -(Complex.I • 1) else 0) α := by
  intro A _ ι hι α h
  obtain ⟨_, -, -, -, hsa⟩ := h
  have := hsa 0 (by simp) ∅
  dsimp only at this
  rw [if_pos rfl] at this
  exact not_isSelfAdjoint_I_smul this

/-- The solutions of a symmetric path in the intervals are unitary. -/
theorem flow_solution_unitary (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X} (hΦ : IsSymmetricChainPath hι β Φ) (l r : ℤ)
    {V : ℝ → VolumeOp (fun _ => 2) (Finset.Icc l r)} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V
      (Complex.I • (volumeHamiltonian (Φ s) _ * V s)) (Icc 0 1) s) :
    V 1 ∈ unitary (VolumeOp (fun _ => 2) (Finset.Icc l r)) :=
  IsQuasiLocalAlgebra.solution_mem_unitary hΦ l r hV0 hV (right_mem_Icc.2 zero_le_one)

/-- The flow of a symmetric path commutes with the symmetry. -/
theorem flow_commutes (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X} {α : A ≃⋆ₐ[ℂ] A}
    (hΦ : IsSymmetricChainPath hι β Φ) (hα : hι.IsTimeOneFlow Φ α) (a : A) :
    α (β () a) = β () (α a) :=
  hα.map_symmetry hΦ () a

/-- An invariant functional is equivalent only to invariant ones. -/
theorem equivalent_invariant (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A)
    {ω₀ ω₁ : A →ₗ[ℂ] ℂ} (h₀ : ∀ a, ω₀ (β () a) = ω₀ a)
    (h : hι.AreSymmetricallyEquivalent β ω₀ ω₁) (a : A) : ω₁ (β () a) = ω₁ a :=
  h.map_invariant () h₀ a

/-- The matrix of the rotation taking the axis `z` to the axis `x`. -/
noncomputable def axisSwap : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • !![1, 1; 1, -1]

/-- The matrix `axisSwap` is unitary. -/
theorem axisSwap_mem : axisSwap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]
    norm_num
  push_cast at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisSwap, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * h

/-- The state polarised along `x` at the site `0` is equivalent, along the field, to a state that
is not, and the product state polarised along the symmetry axis to neither. -/
theorem equivalent_moved (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) :
    ∃ ω ω₀ ω₁, CStarAlgebra.IsPureState ω ∧ CStarAlgebra.IsState ω₀ ∧
      hι.AreSymmetricallyEquivalent β ω₀ ω₁ ∧
      ω₀ (ι {0} (everySite {0} !![0, 1; 1, 0])) = 1 ∧
      ω₁ (ι {0} (everySite {0} !![0, 1; 1, 0])) = 0 ∧
      ¬ hι.AreSymmetricallyEquivalent β ω ω₀ := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hu : everySite {0} axisSwap ∈ unitary (VolumeOp (fun _ : ℤ => 2) {0}) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [everySite, star_productOp, productOp_mul] <;>
      simp only [Matrix.mem_unitaryGroup_iff'.1 axisSwap_mem,
        Matrix.mem_unitaryGroup_iff.1 axisSwap_mem, productOp_one]
  let x : unitary A := ⟨_, Unitary.map_mem (ι {0}) hu⟩
  let ω₀ := ω.comp (Unitary.conjStarAlgAut ℂ A x).toAlgEquiv.toLinearMap
  have h₀ : ∀ M, ω₀ (ι {0} (everySite {0} M)) = (axisSwap * M * star axisSwap) 0 0 := fun M => by
    show ω (Unitary.conjStarAlgAut ℂ A x _) = _
    rw [Unitary.conjStarAlgAut_apply]
    show ω (ι {0} _ * ι {0} _ * star (ι {0} _)) = _
    rw [← map_star, ← map_mul, ← map_mul, hω.apply_local]
    simp [everySite, star_productOp, productOp_mul, opMatrix_productOp]
  have hs : CStarAlgebra.IsState ω₀ := by
    refine ⟨fun a => ?_, ?_⟩
    · show 0 ≤ ω (Unitary.conjStarAlgAut ℂ A x (star a * a))
      rw [map_mul, map_star]
      exact hω.isState.apply_star_mul_self_nonneg _
    · show ω (Unitary.conjStarAlgAut ℂ A x 1) = 1
      rw [map_one, hω.isState.apply_one]
  have hh : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]
    norm_num
  push_cast at hh
  have hx : ω₀ (ι {0} (everySite {0} !![0, 1; 1, 0])) = 1 := by
    rw [h₀]
    simp [axisSwap, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    linear_combination 2 * hh
  obtain ⟨α, hα, hαx⟩ := flow_field hι
  refine ⟨ω, ω₀, ω₀.comp α.toAlgEquiv.toLinearMap, hω.isPureState hι, hs,
    ⟨_, α, path_field hι hβ _, hα, fun a => rfl⟩, hx, ?_, fun h => ?_⟩
  · show ω₀ (α _) = 0
    rw [hαx, h₀]
    simp [axisSwap, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · have hinv : ∀ a, ω (β () a) = ω a := fun a => by
      refine LinearMap.congr_fun (IsVacuum.ext hι hω (φ := ω.comp (β ()).toAlgEquiv.toLinearMap)
        ⟨⟨fun b => ?_, ?_⟩, fun X => ?_⟩) a
      · show 0 ≤ ω (β () (star b * b))
        rw [map_mul, map_star]
        exact hω.isState.apply_star_mul_self_nonneg _
      · show ω (β () 1) = 1
        rw [map_one, hω.isState.apply_one]
      · show ω (β () (ι X (vacuumProj 2 X))) = 1
        rw [hβ]
        exact (congrArg (fun b => ω (ι X b)) (everySite_single_props X 0).2).trans (hω.apply_proj X)
    have h1 := equivalent_invariant hι β hinv h (ι {0} (everySite {0} !![0, 1; 1, 0]))
    rw [hx, hβ, everySite, everySite, star_productOp, productOp_mul, productOp_mul] at h1
    rw [← everySite, h₀,
      show sigmaZ * !![0, 1; 1, 0] * star sigmaZ = !![0, -1; -1, 0] by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]] at h1
    simp [axisSwap, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at h1
    exact two_ne_zero (α := ℂ) (by linear_combination -2 * hh - h1)

/-- A continuous bounded path of symmetric self-adjoint terms of finite range is a symmetric
path. -/
theorem path_finiteRange (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A)
    {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X}
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hcont : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1))
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, β () (ι X (Φ s X)) = ι X (Φ s X))
    {R : ℕ} {B : ℝ} (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ B)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ∀ x ∈ X, ∀ y ∈ X, R < (x - y).natAbs → Φ s X = 0) :
    IsSymmetricChainPath hι β Φ :=
  isSymmetricChainPath_of_finiteRange hι hsa hcont (fun _ => hinv) hB hR

/-- A field at every site, switched on linearly, is a symmetric path. -/
theorem path_uniform (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ (X : Finset ℤ) a,
      β () (ι X a) = ι X (everySite X sigmaZ * a * star (everySite X sigmaZ))) :
    IsSymmetricChainPath hι β fun s X => if X.card = 1 then
      (s : ℂ) • (everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1)) else 0 := by
  have hp : ∀ (X : Finset ℤ) (k : Fin 2),
      IsStarProjection (everySite X (Matrix.single k k (1 : ℂ))) := fun X k => by
    refine ⟨?_, (everySite_single_props X k).1⟩
    rw [IsIdempotentElem, everySite, productOp_mul]
    simp
  refine path_finiteRange hι β (fun s _ X => ?_) (fun X => ?_) (fun s _ X => ?_) (R := 0) (B := 2)
    (fun s hs X => ?_) (fun s _ X x hx y hy hxy => ?_)
  · split_ifs
    · have h2 : star (everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1)) =
          everySite X (Matrix.single 0 0 1) - everySite X (Matrix.single 1 1 1) := by
        rw [ContinuousLinearMap.star_eq_adjoint, map_sub, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, (everySite_single_props X 0).1,
          (everySite_single_props X 1).1]
      simp [IsSelfAdjoint, star_smul, h2, Complex.conj_ofReal]
    · simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  · by_cases h : X.card = 1
    · simp only [if_pos h]
      exact (Complex.continuous_ofReal.smul continuous_const).continuousOn
    · simp only [if_neg h]
      exact continuousOn_const
  · split_ifs
    · rw [hβ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, (everySite_single_props X 0).2,
        (everySite_single_props X 1).2]
    · simp
  · split_ifs
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ((norm_sub_le _ _).trans ?_)
      linarith [(hp X 0).norm_le, (hp X 1).norm_le]
    · simp
  · refine if_neg fun h => ?_
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy
    simp at hxy

/-- Terms of norm `exp (-k)` on the intervals of `k` sites from `0` give a path, although their
range is not bounded. -/
theorem path_decaying (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (β : Unit → A ≃⋆ₐ[ℂ] A) :
    IsSymmetricChainPath hι β fun _ X =>
      if X = Finset.Ico (0 : ℤ) X.card then (Real.exp (-(X.card : ℝ)) : ℂ) • 1 else 0 := by
  refine ⟨fun _ _ X => ?_, fun _ => continuousOn_const, fun _ _ _ X => ?_, 1, one_pos, 1 / 2,
    by norm_num, Real.exp 1 * ∑' k : ℕ, Real.exp (-(1 / 2)) ^ k, fun _ _ x y S hS => ?_⟩
  · split_ifs <;> simp [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ← Complex.exp_conj]
  · split_ifs <;> simp
  rw [Finset.mul_sum, ← Finset.sum_filter_of_ne
    (p := fun X => X = Finset.Ico (0 : ℤ) X.card) fun X _ hne => by
      by_contra h
      rw [if_neg h, norm_zero, mul_zero] at hne
      exact hne rfl]
  set T := S.filter fun X => X = Finset.Ico (0 : ℤ) X.card
  refine (Finset.sum_le_sum (g := fun X => Real.exp 1 * Real.exp (-(1 / 2)) ^ X.card)
    fun X hX => ?_).trans ?_
  · obtain ⟨hXS, hXI⟩ := Finset.mem_filter.1 hX
    rw [if_pos hXI, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul, ← Real.exp_add, one_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
      ContinuousLinearMap.norm_id_le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨hx, hy⟩ := hS X hXS
    rw [hXI, Finset.mem_Ico] at hx hy
    have hd : |((x - y : ℤ) : ℝ)| ≤ X.card := by
      rw [← Int.cast_abs]
      exact_mod_cast (show |x - y| ≤ (X.card : ℤ) by rw [abs_le]; omega)
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (abs_nonneg ((x - y : ℤ) : ℝ)),
      sq_nonneg (Real.sqrt |((x - y : ℤ) : ℝ)| - 1)]
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Finset.sum_image (f := fun k => Real.exp (-(1 / 2)) ^ k) (g := Finset.card) fun X hX Y hY e =>
      (Finset.mem_filter.1 hX).2.trans (e ▸ (Finset.mem_filter.1 hY).2.symm)]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).sum_le_tsum _ fun _ _ => by positivity

/-- Every term of a path decays like a stretched exponential in the distances within its set. -/
theorem path_term_decay (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X} (hΦ : IsSymmetricChainPath hι β Φ) :
    ∃ a > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ∀ x ∈ X, ∀ y ∈ X,
      ‖Φ s X‖ ≤ C * Real.exp (-(a * |((x - y : ℤ) : ℝ)| ^ θ)) := by
  obtain ⟨a, ha, θ, hθ, C, hC⟩ := hΦ.decay
  refine ⟨a, ha, θ, hθ, C, fun s hs X x hx y hy => ?_⟩
  have h := hC s hs x y {X} fun Y hY => by rw [Finset.mem_singleton] at hY; exact hY ▸ ⟨hx, hy⟩
  rw [Finset.sum_singleton] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact h

/-- An operator is self-adjoint with its negative. -/
theorem isSelfAdjoint_neg_iff {X : Finset ℤ} {T : VolumeOp (fun _ => 2) X} :
    IsSelfAdjoint (-T) ↔ IsSelfAdjoint T := by
  simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]

/-- Symmetric paths are closed under changing the sign of the terms. -/
theorem path_neg (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X} (hΦ : IsSymmetricChainPath hι β Φ) :
    IsSymmetricChainPath hι β fun s X => -Φ s X where
  isSelfAdjoint s hs X := isSelfAdjoint_neg_iff.2 (hΦ.isSelfAdjoint s hs X)
  continuousOn X := (hΦ.continuousOn X).neg
  invariant g s hs X := by rw [map_neg, map_neg, hΦ.invariant g s hs X]
  decay := by simpa [norm_neg] using hΦ.decay

/-- The other convention for the sign: the flow of `-Φ` conjugates by the solutions of
`U' = -i H_Λ U` for the terms of `Φ`. -/
theorem flow_neg_iff (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X) (α : A ≃⋆ₐ[ℂ] A) :
    hι.IsTimeOneFlow (fun s X => -Φ s X) α ↔
      ∃ U : ∀ p : ℕ × ℕ, ℝ → VolumeOp (fun _ => 2) (Finset.Icc (-(p.1 : ℤ)) p.2),
        (∀ p, U p 0 = 1) ∧
        (∀ p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (U p)
          ((-Complex.I) • (volumeHamiltonian (Φ s) _ * U p s)) (Icc 0 1) s) ∧
        (∀ a, Tendsto (fun p => star (ι _ (U p 1)) * a * ι _ (U p 1)) atTop (𝓝 (α a))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X) := by
  have hH : ∀ (s : ℝ) (Λ : Finset ℤ),
      volumeHamiltonian (fun X => -Φ s X) Λ = -volumeHamiltonian (Φ s) Λ := fun s Λ => by
    simp only [volumeHamiltonian, ← includeHom_apply, map_neg, Finset.sum_neg_distrib]
  have hI : ∀ (Λ : Finset ℤ) (T W : VolumeOp (fun _ => 2) Λ),
      Complex.I • (-T * W) = (-Complex.I) • (T * W) := fun Λ T W => by
    rw [show -T * W = -(T * W) from ContinuousLinearMap.ext fun _ => rfl]
    module
  simp only [IsQuasiLocalAlgebra.IsTimeOneFlow, hH, hI, isSelfAdjoint_neg_iff]

/-- With either convention for the sign the symmetric paths give the same equivalence. -/
theorem equivalent_iff_neg (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {β : Unit → A ≃⋆ₐ[ℂ] A}
    (ω₀ ω₁ : A →ₗ[ℂ] ℂ) :
    hι.AreSymmetricallyEquivalent β ω₀ ω₁ ↔
      ∃ Φ α, IsSymmetricChainPath hι β Φ ∧ hι.IsTimeOneFlow (fun s X => -Φ s X) α ∧
        ∀ a, ω₁ a = ω₀ (α a) := by
  refine ⟨fun ⟨Φ, α, hΦ, hα, he⟩ => ⟨fun s X => -Φ s X, α, path_neg hι hΦ, ?_, he⟩,
    fun ⟨Φ, α, hΦ, hα, he⟩ => ⟨_, α, path_neg hι hΦ, hα, he⟩⟩
  simpa using hα

end Quantum.Lattice.SymmetricEquivalenceSanity
