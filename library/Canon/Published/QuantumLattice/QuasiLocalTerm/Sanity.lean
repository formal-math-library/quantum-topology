import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Published.QuantumLattice.QuasiLocalTerm
import Canon.Published.QuantumLattice.QuasiLocalTerm.Witnesses.Criteria
import Canon.Quantum.Pauli.Sanity
import Mathlib.Analysis.PSeries

/-!
# Tests for quasi-local observables

The observables of the finite volumes are quasi-local, and so are sums and products of quasi-local
elements. The site in the definition does not matter for a single element: an element that is
quasi-local at one site is quasi-local at every other site, with another function `u`.

For a spin one half at each site it is enough to bound the commutators with the three Pauli
operators of each site. This computes the notion for a field, a sum `∑ c k σᶻ_k` over all the sites:
it is quasi-local when the coefficients decay faster than any power of the distance, and only then.
On the chain of the integers the coefficients `exp (-|k|)` give a quasi-local element that is not an
observable of a finite volume, and the coefficients `((1 + |k|) ^ 2)⁻¹` give an element of the
quasi-local algebra that is not quasi-local. On the chain the notion also says that the element
nearly commutes with the observables of far away regions, and that observables of the intervals
`[-R, R]` approximate it.
-/

namespace Published.QuantumLattice

namespace QuasiLocalTermSanity

open Asymptotics Filter Topology Quantum.Lattice

section General

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

/-- The observables of a finite volume are quasi-local at every site. -/
theorem isQuasiLocalAt_apply (j : V) (X : Finset V) (a : VolumeOp d X) :
    IsQuasiLocalAt hι j (ι X a) := by
  obtain ⟨M, hM⟩ := (X.image (dist j)).bddAbove
  refine ⟨fun r => if r ≤ M then 2 * ‖ι X a‖ else 0, fun n => ?_, fun k b hb => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M] with r hr
    simp [not_le.2 hr]
  · simp only
    split_ifs with hk
    · exact norm_commutator_le hι _ b hb
    · have hkX : k ∉ X := fun h => hk (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h)))
      rw [(hι.commute_apply (Finset.disjoint_singleton_right.2 hkX) a b).eq, sub_self, norm_zero]

/-- Sums of quasi-local elements are quasi-local. -/
theorem isQuasiLocalAt_add {j : V} {g h : A} (hg : IsQuasiLocalAt hι j g)
    (hh : IsQuasiLocalAt hι j h) : IsQuasiLocalAt hι j (g + h) := by
  obtain ⟨u, hu, hub⟩ := hg
  obtain ⟨v, hv, hvb⟩ := hh
  refine ⟨u + v, hu.add hv, fun k b hb => ?_⟩
  have : (g + h) * ι {k} b - ι {k} b * (g + h) =
      (g * ι {k} b - ι {k} b * g) + (h * ι {k} b - ι {k} b * h) := by
    rw [add_mul, mul_add]; abel
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hub k b hb) (hvb k b hb))

/-- Products of quasi-local elements are quasi-local. -/
theorem isQuasiLocalAt_mul {j : V} {g h : A} (hg : IsQuasiLocalAt hι j g)
    (hh : IsQuasiLocalAt hι j h) : IsQuasiLocalAt hι j (g * h) := by
  obtain ⟨u, hu, hub⟩ := hg
  obtain ⟨v, hv, hvb⟩ := hh
  refine ⟨(fun r => ‖g‖ * v r) + fun r => u r * ‖h‖, (hv.const_mul _).add (hu.mul_const _),
    fun k b hb => ?_⟩
  have : g * h * ι {k} b - ι {k} b * (g * h) =
      g * (h * ι {k} b - ι {k} b * h) + (g * ι {k} b - ι {k} b * g) * h := by
    rw [mul_sub, sub_mul]
    simp only [mul_assoc]
    abel
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hvb k b hb) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hub k b hb) (norm_nonneg _))

/-- An element that is quasi-local at one site is quasi-local at every site. -/
theorem isQuasiLocalAt_of_isQuasiLocalAt {j : V} (j' : V) {h : A} (hh : IsQuasiLocalAt hι j h) :
    IsQuasiLocalAt hι j' h := by
  obtain ⟨u, hu, hub⟩ := hh
  let S (r : ℝ) : Set ℝ := insert 0 {x | ∃ (k : V) (b : VolumeOp d {k}), dist j' k = r ∧ ‖b‖ ≤ 1 ∧
    x = ‖h * ι {k} b - ι {k} b * h‖}
  have hS (r : ℝ) : BddAbove (S r) := ⟨2 * ‖h‖, by
    rintro x (rfl | ⟨k, b, -, hb, rfl⟩)
    · positivity
    · exact norm_commutator_le hι h b hb⟩
  refine ⟨fun r => sSup (S r), superpolynomialDecay_of_eventually_le
    (fun r => le_csSup (hS r) (Set.mem_insert _ _)) fun n => ⟨2 ^ n, ?_⟩,
    fun k b hb => le_csSup (hS _) (Set.mem_insert_of_mem _ ⟨k, b, rfl, hb, rfl⟩)⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_le_inv_pow hu n)
  filter_upwards [eventually_ge_atTop (R₀ + dist j j'), eventually_ge_atTop (2 * dist j j')]
    with r hr1 hr2
  have hd := dist_nonneg (x := j) (y := j')
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨k, b, rfl, hb, rfl⟩)
  · have : 0 ≤ r := by linarith
    positivity
  · have h1 : dist j' k ≤ dist j j' + dist j k := by
      rw [dist_comm j j']
      exact dist_triangle _ _ _
    refine (hub k b hb).trans ((hR₀ _ (by linarith)).trans ?_)
    rw [← inv_inv ((2 : ℝ) ^ n), ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n

end General

section Pauli

variable {V : Type*} [DecidableEq V]

/-- The matrix entries of an operator are bounded by its norm. -/
theorem norm_opMatrix_le {d : V → ℕ} {X : Finset V} (b : VolumeOp d X)
    (u v : ∀ x : X, Fin (d x)) : ‖opMatrix b u v‖ ≤ ‖b‖ := by
  have h : opMatrix b u v = b (EuclideanSpace.single v 1) u := by
    have h1 : b = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix b) :=
      (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) b).symm
    conv_rhs => rw [h1]
    simp
  rw [h]
  refine (PiLp.norm_apply_le _ u).trans ((b.le_opNorm _).trans ?_)
  simp

/-- The site `k` as the only qubit of the register `{k}`. -/
abbrev only (k : V) : ({k} : Finset V) :=
  ⟨k, Finset.mem_singleton_self k⟩

/-- The three Pauli operators `σˣ`, `σʸ` and `σᶻ` at the site `k`. -/
noncomputable def pauli (k : V) : Fin 3 → VolumeOp (fun _ : V => 2) {k} :=
  ![Quantum.pauliX (only k), Quantum.pauliY (only k), Quantum.pauliZ (only k)]

/-- The Pauli operators are unitary. -/
theorem pauli_mem_unitary (k : V) (α : Fin 3) : pauli k α ∈ unitary _ := by
  fin_cases α
  · exact Quantum.PauliTest.pauliX_mem_unitary (only k)
  · exact Quantum.PauliTest.pauliY_mem_unitary (only k)
  · exact Quantum.PauliTest.pauliZ_mem_unitary (only k)

/-- The three Pauli matrices. -/
def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The entries of the Pauli operators. -/
theorem opMatrix_pauli (k : V) (α : Fin 3) (s t : Fin 2) :
    opMatrix (pauli k α) (fun _ => s) (fun _ => t) = pauliMatrix α s t := by
  have h (m : Matrix (ZMod 2) (ZMod 2) ℂ) (s t : ZMod 2) :
      ∏ i : ({k} : Finset V), (if i = only k then m else 1) s t = m s t := by
    rw [Finset.prod_eq_single (only k) (fun i _ hi => absurd (Subsingleton.elim _ _) hi)
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  fin_cases α
  · exact (Quantum.PauliTest.pauliX_entry (only k) _ _).trans (h _ _ _)
  · exact (Quantum.PauliTest.pauliY_entry (only k) _ _).trans (h _ _ _)
  · exact (Quantum.PauliTest.pauliZ_entry (only k) _ _).trans (h _ _ _)

/-- Two operators of a qubit with the same entries are equal. -/
theorem eq_of_opMatrix {k : V} {b c : VolumeOp (fun _ : V => 2) {k}}
    (h : ∀ s t : Fin 2, opMatrix b (fun _ => s) (fun _ => t) =
      opMatrix c (fun _ => s) (fun _ => t)) : b = c := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have hu (u : ∀ _ : ({k} : Finset V), Fin 2) : u = fun _ => u (only k) :=
    funext fun x => congrArg u (Subsingleton.elim _ _)
  rw [hu u, hu v]
  exact h _ _

/-- Every operator of a qubit is a combination of the identity and the Pauli operators. -/
theorem exists_pauli (k : V) (b : VolumeOp (fun _ : V => 2) {k}) :
    ∃ (c : ℂ) (β : Fin 3 → ℂ), (∀ α, ‖β α‖ ≤ ‖b‖) ∧ b = c • 1 + ∑ α, β α • pauli k α := by
  let m (s t : Fin 2) : ℂ := opMatrix b (fun _ => s) fun _ => t
  refine ⟨(m 0 0 + m 1 1) / 2,
    ![(m 0 1 + m 1 0) / 2, Complex.I * ((m 0 1 - m 1 0) / 2), (m 0 0 - m 1 1) / 2], ?_, ?_⟩
  · have h (s t : Fin 2) : ‖m s t‖ ≤ ‖b‖ := norm_opMatrix_le b _ _
    have h2 {x y : ℂ} (hx : ‖x‖ ≤ ‖b‖) (hy : ‖y‖ ≤ ‖b‖) : ‖(x + y) / 2‖ ≤ ‖b‖ := by
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
      linarith [norm_add_le x y]
    have h3 {x y : ℂ} (hx : ‖x‖ ≤ ‖b‖) (hy : ‖y‖ ≤ ‖b‖) : ‖(x - y) / 2‖ ≤ ‖b‖ := by
      rw [sub_eq_add_neg]
      exact h2 hx (by rwa [norm_neg])
    intro α
    fin_cases α
    · exact h2 (h 0 1) (h 1 0)
    · change ‖Complex.I * ((m 0 1 - m 1 0) / 2)‖ ≤ ‖b‖
      rw [norm_mul, Complex.norm_I, one_mul]
      exact h3 (h 0 1) (h 1 0)
    · exact h3 (h 0 0) (h 1 1)
  · refine eq_of_opMatrix fun s t => ?_
    have h1 : opMatrix (1 : VolumeOp (fun _ : V => 2) {k}) (fun _ => s) (fun _ => t) =
        if s = t then 1 else 0 := by
      rw [show opMatrix (1 : VolumeOp (fun _ : V => 2) {k}) = 1 from map_one _, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      rw [funext_iff]
      simp
    have hadd (x y : VolumeOp (fun _ : V => 2) {k}) : opMatrix (x + y) (fun _ => s) (fun _ => t) =
        opMatrix x (fun _ => s) (fun _ => t) + opMatrix y (fun _ => s) (fun _ => t) :=
      congrFun (congrFun (map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm x y) _) _
    have hsmul (c : ℂ) (x : VolumeOp (fun _ : V => 2) {k}) :
        opMatrix (c • x) (fun _ => s) (fun _ => t) = c * opMatrix x (fun _ => s) (fun _ => t) :=
      congrFun (congrFun (map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm c x) _) _
    rw [Fin.sum_univ_three]
    simp only [hadd, hsmul, h1, opMatrix_pauli]
    change m s t = _
    fin_cases s <;> fin_cases t <;> simp [pauliMatrix]
    · ring
    · linear_combination (m 0 1 - m 1 0) / 2 * Complex.I_mul_I
    · linear_combination -(m 0 1 - m 1 0) / 2 * Complex.I_mul_I
    · ring

/-- The commutator of `σᶻ` with `σˣ` has norm two. -/
theorem norm_commutator_pauli (k : V) :
    ‖pauli k 2 * pauli k 0 - pauli k 0 * pauli k 2‖ = 2 := by
  have h1 : pauli k 0 * pauli k 2 = -(pauli k 2 * pauli k 0) :=
    Quantum.PauliTest.pauliX_mul_pauliZ (only k)
  have h2 : pauli k 2 * pauli k 0 ∈ unitary _ :=
    mul_mem (pauli_mem_unitary k 2) (pauli_mem_unitary k 0)
  rw [h1, sub_neg_eq_add, ← two_smul ℂ, norm_smul, CStarRing.norm_of_mem_unitary h2]
  simp

end Pauli

section Qubits

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)

/-- For a spin one half at each site, an element is quasi-local at `j` exactly when its commutators
with the Pauli operators `σᵅ_k` are bounded by `u |j - k|` for a function `u` that decays faster
than any power. -/
theorem isQuasiLocalAt_iff_pauli (j : V) (h : A) :
    IsQuasiLocalAt hι j h ↔ ∃ u : ℝ → ℝ, SuperpolynomialDecay atTop id u ∧
      ∀ (k : V) (α : Fin 3),
        ‖h * ι {k} (pauli k α) - ι {k} (pauli k α) * h‖ ≤ u (dist j k) := by
  constructor
  · rintro ⟨u, hu, hb⟩
    exact ⟨u, hu, fun k α => hb k _ (norm_le_one_of_mem_unitary (pauli_mem_unitary k α))⟩
  · rintro ⟨u, hu, hb⟩
    refine ⟨fun r => 3 * u r, hu.const_mul 3, fun k b h1 => ?_⟩
    obtain ⟨c, β, hβ, rfl⟩ := exists_pauli k b
    have h2 : h * ι {k} (c • 1 + ∑ α, β α • pauli k α) - ι {k} (c • 1 + ∑ α, β α • pauli k α) * h =
        ∑ α, β α • (h * ι {k} (pauli k α) - ι {k} (pauli k α) * h) := by
      simp only [map_add, map_smul, map_one, map_sum, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, mul_one, one_mul, Finset.mul_sum, Finset.sum_mul,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, smul_sub]
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ => ?_).trans_eq
      (show ∑ _α : Fin 3, u (dist j k) = 3 * u (dist j k) by simp))
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hβ α).trans h1)).trans (hb k α)

/-- The field with the strength `c k` at the site `k`: the sum of the operators `c k σᶻ_k`. -/
noncomputable def field (ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (c : V → ℝ) : A :=
  ∑' k, (c k : ℂ) • ι {k} (pauli k 2)

include hι

omit [PseudoMetricSpace V] in
/-- The commutator of a field with an observable of a single site. -/
theorem field_commutator {c : V → ℝ} (hc : Summable c) (k : V) (b : VolumeOp (fun _ : V => 2) {k}) :
    field ι c * ι {k} b - ι {k} b * field ι c =
      (c k : ℂ) • ι {k} (pauli k 2 * b - b * pauli k 2) := by
  have h1 : Summable fun k => (c k : ℂ) • ι {k} (pauli k 2) := by
    refine Summable.of_norm_bounded hc.abs fun k => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hι.norm_apply]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_le_one_of_mem_unitary (pauli_mem_unitary k 2))
  refine ((h1.hasSum.mul_right (ι {k} b)).sub (h1.hasSum.mul_left (ι {k} b))).unique ?_
  convert hasSum_single k fun k' hk' => ?_ using 1
  · rw [map_sub, map_mul, map_mul, smul_sub, smul_mul_assoc, mul_smul_comm]
  · rw [smul_mul_assoc, mul_smul_comm,
      (hι.commute_apply (Finset.disjoint_singleton.2 hk') (pauli k' 2) b).eq, sub_self]

/-- A field is quasi-local exactly when its strength decays faster than any power of the
distance. -/
theorem isQuasiLocalAt_field_iff (j : V) {c : V → ℝ} (hc : Summable c) :
    IsQuasiLocalAt hι j (field ι c) ↔
      ∃ u : ℝ → ℝ, SuperpolynomialDecay atTop id u ∧ ∀ k, |c k| ≤ u (dist j k) := by
  constructor
  · rintro ⟨u, hu, hb⟩
    refine ⟨u, hu, fun k => ?_⟩
    have h1 := hb k (pauli k 0) (norm_le_one_of_mem_unitary (pauli_mem_unitary k 0))
    rw [field_commutator hι hc, norm_smul, hι.norm_apply, norm_commutator_pauli, Complex.norm_real,
      Real.norm_eq_abs] at h1
    linarith [abs_nonneg (c k)]
  · rintro ⟨u, hu, hb⟩
    refine ⟨fun r => u r * 2, hu.mul_const 2, fun k b h1 => ?_⟩
    have h2 : ‖pauli k 2‖ ≤ 1 := norm_le_one_of_mem_unitary (pauli_mem_unitary k 2)
    have h3 : ‖pauli k 2 * b - b * pauli k 2‖ ≤ 2 := by
      have h4 := (norm_mul_le (pauli k 2) b).trans (mul_le_one₀ h2 (norm_nonneg _) h1)
      have h5 := (norm_mul_le b (pauli k 2)).trans (mul_le_one₀ h1 (norm_nonneg _) h2)
      linarith [norm_sub_le (pauli k 2 * b) (b * pauli k 2)]
    rw [field_commutator hι hc, norm_smul, hι.norm_apply, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hb k) h3 (norm_nonneg _) ((abs_nonneg _).trans (hb k))

omit [PseudoMetricSpace V] in
/-- A field that is nowhere zero is not an observable of a finite volume. -/
theorem field_ne_apply [Infinite V] {c : V → ℝ} (hc : Summable c) (h0 : ∀ k, c k ≠ 0)
    (X : Finset V) (a : VolumeOp (fun _ : V => 2) X) : field ι c ≠ ι X a := fun h => by
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset X
  have h1 := field_commutator hι hc k (pauli k 0)
  rw [h, (hι.commute_apply (Finset.disjoint_singleton_right.2 hk) a (pauli k 0)).eq, sub_self] at h1
  have h2 := congrArg norm h1
  rw [norm_zero, norm_smul, hι.norm_apply, norm_commutator_pauli, Complex.norm_real] at h2
  exact h0 k (norm_eq_zero.1 (by linarith))

end Qubits

section Chain

variable {A : Type*} [CStarAlgebra A]

/-- The inverse squares of the distances on the chain are summable. -/
theorem summable_chain : Summable fun k : ℤ => ((1 + dist 0 k) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    refine ((summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
      (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun n => ?_
    push_cast
    rw [add_comm]
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa [Int.dist_eq] using h

/-- On a chain an element is quasi-local at the origin exactly when its commutators with the
observables of the regions outside `[-R, R]` decay faster than any power of `R`. -/
theorem isQuasiLocalAt_chain_iff_volume {d : ℤ → ℕ} {ι : ∀ X : Finset ℤ, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) (h : A) :
    IsQuasiLocalAt hι 0 h ↔ ∃ v : ℝ → ℝ, SuperpolynomialDecay atTop id v ∧
      ∀ (R : ℝ) (Y : Finset ℤ) (b : VolumeOp d Y), (∀ k ∈ Y, R < |(k : ℝ)|) → ‖b‖ ≤ 1 →
        ‖h * ι Y b - ι Y b * h‖ ≤ v R := by
  simpa [Int.dist_eq] using isQuasiLocalAt_iff_volume hι 0 summable_chain h

/-- On a chain an element is quasi-local at the origin exactly when the observables of the sites in
`[-R, R]` approximate it up to an error that decays faster than any power of `R`. -/
theorem isQuasiLocalAt_chain_iff_approx {d : ℤ → ℕ} {ι : ∀ X : Finset ℤ, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) (h : A) :
    IsQuasiLocalAt hι 0 h ↔ ∃ v : ℝ → ℝ, SuperpolynomialDecay atTop id v ∧
      ∀ R : ℝ, ∃ (Y : Finset ℤ) (b : VolumeOp d Y), (∀ k ∈ Y, |(k : ℝ)| ≤ R) ∧
        ‖h - ι Y b‖ ≤ v R := by
  simpa [Int.dist_eq] using isQuasiLocalAt_iff_approx hι 0 summable_chain h

/-- On the spin chain there is a quasi-local element that is not an observable of a finite
volume. -/
theorem exists_isQuasiLocalAt : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (h : A), IsQuasiLocalAt hι 0 h ∧ ∀ (X : Finset ℤ) (a : VolumeOp (fun _ => 2) X), h ≠ ι X a := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (fun _ : ℤ => 2) fun _ => one_le_two
  have hc : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat
  refine ⟨A, _, ι, hι, field ι fun k => Real.exp (-|(k : ℝ)|),
    (isQuasiLocalAt_field_iff hι 0 hc).2 ⟨fun r => Real.exp (-r), fun n => ?_, fun k => ?_⟩,
    field_ne_apply hι hc fun k => (Real.exp_pos _).ne'⟩
  · simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  · rw [abs_of_pos (Real.exp_pos _), Int.dist_eq]
    simp

/-- On the spin chain a field whose strength decays like the inverse square of the distance is not
quasi-local. -/
theorem not_isQuasiLocalAt_field {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ¬ IsQuasiLocalAt hι 0 (field ι fun k => ((1 + dist 0 k) ^ 2)⁻¹) := fun h => by
  obtain ⟨u, hu, hb⟩ := (isQuasiLocalAt_field_iff hι 0 summable_chain).1 h
  have h1 := ((hu 2).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨n, h2, hn⟩ := (h1.and (eventually_ge_atTop 1)).exists
  have h3 : ((1 + (n : ℝ)) ^ 2)⁻¹ ≤ u n := by
    have := hb n
    rw [abs_of_pos (by positivity), Int.dist_eq] at this
    simpa using this
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : (n : ℝ) ^ 2 * ((1 + (n : ℝ)) ^ 2)⁻¹ < 1 / 4 :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_lt h2
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at h5
  nlinarith

/-- On the spin chain not every element of the quasi-local algebra is quasi-local. -/
theorem exists_not_isQuasiLocalAt {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) : ∃ h : A, ¬ IsQuasiLocalAt hι 0 h :=
  ⟨_, not_isQuasiLocalAt_field hι⟩

end Chain

end QuasiLocalTermSanity

end Published.QuantumLattice
