/-
Tests for the telescopic decomposition of the time average of an observable.
-/
import Canon.Lemmas.LatticeDynamics.Generator
import Canon.Lemmas.Links.Lattice.TraceOut
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Published.Lattice.TelescopicPiece

/-!
# Tests for the telescopic decomposition of the time average of an observable

* The terms are differences of the integrals of the source.
* The first terms add up to an approximation of the time average, and all terms to the average.
* The term of index `n` is an operator of the sites at distance at most `n`.
* An observable of the set that commutes with the Hamiltonian has only the term of index `0`.
* For two coupled qubits an observable of the first has a term at the first qubit and one at both,
  and no others.
-/

namespace Published.Lattice.TelescopicPieceSanity

open LatticeDynamics MeasureTheory Quantum Quantum.Lattice

section General

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {X Λ : Finset V}
  {W : ℝ → ℝ} {H : VolumeOp d Λ}

omit [DecidableEq V] in
/-- The sites of the volume away from `X`. -/
theorem mem_farSites {n : ℕ} {z : V} : z ∈ farSites Λ X n ↔ z ∈ Λ ∧ ∀ x ∈ X, n < dist z x := by
  simp [farSites]

omit [DecidableEq V] in
/-- The sites away from `X` become fewer as the distance grows. -/
theorem farSites_anti {m n : ℕ} (h : m ≤ n) : farSites Λ X n ⊆ farSites Λ X m := fun z hz => by
  rw [mem_farSites] at hz ⊢
  exact ⟨hz.1, fun x hx => (Nat.cast_le.2 h).trans_lt (hz.2 x hx)⟩

/-- The sites at positive distance are those outside `X`. -/
theorem farSites_zero : farSites Λ X 0 = Λ \ X := by
  ext z
  simp only [mem_farSites, Finset.mem_sdiff, Nat.cast_zero, dist_pos]
  exact and_congr_right fun _ => ⟨fun h hz => h z hz rfl, fun h x hx hzx => h (hzx ▸ hx)⟩

omit [DecidableEq V] [MetricSpace V] in
/-- The time average of the evolution is the generator of the spectral flow. -/
theorem generator_eq_smearedEvolution (W : ℝ → ℝ) (H a : A) :
    SpectralFlow.generator W H a = smearedEvolution W H a := by
  simp only [SpectralFlow.generator, smearedEvolution, heisenberg, Complex.coe_smul]

omit [MetricSpace V] in
/-- Property. The normalised trace of the time average is the average of the normalised traces. -/
theorem traceOut_generator (hW : Integrable W) (hH : IsSelfAdjoint H) (Y : Finset V) (a : A) :
    traceOut hι Y (SpectralFlow.generator W (ι Λ H) a) = ∫ t : ℝ, (W t : ℂ) • traceOut hι Y
      (NormedSpace.exp ((Complex.I * t) • ι Λ H) * a *
        NormedSpace.exp (-((Complex.I * t) • ι Λ H))) := by
  have h : Continuous (traceOut hι Y) := by
    rw [funext (traceOut_apply hι)]
    fun_prop
  rw [generator_eq_smearedEvolution, smearedEvolution]
  refine ((⟨traceOut hι Y, h⟩ : A →L[ℂ] A).integral_comp_comm
    (integrable_heisenberg hW (hH.map (ι Λ)) a)).symm.trans ?_
  simp [heisenberg, ← Complex.coe_smul]

/-- Property. **The terms are those of the source**, differences of integrals over the time. -/
theorem telescopicPiece_succ (hW : Integrable W) (hH : IsSelfAdjoint H) (a : A) (n : ℕ) :
    telescopicPiece hι W H X a (n + 1) =
      (∫ t : ℝ, (W t : ℂ) • traceOut hι (farSites Λ X (n + 1))
        (NormedSpace.exp ((Complex.I * t) • ι Λ H) * a *
          NormedSpace.exp (-((Complex.I * t) • ι Λ H)))) -
      ∫ t : ℝ, (W t : ℂ) • traceOut hι (farSites Λ X n)
        (NormedSpace.exp ((Complex.I * t) • ι Λ H) * a *
          NormedSpace.exp (-((Complex.I * t) • ι Λ H))) := by
  rw [telescopicPiece, traceOut_generator hι hW hH, traceOut_generator hι hW hH]

/-- Property. The term of index `0` is the average of the traces over the sites outside `X`. -/
theorem telescopicPiece_zero (hW : Integrable W) (hH : IsSelfAdjoint H) (a : A) :
    telescopicPiece hι W H X a 0 = ∫ t : ℝ, (W t : ℂ) • traceOut hι (Λ \ X)
      (NormedSpace.exp ((Complex.I * t) • ι Λ H) * a *
        NormedSpace.exp (-((Complex.I * t) • ι Λ H))) := by
  rw [telescopicPiece, farSites_zero, traceOut_generator hι hW hH]

/-- Property. The first terms add up to the approximation of the time average by operators of the
sites at distance at most `n`. -/
theorem sum_range_telescopicPiece (n : ℕ) (a : A) :
    ∑ k ∈ Finset.range (n + 1), telescopicPiece hι W H X a k =
      traceOut hι (farSites Λ X n) (SpectralFlow.generator W (ι Λ H) a) := by
  induction n with
  | zero => simp [telescopicPiece]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [telescopicPiece]

/-- Property. **All terms add up to the time average** of the evolution of the observable. -/
theorem sum_telescopicPiece {n : ℕ} (h : ∀ z ∈ Λ, ∃ x ∈ X, dist z x ≤ n) (a : A) :
    ∑ k ∈ Finset.range (n + 1), telescopicPiece hι W H X a k =
      SpectralFlow.generator W (ι Λ H) a := by
  have h1 : farSites Λ X n = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
    rw [mem_farSites] at hz
    obtain ⟨x, hx, hzx⟩ := h z hz.1
    exact (hz.2 x hx).not_ge hzx
  rw [sum_range_telescopicPiece, h1, traceOut_empty]

/-- Property. Beyond the largest distance there are no terms. -/
theorem telescopicPiece_eq_zero {n : ℕ} (h : ∀ z ∈ Λ, ∃ x ∈ X, dist z x ≤ n) (a : A) :
    telescopicPiece hι W H X a (n + 1) = 0 := by
  have h1 := sum_telescopicPiece hι (W := W) (H := H) h a
  have h2 := sum_telescopicPiece hι (W := W) (H := H) (n := n + 1)
    (fun z hz => (h z hz).imp fun x hx => ⟨hx.1, hx.2.trans (Nat.cast_le.2 n.le_succ)⟩) a
  rw [Finset.sum_range_succ, h1] at h2
  exact add_eq_left.1 h2

/-- Property. The term of index `n` of an observable of `Λ` is an operator of the sites of `Λ` at
distance at most `n` from `X`. -/
theorem telescopicPiece_mem_range (hW : Integrable W) (hH : IsSelfAdjoint H) (n : ℕ)
    (a : VolumeOp d Λ) :
    telescopicPiece hι W H X (ι Λ a) n ∈ Set.range (ι (Λ \ farSites Λ X n)) := by
  obtain ⟨b, hb⟩ : SpectralFlow.generator W (ι Λ H) (ι Λ a) ∈ (ι Λ).range := by
    rw [generator_eq_smearedEvolution]
    exact smearedEvolution_mem
      (AddMonoidHomClass.isometry_of_norm (ι Λ) (hι.norm_apply Λ)).isClosedEmbedding.isClosed_range
      hW (hH.map (ι Λ)) ⟨H, rfl⟩ ⟨a, rfl⟩
  have h : ∀ m ≤ n, traceOut hι (farSites Λ X m) (SpectralFlow.generator W (ι Λ H) (ι Λ a)) ∈
      (ι (Λ \ farSites Λ X n)).range := by
    intro m hm
    have h1 : farSites Λ X m ⊆ Λ := fun z hz => (mem_farSites.1 hz).1
    obtain ⟨c, hc⟩ := exists_traceOut_eq hι h1 b
    rw [← hb]
    refine hc ▸ ?_
    rw [← hι.apply_includeOp (Finset.sdiff_subset_sdiff subset_rfl (farSites_anti hm))]
    exact ⟨_, rfl⟩
  cases n with
  | zero => exact h 0 le_rfl
  | succ n => exact sub_mem (h (n + 1) le_rfl) (h n n.le_succ)

omit [MetricSpace V] in
/-- The time average of an observable that the evolution leaves as it is. -/
theorem generator_of_commute {h a : A} (hc : Commute h a) :
    SpectralFlow.generator W h a = (∫ t, (W t : ℂ)) • a := by
  have h1 (t : ℝ) : NormedSpace.exp ((Complex.I * t) • h) * a *
      NormedSpace.exp (-((Complex.I * t) • h)) = a := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have h2 : Commute (NormedSpace.exp ((Complex.I * t) • h)) a := (hc.smul_left _).exp_left
    rw [h2.eq, mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero, mul_one]
  simp only [SpectralFlow.generator, h1]
  exact integral_smul_const _ _

/-- Value. An observable of `X` that commutes with the Hamiltonian has only the term of index `0`,
which is the observable times the integral of the weight. -/
theorem telescopicPiece_apply_self {a : VolumeOp d X} (h : Commute (ι Λ H) (ι X a)) (n : ℕ) :
    telescopicPiece hι W H X (ι X a) n = if n = 0 then (∫ t, (W t : ℂ)) • ι X a else 0 := by
  have h (m : ℕ) : traceOut hι (farSites Λ X m) (SpectralFlow.generator W (ι Λ H) (ι X a)) =
      (∫ t, (W t : ℂ)) • ι X a := by
    rw [generator_of_commute h, map_smul, traceOut_of_disjoint hι (Finset.disjoint_left.2
      fun x hx hx' => ?_) a]
    have := (mem_farSites.1 hx').2 x hx
    rw [dist_self] at this
    exact this.not_ge m.cast_nonneg
  cases n with
  | zero => simp [telescopicPiece, h]
  | succ n => simp [telescopicPiece, h]

omit [DecidableEq V] [MetricSpace V] in
/-- The exponential of a multiple of a projection. -/
theorem exp_smul_projection {p : A} (hp : p * p = p) (c : ℂ) :
    NormedSpace.exp (c • p) = Complex.exp c • p + (1 - p) := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • c ^ n) • p + if n = 0 then 1 - p else 0)
      (Complex.exp c • p + (1 - p)) := by
    refine HasSum.add ?_ (hasSum_ite_eq 0 (1 - p))
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const p
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • p)).unique (h1.congr_fun ?_)
  rintro (_ | n)
  · simp
  · have h2 : p ^ (n + 1) = p := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, hp]
    simp [smul_pow, h2, smul_smul]

end General

section Qubits

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ : ℤ => 2) ι) {W : ℝ → ℝ}

/-- A matrix unit of the qubit at the site `x`. -/
noncomputable def qubitUnit (x : ℤ) (i j : Fin 2) : VolumeOp (fun _ : ℤ => 2) {x} :=
  matrixUnit {x} (fun _ => i) fun _ => j

/-- The Hamiltonian of the qubits at the sites `0` and `1` that is the projection to the state in
which both are `1`. -/
noncomputable def coupling : VolumeOp (fun _ : ℤ => 2) {0, 1} :=
  includeOp (by simp) (qubitUnit 0 1 1) * includeOp (by simp) (qubitUnit 1 1 1)

/-- The products of the matrix units. -/
theorem qubitUnit_mul (x : ℤ) (i j k l : Fin 2) :
    qubitUnit x i j * qubitUnit x k l = if j = k then qubitUnit x i l else 0 := by
  rw [qubitUnit, qubitUnit, matrixUnit_mul, qubitUnit]
  refine if_congr ⟨fun h => congrFun h ⟨x, Finset.mem_singleton_self x⟩, fun h => h ▸ rfl⟩ rfl rfl

include hι in
/-- The evolution of the matrix unit `|0⟩⟨1|` of the site `0`. -/
theorem evolution_coupling (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • ι {0, 1} coupling) * ι {0} (qubitUnit 0 0 1) *
        NormedSpace.exp (-((Complex.I * t) • ι {0, 1} coupling)) =
      ι {0} (qubitUnit 0 0 1) + (Complex.exp (-(Complex.I * t)) - 1) •
        (ι {0} (qubitUnit 0 0 1) * ι {1} (qubitUnit 1 1 1)) := by
  have hc (b : VolumeOp (fun _ : ℤ => 2) {0}) (c : VolumeOp (fun _ : ℤ => 2) {1}) :
      Commute (ι {0} b) (ι {1} c) :=
    hι.commute_apply (Finset.disjoint_singleton.2 zero_ne_one) b c
  have h0 : ι {0, 1} coupling = ι {0} (qubitUnit 0 1 1) * ι {1} (qubitUnit 1 1 1) := by
    rw [coupling, map_mul, hι.apply_includeOp, hι.apply_includeOp]
  have h1 : ι {0, 1} coupling * ι {0, 1} coupling = ι {0, 1} coupling := by
    rw [h0, mul_assoc, ← mul_assoc (ι {1} _), ← (hc _ _).eq, mul_assoc, ← map_mul, ← mul_assoc,
      ← map_mul, qubitUnit_mul, qubitUnit_mul, if_pos rfl, if_pos rfl]
  have h2 : ι {0, 1} coupling * ι {0} (qubitUnit 0 0 1) = 0 := by
    rw [h0, mul_assoc, ← (hc _ _).eq, ← mul_assoc, ← map_mul, qubitUnit_mul, if_neg (by decide),
      map_zero, zero_mul]
  have h3 : ι {0} (qubitUnit 0 0 1) * ι {0, 1} coupling =
      ι {0} (qubitUnit 0 0 1) * ι {1} (qubitUnit 1 1 1) := by
    rw [h0, ← mul_assoc, ← map_mul, qubitUnit_mul, if_pos rfl]
  rw [← neg_smul, exp_smul_projection h1, exp_smul_projection h1, ← h3]
  simp only [add_mul, sub_mul, smul_mul_assoc, h2, smul_zero, one_mul, zero_add, sub_zero, mul_add,
    mul_sub, mul_one, mul_smul_comm, sub_smul, one_smul]
  abel

include hι in
/-- The time average of this matrix unit. -/
theorem generator_coupling (hW : Integrable W) :
    SpectralFlow.generator W (ι {0, 1} coupling) (ι {0} (qubitUnit 0 0 1)) =
      (∫ t, (W t : ℂ)) • ι {0} (qubitUnit 0 0 1) +
        ((∫ t, W t * Complex.exp (-(Complex.I * t))) - ∫ t, (W t : ℂ)) •
          (ι {0} (qubitUnit 0 0 1) * ι {1} (qubitUnit 1 1 1)) := by
  have hI : Integrable fun t => (W t : ℂ) := hW.ofReal
  have hI' : Integrable fun t => W t * Complex.exp (-(Complex.I * t)) := by
    refine hI.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => ?_)
    rw [Complex.norm_exp]
    simp
  simp only [SpectralFlow.generator, evolution_coupling hι, smul_add, smul_smul]
  rw [integral_add (hI.smul_const _), integral_smul_const, integral_smul_const,
    ← integral_sub hI' hI]
  · congr 3
    ext t
    ring
  · refine Integrable.smul_const ?_ _
    refine (hI'.sub hI).congr (.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring

/-- Value. **The telescopic decomposition for two coupled qubits.**  The matrix unit `|0⟩⟨1|` of the
site `0` has a term at the site `0` and one at both sites. -/
theorem telescopicPiece_coupling (hW : Integrable W) :
    telescopicPiece hι W coupling {0} (ι {0} (qubitUnit 0 0 1)) 0 =
        (((∫ t, (W t : ℂ)) + ∫ t, W t * Complex.exp (-(Complex.I * t))) / 2) •
          ι {0} (qubitUnit 0 0 1) ∧
      telescopicPiece hι W coupling {0} (ι {0} (qubitUnit 0 0 1)) 1 =
        (((∫ t, (W t : ℂ)) - ∫ t, W t * Complex.exp (-(Complex.I * t))) / 2) •
          (ι {0} (qubitUnit 0 0 1) * (1 - (2 : ℂ) • ι {1} (qubitUnit 1 1 1))) ∧
      ∀ n, telescopicPiece hι W coupling {0} (ι {0} (qubitUnit 0 0 1)) (n + 2) = 0 := by
  have f0 : farSites {0, 1} {(0 : ℤ)} 0 = {1} := by
    rw [farSites_zero]
    decide
  have f1 : farSites {0, 1} {(0 : ℤ)} 1 = ∅ := by
    ext z
    rw [mem_farSites]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h⟩ <;> norm_num at h
  have h1 : traceOut hι {1} (ι {0} (qubitUnit 0 0 1) * ι {1} (qubitUnit 1 1 1)) =
      (2 : ℂ)⁻¹ • ι {0} (qubitUnit 0 0 1) := by
    have hc (b : VolumeOp (fun _ : ℤ => 2) {1}) : Commute (ι {0} (qubitUnit 0 0 1)) (ι {1} b) :=
      hι.commute_apply (Finset.disjoint_singleton.2 zero_ne_one) _ b
    rw [(hc _).eq, traceOut_mul hι _ hc]
    congr 1
    simp [qubitUnit, opMatrix_matrixUnit, Matrix.single_apply]
  have h0 : traceOut hι {1} (ι {0} (qubitUnit 0 0 1)) = ι {0} (qubitUnit 0 0 1) :=
    traceOut_of_disjoint hι (Finset.disjoint_singleton.2 zero_ne_one) _
  refine ⟨?_, ?_, fun n => telescopicPiece_eq_zero hι (fun z hz => ⟨0, by simp, ?_⟩) _⟩
  · rw [telescopicPiece, f0, generator_coupling hι hW, map_add, map_smul, map_smul, h0, h1]
    module
  · rw [telescopicPiece, f0, f1, generator_coupling hι hW, traceOut_empty, map_add, map_smul,
      map_smul, h0, h1, mul_sub, mul_one, mul_smul_comm]
    module
  · rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (dist_self _).trans_le (Nat.cast_nonneg _)
    · simp

/-- Example. In the chain of qubits on `ℤ`, averaged over a period of the evolution, the matrix unit
`a = |0⟩⟨1|` of the site `0` has the terms `π a` and `π a (1 - 2 p)`, where `p` is the projection
`|1⟩⟨1|` of the site `1`. -/
theorem exists_qubit_chain : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (W : ℝ → ℝ) (H : VolumeOp (fun _ => 2) {0, 1}) (a : VolumeOp (fun _ => 2) {0})
    (p : VolumeOp (fun _ => 2) {1}), a ≠ 0 ∧ p ≠ 0 ∧ p * p = p ∧
      telescopicPiece hι W H {0} (ι {0} a) 0 = (Real.pi : ℂ) • ι {0} a ∧
      telescopicPiece hι W H {0} (ι {0} a) 1 =
        (Real.pi : ℂ) • (ι {0} a * (1 - (2 : ℂ) • ι {1} p)) ∧
      ∀ n, telescopicPiece hι W H {0} (ι {0} a) (n + 2) = 0 := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (fun _ : ℤ => 2) fun _ => one_le_two
  have hne (x : ℤ) (i j : Fin 2) : qubitUnit x i j ≠ 0 := fun h => by
    have h1 := congrFun (congrFun (congrArg opMatrix h) fun _ => i) fun _ => j
    rw [qubitUnit, opMatrix_matrixUnit] at h1
    simp [opMatrix] at h1
  set W : ℝ → ℝ := (Set.Ioc 0 (2 * Real.pi)).indicator 1 with hWdef
  have hW : Integrable W := (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
  have h0 : ∫ t, (W t : ℂ) = 2 * Real.pi := by
    rw [integral_complex_ofReal, hWdef, integral_indicator_one measurableSet_Ioc]
    simp [Real.pi_pos.le, Measure.real]
  have h1 : ∫ t, W t * Complex.exp (-(Complex.I * t)) = 0 := by
    have h2 : (fun t => W t * Complex.exp (-(Complex.I * t))) =
        (Set.Ioc 0 (2 * Real.pi)).indicator fun t : ℝ => Complex.exp (-Complex.I * t) := by
      ext t
      rw [hWdef, Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp
    rw [h2, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex (neg_ne_zero.2 Complex.I_ne_zero)]
    have h3 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-1, by push_cast; ring⟩
    rw [h3]
    simp
  have h := telescopicPiece_coupling hι hW
  rw [h0, h1, add_zero, sub_zero, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h
  exact ⟨A, _, ι, hι, W, coupling, qubitUnit 0 0 1, qubitUnit 1 1 1, hne _ _ _, hne _ _ _,
    (qubitUnit_mul 1 1 1 1 1).trans (if_pos rfl), h⟩

end Qubits

end Published.Lattice.TelescopicPieceSanity
