/-
Tests for finite von Neumann algebras and the 2-norm of a trace.
-/
import Canon.Lemmas.Links2.FiniteTower.VonNeumannAlgebra
import Canon.Lemmas.Links2.VonNeumann.ConvergentSequence
import Canon.Lemmas.Links2.VonNeumann.FiniteOfTrace
import Canon.Published2.FiniteVonNeumann

/-!
# Tests for finite von Neumann algebras and the 2-norm of a trace

* The 2-norm is the norm of the Hilbert space of the trace, and vanishes only at zero.
* The complex numbers, and every von Neumann algebra of operators with a faithful normal tracial
  state, are finite von Neumann algebras; among them is the hyperfinite factor of type II₁.
* The C*-algebra of the convergent sequences of complex numbers has a faithful tracial state, and it
  is not a finite von Neumann algebra.
-/

noncomputable section

namespace Published2.FiniteVonNeumannSanity

open Filter ConvergentSequence
open scoped ComplexOrder Topology

/-! ### The 2-norm -/

section TwoNorm

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)

/-- The 2-norm is the norm of the Hilbert space of the tracial state. -/
theorem norm_toL2 (a : A) : ‖τ.toL2 a‖ = τ.twoNorm a := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), AdmissibleFunctional.inner_toL2]
  rfl

/-- The unit has 2-norm one. -/
theorem twoNorm_one : τ.twoNorm 1 = 1 := by
  simp [TracialState.twoNorm, τ.map_one]

/-- The involution preserves the 2-norm. -/
theorem twoNorm_star (a : A) : τ.twoNorm (star a) = τ.twoNorm a := by
  rw [TracialState.twoNorm, TracialState.twoNorm, star_star, τ.map_mul_comm]

/-- The triangle inequality. -/
theorem twoNorm_add_le (a b : A) : τ.twoNorm (a + b) ≤ τ.twoNorm a + τ.twoNorm b := by
  rw [← norm_toL2, ← norm_toL2, ← norm_toL2, map_add]
  exact norm_add_le _ _

/-- The 2-norm of a multiple. -/
theorem twoNorm_smul (c : ℂ) (a : A) : τ.twoNorm (c • a) = ‖c‖ * τ.twoNorm a := by
  rw [← norm_toL2, ← norm_toL2, map_smul]
  exact norm_smul _ _

/-- The 2-norm of a difference does not depend on the order. -/
theorem twoNorm_sub_comm (a b : A) : τ.twoNorm (a - b) = τ.twoNorm (b - a) := by
  rw [← norm_toL2, ← norm_toL2, map_sub, map_sub]
  exact norm_sub_rev _ _

end TwoNorm

/-- In a finite von Neumann algebra only zero has 2-norm zero. -/
theorem twoNorm_eq_zero_iff {M : Type*} [CStarAlgebra M] (V : FiniteVonNeumannAlgebra M) (a : M) :
    V.twoNorm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have h1 := (Complex.lt_def.1 (V.pos a ha)).1
    exact absurd h (Real.sqrt_pos.2 h1).ne'
  · rintro rfl
    simp [TracialState.twoNorm]

/-! ### Examples -/

/-- The identity is a tracial state of the complex numbers. -/
def complexTrace : TracialState ℂ where
  toLinearMap := LinearMap.id
  nonneg a := star_mul_self_nonneg a
  bounded a := ⟨‖a‖ ^ 2, fun b => le_of_eq (by
    have h : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul' a]
      rfl
    rw [h, LinearMap.id_apply, LinearMap.id_apply, star_mul]
    ring)⟩
  map_one := rfl
  map_mul_comm := mul_comm

/-- On the complex numbers the 2-norm is the absolute value. -/
theorem twoNorm_complexTrace (a : ℂ) : complexTrace.twoNorm a = ‖a‖ := by
  have h : (complexTrace (star a * a)).re = ‖a‖ ^ 2 := by
    have h1 : complexTrace (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul' a]
      rfl
    rw [h1, Complex.ofReal_re]
  rw [TracialState.twoNorm, h, Real.sqrt_sq (norm_nonneg a)]

/-- The complex numbers are a finite von Neumann algebra. -/
def complex : FiniteVonNeumannAlgebra ℂ where
  toTracialState := complexTrace
  pos a ha := by
    refine lt_of_le_of_ne (star_mul_self_nonneg a) fun h => ha ?_
    exact (CStarRing.star_mul_self_eq_zero_iff a).1 h.symm
  complete u hu hc := by
    simp only [twoNorm_complexTrace] at hc ⊢
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hc ε hε
      exact ⟨N, fun i hi j hj => (dist_eq_norm _ _).trans_lt (hN i hi j hj)⟩ : CauchySeq u)
    exact ⟨a, le_of_tendsto ha.norm (Eventually.of_forall hu),
      tendsto_iff_norm_sub_tendsto_zero.1 ha⟩

/-- There is a finite von Neumann algebra structure on the complex numbers. -/
theorem nonempty_complex : Nonempty (FiniteVonNeumannAlgebra ℂ) := ⟨complex⟩

attribute [local instance] VonNeumann.cstarAlgebra in
/-- Every von Neumann algebra of operators with a faithful normal tracial state is a finite von
Neumann algebra, with the restriction of this state as its trace. -/
theorem exists_of_isTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} (h : M.IsTrace τ) :
    ∃ V : FiniteVonNeumannAlgebra M.toStarSubalgebra, ∀ x : M.toStarSubalgebra,
      V.toTracialState x = τ x :=
  ⟨FiniteVonNeumannAlgebra.ofIsTrace h, fun _ => rfl⟩

attribute [local instance] VonNeumann.cstarAlgebra in
/-- The hyperfinite factor of type II₁, which the algebras of `k ^ n × k ^ n` matrices generate for
`k ≥ 2`, is a finite von Neumann algebra. Its trace is the normalised trace on these matrices. -/
theorem exists_hyperfinite (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (FiniteTower.matrices ι).vonNeumannAlgebra.IsIIOneFactor ∧
      ∃ V : FiniteVonNeumannAlgebra (FiniteTower.matrices ι).vonNeumannAlgebra.toStarSubalgebra,
        ∀ n a, V.toTracialState ⟨_, (FiniteTower.matrices ι).leftMul_mem
          ((FiniteTower.matrices ι).toUnion n a)⟩ = (FiniteTower.matrices ι).tr n a := by
  obtain ⟨V, hV⟩ := exists_of_isTrace (FiniteTower.matrices ι).isTrace_vonNeumannAlgebra
  exact ⟨FiniteTower.isIIOneFactor_matrices ι, V, fun n a =>
    (hV _).trans ((FiniteTower.matrices ι).inner_leftMul n a)⟩

/-! ### A C*-algebra that is not a finite von Neumann algebra -/

/-- The convergent sequence that is one on the finite set `s` and zero elsewhere. -/
def proj (s : Finset ℕ) : C(OnePoint ℕ, ℂ) where
  toFun := Set.indicator ((↑) '' (s : Set ℕ)) 1
  continuous_toFun := by
    have h1 : IsOpen ((↑) '' (s : Set ℕ) : Set (OnePoint ℕ)) :=
      OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
    have h2 : IsClosed ((↑) '' (s : Set ℕ) : Set (OnePoint ℕ)) :=
      (s.finite_toSet.image _).isClosed
    exact continuous_one.indicator (by simp [IsClopen.frontier_eq ⟨h2, h1⟩])

/-- The terms of the sequence. -/
theorem proj_coe (s : Finset ℕ) (n : ℕ) : proj s n = if n ∈ s then 1 else 0 := by
  classical
  refine (Set.indicator_apply _ _ _).trans ?_
  simp

/-- The limit of the sequence. -/
theorem proj_infty (s : Finset ℕ) : proj s OnePoint.infty = 0 := by
  simp [proj]

/-- The sequence is real. -/
theorem star_proj (s : Finset ℕ) : star (proj s) = proj s :=
  ext_coe (fun n => by simp [proj_coe, apply_ite (starRingEnd ℂ)]) (by simp [proj_infty])

/-- The sequence is a projection. -/
theorem star_proj_mul_proj (s : Finset ℕ) : star (proj s) * proj s = proj s := by
  rw [star_proj]
  exact ext_coe (fun n => by simp [proj_coe]) (by simp [proj_infty])

/-- The difference of two such sequences. -/
theorem proj_sub_proj {s t : Finset ℕ} (h : s ⊆ t) : proj t - proj s = proj (t \ s) :=
  ext_coe (fun n => by
    by_cases hs : n ∈ s
    · simp [proj_coe, hs, h hs]
    · simp [proj_coe, hs]) (by simp [proj_infty])

/-- The 2-norm of a convergent sequence bounds each of its terms. -/
theorem norm_mul_twoNorm_le (τ : TracialState C(OnePoint ℕ, ℂ)) (b : C(OnePoint ℕ, ℂ)) (n : ℕ) :
    ‖b n‖ * τ.twoNorm (proj {n}) ≤ τ.twoNorm b := by
  have h2 : star b * b = star (b n • proj {n}) * (b n • proj {n}) +
      star (b - b n • proj {n}) * (b - b n • proj {n}) :=
    ext_coe (fun m => by
      by_cases h : m = n
      · simp [proj_coe, h, mul_comm]
      · simp [proj_coe, h]) (by simp [proj_infty])
  rw [← twoNorm_smul]
  refine Real.sqrt_le_sqrt ?_
  rw [h2, map_add, Complex.add_re]
  exact le_add_of_nonneg_right (Complex.le_def.1 (τ.nonneg _)).1

/-- Convergence in the 2-norm of a faithful trace implies convergence of the terms. -/
theorem apply_eq_of_tendsto (V : FiniteVonNeumannAlgebra C(OnePoint ℕ, ℂ))
    {u : ℕ → C(OnePoint ℕ, ℂ)} {a : C(OnePoint ℕ, ℂ)}
    (ha : Tendsto (fun k => V.twoNorm (u k - a)) atTop (𝓝 0)) (n : ℕ) {c : ℂ}
    (hc : ∀ᶠ k in atTop, u k n = c) : a n = c := by
  have h1 : ‖c - a n‖ * V.twoNorm (proj {n}) ≤ 0 :=
    ge_of_tendsto ha (hc.mono fun k hk => by
      rw [← hk]
      exact norm_mul_twoNorm_le V.toTracialState (u k - a) n)
  have h2 : 0 < V.twoNorm (proj {n}) := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
    have h4 := congrArg (fun f : C(OnePoint ℕ, ℂ) => f n)
      ((twoNorm_eq_zero_iff V (proj {n})).1 h.symm)
    simp [proj_coe] at h4
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h1 h2))).symm

/-- The sequence `1, 0, 1, 0, …` does not converge. -/
theorem exists_apply_ne (a : C(OnePoint ℕ, ℂ)) : ∃ n : ℕ, a n ≠ if Even n then 1 else 0 := by
  by_contra! h
  have h0 : a OnePoint.infty = 1 :=
    tendsto_nhds_unique ((tendsto_apply a).comp (tendsto_id.const_mul_atTop' two_pos))
      (tendsto_const_nhds.congr fun n => by simp [h])
  have h1 : a OnePoint.infty = 0 :=
    tendsto_nhds_unique ((tendsto_apply a).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos)))
      (tendsto_const_nhds.congr fun n => by
        simp [h, Nat.not_even_iff_odd.2 (odd_two_mul_add_one n)])
  exact one_ne_zero (h0.symm.trans h1)

/-- The C*-algebra of convergent sequences has a faithful tracial state. -/
theorem exists_faithful : ∃ τ : TracialState C(OnePoint ℕ, ℂ), ∀ f ≠ 0, 0 < τ (star f * f) :=
  ⟨ConvergentSequence.tracialState, fun _ => tracialState_pos⟩

/-- The C*-algebra of convergent sequences is not a finite von Neumann algebra, for any trace. -/
theorem isEmpty_convergent : IsEmpty (FiniteVonNeumannAlgebra C(OnePoint ℕ, ℂ)) := by
  refine ⟨fun V => ?_⟩
  let s : ℕ → Finset ℕ := fun k => (Finset.range k).filter Even
  have hs : Monotone s := fun i j h =>
    Finset.filter_subset_filter _ (Finset.range_mono h)
  -- the traces of the projections onto the even terms below `k` form a Cauchy sequence
  let r : ℕ → ℝ := fun k => (V.toTracialState (proj (s k))).re
  have hsub : ∀ {i j}, i ≤ j → (V.toTracialState (star (proj (s j) - proj (s i)) *
      (proj (s j) - proj (s i)))).re = r j - r i := fun {i j} hij => by
    rw [proj_sub_proj (hs hij), star_proj_mul_proj, ← proj_sub_proj (hs hij), map_sub,
      Complex.sub_re]
  have hmono : Monotone r := fun i j hij => by
    have h := (Complex.le_def.1 (V.nonneg (proj (s j) - proj (s i)))).1
    exact sub_nonneg.1 (h.trans_eq (hsub hij))
  have hle : ∀ k, r k ≤ 1 := fun k => by
    have h1 : star (1 - proj (s k)) * (1 - proj (s k)) = 1 - proj (s k) := by
      rw [star_sub, star_one, sub_mul, one_mul, mul_sub, mul_one, star_proj_mul_proj, star_proj,
        sub_self, sub_zero]
    have h2 := V.nonneg (1 - proj (s k))
    rw [h1, map_sub, V.map_one] at h2
    exact sub_nonneg.1 ((Complex.le_def.1 h2).1.trans_eq (by simp [r]))
  have hcauchy : CauchySeq r :=
    (tendsto_atTop_ciSup hmono ⟨1, by rintro - ⟨k, rfl⟩; exact hle k⟩).cauchySeq
  have hnorm : ∀ {i j}, i ≤ j → V.twoNorm (proj (s j) - proj (s i)) = √(r j - r i) :=
    fun hij => congrArg Real.sqrt (hsub hij)
  obtain ⟨a, -, ha⟩ := V.complete (fun k => proj (s k))
    (fun k => (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
      induction x using OnePoint.rec with
      | infty => simp [proj_infty]
      | coe n =>
        rw [proj_coe]
        split_ifs <;> simp) fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy (ε ^ 2) (by positivity)
    have key : ∀ i ≥ N, ∀ j ≥ i, V.twoNorm (proj (s j) - proj (s i)) < ε := fun i hi j hj => by
      rw [hnorm hj, Real.sqrt_lt' hε]
      exact (le_abs_self _).trans_lt (hN j (hi.le.trans hj) i hi)
    refine ⟨N, fun i hi j hj => ?_⟩
    rcases le_total i j with h | h
    · rw [twoNorm_sub_comm]
      exact key i hi j h
    · exact key j hj i h
  -- the terms of a limit would be those of the sequence `1, 0, 1, 0, …`
  obtain ⟨n, hn⟩ := exists_apply_ne a
  exact hn (apply_eq_of_tendsto V ha n (eventually_atTop.2 ⟨n + 1, fun k hk => by
    simp [proj_coe, s, Nat.lt_of_succ_le hk]⟩))

end Published2.FiniteVonNeumannSanity

end
