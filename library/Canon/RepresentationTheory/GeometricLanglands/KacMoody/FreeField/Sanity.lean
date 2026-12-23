import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField
import Mathlib.Topology.Instances.Rat

noncomputable section

open MvPolynomial Filter Topology

namespace FreeField

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- `T = Σ_{m ≥ 0} (b_{-m-1}/(m+1)) z^m`, so that the exponent of (7.3-6) is `z T`. -/
def screeningTail : PowerSeries (HeisenbergFock k) :=
  PowerSeries.mk fun m => algebraMap ℚ _ (1 / ((m + 1 : ℕ) : ℚ)) * X m

theorem coeff_screeningTail (m : ℕ) :
    PowerSeries.coeff m (screeningTail k) = algebraMap ℚ _ (1 / ((m + 1 : ℕ) : ℚ)) * X m :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_screeningTail : PowerSeries.constantCoeff (screeningTail k) = X 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_screeningTail]
  simp [-RingHom.map_rat_algebraMap]

/-- The exponent of (7.3-6) is `z T`, `T = Σ_{m ≥ 0} (b_{-m-1}/(m+1)) z^m`. -/
theorem screeningExponent_eq : screeningExponent k = PowerSeries.X * screeningTail k := by
  ext n
  cases n with
  | zero => simp [screeningExponent, -RingHom.map_rat_algebraMap]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_screeningTail]
    simp [screeningExponent, -RingHom.map_rat_algebraMap]

/-- `V[n] = Σ_{d ≤ n} (1/d!) [z^{n-d}] T^d`: the exponential, truncated at `zⁿ`. -/
theorem screeningCoeff_eq_sum (n : ℕ) : screeningCoeff k n =
    ∑ d ∈ Finset.range (n + 1), algebraMap ℚ _ (1 / (d.factorial : ℚ)) *
      PowerSeries.coeff (n - d) (screeningTail k ^ d) := by
  have hS : PowerSeries.HasSubst (screeningExponent k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [screeningExponent_eq]; simp)
  have key : ∀ d, PowerSeries.coeff d (PowerSeries.exp (HeisenbergFock k)) •
      PowerSeries.coeff n (screeningExponent k ^ d) = if d ≤ n then
        algebraMap ℚ _ (1 / (d.factorial : ℚ)) * PowerSeries.coeff (n - d) (screeningTail k ^ d)
        else 0 := by
    intro d
    rw [screeningExponent_eq, mul_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_exp,
      smul_eq_mul]
    split_ifs <;> simp [-RingHom.map_rat_algebraMap]
  unfold screeningCoeff screeningSeries
  rw [PowerSeries.coeff_subst' hS, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [key, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]
  · intro d hd
    rw [Function.mem_support, key] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hd (if_neg (by omega))

/-- `V[0] = 1`: the constant term of `exp(Σ_{m>0} (b_{-m}/m) z^m)`. -/
theorem screeningCoeff_zero : screeningCoeff k 0 = 1 := by
  rw [screeningCoeff_eq_sum]
  simp [-RingHom.map_rat_algebraMap]

/-- `V[1] = b_{-1}`: the sign of the exponent in (7.3-6) (`V_{2β}` maps `π_0` to `π_{2β}`). -/
theorem screeningCoeff_one : screeningCoeff k 1 = X 0 := by
  rw [screeningCoeff_eq_sum]
  simp [Finset.sum_range_succ, coeff_screeningTail, -RingHom.map_rat_algebraMap]

/-- `V[2] = (b_{-1}² + b_{-2})/2`: the factor `1/m` in (7.3-6). -/
theorem screeningCoeff_two :
    screeningCoeff k 2 = algebraMap ℚ _ (1 / 2) * (X 0 ^ 2 + X 1) := by
  rw [screeningCoeff_eq_sum]
  simp [Finset.sum_range_succ, constantCoeff_screeningTail, coeff_screeningTail,
    -RingHom.map_rat_algebraMap]
  ring

/-- `V[n]†` on `f` is `-2` times the truncation of `Σ_{m ≥ 0} V[m] ∂f/∂b_{-m-n}` at any
`N ≥ max f.vars + 2`. -/
theorem screeningDagger_apply_eq_sum (n N : ℕ) (f : HeisenbergFock k)
    (hN : f.vars.sup id + 2 ≤ N) :
    screeningDagger k n f = (-2 : k) • screeningDaggerSum k n N f := by
  change (-2 : k) • screeningDaggerSum k n (f.vars.sup id + 2) f = _
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun m hm hm' => ?_
  have hv : m + n - 1 ∉ f.vars := fun hv => by
    have := Finset.le_sup (f := id) hv
    simp only [Finset.mem_range, not_lt] at hm'
    simp only [id] at this
    omega
  rw [pderiv_eq_zero_of_notMem_vars hv, mul_zero, ite_self]

/-- `V[n]† 1 = 0`: `V[n]†` kills the vacuum. -/
theorem screeningDagger_apply_one (n : ℕ) : screeningDagger k n 1 = 0 := by
  rw [screeningDagger_apply_eq_sum k n 2 1 (by simp)]
  simp [screeningDaggerSum]

variable [Nontrivial k]

/-- `V[1]† b_{-1} = -2`: the term `-2 V[0] ∂/∂b_{-1}` of `V[1]†`. -/
theorem screeningDagger_one_X_zero : screeningDagger k 1 (X 0) = C (-2) := by
  rw [screeningDagger_apply_eq_sum k 1 2 _ (by simp)]
  simp [screeningDaggerSum, Finset.sum_range_succ, pderiv_X, screeningCoeff_zero, smul_eq_C_mul]

/-- `V[1]† b_{-2} = -2 b_{-1}`: the term `-2 V[1] ∂/∂b_{-2}` (`m = 1 ≥ n`) of `V[1]†`. -/
theorem screeningDagger_one_X_one : screeningDagger k 1 (X 1) = C (-2) * X 0 := by
  rw [screeningDagger_apply_eq_sum k 1 3 _ (by simp)]
  simp [screeningDaggerSum, Finset.sum_range_succ, pderiv_X, screeningCoeff_one, smul_eq_C_mul]

/-- `V[2]† b_{-1} = 0`: `b_{-1}` is not among the `b_{-m-2}`, `m ≥ 0`. -/
theorem screeningDagger_two_X_zero : screeningDagger k 2 (X 0) = 0 := by
  rw [screeningDagger_apply_eq_sum k 2 2 _ (by simp)]
  simp [screeningDaggerSum, pderiv_X]

/-- `V[2]† b_{-2} = -2`: the term `-2 V[0] ∂/∂b_{-2}` of `V[2]†`. -/
theorem screeningDagger_two_X_one : screeningDagger k 2 (X 1) = C (-2) := by
  rw [screeningDagger_apply_eq_sum k 2 3 _ (by simp)]
  simp [screeningDaggerSum, Finset.sum_range_succ, pderiv_X, screeningCoeff_zero, smul_eq_C_mul]

end FreeField

namespace FeiginFrenkel

section General

variable {k : Type*} [CommRing k] {U : Type*} [AddCommGroup U] [Module k U] [TopologicalSpace U]
  [ContinuousAdd U] [ContinuousConstSMul k U]

/-- For a monotone filtration `U'_n`, `W` is the union of the `W_n`. -/
theorem mem_wUnion_iff {F : ℕ → Submodule k U} (hF : Monotone F) (a : ℤ → U) :
    a ∈ wUnion F ↔ ∃ n, a ∈ wSpace F n := by
  refine Submodule.mem_iSup_of_directed _ (Monotone.directed_le ?_)
  intro n m h b hb
  exact show (∀ i, b i ∈ F m) ∧ _ from ⟨fun i => hF h (hb.1 i), hb.2⟩

end General

/-- `Σ_{i ≥ 0} ζⁱ ∈ W_0` over `U' = ℚ`: coefficients vanishing for `i ≪ 0` tend to `0`. -/
theorem positive_mem_wSpace :
    (fun i : ℤ => if 0 ≤ i then (1 : ℚ) else 0) ∈ wSpace (fun _ : ℕ => (⊤ : Submodule ℚ ℚ)) 0 := by
  show (∀ i, _ ∈ _) ∧ Tendsto _ atBot (𝓝 0)
  refine ⟨fun _ => Submodule.mem_top, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_le_atBot (-1 : ℤ)] with i hi
  rw [if_neg (by omega)]

/-- `Σ_{i ∈ ℤ} ζⁱ ∉ W_0` over `U' = ℚ`: its coefficients do not tend to `0` as `i → -∞`. -/
theorem const_not_mem_wSpace :
    (fun _ : ℤ => (1 : ℚ)) ∉ wSpace (fun _ : ℕ => (⊤ : Submodule ℚ ℚ)) 0 := by
  exact fun h => one_ne_zero (tendsto_const_nhds_iff.mp h.2)

end FeiginFrenkel

namespace FreeField

variable {K : Type*} [Field K] {σ : Type*}

/-- `P = 1`: the state of `Y(a_{β,-1}, z) = a_β(z)` is `a_{β,-1}|0⟩`. -/
theorem vectorFieldState_one (β : σ) :
    vectorFieldState (1 : MvPolynomial (σ × ℕ) K) β =
      Submodule.Quotient.mk (LoopWeylAlgebra.gen K (.inl (β, -1))) := by
  simp [vectorFieldState, aStarEval]

/-- `P = a*_{α,-j}` (i.e. `∂^j a*_α(z)/j!`) gives the state `a*_{α,-j} a_{β,-1}|0⟩`. -/
theorem vectorFieldState_X (α β : σ) (j : ℕ) :
    vectorFieldState (X (α, j) : MvPolynomial (σ × ℕ) K) β =
      Submodule.Quotient.mk (LoopWeylAlgebra.gen K (.inr (α, -(j : ℤ))) *
        LoopWeylAlgebra.gen K (.inl (β, -1))) := by
  simp [vectorFieldState, aStarEval]

/-- `P = 0`: the degenerate case, the zero state. -/
theorem vectorFieldState_zero (β : σ) :
    vectorFieldState (0 : MvPolynomial (σ × ℕ) K) β = 0 := by
  simp [vectorFieldState, aStarEval]

/-- `∂/∂x_i` on `K[x_i]_{i ∈ ℤ ⊕ ℤ}` as a `K`-linear endomorphism. -/
def unitFockD (i : ℤ ⊕ ℤ) : Module.End K (MvPolynomial (ℤ ⊕ ℤ) K) :=
  (pderiv (R := K) i).toLinearMap

/-- `-∂/∂x_i` on `K[x_i]_{i ∈ ℤ ⊕ ℤ}` as a `K`-linear endomorphism. -/
def unitFockN (i : ℤ ⊕ ℤ) : Module.End K (MvPolynomial (ℤ ⊕ ℤ) K) :=
  (-pderiv (R := K) i).toLinearMap

/-- Multiplication by `x_i` on `K[x_i]_{i ∈ ℤ ⊕ ℤ}`. -/
def unitFockX (i : ℤ ⊕ ℤ) : Module.End K (MvPolynomial (ℤ ⊕ ℤ) K) :=
  LinearMap.mulLeft K (X i)

/-- The action of the generators of `A` (`σ = Unit`) on `K[a_n (n < 0), a*_n (n ≤ 0)]`,
the variable `.inl n` being `a_n` and `.inr n` being `a*_n`. -/
def unitWeylAct : (Unit × ℤ) ⊕ (Unit × ℤ) → Module.End K (MvPolynomial (ℤ ⊕ ℤ) K)
  | .inl (_, n) => if n < 0 then unitFockX (.inl n) else unitFockD (.inr (-n))
  | .inr (_, m) => if m ≤ 0 then unitFockX (.inr m) else unitFockN (.inl (-m))

theorem unitFockD_apply (i : ℤ ⊕ ℤ) (f : MvPolynomial (ℤ ⊕ ℤ) K) :
    unitFockD i f = pderiv i f := rfl

theorem unitFockN_apply (i : ℤ ⊕ ℤ) (f : MvPolynomial (ℤ ⊕ ℤ) K) :
    unitFockN i f = -pderiv i f := rfl

theorem unitFockX_apply (i : ℤ ⊕ ℤ) (f : MvPolynomial (ℤ ⊕ ℤ) K) :
    unitFockX i f = X i * f := rfl

theorem unitFock_pderiv_comm (i j : ℤ ⊕ ℤ) (f : MvPolynomial (ℤ ⊕ ℤ) K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have : ⁅pderiv (R := K) i, pderiv (R := K) j⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h := congrArg (fun D : Derivation K _ _ => D f) this
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using h

theorem unitFockD_mul_sub (i j : ℤ ⊕ ℤ) :
    unitFockD (K := K) i * unitFockX j - unitFockX j * unitFockD i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, unitFockD_apply, unitFockX_apply,
    Derivation.leibniz, pderiv_X, smul_eq_mul]
  split_ifs with h <;> simp [h]

theorem unitFockX_mul_sub (i j : ℤ ⊕ ℤ) :
    unitFockX (K := K) j * unitFockN i - unitFockN i * unitFockX j = if i = j then 1 else 0 := by
  rw [← unitFockD_mul_sub]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, unitFockD_apply, unitFockX_apply,
    unitFockN_apply]
  ring

theorem unitFock_commute (i j : ℤ ⊕ ℤ) :
    unitFockX (K := K) i * unitFockX j = unitFockX j * unitFockX i ∧
    unitFockD (K := K) i * unitFockD j = unitFockD j * unitFockD i ∧
    unitFockN (K := K) i * unitFockN j = unitFockN j * unitFockN i ∧
    unitFockD (K := K) i * unitFockN j = unitFockN j * unitFockD i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun f => ?_ <;>
    simp only [Module.End.mul_apply, unitFockD_apply, unitFockX_apply, unitFockN_apply, map_neg,
      neg_neg, unitFock_pderiv_comm i j]
  ring

theorem unitFock_commute_ne (i j : ℤ ⊕ ℤ) (h : i ≠ j) :
    unitFockX (K := K) j * unitFockD i = unitFockD i * unitFockX j ∧
    unitFockX (K := K) j * unitFockN i = unitFockN i * unitFockX j := by
  have h1 := unitFockD_mul_sub (K := K) i j
  have h2 := unitFockX_mul_sub (K := K) i j
  rw [if_neg h, sub_eq_zero] at h1 h2
  exact ⟨h1.symm, h2⟩

open LoopWeylAlgebra in
/-- The polynomial realisation `A → End K[a_n (n < 0), a*_n (n ≤ 0)]` for `σ = Unit`. -/
def unitWeylRep : LoopWeylAlgebra K Unit →ₐ[K] Module.End K (MvPolynomial (ℤ ⊕ ℤ) K) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K unitWeylAct, fun s t h => by
    induction h with
    | a_aStar_self α n m =>
      rw [show FreeAlgebra.lift K unitWeylAct (if n + m = 0 then 1 else 0) =
        if n + m = 0 then 1 else 0 by split_ifs <;> simp]
      simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, unitWeylAct]
      by_cases hn : n < 0 <;> by_cases hm : m ≤ 0 <;> simp only [hn, hm, if_true, if_false]
      · rw [(unitFock_commute _ _).1, sub_self, if_neg (by omega)]
      · rw [unitFockX_mul_sub]
        exact if_congr (by simp; omega) rfl rfl
      · rw [unitFockD_mul_sub]
        exact if_congr (by simp; omega) rfl rfl
      · rw [(unitFock_commute _ _).2.2.2, sub_self, if_neg (by omega)]
    | a_aStar_ne α β h => exact absurd (Subsingleton.elim α β) h
    | same x y h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rcases x with ⟨_, n⟩ | ⟨_, n⟩ <;> rcases y with ⟨_, m⟩ | ⟨_, m⟩
      · simp only [unitWeylAct]
        split_ifs
        · exact (unitFock_commute _ _).1
        · refine (unitFock_commute_ne (K := K) _ _ ?_).1; simp
        · refine ((unitFock_commute_ne (K := K) _ _ ?_).1).symm; simp
        · exact (unitFock_commute _ _).2.1
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · simp only [unitWeylAct]
        split_ifs
        · exact (unitFock_commute _ _).1
        · refine (unitFock_commute_ne (K := K) _ _ ?_).2; simp
        · refine ((unitFock_commute_ne (K := K) _ _ ?_).2).symm; simp
        · exact (unitFock_commute _ _).2.2.1⟩

theorem unitWeylRep_gen (x : (Unit × ℤ) ⊕ (Unit × ℤ)) :
    unitWeylRep (K := K) (LoopWeylAlgebra.gen K x) = unitWeylAct x := by
  simp [unitWeylRep, LoopWeylAlgebra.gen, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem unitWeylRep_apply_one_of_mem (y : LoopWeylAlgebra K Unit)
    (hy : y ∈ LoopWeylAlgebra.vacuumIdeal K (LoopWeylAlgebra.fockAnnihilators Unit)) :
    unitWeylRep y 1 = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [unitWeylRep_gen]
    rcases x with ⟨_, n⟩ | ⟨_, m⟩
    · have hn : 0 ≤ n := hx
      simp [unitWeylAct, unitFockD_apply, not_lt.mpr hn]
    · have hm : 0 < m := hx
      simp [unitWeylAct, unitFockN_apply, not_le.mpr hm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

/-- `σ = Unit`: `a_{-1}|0⟩ ≠ 0` in `M_𝔤`; the realisation sends it to `x_{.inl (-1)}`. -/
theorem vectorFieldState_one_ne_zero :
    vectorFieldState (1 : MvPolynomial (Unit × ℕ) K) () ≠ 0 := by
  intro h
  simp only [vectorFieldState, aStarEval, map_one, OneMemClass.coe_one, one_mul,
    Submodule.Quotient.mk_eq_zero] at h
  have := unitWeylRep_apply_one_of_mem _ h
  rw [unitWeylRep_gen] at this
  simp [unitWeylAct, unitFockX_apply] at this

end FreeField
