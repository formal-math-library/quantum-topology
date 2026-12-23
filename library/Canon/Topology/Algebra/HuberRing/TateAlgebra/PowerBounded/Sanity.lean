import Canon.Topology.Algebra.HuberRing.TateAlgebra.PowerBounded
import Canon.AlgebraicGeometry.RigidAnalytic.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.UniformConvergence

universe u v

namespace TateAlgebraPowerBoundedSanity

open Filter Topology Pointwise

/-- A complete nontrivially normed field with an ultrametric norm is a nonarchimedean field. -/
theorem isNonarchimedeanField_of_normed (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : IsNonarchimedeanField K := by
  have hv : ∀ a : K, NormedField.toAbsoluteValue K a = ‖a‖ := fun _ => rfl
  refine ⟨⟨NormedField.toAbsoluteValue K, IsUltrametricDist.isNonarchimedean_norm, ?_,
    fun x => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨x, ne_of_apply_ne norm (by rw [norm_zero]; exact (zero_lt_one.trans hx).ne'),
      by rw [hv]; exact hx.ne'⟩
  · convert Metric.nhds_basis_ball (x := x) using 1
    ext ε y
    simp only [hv, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  · exact cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => by
        simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `ℚ_p` with the `p`-adic absolute value is a nonarchimedean field. -/
instance isNonarchimedeanField_padic : IsNonarchimedeanField ℚ_[p] :=
  isNonarchimedeanField_of_normed ℚ_[p]

/-- In `ℚ_p`, the multiple `a • ℤ_p` (`a ≠ 0`) is the closed ball of radius `‖a‖`. -/
theorem smul_padicInt (a : ℚ_[p]) (ha : a ≠ 0) :
    a • (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 ‖a‖ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha, mem_closedBall_zero_iff, SetLike.mem_coe,
    PadicInt.mem_subring_iff, smul_eq_mul, norm_mul, norm_inv,
    inv_mul_le_one₀ (norm_pos_iff.2 ha)]

/-- In `ℚ_p`, the sets `a • ℤ_p`, `a ≠ 0`, form a basis of the neighbourhoods of `0`. -/
theorem hasBasis_padicInt :
    (𝓝 (0 : ℚ_[p])).HasBasis (fun a : ℚ_[p] => a ≠ 0)
      (fun a => a • (PadicInt.subring p : Set ℚ_[p])) := by
  refine (Metric.nhds_basis_closedBall (x := (0 : ℚ_[p]))).to_hasBasis (fun ε hε => ?_)
    (fun a ha => ⟨‖a‖, norm_pos_iff.2 ha, (smul_padicInt p a ha).ge⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ_[p]) ^ n, pow_ne_zero n hp, ?_⟩
  rw [smul_padicInt p _ (pow_ne_zero n hp)]
  exact Metric.closedBall_subset_closedBall (by rw [norm_pow]; exact hn.le)

/-- `ℚ_p` is a Tate `ℚ_p`-algebra, with `R₀ = ℤ_p`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6 (i), pdf p. 8. -/
theorem isTateAlgebra_padic : IsTateAlgebra ℚ_[p] ℚ_[p] :=
  ⟨inferInstance, inferInstance, PadicInt.subring p, hasBasis_padicInt p,
    fun _ ha => IsTateAlgebra.isOpen_smul_of_hasBasis (hasBasis_padicInt p) ha⟩

/-- The module's `IsTateAlgebra.isTateRing` at `ℚ_p`: `ℚ_p` is a Tate ring. -/
theorem isTateRing_padic : IsTateRing ℚ_[p] :=
  (isTateAlgebra_padic p).isTateRing

/-- The printed `R°` of `ℚ_p`, formed through `IsTateAlgebra.nonarchimedeanRing`, is `ℤ_p`: an
element is power-bounded iff its norm is at most `1`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6 (i), pdf p. 8. -/
theorem coe_powerBoundedSubring_padic :
    (@powerBoundedSubring ℚ_[p] _ _ (isTateAlgebra_padic p).nonarchimedeanRing : Set ℚ_[p]) =
      (PadicInt.subring p : Set ℚ_[p]) := by
  rw [IsTateAlgebra.coe_powerBoundedSubring (isTateAlgebra_padic p) (hasBasis_padicInt p)]
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, PadicInt.mem_subring_iff]
  constructor
  · rintro ⟨a, ha, hsub⟩
    by_contra hx
    rw [not_le] at hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ hx
    have hmem := hsub ⟨n, rfl⟩
    rw [smul_padicInt p a ha, mem_closedBall_zero_iff, norm_pow] at hmem
    exact absurd hmem (not_le.2 hn)
  · intro hx
    refine ⟨1, one_ne_zero, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [smul_padicInt p 1 one_ne_zero, mem_closedBall_zero_iff, norm_one, norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx

/-- `p⁻¹` is not power-bounded in `ℚ_p`: it lies outside the printed `R°`. -/
theorem inv_p_not_mem_powerBoundedSubring :
    (p : ℚ_[p])⁻¹ ∉
      (@powerBoundedSubring ℚ_[p] _ _ (isTateAlgebra_padic p).nonarchimedeanRing : Set ℚ_[p]) := by
  rw [coe_powerBoundedSubring_padic, SetLike.mem_coe, PadicInt.mem_subring_iff, norm_inv,
    Padic.norm_p, inv_inv, not_le]
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- `1 + p` is power-bounded in `ℚ_p`: it lies in the printed `R°`. -/
theorem one_add_p_mem_powerBoundedSubring :
    (1 + p : ℚ_[p]) ∈
      (@powerBoundedSubring ℚ_[p] _ _ (isTateAlgebra_padic p).nonarchimedeanRing : Set ℚ_[p]) := by
  rw [coe_powerBoundedSubring_padic, SetLike.mem_coe, PadicInt.mem_subring_iff]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_one]
  · exact (Padic.norm_p_lt_one (p := p)).le

/-- Printed boundedness asks `M ⊆ a • R₀` for SOME `a ≠ 0`, not `M ⊆ R₀`: the set `{p⁻¹}` is
bounded in `ℚ_p` although `p⁻¹ ∉ ℤ_p`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6 (i), pdf p. 8. -/
theorem isBounded_singleton_inv_p :
    TopologicalRing.IsBounded ({(p : ℚ_[p])⁻¹} : Set ℚ_[p]) ∧
      (p : ℚ_[p])⁻¹ ∉ (PadicInt.subring p : Set ℚ_[p]) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(IsTateAlgebra.isBounded_iff (hasBasis_padicInt p) _).2
    ⟨(p : ℚ_[p])⁻¹, inv_ne_zero hp, ?_⟩, ?_⟩
  · rintro _ rfl
    exact Set.mem_smul_set.2 ⟨1, (PadicInt.subring p).one_mem, by rw [smul_eq_mul, mul_one]⟩
  · rw [SetLike.mem_coe, PadicInt.mem_subring_iff, norm_inv, Padic.norm_p, inv_inv, not_le]
    exact_mod_cast (Fact.out : p.Prime).one_lt

/-- The powers of `p⁻¹` form no bounded subset of `ℚ_p`. -/
theorem not_isBounded_range_inv_p_pow :
    ¬ TopologicalRing.IsBounded (Set.range ((p : ℚ_[p])⁻¹ ^ · : ℕ → ℚ_[p])) := by
  intro h
  have hx : (p : ℚ_[p])⁻¹ ∈
      (@powerBoundedSubring ℚ_[p] _ _ (isTateAlgebra_padic p).nonarchimedeanRing : Set ℚ_[p]) :=
    h
  exact inv_p_not_mem_powerBoundedSubring p hx

end Padic

section General

variable {k : Type u} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k]

/-- A strongly noetherian Tate `k`-algebra (whose ⸤Tate `k`-algebra⸥ is written inline as a Tate
ring with continuous structure map) is a Tate `k`-algebra in the class's sense. -/
theorem isTateAlgebra_of_isStronglyNoetherianTateAlgebra {R : Type v} [CommRing R] [Algebra k R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [h : IsStronglyNoetherianTateAlgebra k R] : IsTateAlgebra k R :=
  IsTateAlgebra.iff_isTateRing_and_continuous.2 ⟨h.isTateRing, h.continuous_algebraMap⟩

/-- For a topological ring `R`, continuity of the scalar action `k × R → R` (the class's reading
of ⸤topological `k`-algebra⸥) is continuity of the structure map `k → R`. -/
theorem continuousSMul_iff_continuous_algebraMap {R : Type v} [CommRing R] [TopologicalSpace R]
    [Algebra k R] [IsTopologicalRing R] :
    ContinuousSMul k R ↔ Continuous (algebraMap k R) :=
  ⟨fun _ => continuous_algebraMap k R, continuousSMul_of_algebraMap k R⟩

theorem isTateAlgebra_iff_isHuberRing_and_continuous {R : Type v} [CommRing R]
    [TopologicalSpace R] [Algebra k R] :
    IsTateAlgebra k R ↔ IsHuberRing R ∧ Continuous (algebraMap k R) := by
  rw [IsTateAlgebra.iff_isTateRing_and_continuous]
  exact ⟨fun h => ⟨h.1.toIsHuberRing, h.2⟩,
    fun h => IsTateAlgebra.iff_isTateRing_and_continuous.1 (IsTateAlgebra.of_isHuberRing h.1 h.2)⟩

end General

section Disc

open MvPowerSeries

variable {k : Type u} [NormedField k] [IsUltrametricDist k] {σ : Type v}

/-- Over an ultrametric normed field, if all coefficients of `f` have norm at most `a` and all
coefficients of `g` norm at most `b`, all coefficients of `f g` have norm at most `a b`. -/
theorem norm_coeff_mul_le {f g : MvPowerSeries σ k} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ m, ‖coeff m f‖ ≤ a) (hg : ∀ m, ‖coeff m g‖ ≤ b) (m : σ →₀ ℕ) :
    ‖coeff m (f * g)‖ ≤ a * b := by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

variable (k σ) in
def coeffHom : tateAlgebra k σ →+ UniformFun (σ →₀ ℕ) k where
  toFun f := UniformFun.ofFun fun t => coeff t (f : MvPowerSeries σ k)
  map_zero' := by
    funext t
    exact map_zero (coeff (R := k) t)
  map_add' f g := by
    funext t
    exact map_add (coeff (R := k) t) _ _

/-- `k⟨T⟩` is a topological additive group. -/
theorem isTopologicalAddGroup_tateAlgebra : IsTopologicalAddGroup (tateAlgebra k σ) :=
  IsInducing.topologicalAddGroup (coeffHom k σ) ⟨rfl⟩

/-- The neighbourhoods of `0` in `k⟨T⟩`: for `ε > 0`, the sets of series all of whose
coefficients have norm below `ε` form a basis. -/
theorem hasBasis_nhds_zero_tateAlgebra :
    (𝓝 (0 : tateAlgebra k σ)).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {f : tateAlgebra k σ | ∀ m, ‖coeff m (f : MvPowerSeries σ k)‖ < ε}) := by
  have h := (UniformFun.hasBasis_nhds_of_basis (σ →₀ ℕ) k (coeffHom k σ 0)
    Metric.uniformity_basis_dist).comap (coeffHom k σ)
  rw [← nhds_induced] at h
  refine h.to_hasBasis (fun ε hε => ⟨ε, hε, fun f hf m => ?_⟩)
    (fun ε hε => ⟨ε, hε, fun f hf => ?_⟩)
  · change dist (coeff m ((0 : tateAlgebra k σ) : MvPowerSeries σ k))
      (coeff m (f : MvPowerSeries σ k)) < ε
    simpa [dist_eq_norm] using hf m
  · intro m
    have h1 : dist (coeff m ((0 : tateAlgebra k σ) : MvPowerSeries σ k))
        (coeff m (f : MvPowerSeries σ k)) < ε := hf m
    simpa [dist_eq_norm] using h1

/-- The coefficients of an element of `k⟨T⟩` are bounded (they tend to `0`). -/
theorem exists_bound_tateAlgebra (f : tateAlgebra k σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, ‖coeff m (f : MvPowerSeries σ k)‖ ≤ C := by
  have h : IsRestricted (1 : σ → ℝ) (f : MvPowerSeries σ k) := f.2
  have h' : Tendsto (fun m => ‖coeff m (f : MvPowerSeries σ k)‖) cofinite (𝓝 0) := by
    simpa [IsRestricted, Finsupp.prod] using h
  obtain ⟨C, hC⟩ := h'.bddAbove_range_of_cofinite
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun m => ?_⟩
  exact (hC ⟨m, rfl⟩).trans (le_max_left _ _)

theorem isTopologicalRing_tateAlgebra : IsTopologicalRing (tateAlgebra k σ) := by
  have := isTopologicalAddGroup_tateAlgebra (k := k) (σ := σ)
  have hB := hasBasis_nhds_zero_tateAlgebra (k := k) (σ := σ)
  refine IsTopologicalRing.of_addGroup_of_nhds_zero ?_ (fun x₀ => ?_) (fun x₀ => ?_)
  · rw [hB.prod_self.tendsto_iff hB]
    intro ε hε
    refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun x hx m => ?_⟩
    have hδ0 : 0 ≤ min 1 (ε / 2) := le_of_lt (lt_min one_pos (half_pos hε))
    have h1 := norm_coeff_mul_le hδ0 hδ0 (fun m => (hx.1 m).le) (fun m => (hx.2 m).le) m
    have h2 : min 1 (ε / 2) * min 1 (ε / 2) ≤ ε / 2 :=
      (mul_le_of_le_one_left hδ0 (min_le_left _ _)).trans (min_le_right _ _)
    exact lt_of_le_of_lt (h1.trans h2) (half_lt_self hε)
  · obtain ⟨C, hC0, hC⟩ := exists_bound_tateAlgebra x₀
    rw [hB.tendsto_iff hB]
    intro ε hε
    refine ⟨ε / (2 * C), by positivity, fun x hx m => ?_⟩
    have h1 := norm_coeff_mul_le hC0.le (by positivity) hC (fun m => (hx m).le) m
    have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
    exact lt_of_le_of_lt (h1.trans h2.le) (half_lt_self hε)
  · obtain ⟨C, hC0, hC⟩ := exists_bound_tateAlgebra x₀
    rw [hB.tendsto_iff hB]
    intro ε hε
    refine ⟨ε / (2 * C), by positivity, fun x hx m => ?_⟩
    have h1 := norm_coeff_mul_le (by positivity) hC0.le (fun m => (hx m).le) hC m
    have h2 : ε / (2 * C) * C = ε / 2 := by field_simp
    exact lt_of_le_of_lt (h1.trans h2.le) (half_lt_self hε)

variable (k σ) in
/-- The subring `k°⟨T⟩` of `k⟨T⟩`: the series all of whose coefficients have norm at most `1`
(for `k = ℚ_p`, the series with coefficients in `ℤ_p`). -/
def unitBall : Subring (tateAlgebra k σ) where
  carrier := {f | ∀ m, ‖coeff m (f : MvPowerSeries σ k)‖ ≤ 1}
  one_mem' := by
    classical
    intro m
    simp only [Subalgebra.coe_one, coeff_one]
    split_ifs <;> simp
  mul_mem' := by
    intro f g hf hg m
    have := norm_coeff_mul_le zero_le_one zero_le_one hf hg m
    rw [one_mul] at this
    simpa using this
  zero_mem' := by
    intro m
    simp
  add_mem' := by
    intro f g hf hg m
    simp only [Subalgebra.coe_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))
  neg_mem' := by
    intro f hf m
    simpa using hf m

/-- The coefficients of `a • f` in `k⟨T⟩` are `a` times those of `f`. -/
theorem coeff_smul_tateAlgebra (a : k) (f : tateAlgebra k σ) (m : σ →₀ ℕ) :
    coeff m ((a • f : tateAlgebra k σ) : MvPowerSeries σ k) =
      a * coeff m (f : MvPowerSeries σ k) := by
  simp

end Disc

section DiscNontrivial

open MvPowerSeries

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] {σ : Type v}

/-- The sets `a • k°⟨T⟩`, `a ≠ 0`, form a basis of the neighbourhoods of `0` in `k⟨T⟩`. -/
theorem hasBasis_smul_unitBall :
    (𝓝 (0 : tateAlgebra k σ)).HasBasis (fun a : k => a ≠ 0)
      (fun a => a • (unitBall k σ : Set (tateAlgebra k σ))) := by
  refine hasBasis_nhds_zero_tateAlgebra.to_hasBasis (fun ε hε => ?_) (fun a ha => ?_)
  · obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt k hε
    refine ⟨a, norm_pos_iff.1 ha0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ m
    rw [coeff_smul_tateAlgebra, norm_mul]
    calc ‖a‖ * ‖coeff m (f : MvPowerSeries σ k)‖ ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (hf m) (norm_nonneg a)
      _ < ε := by rwa [mul_one]
  · refine ⟨‖a‖, norm_pos_iff.2 ha, fun f hf => ?_⟩
    refine ⟨a⁻¹ • f, fun m => ?_, smul_inv_smul₀ ha f⟩
    rw [coeff_smul_tateAlgebra, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hf m).le (norm_nonneg a)

/-- The structure map `k → k⟨T⟩` (constant series) is continuous. -/
theorem continuous_algebraMap_tateAlgebra : Continuous (algebraMap k (tateAlgebra k σ)) := by
  classical
  have := isTopologicalAddGroup_tateAlgebra (k := k) (σ := σ)
  refine continuous_of_continuousAt_zero (algebraMap k (tateAlgebra k σ)) ?_
  rw [ContinuousAt, map_zero, (Metric.nhds_basis_ball).tendsto_iff
    hasBasis_nhds_zero_tateAlgebra]
  intro ε hε
  refine ⟨ε, hε, fun a ha m => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at ha
  have : ((algebraMap k (tateAlgebra k σ) a : tateAlgebra k σ) : MvPowerSeries σ k) = C a := rfl
  rw [this, coeff_C]
  split_ifs
  · exact ha
  · simpa using hε

variable (p : ℕ) [Fact p.Prime]

/-- The print's example: `ℚ_p⟨T⟩` is a Tate `ℚ_p`-algebra, with `R₀ = ℤ_p⟨T⟩`.
See more: Scholze, *Perfectoid spaces*, Definition 2.6 (i) and (iii), pdf p. 8. -/
theorem isTateAlgebra_padic_tateAlgebra : IsTateAlgebra ℚ_[p] (tateAlgebra ℚ_[p] (Fin 1)) := by
  have := isTopologicalRing_tateAlgebra (k := ℚ_[p]) (σ := Fin 1)
  exact ⟨this, continuousSMul_of_algebraMap _ _ continuous_algebraMap_tateAlgebra,
    unitBall ℚ_[p] (Fin 1), hasBasis_smul_unitBall,
    fun _ ha => IsTateAlgebra.isOpen_smul_of_hasBasis hasBasis_smul_unitBall ha⟩

end DiscNontrivial

section SecondWitness

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

local notation "QpT" => tateAlgebra ℚ_[p] (Fin 1)

/-- A second witness in `ℚ_p⟨T⟩`: the subring `ℤ_p + p·ℤ_p⟨T⟩` of series whose constant term has
norm at most `1` and whose other coefficients have norm at most `‖p‖`. -/
def secondWitness : Subring QpT where
  carrier := {f | ∀ m, ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤
    if m = 0 then 1 else ‖(p : ℚ_[p])‖}
  one_mem' := by
    classical
    intro m
    simp only [Subalgebra.coe_one, coeff_one]
    split_ifs <;> simp
  mul_mem' := by
    classical
    intro f g hf hg m
    have hp1 : ‖(p : ℚ_[p])‖ ≤ 1 := (Padic.norm_p_lt_one (p := p)).le
    have hf1 : ∀ i, ‖coeff i (f : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ 1 := fun i => by
      have := hf i
      split_ifs at this <;> linarith
    have hg1 : ∀ i, ‖coeff i (g : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ 1 := fun i => by
      have := hg i
      split_ifs at this <;> linarith
    simp only [Subring.coe_mul, Subalgebra.coe_mul] at *
    split_ifs with hm
    · have := norm_coeff_mul_le zero_le_one zero_le_one hf1 hg1 m
      simpa using this
    · rw [coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i hi => ?_
      rw [Finset.mem_antidiagonal] at hi
      rw [norm_mul]
      by_cases h1 : i.1 = 0
      · have h2 : i.2 ≠ 0 := by
          rintro h2
          rw [h1, h2, add_zero] at hi
          exact hm hi.symm
        have := hg i.2
        rw [if_neg h2] at this
        calc ‖coeff i.1 (f : MvPowerSeries (Fin 1) ℚ_[p])‖ *
              ‖coeff i.2 (g : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ 1 * ‖(p : ℚ_[p])‖ :=
              mul_le_mul (hf1 _) this (norm_nonneg _) zero_le_one
          _ = ‖(p : ℚ_[p])‖ := one_mul _
      · have := hf i.1
        rw [if_neg h1] at this
        calc ‖coeff i.1 (f : MvPowerSeries (Fin 1) ℚ_[p])‖ *
              ‖coeff i.2 (g : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ * 1 :=
              mul_le_mul this (hg1 _) (norm_nonneg _) (norm_nonneg _)
          _ = ‖(p : ℚ_[p])‖ := mul_one _
  zero_mem' := by
    intro m
    simp only [ZeroMemClass.coe_zero, map_zero, norm_zero]
    split_ifs <;> simp
  add_mem' := by
    intro f g hf hg m
    simp only [Subalgebra.coe_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))
  neg_mem' := by
    intro f hf m
    simpa using hf m

/-- The variable `T` of `ℚ_p⟨T⟩`. -/
noncomputable def varT : QpT :=
  ⟨X 0, by
    show IsRestricted (1 : Fin 1 → ℝ) (X 0 : MvPowerSeries (Fin 1) ℚ_[p])
    exact isRestricted_monomial _ _ _⟩

/-- The second witness is a witness too: its multiples `a • (ℤ_p + p·ℤ_p⟨T⟩)`, `a ≠ 0`, form a
basis of the neighbourhoods of `0` in `ℚ_p⟨T⟩`. -/
theorem hasBasis_smul_secondWitness :
    (𝓝 (0 : QpT)).HasBasis (fun a : ℚ_[p] => a ≠ 0)
      (fun a => a • (secondWitness p : Set QpT)) := by
  have hp1 : ‖(p : ℚ_[p])‖ ≤ 1 := (Padic.norm_p_lt_one (p := p)).le
  have hsub1 : (secondWitness p : Set QpT) ⊆ unitBall ℚ_[p] (Fin 1) := fun f hf m => by
    have := hf m
    split_ifs at this
    · exact this
    · exact this.trans hp1
  have hsub2 : (p : ℚ_[p]) • (unitBall ℚ_[p] (Fin 1) : Set QpT) ⊆ secondWitness p := by
    rintro _ ⟨f, hf, rfl⟩ m
    rw [coeff_smul_tateAlgebra, norm_mul]
    have h : ‖(p : ℚ_[p])‖ * ‖coeff m (f : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (hf m)
    split_ifs
    · exact h.trans hp1
    · exact h
  refine hasBasis_smul_unitBall.to_hasBasis (fun a ha => ⟨a, ha, Set.smul_set_mono hsub1⟩)
    (fun a ha => ⟨a * p, mul_ne_zero ha (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), ?_⟩)
  rw [mul_smul]
  exact Set.smul_set_mono hsub2

/-- The coefficient of `T` in `T` is `1`. -/
theorem coeff_X_single :
    coeff (Finsupp.single (0 : Fin 1) 1) (X 0 : MvPowerSeries (Fin 1) ℚ_[p]) = 1 := by
  rw [coeff_X, if_pos rfl]

/-- `T` does not lie in the second witness `ℤ_p + p·ℤ_p⟨T⟩`. -/
theorem varT_not_mem_secondWitness : varT p ∉ secondWitness p := by
  intro h
  have := h (Finsupp.single 0 1)
  have hne : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.2 one_ne_zero
  rw [if_neg hne] at this
  change ‖coeff _ (X 0 : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ _ at this
  rw [coeff_X_single, norm_one] at this
  exact absurd this (not_le.2 Padic.norm_p_lt_one)

/-- `R°` is not the witness `R₀`: read off the second witness `ℤ_p + p·ℤ_p⟨T⟩` (by
`IsTateAlgebra.coe_powerBoundedSubring`), `R°` of `ℚ_p⟨T⟩` still contains `T`, which that witness
does not contain.
See more: Scholze, *Perfectoid spaces*, Definition 2.6 (i), pdf p. 8. -/
theorem varT_mem_powerBoundedSubring :
    varT p ∈ (@powerBoundedSubring QpT _ _
      (isTateAlgebra_padic_tateAlgebra p).nonarchimedeanRing : Set QpT) ∧
      varT p ∉ secondWitness p := by
  refine ⟨?_, varT_not_mem_secondWitness p⟩
  rw [IsTateAlgebra.coe_powerBoundedSubring (isTateAlgebra_padic_tateAlgebra p)
    (hasBasis_smul_secondWitness p)]
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : ℚ_[p])‖ ≤ 1 := (Padic.norm_p_lt_one (p := p)).le
  simp only [Set.mem_ofPred_eq]
  refine ⟨(p : ℚ_[p])⁻¹, inv_ne_zero hp, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(p : ℚ_[p]) • varT p ^ n, fun m => ?_, inv_smul_smul₀ hp _⟩
  rw [coeff_smul_tateAlgebra, norm_mul]
  have hc : ‖coeff m ((varT p ^ n : QpT) : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤ 1 := by
    rw [SubmonoidClass.coe_pow]
    change ‖coeff m ((X 0 : MvPowerSeries (Fin 1) ℚ_[p]) ^ n)‖ ≤ 1
    rw [coeff_X_pow]
    split_ifs <;> simp
  have h : ‖(p : ℚ_[p])‖ * ‖coeff m ((varT p ^ n : QpT) : MvPowerSeries (Fin 1) ℚ_[p])‖ ≤
      ‖(p : ℚ_[p])‖ := mul_le_of_le_one_right (norm_nonneg _) hc
  split_ifs
  · exact h.trans hp1
  · exact h

end SecondWitness

end TateAlgebraPowerBoundedSanity

