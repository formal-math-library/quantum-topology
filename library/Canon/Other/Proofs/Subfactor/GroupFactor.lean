import Canon.Other.Proofs.Subfactor.GroupAlgebra
import Canon.Other.Proofs.Subfactor.TracialVector

/-!
# The II₁ factor of a group

The point mass at the identity is a tracial vector for `L(G)`, which is thus a finite von Neumann
algebra with trace `a ↦ ⟪δ_1, a δ_1⟫`; it is a II₁ factor when `G` is a non-trivial group all of
whose non-trivial conjugacy classes are infinite.

## Main results

* `Canon.GroupAlgebra.isTracialVector`
* `Canon.groupVonNeumannAlgebra.instFiniteVonNeumannAlgebra`
* `Canon.groupVonNeumannAlgebra.instIIOneFactor`
-/

open scoped InnerProductSpace ComplexOrder
open Filter Topology

universe u

namespace Canon

namespace GroupAlgebra

variable {G : Type u} [Group G] [DecidableEq G] {a b : Op G}

theorem star_apply_single_one (ha : a ∈ groupVonNeumannAlgebra G) (g : G) :
    star a (delta 1) g = star (a (delta 1) g⁻¹) := by
  have h : ∀ f : Space G, f g = ⟪(delta g), f⟫_ℂ := fun f => by
    simp [lp.inner_single_left]
  rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  simp [lp.inner_single_left]
  rw [apply_single ha 1 g, one_mul]

theorem mul_apply_single_one (ha : a ∈ groupVonNeumannAlgebra G) :
    (a * b) (delta 1) 1 = ∑' g, a (delta 1) g⁻¹ * b (delta 1) g := by
  have h : ∀ f : Space G, f 1 = ⟪(delta 1), f⟫_ℂ := fun f => by
    simp [lp.inner_single_left]
  rw [h, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum,
    ← ContinuousLinearMap.star_eq_adjoint]
  simp [star_apply_single_one ha, mul_comm]

theorem isTracialVector (G : Type u) [Group G] [DecidableEq G] :
    IsSeparatingTracialVector (groupVonNeumannAlgebra G) (delta (1 : G)) where
  norm_eq_one := by simp [lp.norm_single]
  inner_mul_comm a ha b hb := by
    simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    rw [mul_apply_single_one ha, mul_apply_single_one hb, ← (Equiv.inv G).tsum_eq]
    simp [mul_comm]
  cyclic_commutant := by
    rw [eq_top_iff]
    intro f _
    have hf := lp.hasSum_single (by simp : (2 : ENNReal) ≠ ⊤) f
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hf
      (Eventually.of_forall fun s => ?_)
    refine sum_mem fun g _ => Submodule.le_topologicalClosure _ ?_
    have hsingle : lp.single 2 g (f g) = f g • ((delta g) : Space G) := by
      ext k
      by_cases hk : k = g <;> simp [hk]
    rw [hsingle]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨rightRegular G g⁻¹, ?_, ?_⟩)
    · rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
      exact fun x hx => (mem_groupVonNeumannAlgebra_iff.1 hx _ (rightRegular_mem_commutant _)).symm
    · show rightRegular G g⁻¹ (delta 1) = _
      simp [rightRegular_single]

theorem apply_single_one_conj (hc : a ∈ groupVonNeumannAlgebra G) (g k : G)
    (hk : leftRegular G k * a = a * leftRegular G k) :
    a (delta 1) (k * g * k⁻¹) = a (delta 1) g := by
  have h := congrArg (fun T : Op G => T (delta 1) (k * g))
    hk
  simp [leftRegular_single] at h
  exact (h.trans (apply_single hc (k * g) k)).symm

theorem eq_smul_one_of_support (ha : a ∈ groupVonNeumannAlgebra G)
    (h : ∀ g, g ≠ 1 → a (delta 1) g = 0) : a = a (delta 1) 1 • 1 := by
  refine (isTracialVector G).ext ha
    ((groupVonNeumannAlgebra G).toStarSubalgebra.smul_mem (one_mem _) _) ?_
  ext k
  rcases eq_or_ne k 1 with rfl | hk
  · simp
  · simp [h k hk, hk]

/-- An element commuting with translations that move a point through an infinite set vanishes
there. -/
theorem apply_single_one_eq_zero (ha : a ∈ groupVonNeumannAlgebra G) {K : Set G}
    (hK : ∀ k ∈ K, leftRegular G k * a = a * leftRegular G k) {g : G}
    (hinf : ((fun k => k * g * k⁻¹) '' K).Infinite) : a (delta 1) g = 0 := by
  by_contra hne
  have hs := ((lp.memℓp (a (delta 1))).summable (by norm_num)).tendsto_cofinite_zero
  have hev := hs.eventually (eventually_lt_nhds
    (show (0 : ℝ) < ‖a (delta 1) g‖ ^ (2 : ENNReal).toReal by positivity))
  rw [eventually_cofinite] at hev
  refine hinf (hev.subset ?_)
  rintro _ ⟨k, hk, rfl⟩
  simp [apply_single_one_conj ha g k (hK k hk)]

variable (G) in
theorem linearIndependent_leftRegular :
    LinearIndependent ℂ (fun g : G => leftRegular G g) := by
  rw [linearIndependent_iff']
  intro s c hc g hg
  have := congrArg
    (fun T : Op G => ⟪(delta g), T (delta 1)⟫_ℂ) hc
  simp [leftRegular_single, lp.inner_single_left] at this
  simpa [Pi.single_apply, hg] using this

end GroupAlgebra

open Canon.GroupAlgebra FiniteVonNeumannAlgebra

variable {G : Type u} [Group G]

/-- The trace of `L(G)` is `a ↦ ⟪δ_1, a δ_1⟫`, the coefficient of the identity. -/
noncomputable instance groupVonNeumannAlgebra.instFiniteVonNeumannAlgebra :
    FiniteVonNeumannAlgebra (groupVonNeumannAlgebra G).toStarSubalgebra :=
  open scoped Classical in (GroupAlgebra.isTracialVector G).finiteVonNeumannAlgebra

theorem groupVonNeumannAlgebra.re_tr_star_mul_self [DecidableEq G]
    (a : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    (tr (star a * a)).re = ‖(a : Op G) (delta 1)‖ ^ 2 := by
  have h : tr (star a * a) =
      ⟪delta (1 : G), (star (a : Op G) * (a : Op G)) (delta 1)⟫_ℂ := by
    obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _
    rfl
  rw [h, IsSeparatingTracialVector.inner_star_mul_self, Complex.ofReal_re]

instance groupVonNeumannAlgebra.instIIOneFactor [IsICC G] [Nontrivial G] :
    IIOneFactor (groupVonNeumannAlgebra G).toStarSubalgebra where
  center_eq := by
    classical
    refine Set.Subset.antisymm (fun a ha => ⟨(a : Op G) (delta 1) 1, ?_⟩) ?_
    · refine Subtype.ext ?_
      refine (Algebra.algebraMap_eq_smul_one (A := Op G) _).trans
        (eq_smul_one_of_support a.2 fun g hg =>
        apply_single_one_eq_zero a.2 (K := Set.univ) (fun k _ => ?_) ?_).symm
      · exact congrArg Subtype.val (ha.comm ⟨_, leftRegular_mem k⟩).eq.symm
      · refine (IsICC.infinite_conjClass g hg).mono ?_
        intro k hk
        obtain ⟨c, rfl⟩ := isConj_iff.1 hk
        exact ⟨c, trivial, rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact Set.algebraMap_mem_center c
  not_finiteDimensional h := by
    have := IsICC.infinite G
    classical
    have key : LinearIndependent ℂ fun g : G => (⟨leftRegular G g, leftRegular_mem g⟩ :
        (groupVonNeumannAlgebra G).toStarSubalgebra) := by
      rw [linearIndependent_iff']
      intro s c hc
      refine linearIndependent_iff'.1 (linearIndependent_leftRegular G) s c ?_
      simpa using congrArg (fun x : (groupVonNeumannAlgebra G).toStarSubalgebra => (x.1 : Op G)) hc
    exact Infinite.not_finite key.finite

namespace GroupAlgebra


theorem exists_limit_mem_subgroupSubalgebra (H : Subgroup G)
    (x : ℕ → (groupVonNeumannAlgebra G).toStarSubalgebra)
    (hx : ∀ n, x n ∈ subgroupSubalgebra H ∧ ‖x n‖ ≤ 1)
    (hc : ∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (tr (star (x m - x n) * (x m - x n))).re < ε) :
    ∃ a ∈ subgroupSubalgebra H, ‖a‖ ≤ 1 ∧
      Tendsto (fun n => (tr (star (x n - a) * (x n - a))).re) atTop (𝓝 0) := by
  classical
  let y : ℕ → Op G := fun n => (x n).1
  have hy : CauchySeq fun n => y n (delta 1) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [groupVonNeumannAlgebra.re_tr_star_mul_self] at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨a, ha, ha1, hlim⟩ :=
    (isTracialVector G).exists_strong_limit (fun n => (x n).2) (fun n => (hx n).2) hy
  refine ⟨⟨a, ha⟩,
    mem_subgroupSubalgebra_iff.2 fun z hz => ContinuousLinearMap.ext fun v => ?_,
    ha1, ?_⟩
  · exact tendsto_nhds_unique (((z.continuous.tendsto _).comp (hlim v)).congr fun n =>
      congrArg (fun T : Op G => T v) (mem_subgroupSubalgebra_iff.1 (hx n).1 z hz)) (hlim (z v))
  · simp only [groupVonNeumannAlgebra.re_tr_star_mul_self]
    have h := (tendsto_sub_nhds_zero_iff.2 (hlim (delta 1))).norm.pow 2
    rw [norm_zero, zero_pow two_ne_zero] at h
    exact h

theorem diagonal_projection (H : Subgroup G) :
    ∃ p ∈ StarSubalgebra.centralizer ℂ (leftRegular G '' H),
      ∀ f : Space G, ∀ g, p f g = (H : Set G).indicator (f : G → ℂ) g := by
  have hmem : ∀ f : Space G,
      Memℓp (fun g => (H : Set G).indicator (f : G → ℂ) g) 2 := fun f =>
    (lp.memℓp f).mono' fun _ => norm_indicator_le_norm_self _ _
  let l : Space G →ₗ[ℂ] Space G :=
    { toFun := fun f => ⟨_, hmem f⟩
      map_add' := fun f f' => by
        ext g
        exact congrFun (Set.indicator_add (H : Set G) (f : G → ℂ) f') g
      map_smul' := fun c f => by
        ext g
        exact Set.indicator_const_smul_apply (H : Set G) c (f : G → ℂ) g }
  have hl : ∀ f, ‖l f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) fun g => norm_indicator_le_norm_self _ _
  refine ⟨l.mkContinuous 1 hl, ?_, fun _ _ => rfl⟩
  rw [StarSubalgebra.mem_centralizer_iff]
  have comm : ∀ k ∈ H, leftRegular G k * l.mkContinuous 1 hl =
      l.mkContinuous 1 hl * leftRegular G k := fun k hk => by
    ext f g
    show (H : Set G).indicator (f : G → ℂ) (k⁻¹ * g) = (H : Set G).indicator _ g
    by_cases hg : g ∈ H
    · simp [Set.indicator_of_mem (s := (H : Set G)) hg,
        Set.indicator_of_mem (s := (H : Set G)) (H.mul_mem (H.inv_mem hk) hg)]
    · have : k⁻¹ * g ∉ H := fun h => hg (by simpa using H.mul_mem hk h)
      simp [Set.indicator_of_notMem (s := (H : Set G)) hg,
        Set.indicator_of_notMem (s := (H : Set G)) this]
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨comm k hk, by rw [star_leftRegular]; exact comm _ (H.inv_mem hk)⟩

theorem apply_single_one_eq_zero_of_notMem [DecidableEq G] {H : Subgroup G}
    {a : (groupVonNeumannAlgebra G).toStarSubalgebra} (ha : a ∈ subgroupSubalgebra H) {g : G}
    (hg : g ∉ H) : (a : Op G) (delta 1) g = 0 := by
  obtain ⟨p, hp, hpf⟩ := diagonal_projection H
  have h := congrArg (fun T : Op G => T (delta 1) g)
    (mem_subgroupSubalgebra_iff.1 ha p hp)
  have hp1 : p (delta 1) = (delta 1) := by
    ext k
    rw [hpf]
    rcases eq_or_ne k 1 with rfl | hk
    · simp
    · simp [Set.indicator, hk]
  change p ((a : Op G) (delta 1)) g = (a : Op G) (p (delta 1)) g at h
  rw [hp1, hpf, Set.indicator_of_notMem (s := (H : Set G)) hg] at h
  exact h.symm

end GroupAlgebra

end Canon
