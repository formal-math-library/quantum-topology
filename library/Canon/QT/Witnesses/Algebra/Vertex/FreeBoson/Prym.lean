import Canon.Algebra.Vertex.FreeBoson.Prym
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

open Complex Set Filter Topology Manifold FreeBoson RiemannSurface TopologicalRecursion
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.FreeBoson.Prym

/-- The lattice `ℤ + k i ℤ ⊆ ℂ`. -/
def lat (k : ℕ) : AddSubgroup ℂ :=
  (AddMonoidHom.mk' (fun p : ℤ × ℤ => (p.1 : ℂ) + (k : ℂ) * p.2 * I) fun a b => by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring).range

theorem mem_lat {k : ℕ} {z : ℂ} : z ∈ lat k ↔ ∃ m n : ℤ, (m : ℂ) + k * n * I = z := by
  simp [lat]

/-- The lattice is uniformly discrete: a lattice vector of norm `< 1` is `0`. -/
theorem eq_zero_of_norm_lt {k : ℕ} {l : ℂ} (hl : l ∈ lat k) (hn : ‖l‖ < 1) : l = 0 := by
  obtain ⟨m, n, rfl⟩ := mem_lat.mp hl
  have hre := (abs_re_le_norm ((m : ℂ) + k * n * I)).trans_lt hn
  have him := (abs_im_le_norm ((m : ℂ) + k * n * I)).trans_lt hn
  simp only [add_re, intCast_re, mul_re, natCast_re, intCast_im, natCast_im, I_re, I_im,
    mul_zero, sub_zero, mul_one, zero_mul, add_im, mul_im, zero_add, add_zero] at hre him
  have hm : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hre)
  have hkn : (k : ℤ) * n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast him)
  have hkn' : (k : ℂ) * n = 0 := by exact_mod_cast hkn
  rw [hm, hkn']; simp

instance (k : ℕ) : DiscreteTopology (lat k) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1, one_pos, fun y hy => Subtype.ext (eq_zero_of_norm_lt y.2 ?_)⟩
  simpa [Subtype.dist_eq] using hy

instance (k : ℕ) : IsClosed (lat k : Set ℂ) := AddSubgroup.isClosed_of_discrete

/-- The complex torus `ℂ ⧸ (ℤ + k i ℤ)`. -/
abbrev Tor (k : ℕ) : Type := ℂ ⧸ lat k

/-- The projection `ℂ → ℂ ⧸ (ℤ + k i ℤ)`. -/
def mk (k : ℕ) : ℂ → Tor k := QuotientAddGroup.mk

theorem continuous_mk (k : ℕ) : Continuous (mk k) := continuous_quot_mk

theorem isOpenMap_mk (k : ℕ) : IsOpenMap (mk k) := QuotientAddGroup.isOpenMap_coe

theorem surjective_mk (k : ℕ) : Function.Surjective (mk k) := QuotientAddGroup.mk_surjective

theorem mk_eq_mk_iff {k : ℕ} (a b : ℂ) : mk k a = mk k b ↔ a - b ∈ lat k := by
  rw [mk, QuotientAddGroup.eq_iff_sub_mem]

theorem mk_eq_zero_iff {k : ℕ} (a : ℂ) : mk k a = 0 ↔ a ∈ lat k := QuotientAddGroup.eq_zero_iff a

theorem mk_add {k : ℕ} (a b : ℂ) : mk k (a + b) = mk k a + mk k b := rfl

theorem mk_sub {k : ℕ} (a b : ℂ) : mk k (a - b) = mk k a - mk k b := rfl

theorem injOn_mk (k : ℕ) (a : ℂ) : InjOn (mk k) (Metric.ball a (1 / 2)) := by
  intro x hx y hy hxy
  have h1 := Metric.mem_ball.mp hx
  have h2 := Metric.mem_ball.mp hy
  refine sub_eq_zero.mp (eq_zero_of_norm_lt ((mk_eq_mk_iff x y).mp hxy) ?_)
  calc ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
    _ ≤ dist x a + dist y a := dist_triangle_right _ _ _
    _ < 1 := by linarith

/-- The inverse of a chart: the projection on the ball of radius `½` around `a`. -/
def localSection (k : ℕ) (a : ℂ) : OpenPartialHomeomorph ℂ (Tor k) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((injOn_mk k a).toPartialEquiv _ _) (continuous_mk k).continuousOn
    (isOpenMap_mk k) Metric.isOpen_ball

theorem localSection_apply (k : ℕ) (a z : ℂ) : localSection k a z = mk k z := rfl

/-- The local lift of a point of the torus differs, near `z₀`, from the identity by a constant
lattice vector. -/
theorem eventuallyEq_lift (k : ℕ) (a z₀ : ℂ) (hz₀ : mk k z₀ ∈ (localSection k a).target) :
    (fun z => (localSection k a).symm (mk k z)) =ᶠ[𝓝 z₀]
      fun z => z + ((localSection k a).symm (mk k z₀) - z₀) := by
  set g := fun z => (localSection k a).symm (mk k z)
  have hmem : ∀ᶠ z in 𝓝 z₀, mk k z ∈ (localSection k a).target :=
    (continuous_mk k).continuousAt.preimage_mem_nhds
      ((localSection k a).open_target.mem_nhds hz₀)
  have hcont : ContinuousAt g z₀ :=
    ((localSection k a).continuousAt_symm hz₀).comp (continuous_mk k).continuousAt
  have hlat : ∀ z, mk k z ∈ (localSection k a).target → g z - z ∈ lat k := by
    intro z hz
    rw [← mk_eq_mk_iff, ← localSection_apply k a]
    exact (localSection k a).right_inv hz
  have hclose : ∀ᶠ z in 𝓝 z₀, dist (g z - z) (g z₀ - z₀) < 1 :=
    (hcont.sub continuousAt_id).eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hmem, hclose] with z hz hd
  have h := eq_zero_of_norm_lt (sub_mem (hlat z hz) (hlat z₀ hz₀)) (by rwa [← dist_eq_norm])
  change g z = z + (g z₀ - z₀)
  linear_combination h

theorem contDiffAt_lift {n : WithTop ℕ∞} (k : ℕ) (a z₀ : ℂ)
    (hz₀ : mk k z₀ ∈ (localSection k a).target) :
    ContDiffAt ℂ n (fun z => (localSection k a).symm (mk k z)) z₀ :=
  (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (eventuallyEq_lift k a z₀ hz₀)

/-- A chosen representative in `ℂ` of a point of the torus. -/
def rep (k : ℕ) (q : Tor k) : ℂ := (surjective_mk k q).choose

theorem mk_rep (k : ℕ) (q : Tor k) : mk k (rep k q) = q := (surjective_mk k q).choose_spec

/-- The complex charts of `ℂ ⧸ (ℤ + k i ℤ)`: local inverses of the projection. -/
instance (k : ℕ) : ChartedSpace ℂ (Tor k) where
  atlas := range fun a => (localSection k a).symm
  chartAt q := (localSection k (rep k q)).symm
  mem_chart_source q := ⟨rep k q, Metric.mem_ball_self (by norm_num), mk_rep k q⟩
  chart_mem_atlas q := ⟨rep k q, rfl⟩

theorem chartAt_tor (k : ℕ) (q : Tor k) : chartAt ℂ q = (localSection k (rep k q)).symm := rfl

instance (k : ℕ) : IsManifold 𝓘(ℂ) ω (Tor k) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.symm_symm]
  intro z hz
  have hz' : z ∈ (localSection k a).source ∧
      localSection k a z ∈ (localSection k b).symm.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  exact (contDiffAt_lift k b z hz'.2).contDiffWithinAt

/-- A map of tori induced by a translation `w ↦ w + c` of `ℂ` is holomorphic. -/
theorem contMDiff_of_mk {j k : ℕ} (F : Tor j → Tor k) (c : ℂ)
    (hF : ∀ w, F (mk j w) = mk k (w + c)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
  have hcont : Continuous F := by
    refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
    change Continuous (F ∘ mk j)
    rw [show F ∘ mk j = mk k ∘ (· + c) from funext hF]
    exact (continuous_mk k).comp (continuous_add_const c)
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, contDiffWithinAt_univ, Function.id_comp,
    Function.comp_id, chartAt_tor, OpenPartialHomeomorph.symm_symm]
  set z₀ := (localSection j (rep j x)).symm x
  have hx : mk j z₀ = x :=
    (localSection j (rep j x)).right_inv (mem_chart_source ℂ x)
  have hmem : mk k (z₀ + c) ∈ (localSection k (rep k (F x))).target := by
    rw [← hF, hx]; exact mem_chart_source ℂ (F x)
  have e : (localSection k (rep k (F x))).symm ∘ F ∘ localSection j (rep j x) =
      (fun z => (localSection k (rep k (F x))).symm (mk k z)) ∘ (· + c) := by
    funext w; simp [localSection_apply, hF]
  rw [e]
  exact (contDiffAt_lift k _ _ hmem).comp z₀ (contDiffAt_id.add contDiffAt_const)

theorem lat_two_le : lat 2 ≤ (lat 1).comap (AddMonoidHom.id ℂ) := by
  intro z hz
  obtain ⟨m, n, rfl⟩ := mem_lat.mp hz
  exact mem_lat.mpr ⟨m, 2 * n, by push_cast; ring⟩

theorem I_mem_lat_one : I ∈ lat 1 := mem_lat.mpr ⟨0, 1, by simp⟩

theorem one_mem_lat_two : (1 : ℂ) ∈ lat 2 := mem_lat.mpr ⟨1, 0, by simp⟩

theorem two_I_mem_lat_two : 2 * I ∈ lat 2 := mem_lat.mpr ⟨0, 1, by simp⟩

theorem I_notMem_lat_two : I ∉ lat 2 := by
  intro h
  obtain ⟨m, n, h⟩ := mem_lat.mp h
  have h' := congrArg im h
  simp at h'
  have : (((2 : ℤ) * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : (2 : ℤ) * n = 1 := by exact_mod_cast this
  omega

theorem mem_lat_one {z : ℂ} (hz : z ∈ lat 1) : z ∈ lat 2 ∨ z - I ∈ lat 2 := by
  obtain ⟨m, n, rfl⟩ := mem_lat.mp hz
  rcases Int.even_or_odd' n with ⟨q, rfl | rfl⟩
  · exact Or.inl (mem_lat.mpr ⟨m, q, by push_cast; ring⟩)
  · exact Or.inr (mem_lat.mpr ⟨m, q, by push_cast; ring⟩)

/-- The projection `π : ℂ ⧸ (ℤ + 2iℤ) → ℂ ⧸ (ℤ + iℤ)`, induced by the identity of `ℂ`. -/
def proj : Tor 2 →+ Tor 1 := QuotientAddGroup.map (lat 2) (lat 1) (AddMonoidHom.id ℂ) lat_two_le

theorem proj_mk (z : ℂ) : proj (mk 2 z) = mk 1 z := rfl

/-- The sheet interchange `t(z) = z + i`. -/
def sheetSwap (q : Tor 2) : Tor 2 := q + mk 2 I

theorem sheetSwap_mk (z : ℂ) : sheetSwap (mk 2 z) = mk 2 (z + I) := rfl

/-- The kernel of `π` is `{0, i}`. -/
theorem eq_zero_or_eq_of_proj_eq_zero {q : Tor 2} (hq : proj q = 0) : q = 0 ∨ q = mk 2 I := by
  obtain ⟨z, rfl⟩ := surjective_mk 2 q
  rw [proj_mk, mk_eq_zero_iff] at hq
  rcases mem_lat_one hq with h | h
  · exact Or.inl ((mk_eq_zero_iff z).mpr h)
  · exact Or.inr ((mk_eq_mk_iff z I).mpr h)

theorem isDiscrete_ker_proj : IsDiscrete (proj.ker : Set (Tor 2)) :=
  (((Set.finite_singleton _).insert 0).subset fun _ hq =>
    eq_zero_or_eq_of_proj_eq_zero (AddMonoidHom.mem_ker.mp hq)).isDiscrete

theorem continuous_proj : Continuous proj := by
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  exact continuous_mk 1

theorem isCoveringMap_proj : IsCoveringMap proj := by
  have hq : IsQuotientMap (proj ∘ mk 2) := isQuotientMap_quotient_mk'
  exact ((IsQuotientMap.of_comp (continuous_mk 2) continuous_proj hq)
    |>.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom isDiscrete_ker_proj).isCoveringMap

/-- The cycle `A = [0, 1]` of the base. -/
def baseA : Fin 1 → ℝ → Tor 1 := ![fun r => mk 1 r]

/-- The cycle `B = [0, i]` of the base. -/
def baseB : Fin 1 → ℝ → Tor 1 := ![fun r => mk 1 (r * I)]

/-- A lift of the path `mk ∘ p` differs from `mk ∘ p` by a constant point of the kernel of `π`. -/
theorem lift_sub_eq {p : ℝ → ℂ} (hp : Continuous p) (γ : ℝ → Tor 2)
    (hγ : ContinuousOn γ (Icc 0 1)) (h : ∀ r ∈ Icc (0 : ℝ) 1, proj (γ r) = mk 1 (p r)) :
    γ 1 - mk 2 (p 1) = γ 0 - mk 2 (p 0) := by
  refine isPreconnected_Icc.constant_of_mapsTo isDiscrete_ker_proj
    (hγ.sub ((continuous_mk 2).comp hp).continuousOn) (fun r hr => ?_)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  change proj (γ r - mk 2 (p r)) = 0
  rw [map_sub, h r hr, proj_mk, sub_self]

/-- The genus-one twisted sector of the canonical twist `[0; ½]` (cut along `A`): the base
`ℂ ⧸ (ℤ + iℤ)`, the cover `ℂ ⧸ (ℤ + 2iℤ)`, `π` induced by `id`, `t(z) = z + i`. The lift of `A`
closes, the lift of `B` ends on the other sheet (Dijkgraaf, thesis, Eq. (7.18), p. 119-120, at
`g = 1`).
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
def torusCover :
    TwistDoubleCover (Tor 1) baseA baseB (TwistStructure.canonical 0) where
  Cover := Tor 2
  proj := proj
  isCoveringMap_proj := isCoveringMap_proj
  surjective_proj q := by
    obtain ⟨z, rfl⟩ := surjective_mk 1 q
    exact ⟨mk 2 z, proj_mk z⟩
  contMDiff_proj := contMDiff_of_mk proj 0 fun w => by rw [add_zero]; rfl
  involution := sheetSwap
  contMDiff_involution := contMDiff_of_mk sheetSwap I sheetSwap_mk
  involutive q := by
    obtain ⟨z, rfl⟩ := surjective_mk 2 q
    rw [sheetSwap_mk, sheetSwap_mk, mk_eq_mk_iff]
    convert two_I_mem_lat_two using 1; ring
  proj_involution q := by
    change proj (q + mk 2 I) = proj q
    rw [map_add, proj_mk, (mk_eq_zero_iff I).mpr I_mem_lat_one, add_zero]
  involution_ne q h := by
    have h' : mk 2 I = 0 := by
      have : q + mk 2 I = q + 0 := by rw [add_zero]; exact h
      exact add_left_cancel this
    exact I_notMem_lat_two ((mk_eq_zero_iff I).mp h')
  eq_or_eq_involution x y hxy := by
    have h0 : proj (y - x) = 0 := by rw [map_sub, hxy, sub_self]
    rcases eq_zero_or_eq_of_proj_eq_zero h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by rw [sheetSwap, ← h, add_sub_cancel])
  lift_monodromy c γ hγ hA := by
    rcases c with i | i <;> obtain rfl := Subsingleton.elim i 0
    · have h := lift_sub_eq (p := fun r : ℝ => (r : ℂ)) continuous_ofReal γ hγ hA
      have h1 : mk 2 ((1 : ℝ) : ℂ) = 0 := by
        rw [ofReal_one]; exact (mk_eq_zero_iff 1).mpr one_mem_lat_two
      have h2 : mk 2 (0 : ℂ) = 0 := rfl
      simp only [ofReal_zero, h1, h2, sub_zero] at h
      rw [h]
      simp [TwistStructure.cycleMonodromy, TwistStructure.canonical]
    · have h := lift_sub_eq (p := fun r : ℝ => (r : ℂ) * I)
        (continuous_ofReal.mul continuous_const) γ hγ hA
      simp only [ofReal_zero, ofReal_one, zero_mul, one_mul] at h
      have h1 : ((1 : ZMod 2)).val = 1 := rfl
      have h2 : mk 2 (0 : ℂ) = 0 := rfl
      rw [h2, sub_zero, sub_eq_iff_eq_add] at h
      simp [TwistStructure.cycleMonodromy, TwistStructure.canonical, h1, h, sheetSwap]

/-- In the genus-one model `ℂ ⧸ (ℤ + 2iℤ) → ℂ ⧸ (ℤ + iℤ)`, the fibre over `0` is `{0, i}`.
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
theorem torusCover_fibre_zero :
    {y | torusCover.proj y = 0} = ({0, mk 2 I} : Set (Tor 2)) := by
  ext y
  refine ⟨fun h => eq_zero_or_eq_of_proj_eq_zero h, ?_⟩
  rintro (rfl | rfl)
  · exact map_zero proj
  · exact (proj_mk I).trans ((mk_eq_zero_iff I).mpr I_mem_lat_one)

/-- A chart of the torus, composed with the projection, has derivative `1` where defined. -/
theorem hasDerivAt_chartAt_mk {k : ℕ} (q : Tor k) {z : ℂ}
    (hz : mk k z ∈ (chartAt ℂ q).source) :
    HasDerivAt (fun w => chartAt ℂ q (mk k w)) 1 z := by
  rw [chartAt_tor, OpenPartialHomeomorph.symm_source] at hz
  rw [chartAt_tor]
  exact ((hasDerivAt_id' z).add_const _).congr_of_eventuallyEq (eventuallyEq_lift k _ z hz)

theorem extChartAt_tor_symm {k : ℕ} (p : Tor k) : ⇑(extChartAt 𝓘(ℂ) p).symm = mk k := by
  funext z
  simp [chartAt_tor, localSection_apply]

theorem extChartAt_tor_apply {k : ℕ} (p q : Tor k) : extChartAt 𝓘(ℂ) p q = chartAt ℂ p q := by
  simp

/-- In the charts of the torus, the coefficient of a one-form is its value: `η ∘ mk`. -/
theorem chartCoeff_tor {k : ℕ} (η : Tor k → ℂ) (p : Tor k) : chartCoeff η p = η ∘ mk k := by
  funext z
  have e : extChartAt 𝓘(ℂ) (mk k z) ∘ mk k = fun w => chartAt ℂ (mk k z) (mk k w) := by
    funext w; simp
  simp only [chartCoeff, extChartAt_tor_symm, Function.comp_apply]
  rw [e, (hasDerivAt_chartAt_mk _ (mem_chart_source ℂ _)).deriv, mul_one]

/-- The constant coefficient `c dz` is of the first kind. -/
theorem isFirstKind_const {k : ℕ} (c : ℂ) : IsFirstKind (fun _ : Tor k => c) :=
  ⟨fun p => by rw [chartCoeff_tor]; exact analyticAt_const.meromorphicAt,
    fun p => by rw [chartCoeff_tor]; exact analyticAt_const.meromorphicOrderAt_nonneg⟩

/-- The pullback by `z ↦ -z` reverses the sign of the coefficient: `(-)^*η (p) = -η(-p)`. -/
theorem pullbackForm_neg {k : ℕ} (η : Tor k → ℂ) (p : Tor k) :
    pullbackForm (Neg.neg : Tor k → Tor k) η p = -η (-p) := by
  simp only [pullbackForm, extChartAt_tor_symm]
  set z₀ := extChartAt 𝓘(ℂ) p p
  have hp : mk k z₀ = p := by
    rw [← extChartAt_tor_symm p]; exact (extChartAt 𝓘(ℂ) p).left_inv (mem_extChartAt_source p)
  have e : extChartAt 𝓘(ℂ) (-p) ∘ Neg.neg ∘ mk k =
      (fun w => chartAt ℂ (-p) (mk k w)) ∘ fun w => -w := by
    funext w; simp only [Function.comp_apply, extChartAt_tor_apply]; rfl
  have hmem : mk k (-z₀) ∈ (chartAt ℂ (-p)).source := by
    rw [show mk k (-z₀) = -mk k z₀ from rfl, hp]; exact mem_chart_source ℂ _
  have hd := (hasDerivAt_chartAt_mk (-p) hmem).comp z₀ (hasDerivAt_neg z₀)
  rw [e, hd.deriv]
  ring

/-- `∫_γ c dz = c w` along the straight path `γ(r) = r w` of the torus. -/
theorem integralAlong_const_mk {k : ℕ} (c w : ℂ) :
    integralAlong (fun _ => c) (fun r : ℝ => mk k (r * w)) = c * w := by
  have hd : ∀ t : ℝ,
      deriv (extChartAt 𝓘(ℂ) (mk k (t * w)) ∘ fun r : ℝ => mk k (r * w)) t = w := by
    intro t
    have e : extChartAt 𝓘(ℂ) (mk k (t * w)) ∘ (fun r : ℝ => mk k (r * w)) =
        (fun z => chartAt ℂ (mk k (t * w)) (mk k z)) ∘ fun r : ℝ => (r : ℂ) * w := by
      funext r; simp
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    rw [e, ((hasDerivAt_chartAt_mk _ (mem_chart_source ℂ _)).comp t h2).deriv, one_mul]
  simp only [integralAlong, hd, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Translation by `l` maps punctured neighbourhoods of `z` to those of `z + l`. -/
theorem tendsto_add_nhdsNE (z l : ℂ) : Tendsto (· + l) (𝓝[≠] z) (𝓝[≠] (z + l)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_add_const l).tendsto z).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact fun h => hw (add_right_cancel h)

theorem mem_lat_one_of {m n : ℤ} : (m : ℂ) + n * I ∈ lat 1 := mem_lat.mpr ⟨m, n, by simp⟩

/-- Every holomorphic one-form on `ℂ ⧸ (ℤ + iℤ)` is, off a discrete set, a constant `C dz`:
its coefficient lifts to a doubly periodic function on `ℂ` whose normal form is entire and
bounded, hence constant (Liouville). -/
theorem exists_eventuallyEq_const (η : Tor 1 → ℂ) (hη : IsFirstKind η) :
    ∃ C : ℂ, ∀ᶠ p in Filter.codiscrete (Tor 1), η p = C := by
  set f : ℂ → ℂ := η ∘ mk 1 with hf
  have hper : ∀ l ∈ lat 1, ∀ w, f (w + l) = f w := by
    intro l hl w
    simp only [hf, Function.comp_apply]
    congr 1
    exact (mk_eq_mk_iff _ _).mpr (by simpa using hl)
  have hloc : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g := by
    intro z
    have hm := hη.1 (mk 1 z)
    have ho := hη.2 (mk 1 z)
    rw [chartCoeff_tor] at hm ho
    set z₀ := extChartAt 𝓘(ℂ) (mk 1 z) (mk 1 z)
    obtain ⟨g, hg, hfg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp ho
    have hz₀ : mk 1 z₀ = mk 1 z := by
      rw [← extChartAt_tor_symm (mk 1 z)]
      exact (extChartAt 𝓘(ℂ) (mk 1 z)).left_inv (mem_extChartAt_source _)
    have hl : z₀ - z ∈ lat 1 := (mk_eq_mk_iff z₀ z).mp hz₀
    have hzl : z + (z₀ - z) = z₀ := by ring
    refine ⟨fun w => g (w + (z₀ - z)), ?_, ?_⟩
    · have hg' : AnalyticAt ℂ g (z + (z₀ - z)) := by rw [hzl]; exact hg
      exact AnalyticAt.comp (f := fun w => w + (z₀ - z)) hg' (by fun_prop)
    · have ht := tendsto_add_nhdsNE z (z₀ - z)
      rw [hzl] at ht
      filter_upwards [ht.eventually hfg] with w hw
      rw [← hper _ hl w]; exact hw
  have hmer : MeromorphicOn f univ := fun z _ => by
    obtain ⟨g, hg, hfg⟩ := hloc z
    exact hg.meromorphicAt.congr hfg.symm
  set F := toMeromorphicNFOn f univ
  have hF : ∀ z, F =ᶠ[𝓝[≠] z] f := fun z => hmer.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hFan : ∀ z, AnalyticAt ℂ F z := by
    intro z
    obtain ⟨g, hg, hfg⟩ := hloc z
    have hnf : MeromorphicNFAt F z := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
    rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_congr ((hF z).trans hfg)]
    exact hg.meromorphicOrderAt_nonneg
  have hFper : ∀ l ∈ lat 1, ∀ w, F (w + l) = F w := by
    intro l hl w
    have h1 : ContinuousAt (fun v => F (v + l)) w :=
      (hFan (w + l)).continuousAt.comp (f := fun v => v + l) (continuous_add_const l).continuousAt
    have h : (fun v => F (v + l)) =ᶠ[𝓝[≠] w] F := by
      filter_upwards [(tendsto_add_nhdsNE w l).eventually (hF (w + l)), hF w] with v hv1 hv2
      rw [hv1, hv2]; exact hper l hl v
    exact ((h1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hFan w).continuousAt).mp h).eq_of_nhds
  set K : Set ℂ := (fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * I) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hrange : range F ⊆ F '' K := by
    rintro _ ⟨w, rfl⟩
    set m := ⌊w.re⌋
    set n := ⌊w.im⌋
    refine ⟨w - (m + n * I), ⟨(w.re - m, w.im - n), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · linarith [Int.floor_le w.re]
    · linarith [Int.lt_floor_add_one w.re]
    · linarith [Int.floor_le w.im]
    · linarith [Int.lt_floor_add_one w.im]
    · apply Complex.ext <;> simp
    · rw [← hFper _ mem_lat_one_of, sub_add_cancel]
  have hb : Bornology.IsBounded (range F) :=
    (hK.image_of_continuousOn (fun z _ => (hFan z).continuousAt.continuousWithinAt)).isBounded
      |>.subset hrange
  have hconst : ∀ z, F z = F 0 := fun z =>
    Differentiable.apply_eq_apply_of_bounded (fun z => (hFan z).differentiableAt) hb z 0
  refine ⟨F 0, ?_⟩
  rw [Filter.Eventually, Filter.codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro x _
  refine mem_of_superset ?_ subset_union_left
  set z := rep 1 x
  set e := localSection 1 z
  have hzs : z ∈ e.source := Metric.mem_ball_self (by norm_num)
  have hez : e z = x := mk_rep 1 x
  have hx : x ∈ e.target := hez ▸ e.map_source hzs
  have hsymm : e.symm x = z := by rw [← hez]; exact e.left_inv hzs
  have htgt : ∀ᶠ y in 𝓝[≠] x, y ∈ e.target := nhdsWithin_le_nhds (e.open_target.mem_nhds hx)
  have ht : Tendsto e.symm (𝓝[≠] x) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hsymm]; exact (e.continuousAt_symm hx).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, htgt] with y hy hyt h
      exact hy (by rw [← e.right_inv hyt, mem_singleton_iff.mp h, hez]; rfl)
  have hfC : ∀ᶠ w in 𝓝[≠] z, f w = F 0 := by
    filter_upwards [hF z] with w hw
    rw [← hw, hconst]
  filter_upwards [ht.eventually hfC, htgt] with y hy hyt
  have hy' : mk 1 (e.symm y) = y := e.right_inv hyt
  change η y = F 0
  rw [← hy']; exact hy

/-- **The Prym differential of the elliptic involution.** On the elliptic curve
`E = ℂ ⧸ (ℤ + iℤ)` with the involution `t(z) = -z` (the double cover `E → E/±1 ≅ ℙ¹`)
and the cycle `Ã = [0, 1]`, the form `v = ½ dz` is a normalized Prym basis: `t^*v = -v`,
every holomorphic one-form on `E` is (off a discrete set) a multiple of `v` (Liouville), and
`∮_Ã v - ∮_{tÃ} v = ½ + ½ = 1`. A genuine instance at `n = 1`, with a nonzero `v`.
Catalogue: qt-def-prym-differentials. -/
theorem isPrymBasis_neg :
    IsPrymBasis (Neg.neg : Tor 1 → Tor 1) baseA ![fun _ => (1 / 2 : ℂ)] where
  isPrymDifferential i := by
    obtain rfl := Subsingleton.elim i 0
    refine ⟨isFirstKind_const _, fun p => ?_⟩
    rw [pullbackForm_neg]
    rfl
  exists_eventuallyEq_sum η hη := by
    obtain ⟨C, hC⟩ := exists_eventuallyEq_const η hη.1
    refine ⟨![2 * C], hC.mono fun p hp => ?_⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hp]
    ring
  prymPeriod_A i j := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have hA : baseA 0 = fun r : ℝ => mk 1 (r * 1) := by
      funext r; simp [baseA]
    have hA' : Neg.neg ∘ baseA 0 = fun r : ℝ => mk 1 (r * (-1)) := by
      funext r; simp only [hA, Function.comp_apply, mul_neg]; rfl
    simp only [prymPeriod, Matrix.cons_val_zero, if_true]
    rw [hA', hA, integralAlong_const_mk, integralAlong_const_mk]
    norm_num

end QT.Witnesses.Algebra.Vertex.FreeBoson.Prym
