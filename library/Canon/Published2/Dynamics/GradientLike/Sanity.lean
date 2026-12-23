import Canon.Published2.Dynamics.GradientLike
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.StableManifold.Sanity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Dynamics.OmegaLimit

/-!
# Gradient-like flows: examples and first properties

The examples are the gradient flows, the flow on a sphere that runs from one pole to the other, and
a linear saddle. The rotation of the circle is no gradient-like flow. For the flow of a vector field
the stable sets are the stable manifolds, and the flow of `-ξ` is gradient-like if `ξ` is a
gradient-like vector field.
-/

namespace Published2.Dynamics.GradientLikeSanity

open Filter Set Topology
open scoped ContDiff Gradient Manifold RealInnerProductSpace

section General

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-! ### Rest points, stable and unstable sets -/

/-- The rest points are the fixed points of the action of the real line. -/
theorem restPoints_eq_fixedPoints :
    restPoints φ = letI := φ.toAddAction; AddAction.fixedPoints ℝ X :=
  rfl

/-- A point on the orbit of a rest point is that rest point. -/
theorem eq_of_apply_mem_restPoints {x : X} {t : ℝ} (h : φ t x ∈ restPoints φ) : φ t x = x := by
  have := φ.map_add (-t) t x
  rwa [neg_add_cancel, φ.map_zero_apply, h (-t), eq_comm] at this

/-- A point that a flow fixes for all small positive times is a rest point. -/
theorem mem_restPoints_of_forall_small {x : X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, 0 < t → t < ε → φ t x = x) : x ∈ restPoints φ := by
  have hnat : ∀ (n : ℕ) (t : ℝ), φ t x = x → φ (n * t) x = x := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, φ.map_add, ht, ih]
  have hpos : ∀ t, 0 < t → φ t x = x := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / ε)
    have hn0 : 0 < (n : ℝ) := (by positivity : 0 < t / ε).trans hn
    have := hnat n (t / n)
      (h _ (by positivity) (by rwa [div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hε]))
    rwa [mul_div_cancel₀ _ hn0.ne'] at this
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := φ.map_add t (-t) x
    rw [hpos (-t) (by linarith), add_neg_cancel, φ.map_zero_apply] at this
    exact this.symm
  · exact φ.map_zero_apply x
  · exact hpos t ht

/-- The limit of an orbit is a rest point. -/
theorem mem_restPoints_of_tendsto [T2Space X] {x p : X} (h : Tendsto (φ · x) atTop (𝓝 p)) :
    p ∈ restPoints φ := fun t ↦ by
  have h₁ : Tendsto (fun s ↦ φ (t + s) x) atTop (𝓝 (φ t p)) := by
    simp only [φ.map_add]
    exact ((φ.continuous_toFun t).tendsto p).comp h
  exact tendsto_nhds_unique h₁ (h.comp (tendsto_atTop_add_const_left atTop t tendsto_id))

/-- Only the rest points in a set count for its stable set. -/
theorem stableSet_inter_restPoints [T2Space X] (K : Set X) :
    stableSet φ (K ∩ restPoints φ) = stableSet φ K :=
  Subset.antisymm (fun _ ⟨p, hp, h⟩ ↦ ⟨p, hp.1, h⟩)
    fun _ ⟨p, hp, h⟩ ↦ ⟨p, ⟨hp, mem_restPoints_of_tendsto φ h⟩, h⟩

/-- A rest point lies in its own stable set. -/
theorem inter_restPoints_subset_stableSet (K : Set X) : K ∩ restPoints φ ⊆ stableSet φ K :=
  fun p hp ↦ ⟨p, hp.1, by simp only [hp.2 _, tendsto_const_nhds]⟩

/-- Stable sets are invariant under the flow. -/
theorem isInvariant_stableSet (K : Set X) : IsInvariant φ (stableSet φ K) := fun t x ⟨p, hp, h⟩ ↦
  ⟨p, hp, by
    simp only [← φ.map_add]
    exact h.comp (tendsto_atTop_add_const_right atTop t tendsto_id)⟩

/-- Disjoint sets have disjoint stable sets. -/
theorem disjoint_stableSet [T2Space X] {K L : Set X} (h : Disjoint K L) :
    Disjoint (stableSet φ K) (stableSet φ L) :=
  Set.disjoint_left.2 fun _ ⟨_, hp, hxp⟩ ⟨_, hq, hxq⟩ ↦
    Set.disjoint_left.1 h hp (tendsto_nhds_unique hxp hxq ▸ hq)

/-- The unstable set is the stable set of the reversed flow. -/
theorem stableSet_reverse (K : Set X) : stableSet φ.reverse K = unstableSet φ K := by
  ext x
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [← map_neg_atTop, tendsto_map'_iff]
  rfl

/-! ### Strict Lyapunov functions -/

variable {φ}

/-- A strict Lyapunov function never increases along an orbit. -/
theorem antitone_of_isStrictLyapunov {f : X → ℝ} (h : IsStrictLyapunov φ f) (x : X) :
    Antitone fun t ↦ f (φ t x) := by
  by_cases hx : x ∈ restPoints φ
  · simp only [hx _]
    exact antitone_const
  · exact (h.strictAnti x hx).antitone

/-- In a gradient-like flow a point that returns to itself is a rest point. -/
theorem mem_restPoints_of_periodic (h : IsGradientLike φ) {x : X} {t : ℝ} (ht : t ≠ 0)
    (hx : φ t x = x) : x ∈ restPoints φ := by
  obtain ⟨f, hf⟩ := h
  by_contra hn
  refine ht ((hf.strictAnti x hn).injective ?_)
  simp only [hx, φ.map_zero_apply]

/-- In a gradient-like flow all `ω`-limit points are rest points. -/
theorem omegaLimit_subset_restPoints [T2Space X] (h : IsGradientLike φ) (x : X) :
    omegaLimit atTop φ {x} ⊆ restPoints φ := by
  obtain ⟨f, hf⟩ := h
  intro y hy
  have hanti := antitone_of_isStrictLyapunov hf x
  have key : ∀ z ∈ omegaLimit atTop φ {x}, (∀ t, f z ≤ f (φ t x)) ∧
      ∀ c, (∀ t, c ≤ f (φ t x)) → c ≤ f z := by
    intro z hz
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    have hfz : MapClusterPt (f z) atTop fun t ↦ f (φ t x) :=
      hz.continuousAt_comp hf.continuous.continuousAt
    constructor
    · intro t
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨s, hs, hts⟩ := ((hfz.frequently (lt_mem_nhds hlt)).and_eventually
        (eventually_ge_atTop t)).exists
      exact absurd (hanti hts) (not_le.2 hs)
    · intro c hc
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨s, hs⟩ := (hfz.frequently (gt_mem_nhds hlt)).exists
      exact absurd (hc s) (not_le.2 hs)
  have hinv : ∀ t, φ t y ∈ omegaLimit atTop φ {x} := fun t ↦ by
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy ⊢
    have h₁ : MapClusterPt (φ t y) atTop fun s ↦ φ (t + s) x := by
      simp only [φ.map_add]
      exact hy.continuousAt_comp (φ.continuous_toFun t).continuousAt
    exact h₁.of_comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  have hconst : ∀ t, f (φ t y) = f y := fun t ↦
    le_antisymm ((key y hy).2 _ (key _ (hinv t)).1) ((key _ (hinv t)).2 _ (key y hy).1)
  by_contra hn
  exact one_ne_zero ((hf.strictAnti y hn).injective
    (show f (φ 1 y) = f (φ 0 y) by rw [hconst, hconst]))

/-- On a compact space the stable sets of the rest points of a gradient-like flow with finitely many
rest points cover everything. -/
theorem stableSet_restPoints_eq_univ [CompactSpace X] [T2Space X] (h : IsGradientLike φ)
    (hfin : (restPoints φ).Finite) : stableSet φ (restPoints φ) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, hp⟩ := nonempty_omegaLimit atTop φ {x} (singleton_nonempty x)
  have hpr := omegaLimit_subset_restPoints h x hp
  refine ⟨p, hpr, tendsto_nhds.2 fun U hU hpU ↦ ?_⟩
  obtain ⟨V, hV, hdisj⟩ := hfin.t2_separation
  have hsub : omegaLimit atTop φ {x} ⊆ (U ∩ V p) ∪ ⋃ q ∈ restPoints φ \ {p}, V q := by
    intro q hq
    by_cases hqp : q = p
    · rw [hqp]
      exact Or.inl ⟨hpU, (hV p).1⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨omegaLimit_subset_restPoints h x hq, hqp⟩, (hV q).1⟩)
  have hopen : IsOpen (⋃ q ∈ restPoints φ \ {p}, V q) := isOpen_biUnion fun q _ ↦ (hV q).2
  have hopen' : IsOpen (U ∩ V p) := hU.inter (hV p).2
  have hev := eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop φ {x}
    (hopen'.union hopen) hsub
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hdis : Disjoint (U ∩ V p) (⋃ q ∈ restPoints φ \ {p}, V q) :=
    disjoint_iUnion₂_right.2 fun q hq ↦
      (hdisj hpr hq.1 (Ne.symm hq.2)).mono_left inter_subset_right
  have hconn : IsPreconnected ((fun t ↦ φ t x) '' Ici T) :=
    isPreconnected_Ici.image _ (φ.continuous continuous_id continuous_const).continuousOn
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hp
  obtain ⟨s, hs, hTs⟩ := ((hp.frequently (hopen'.mem_nhds ⟨hpU, (hV p).1⟩)).and_eventually
    (eventually_ge_atTop T)).exists
  have hall := hconn.subset_left_of_subset_union hopen' hopen hdis
    (image_subset_iff.2 fun t ht ↦ hT t ht rfl) ⟨_, mem_image_of_mem _ hTs, hs⟩
  exact mem_atTop_sets.2 ⟨T, fun t ht ↦ (hall (mem_image_of_mem _ ht)).1⟩

end General

/-! ### Gradient flows -/

/-- A differentiable function is a strict Lyapunov function of the flow of its negative gradient. -/
theorem isStrictLyapunov_of_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : Flow ℝ E} {f : E → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x t, HasDerivAt (φ · x) (-∇ f (φ t x)) t) : IsStrictLyapunov φ f := by
  refine ⟨hf.continuous, fun x hx ↦ ?_⟩
  have hder : ∀ t, HasDerivAt (fun t ↦ f (φ t x)) (-‖∇ f (φ t x)‖ ^ 2) t := fun t ↦ by
    have := (hf (φ t x)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (h x t)
    rwa [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] at this
  have hanti : Antitone fun t ↦ f (φ t x) := antitone_of_deriv_nonpos
    (fun t ↦ (hder t).differentiableAt) fun t ↦ by
      rw [(hder t).deriv]
      nlinarith [sq_nonneg ‖∇ f (φ t x)‖]
  intro s t hst
  refine lt_of_le_of_ne (hanti hst.le) fun heq ↦ hx ?_
  have hconst : ∀ r ∈ Ioo s t, ∇ f (φ r x) = 0 := fun r hr ↦ by
    have hev : (fun u ↦ f (φ u x)) =ᶠ[𝓝 r] fun _ ↦ f (φ t x) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      exact le_antisymm ((hanti hu.1.le).trans heq.ge) (hanti hu.2.le)
    have h0 := (hder r).unique ((hasDerivAt_const r (f (φ t x))).congr_of_eventuallyEq hev)
    simpa using h0
  have hmove : ∀ r ∈ Ioo s t, ∀ r' ∈ Ioo s t, φ r x = φ r' x := fun r hr r' hr' ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u _ ↦ (h x u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(h x u).deriv, hconst u hu, neg_zero]; rfl) hr hr'
  have hmid : φ ((s + t) / 2) x ∈ restPoints φ :=
    mem_restPoints_of_forall_small φ (ε := (t - s) / 2) (by linarith) fun u hu hu' ↦ by
      rw [← φ.map_add]
      exact hmove _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
  rwa [eq_of_apply_mem_restPoints φ hmid] at hmid

/-! ### The flow from the south pole to the north pole of a sphere -/

section Sphere

open Metric Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : sphere (0 : E) 1)

theorem abs_height_le_one (x : sphere (0 : E) 1) : |⟪(v : E), x⟫| ≤ 1 := by
  simpa using abs_real_inner_le_norm (v : E) x

theorem cosh_add_mul_sinh_pos {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) : 0 < cosh t + a * sinh t := by
  have h : |a * sinh t| ≤ |sinh t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h' : |sinh t| < cosh t := by
    rw [abs_lt]
    constructor <;> nlinarith [cosh_sub_sinh t, cosh_add_sinh t, exp_pos t, exp_pos (-t)]
  linarith [neg_abs_le (a * sinh t)]

/-- The flow on the unit sphere that runs along the meridians from the pole `-v` to the pole `v`:
the gradient flow of the height over the equator. -/
noncomputable def northSouth : Flow ℝ (sphere (0 : E) 1) where
  toFun t x := ⟨(cosh t + ⟪(v : E), x⟫ * sinh t)⁻¹ •
    ((x : E) + (sinh t + (cosh t - 1) * ⟪(v : E), x⟫) • (v : E)), by
      have hD := cosh_add_mul_sinh_pos (abs_height_le_one v x) t
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_of_nonneg hD.le,
        inv_mul_eq_one₀ hD.ne', ← sq_eq_sq₀ hD.le (norm_nonneg _), norm_add_sq_real,
        norm_smul, mul_pow, real_inner_smul_right, real_inner_comm, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere, norm_eq_abs, sq_abs]
      linear_combination (1 - ⟪(x : E), v⟫ ^ 2) * cosh_sq t⟩
  cont' := Continuous.subtype_mk (Continuous.smul
    (Continuous.inv₀ (f := fun p : ℝ × sphere (0 : E) 1 ↦ cosh p.1 + ⟪(v : E), p.2⟫ * sinh p.1)
      (by fun_prop) fun p ↦ (cosh_add_mul_sinh_pos (abs_height_le_one v p.2) p.1).ne')
    (by fun_prop)) _
  map_zero' x := Subtype.ext (by simp)
  map_add' s t x := by
    have hD := cosh_add_mul_sinh_pos (abs_height_le_one v x) t
    have hD' := cosh_add_mul_sinh_pos (abs_height_le_one v x) (s + t)
    refine Subtype.ext ?_
    simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    generalize ⟪(v : E), x⟫ = a at *
    obtain ⟨D, hDa⟩ : ∃ D, cosh t + a * sinh t = D := ⟨_, rfl⟩
    obtain ⟨D', hDa'⟩ : ∃ D', cosh (s + t) + a * sinh (s + t) = D' := ⟨_, rfl⟩
    rw [hDa] at hD ⊢
    rw [hDa'] at hD' ⊢
    have e : cosh s + D⁻¹ * (a + (sinh t + (cosh t - 1) * a) * 1 ^ 2) * sinh s = D' / D := by
      field_simp
      rw [← hDa, ← hDa', cosh_add, sinh_add]
      ring
    rw [e]
    match_scalars
    · field_simp
    · field_simp
      rw [← hDa, cosh_add, sinh_add]
      ring

/-- The height over the equator after time `t`. -/
theorem height_northSouth (t : ℝ) (x : sphere (0 : E) 1) : ⟪(v : E), northSouth v t x⟫ =
    (sinh t + ⟪(v : E), x⟫ * cosh t) / (cosh t + ⟪(v : E), x⟫ * sinh t) := by
  show ⟪(v : E), (_ : ℝ)⁻¹ • ((x : E) + _ • (v : E))⟫ = _
  rw [inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, div_eq_inv_mul]
  ring

theorem height_eq_one_iff {x : sphere (0 : E) 1} : ⟪(v : E), x⟫ = 1 ↔ x = v := by
  rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere x),
    Subtype.ext_iff, eq_comm]

theorem height_eq_neg_one_iff {x : sphere (0 : E) 1} : ⟪(v : E), x⟫ = -1 ↔ x = -v := by
  rw [inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere x),
    Subtype.ext_iff, coe_neg_sphere, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]

/-- The north–south flow has exactly the two poles as rest points. -/
theorem restPoints_northSouth : restPoints (northSouth v) = {v, -v} := by
  ext x
  have ha := abs_height_le_one v x
  constructor
  · intro hx
    have h := height_northSouth v 1 x
    rw [hx 1, eq_div_iff (cosh_add_mul_sinh_pos ha 1).ne'] at h
    have h' : (1 - ⟪(v : E), x⟫) * (1 + ⟪(v : E), x⟫) * sinh 1 = 0 := by linear_combination -h
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sinh_pos_iff.2 one_pos).ne') with h | h
    · exact Or.inl ((height_eq_one_iff v).1 (by linarith))
    · exact Or.inr ((height_eq_neg_one_iff v).1 (by linarith))
  · rintro (rfl | rfl) t
    · refine (height_eq_one_iff x).1 ?_
      have hD := cosh_add_mul_sinh_pos ha t
      rw [height_northSouth, div_eq_one_iff_eq hD.ne', (height_eq_one_iff x).2 rfl]
      ring
    · refine (height_eq_neg_one_iff v).1 ?_
      have hD := cosh_add_mul_sinh_pos ha t
      rw [height_northSouth, div_eq_iff hD.ne', (height_eq_neg_one_iff v).2 rfl]
      ring

/-- The depth under the equator is a strict Lyapunov function of the north–south flow. -/
theorem isStrictLyapunov_northSouth :
    IsStrictLyapunov (northSouth v) fun x ↦ -⟪(v : E), x⟫ := by
  refine ⟨by fun_prop, fun x hx s t hst ↦ neg_lt_neg ?_⟩
  have ha := abs_height_le_one v x
  rw [restPoints_northSouth, mem_insert_iff, mem_singleton_iff, not_or, ← height_eq_one_iff v,
    ← height_eq_neg_one_iff v] at hx
  have h1 : ⟪(v : E), x⟫ < 1 := lt_of_le_of_ne (abs_le.1 ha).2 hx.1
  have h2 : -1 < ⟪(v : E), x⟫ := lt_of_le_of_ne (abs_le.1 ha).1 (Ne.symm hx.2)
  rw [height_northSouth, height_northSouth,
    div_lt_div_iff₀ (cosh_add_mul_sinh_pos ha s) (cosh_add_mul_sinh_pos ha t), ← sub_pos]
  have h : 0 < (1 - ⟪(v : E), x⟫) * (1 + ⟪(v : E), x⟫) * sinh (t - s) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (sinh_pos_iff.2 (by linarith))
  rw [sinh_sub] at h
  linarith

theorem isGradientLike_northSouth : IsGradientLike (northSouth v) :=
  ⟨_, isStrictLyapunov_northSouth v⟩

/-- The stable set of the north pole is the sphere without the south pole. -/
theorem stableSet_northSouth : stableSet (northSouth v) {v} = {-v}ᶜ := by
  ext x
  constructor
  · rintro ⟨p, rfl, h⟩ rfl
    have hrest : -p ∈ restPoints (northSouth p) := by
      rw [restPoints_northSouth]
      exact Or.inr rfl
    simp only [hrest _, tendsto_const_nhds_iff] at h
    have := (height_eq_one_iff p).2 h
    rw [(height_eq_neg_one_iff p).2 rfl] at this
    norm_num at this
  · intro hx
    refine ⟨v, rfl, ?_⟩
    have hne : 1 + ⟪(v : E), x⟫ ≠ 0 := fun h ↦ hx ((height_eq_neg_one_iff v).1 (by linarith))
    have hexp : Tendsto (fun t : ℝ ↦ exp (-(2 * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have hlim : Tendsto (fun t ↦ ⟪(v : E), northSouth v t x⟫) atTop (𝓝 1) := by
      have := ((hexp.const_mul (1 - ⟪(v : E), x⟫)).const_sub (1 + ⟪(v : E), x⟫)).div
        ((hexp.const_mul (1 - ⟪(v : E), x⟫)).const_add (1 + ⟪(v : E), x⟫)) (by simpa using hne)
      rw [mul_zero, sub_zero, add_zero, div_self hne] at this
      refine this.congr fun t ↦ ?_
      have h₁ : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have h₂ : exp (-t) * exp (-t) = exp (-(2 * t)) := by rw [← exp_add]; ring_nf
      rw [height_northSouth, ← mul_div_mul_left _ _ (by positivity : 2 * exp (-t) ≠ 0), sinh_eq,
        cosh_eq]
      refine congr_arg₂ (fun a b : ℝ ↦ a / b) ?_ ?_
      · linear_combination -(1 + ⟪(v : E), x⟫) * h₁ + (1 - ⟪(v : E), x⟫) * h₂
      · linear_combination -(1 + ⟪(v : E), x⟫) * h₁ - (1 - ⟪(v : E), x⟫) * h₂
    rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ t, ‖(northSouth v t x : E) - v‖ = √(2 - 2 * ⟪(v : E), northSouth v t x⟫) := by
      intro t
      rw [← sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
        real_inner_comm]
      ring_nf
    simp only [hnorm]
    simpa using ((hlim.const_mul 2).const_sub 2).sqrt

end Sphere

/-! ### A sink and a saddle -/

/-- The flow on the line that shrinks all numbers at unit rate. -/
noncomputable def shrink : Flow ℝ ℝ where
  toFun t x := Real.exp (-t) * x
  cont' := by fun_prop
  map_zero' x := by simp
  map_add' s t x := by rw [neg_add, Real.exp_add, mul_assoc]

/-- The square is a strict Lyapunov function of the shrinking flow. -/
theorem isStrictLyapunov_shrink : IsStrictLyapunov shrink fun x ↦ x ^ 2 := by
  refine ⟨by fun_prop, fun x hx s t hst ↦ ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx fun t ↦ mul_zero (Real.exp (-t))
  show (Real.exp (-t) * x) ^ 2 < (Real.exp (-s) * x) ^ 2
  rw [mul_pow, mul_pow]
  gcongr

/-- The linear saddle: the first coordinate shrinks and the second grows. -/
noncomputable def saddle : Flow ℝ (ℝ × ℝ) where
  toFun t p := (Real.exp (-t) * p.1, Real.exp t * p.2)
  cont' := by fun_prop
  map_zero' p := by simp
  map_add' s t p := by simp only [neg_add, Real.exp_add, mul_assoc]

/-- The stable set of the saddle point is the first axis. -/
theorem stableSet_saddle : stableSet saddle {0} = {p | p.2 = 0} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨_, rfl, h⟩
    have h₁ : Tendsto (fun t : ℝ ↦ Real.exp t * b) atTop (𝓝 0) := (continuous_snd.tendsto _).comp h
    have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.mul h₁
    simp only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_zero] at h₂
    exact tendsto_const_nhds_iff.1 h₂
  · rintro rfl
    refine ⟨0, rfl, Tendsto.prodMk_nhds ?_ ?_⟩
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const a
    · simp

/-- The unstable set of the saddle point is the second axis. -/
theorem unstableSet_saddle : unstableSet saddle {0} = {p | p.1 = 0} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨_, rfl, h⟩
    have h₁ : Tendsto (fun t : ℝ ↦ Real.exp (-t) * a) atBot (𝓝 0) :=
      (continuous_fst.tendsto _).comp h
    have h₂ := Real.tendsto_exp_atBot.mul h₁
    simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_zero] at h₂
    exact tendsto_const_nhds_iff.1 h₂
  · rintro rfl
    refine ⟨0, rfl, Tendsto.prodMk_nhds ?_ ?_⟩
    · simp
    · simpa using Real.tendsto_exp_atBot.mul_const b

/-! ### A flow that is not gradient-like -/

/-- The rotation of the circle at unit speed. -/
noncomputable def rotation : Flow ℝ Circle where
  toFun t z := Circle.exp t * z
  cont' := by fun_prop
  map_zero' z := by simp
  map_add' s t z := by rw [Circle.exp_add, mul_assoc]

/-- The rotation of the circle has no rest points, although every point returns to itself. -/
theorem restPoints_rotation : restPoints rotation = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦
    Circle.exp_pi_ne_one (mul_eq_right.1 (show Circle.exp Real.pi * z = z from hz Real.pi))

/-- The rotation of the circle is not gradient-like. -/
theorem not_isGradientLike_rotation : ¬ IsGradientLike rotation := fun h ↦ by
  have h₁ : rotation (2 * Real.pi) 1 = 1 := by
    show Circle.exp (2 * Real.pi) * 1 = 1
    rw [Circle.exp_two_pi, mul_one]
  have h₂ : Circle.exp Real.pi * 1 = 1 :=
    mem_restPoints_of_periodic h Real.two_pi_pos.ne' h₁ Real.pi
  exact Circle.exp_pi_ne_one (by rwa [mul_one] at h₂)

/-! ### Flows of vector fields -/

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [BoundarylessManifold I M] [T2Space M] {ξ : ∀ x : M, TangentSpace I x}

/-- For the flow of a vector field the stable set of a point is its stable manifold. -/
theorem stableSet_eq_stableManifold [IsManifold I 1 M]
    (hξ : ContMDiff I I.tangent 1 fun x ↦ (⟨x, ξ x⟩ : TangentBundle I M)) {φ : Flow ℝ M}
    (hφ : ∀ x, IsMIntegralCurve (φ · x) ξ) (p : M) :
    stableSet φ {p} = Morse.stableManifold ξ p := by
  rw [StableManifoldSanity.stableManifold_eq_of_flow hξ φ φ.map_zero_apply hφ]
  simp [stableSet]

/-- For the flow of a vector field the unstable set of a point is its unstable manifold. -/
theorem unstableSet_eq_unstableManifold [IsManifold I 1 M]
    (hξ : ContMDiff I I.tangent 1 fun x ↦ (⟨x, ξ x⟩ : TangentBundle I M)) {φ : Flow ℝ M}
    (hφ : ∀ x, IsMIntegralCurve (φ · x) ξ) (p : M) :
    unstableSet φ {p} = Morse.unstableManifold ξ p := by
  rw [StableManifoldSanity.unstableManifold_eq_of_flow hξ φ φ.map_zero_apply hφ]
  simp [unstableSet]

omit [CompleteSpace E] in
/-- If the field `ξ` is gradient-like for the Morse function `f`, then `f` is a strict Lyapunov
function of the flow of `-ξ`. -/
theorem isStrictLyapunov_of_isGradientLike [IsManifold I ∞ M] {f : M → ℝ}
    (h : Morse.IsGradientLike I f ξ) {φ : Flow ℝ M} (hφ : ∀ x, IsMIntegralCurve (φ · x) (-ξ)) :
    IsStrictLyapunov φ f := by
  have hξ : ContMDiff I I.tangent 1 fun x ↦ (⟨x, (-ξ) x⟩ : TangentBundle I M) :=
    (h.contMDiff_field.of_le (by simp)).neg_section
  refine ⟨h.contMDiff.continuous, fun x hx ↦ strictAnti_of_deriv_neg fun t ↦ ?_⟩
  have hc : ¬Manifold.IsCriticalPoint I f (φ t x) := fun hc ↦ by
    have h0 : (-ξ) (φ t x) = 0 :=
      neg_eq_zero.2 ((Morse.GradientLikeSanity.eq_zero_iff h (φ t x)).2 hc)
    have h1 : φ t x ∈ restPoints φ := fun s ↦ congrFun
      (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hξ (hφ (φ t x))
        (isMIntegralCurve_const h0) (φ.map_zero_apply _)) s
    exact hx (eq_of_apply_mem_restPoints φ h1 ▸ h1)
  have h1 := (h.contMDiff.mdifferentiable (by simp) (φ t x)).hasMFDerivAt.comp t (hφ x t)
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℝ, L = (mfderiv I 𝓘(ℝ, ℝ) f (φ t x)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((-ξ) (φ t x))) := ⟨_, rfl⟩
  have h2 : HasFDerivAt (fun t ↦ f (φ t x)) L t := hL ▸ hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h3 : L 1 = -mfderiv I 𝓘(ℝ, ℝ) f (φ t x) (ξ (φ t x)) := by
    rw [hL]
    exact (congrArg (mfderiv I 𝓘(ℝ, ℝ) f (φ t x)) (one_smul ℝ ((-ξ) (φ t x)))).trans (map_neg _ _)
  rw [h2.hasDerivAt.deriv, h3]
  exact neg_lt_zero (α := ℝ).2 (h.pos _ hc)

end VectorField

end Published2.Dynamics.GradientLikeSanity
