import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Invariance of dimension and of the boundary

A point of the boundary hyperplane of a half-space has no neighbourhood homeomorphic to an open
subset of `ℝⁿ`, and non-empty open subsets of spaces of different dimensions are not homeomorphic.
-/

noncomputable section

open Metric Set Filter
open scoped Topology unitInterval

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

/-- If a chart sends a neighbourhood `A` of `p` into a vector space, then on `A` without `p` the
chart, moved to vanish at `p`, is not null-homotopic as a map into the punctured space. -/
lemma not_nullhomotopic_chart_sub (e : OpenPartialHomeomorph X F) {p : X} {A : Set X}
    (hA : A ∈ 𝓝 p) (hAs : A ⊆ e.source) (ψ : C({x : X // x ∈ A ∧ x ≠ p}, {v : F // v ≠ 0}))
    (hψ : ∀ x, (ψ x : F) = e x - e p) : ¬ ψ.Nullhomotopic := by
  rintro ⟨c, hc⟩
  have hp : p ∈ e.source := hAs (mem_of_mem_nhds hA)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.image_mem_nhds hp hA)
  have hk : ∀ u : sphere (0 : F) 1, ∃ x ∈ A, e x = e p + r • (u : F) := fun u ↦ by
    obtain ⟨x, hx, hxe⟩ := hball (show e p + r • (u : F) ∈ closedBall (e p) r by
      simp [norm_smul, abs_of_pos hr])
    exact ⟨x, hx, hxe⟩
  have hmem : ∀ u : sphere (0 : F) 1, e.symm (e p + r • (u : F)) ∈ A ∧
      e.symm (e p + r • (u : F)) ≠ p ∧ e (e.symm (e p + r • (u : F))) = e p + r • (u : F) := by
    intro u
    obtain ⟨x, hx, hxe⟩ := hk u
    rw [← hxe, e.left_inv (hAs hx)]
    refine ⟨hx, fun h ↦ ?_, rfl⟩
    rw [h] at hxe
    exact smul_ne_zero hr.ne' (ne_of_mem_sphere u.2 one_ne_zero) (left_eq_add.1 hxe)
  let k : C(sphere (0 : F) 1, {x : X // x ∈ A ∧ x ≠ p}) :=
    ⟨fun u ↦ ⟨_, (hmem u).1, (hmem u).2.1⟩, Continuous.subtype_mk
      (e.continuousOn_symm.comp_continuous (by fun_prop) fun u ↦ by
        obtain ⟨x, hx, hxe⟩ := hk u
        exact hxe ▸ e.map_source (hAs hx)) _⟩
  let i : C(sphere (0 : F) 1, {v : F // v ≠ 0}) :=
    ⟨fun u ↦ ⟨u, ne_of_mem_sphere u.2 one_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  have h1 : i.Homotopic (ψ.comp k) := homotopic_smul_of_pos i _ (fun _ ↦ r) (fun _ ↦ hr) fun u ↦ by
    simp [hψ, k, (hmem u).2.2, i]
  exact not_homotopic_const_of_coe_eq i (fun _ ↦ rfl) c
    (h1.trans (by simpa using hc.comp (ContinuousMap.Homotopic.refl k)))

/-- A point with an open neighbourhood homeomorphic to an open set of `ℝⁿ` has no neighbourhood
inside it that becomes contractible without the point. -/
lemma not_contractibleSpace_punctured (e : OpenPartialHomeomorph X F) {p : X} {A : Set X}
    (hA : A ∈ 𝓝 p) (hAs : A ⊆ e.source) : ¬ ContractibleSpace {x : X // x ∈ A ∧ x ≠ p} := by
  intro h
  have hp : p ∈ e.source := hAs (mem_of_mem_nhds hA)
  let ψ : C({x : X // x ∈ A ∧ x ≠ p}, {v : F // v ≠ 0}) :=
    ⟨fun x ↦ ⟨e x - e p, sub_ne_zero.2 fun h ↦ x.2.2 (e.injOn (hAs x.2.1) hp h)⟩,
      Continuous.subtype_mk ((e.continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ hAs x.2.1).sub continuous_const) _⟩
  obtain ⟨c, hc⟩ := id_nullhomotopic {x : X // x ∈ A ∧ x ≠ p}
  exact not_nullhomotopic_chart_sub e hA hAs ψ (fun _ ↦ rfl)
    ⟨ψ c, by simpa using (ContinuousMap.Homotopic.refl ψ).comp hc⟩

/-- A point of the boundary hyperplane of the half-space has no open neighbourhood homeomorphic
to an open subset of `ℝⁿ`. -/
theorem notMem_source_of_apply_zero_eq_zero {n : ℕ} [NeZero n]
    (e : OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanHalfSpace n} (hp : p.val 0 = 0) : p ∉ e.source := by
  intro hps
  obtain ⟨V, hV, hVs⟩ : ∃ V ∈ 𝓝 p.val, Subtype.val ⁻¹' V ⊆ e.source :=
    mem_nhds_subtype _ p e.source |>.1 (e.open_source.mem_nhds hps)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  let A : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' ball p.val ε
  have hA : A ∈ 𝓝 p := continuous_subtype_val.continuousAt (ball_mem_nhds _ hε)
  refine not_contractibleSpace_punctured e hA ((preimage_mono hball).trans hVs) ?_
  let T : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ ball p.val ε ∧ 0 ≤ x 0 ∧ x ≠ p.val}
  let h : {x : EuclideanHalfSpace n // x ∈ A ∧ x ≠ p} ≃ₜ T :=
    { toFun := fun x ↦ ⟨x.1.1, x.2.1, x.1.2, fun hx ↦ x.2.2 (Subtype.ext hx)⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.2.1⟩, x.2.1, fun hx ↦ x.2.2.2 (congrArg Subtype.val hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  set c : EuclideanSpace ℝ (Fin n) := p.val + EuclideanSpace.single (0 : Fin n) (ε / 2) with hc
  have hc0 : c 0 = ε / 2 := by simp [hc, hp]
  have hcT : c ∈ T := by
    refine ⟨?_, by rw [hc0]; positivity, fun h ↦ ?_⟩
    · simp [hc, abs_of_pos hε, half_lt_self hε]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
      simp only [hc0, hp] at this
      linarith
  have hT : StarConvex ℝ c T := by
    intro x hx a b ha hb hab
    refine ⟨convex_ball _ _ hcT.1 hx.1 ha hb hab, ?_, fun h ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := mul_nonneg ha hcT.2.1
      have := mul_nonneg hb hx.2.1
      linarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hp] at h0
      have ha0 : a = 0 := by nlinarith [mul_nonneg hb hx.2.1]
      subst ha0
      rw [zero_add] at hab
      subst hab
      exact hx.2.2 (by simpa using h)
  have := hT.contractibleSpace ⟨c, hcT⟩
  exact h.contractibleSpace

/-- A map from a space to a larger-dimensional punctured space extends over the origin after a
homotopy: on the unit sphere it is null-homotopic. -/
lemma nullhomotopic_sphere_of_finrank_lt (hEF : Module.finrank ℝ E < Module.finrank ℝ F)
    (a : C(sphere (0 : E) 1, {v : F // v ≠ 0})) {g : E → F} (hg : Continuous g)
    (hga : ∀ u, (a u : F) = g u) : a.Nullhomotopic := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · have : IsEmpty (sphere (0 : E) 1) := isEmpty_coe_sort.2 he
    have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨⟨v, hv⟩, ⟨⟨⟨fun q ↦ isEmptyElim q.2, by fun_prop⟩, fun x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x⟩⟩⟩
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hg.norm.continuousOn
  set c := ‖g u₀‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 (by rw [← hga ⟨u₀, hu₀⟩]; exact (a _).2)
  obtain ⟨φ, hφ, happrox, -⟩ :=
    hg.exists_contDiff_approx 1 continuous_const (ε := fun _ ↦ c / 4) fun _ ↦ by positivity
  obtain ⟨q, hq, hqc⟩ := ((hφ.of_le le_rfl).dense_compl_range_of_finrank_lt_finrank hEF).exists_dist_lt
    (0 : F) (show (0 : ℝ) < c / 4 by positivity)
  have hne : ∀ x : E, φ x - q ≠ 0 := fun x h ↦ hq ⟨x, sub_eq_zero.1 h⟩
  let b : C(sphere (0 : E) 1, {v : F // v ≠ 0}) :=
    ⟨fun u ↦ ⟨φ u - q, hne _⟩,
      ((hφ.continuous.comp continuous_subtype_val).sub continuous_const).subtype_mk _⟩
  have hab : a.Homotopic b := homotopic_of_forall_segment a b fun u t h ↦ by
    have h1 : c ≤ ‖(a u : F)‖ := by rw [hga]; exact hmin u.2
    have h2 : ‖(b u : F) - (a u : F)‖ < c / 2 := by
      have ha := happrox u
      rw [dist_eq_norm] at ha
      rw [dist_zero_left] at hqc
      have h3 : (b u : F) - (a u : F) = (φ u - g u) - q := by simp [b, hga]; abel
      rw [h3]
      linarith [norm_sub_le (φ u - g u) q]
    have h4 : (a u : F) = -((t : ℝ) • ((b u : F) - (a u : F))) := by
      rw [eq_neg_iff_add_eq_zero]; refine Eq.trans ?_ h; module
    have h5 : ‖(a u : F)‖ ≤ ‖(b u : F) - (a u : F)‖ := by
      conv_lhs => rw [h4, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    linarith
  refine ⟨⟨φ 0 - q, hne 0⟩, hab.trans ⟨
    { toFun := fun p ↦ ⟨φ ((1 - (p.1 : ℝ)) • (p.2 : E)) - q, hne _⟩
      continuous_toFun := Continuous.subtype_mk ((hφ.continuous.comp (by fun_prop)).sub
        continuous_const) _
      map_zero_left := fun u ↦ Subtype.ext (by simp [b])
      map_one_left := fun u ↦ Subtype.ext (by simp) }⟩⟩

/-- An open piece of a space is not homeomorphic to an open piece of one of larger dimension. -/
lemma not_finrank_lt_of_mem_source (e : OpenPartialHomeomorph E F) {p : E} (hp : p ∈ e.source) :
    ¬ Module.finrank ℝ E < Module.finrank ℝ F := by
  intro hlt
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_source.mem_nhds hp)
  let ψ : C({x : E // x ∈ closedBall p ρ ∧ x ≠ p}, {v : F // v ≠ 0}) :=
    ⟨fun x ↦ ⟨e x - e p, sub_ne_zero.2 fun h ↦ x.2.2 (e.injOn (hball x.2.1) hp h)⟩,
      Continuous.subtype_mk ((e.continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ hball x.2.1).sub continuous_const) _⟩
  refine not_nullhomotopic_chart_sub e (closedBall_mem_nhds p hρ) hball ψ (fun _ ↦ rfl) ?_
  have hm : ∀ x : E, 0 < max 1 ‖x‖ := fun x ↦ lt_max_of_lt_left one_pos
  have hcl : ∀ x : E, p + ρ • ((max 1 ‖x‖)⁻¹ • x) ∈ closedBall p ρ := fun x ↦ by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hρ, abs_of_pos (inv_pos.2 (hm x))]
    exact mul_le_of_le_one_right hρ.le (by rw [inv_mul_le_one₀ (hm x)]; exact le_max_right _ _)
  let g : E → F := fun x ↦ e (p + ρ • ((max 1 ‖x‖)⁻¹ • x)) - e p
  have hg : Continuous g := (e.continuousOn.comp_continuous (continuous_const.add
    (((continuous_const.max continuous_norm).inv₀ fun x ↦ (hm x).ne').smul
      continuous_id |>.const_smul ρ)) fun x ↦ hball (hcl x)).sub continuous_const
  let s : C(sphere (0 : E) 1, {x : E // x ∈ closedBall p ρ ∧ x ≠ p}) :=
    ⟨fun u ↦ ⟨p + ρ • (u : E), by simp [norm_smul, abs_of_pos hρ],
      by simp [hρ.ne', ne_of_mem_sphere u.2 one_ne_zero]⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let d : C({x : E // x ∈ closedBall p ρ ∧ x ≠ p}, sphere (0 : E) 1) :=
    ⟨fun x ↦ unitSphereRetraction E ⟨(x : E) - p, sub_ne_zero.2 x.2.2⟩,
      (unitSphereRetraction E).continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hscale : ∀ (t : I) (x : {x : E // x ∈ closedBall p ρ ∧ x ≠ p}),
      0 < (1 - (t : ℝ)) + t * (ρ / ‖(x : E) - p‖) ∧
        ((1 - (t : ℝ)) + t * (ρ / ‖(x : E) - p‖)) * ‖(x : E) - p‖ ≤ ρ := by
    intro t x
    have hn : 0 < ‖(x : E) - p‖ := norm_pos_iff.2 (sub_ne_zero.2 x.2.2)
    have hle : ‖(x : E) - p‖ ≤ ρ := mem_closedBall_iff_norm.1 x.2.1
    have hge : 1 ≤ ρ / ‖(x : E) - p‖ := (one_le_div hn).2 hle
    refine ⟨by nlinarith [t.2.1, t.2.2], ?_⟩
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    nlinarith [t.2.1, t.2.2]
  have hid : (ContinuousMap.id _).Homotopic (s.comp d) := ⟨{
    toFun := fun q ↦ ⟨p + ((1 - (q.1 : ℝ)) + q.1 * (ρ / ‖(q.2 : E) - p‖)) • ((q.2 : E) - p), by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hscale q.1 q.2).1]
      exact (hscale q.1 q.2).2, fun h ↦ by
      rw [add_eq_left, smul_eq_zero] at h
      exact h.elim (hscale q.1 q.2).1.ne' (sub_ne_zero.2 q.2.2.2)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_const.add (Continuous.smul
        (Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
          (Continuous.div continuous_const (by fun_prop) fun q ↦ ?_))) (by fun_prop))) _
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 q.2.2.2)
    map_zero_left := fun x ↦ Subtype.ext (by simp)
    map_one_left := fun x ↦ Subtype.ext (by
      simp [s, d, smul_smul, div_eq_mul_inv]) }⟩
  obtain ⟨c, hc⟩ := nullhomotopic_sphere_of_finrank_lt hlt (ψ.comp s) hg fun u ↦ by
    simp [ψ, s, g]
  refine ⟨c, ?_⟩
  have h1 : ψ.Homotopic ((ψ.comp s).comp d) := by
    simpa [ContinuousMap.comp_assoc] using (ContinuousMap.Homotopic.refl ψ).comp hid
  exact h1.trans (by simpa using hc.comp (ContinuousMap.Homotopic.refl d))

/-- Non-empty open subsets of spaces of different dimensions are not homeomorphic. -/
theorem finrank_eq_of_mem_source (e : OpenPartialHomeomorph E F) {p : E} (hp : p ∈ e.source) :
    Module.finrank ℝ E = Module.finrank ℝ F :=
  le_antisymm (not_lt.1 (not_finrank_lt_of_mem_source e.symm (e.map_source hp)))
    (not_lt.1 (not_finrank_lt_of_mem_source e hp))

end Canon
