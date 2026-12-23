/-
Tests for submersive points of functions on a submanifold and for cuts by time functions.
-/
import Canon.Bordism.Higher.BoxBordism
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.Checks.HigherBord.Submersion
import Canon.Lemmas.Links3.Submanifold.BoxBordism
import Canon.Lemmas.Links3.Submanifold.Circle
import Canon.Published3.Submanifold.Submersive

/-!
# Tests for submersive points and transversal cuts

* On an embedded manifold the notion agrees with Mathlib's submersions, and for linear maps with
  `HigherBord.IsSubmersiveOnAt`.
* The height function on the 2-sphere is submersive away from the poles, and the two other
  coordinates are jointly submersive away from the equator.
* The bordisms embedded in a box of `HigherBord.IsBoxBordism` are the bounded and proper
  submanifolds of the box that its coordinates cut transversally.
* The real part cuts the unit circle transversally over `[a, b]` exactly when neither `1` nor `-1`
  lies in `[a, b]`.
-/

namespace Published3.Submanifold.SubmersiveSanity

open HigherBord
open scoped Manifold ContDiff

section Links

/-- Property: on the image of a closed embedding `e` of a manifold, a smooth function `f` is
submersive at a point exactly when `f ∘ e` is a submersion there in Mathlib's sense. -/
theorem isSubmersiveAt_range_iff {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E₀ H}
    [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : N → V}
    (he : ContMDiff J 𝓘(ℝ, V) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hd : ∀ x, Function.Injective (mfderiv J 𝓘(ℝ, V) e x))
    (h : IsSubmanifold (Module.finrank ℝ E₀) (Set.range e)) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : V → G} (hf : ContDiff ℝ ∞ f) (x : N) :
    IsSubmersiveAt ⟨Set.range e, h⟩ f ⟨e x, Set.mem_range_self x⟩ ↔
      Manifold.IsSubmersionAt J 𝓘(ℝ, G) ∞ (f ∘ e) x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hfd : DifferentiableAt ℝ f (e x) := hf.differentiable (by simp) _
  have hT : ∀ v, v ∈ tangentSpace (Set.range e) (e x) ↔ ∃ u, mfderiv J 𝓘(ℝ, V) e x u = v := by
    have h1 := (Checks.isSubmersiveOnAt_range_iff he hemb hd x LinearMap.id
      (LinearMap.range (mfderiv J 𝓘(ℝ, V) e x).toLinearMap)).2
      ⟨fun u => ⟨u, rfl⟩, fun w hw => hw⟩
    have h2 := ((isSubmersiveOnAt_iff_map_tangentSpace (Set.mem_range_self x)).1 h1).2
    rw [Submodule.map_id] at h2
    exact fun v => Iff.of_eq (congrArg (v ∈ ·) h2)
  rw [Checks.isSubmersionAt_iff_surjective_mfderiv (hf.contMDiff.comp he),
    mfderiv_comp x hfd.mdifferentiableAt ((he x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine ⟨fun h0 w => ?_, fun h0 => ⟨hfd, fun w => ?_⟩⟩
  · obtain ⟨v, hv, hvw⟩ := h0.2 w
    obtain ⟨u, rfl⟩ := (hT v).1 hv
    exact ⟨u, hvw⟩
  · obtain ⟨u, hu⟩ := h0 w
    exact ⟨_, (hT _).2 ⟨u, rfl⟩, hu⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {M : {M : Set V // IsSubmanifold n M}}

/-- Property: for a linear map the notion agrees with `HigherBord.IsSubmersiveOnAt`. -/
theorem isSubmersiveAt_linear_iff [CompleteSpace V] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (p : V →L[ℝ] G) (x : M.1) :
    IsSubmersiveAt M p x ↔ IsSubmersiveOnAt n M.1 (p : V →ₗ[ℝ] G) ⊤ (x : V) := by
  rw [isSubmersiveOnAt_iff_map_tangentSpace x.2, IsSubmersiveAt, p.fderiv, Submodule.eq_top_iff']
  exact ⟨fun h => ⟨M.2 x x.2, h.2⟩, fun h => ⟨p.differentiableAt, h.2⟩⟩

/-- Property: a real function is submersive at a point exactly when its derivative there is not zero
on the tangent space. -/
theorem isSubmersiveAt_real_iff {f : V → ℝ} {x : M.1} (hf : DifferentiableAt ℝ f x) :
    IsSubmersiveAt M f x ↔ ∃ v ∈ tangentSpace M.1 (x : V), fderiv ℝ f x v ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨v, hv, h⟩ => ⟨hf, fun w => ⟨(w / fderiv ℝ f x v) • v,
    Submodule.smul_mem _ _ hv, ?_⟩⟩⟩
  · obtain ⟨v, hv, h1⟩ := h.2 1
    exact ⟨v, hv, by rw [h1]; exact one_ne_zero⟩
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

/-- Property: the bordisms embedded in a box are the submanifolds of the box that are bounded in the
direction of `V`, closed and proper over the box, and cut transversally over the intervals by the
coordinates of the box. -/
theorem isBoxBordism_iff {r n d : ℕ} {k : Fin d → ℕ}
    {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (hM : IsSubmanifold n M) :
    IsBoxBordism r n I M ↔
      (∀ i, (∀ j, (I i).1 j < (I i).2 j) ∧ Monotone (I i).1 ∧ Monotone (I i).2) ∧
      (∀ x ∈ M, ∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))) ∧
      Bornology.IsBounded (Prod.fst '' M) ∧
      (∀ x ∈ closure M, (∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))) → x ∈ M) ∧
      (∀ K : Set (Fin d → ℝ), (∀ t ∈ K, ∀ i, (I i).1 0 < t i ∧ t i < (I i).2 (Fin.last (k i))) →
        IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K)) ∧
      IsCutTransversally ⟨M, hM⟩ Prod.snd I :=
  Submanifold.isBoxBordism_iff hM

end Links

section Examples

/-- The coordinates of a point of the unit sphere. -/
theorem sum_sq_eq_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa using h

/-- The tangent plane of the unit sphere, in coordinates. -/
theorem mem_tangentSpace_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ tangentSpace (Metric.sphere 0 1) x.1 ↔
      x.1 0 * v 0 + x.1 1 * v 1 + x.1 2 * v 2 = 0 := by
  rw [mem_tangentSpace_unitSphere x.2, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Example: the height function on the unit sphere is submersive exactly away from the poles. -/
theorem isSubmersiveAt_height_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsSubmersiveAt ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, isSubmanifold_unitSphere⟩
      (fun y => y 2) x ↔ x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 := by
  have hx := sum_sq_eq_one x
  have hT := mem_tangentSpace_sphere x
  have hfd : ∀ v, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 2) x.1 v = v 2 := fun v =>
    congrArg (· v) (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  rw [isSubmersiveAt_real_iff (by fun_prop)]
  simp only [hfd]
  constructor
  · rintro ⟨v, hv, hv2⟩
    by_contra h
    push Not at h
    have h1 := (hT v).1 hv
    rw [h.1, h.2] at h1 hx
    have h2 : x.1 2 ≠ 0 := fun h0 => by
      rw [h0] at hx
      norm_num at hx
    exact hv2 (by simpa [h2] using h1)
  · rintro (h | h)
    · exact ⟨!₂[-x.1 2, 0, x.1 0], (hT _).2 (by simp; ring), by simpa using h⟩
    · exact ⟨!₂[0, -x.1 2, x.1 1], (hT _).2 (by simp; ring), by simpa using h⟩

/-- Example: the two horizontal coordinates on the unit sphere are jointly submersive exactly away
from the equator. -/
theorem isSubmersiveAt_horizontal_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsSubmersiveAt ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, isSubmanifold_unitSphere⟩
      (fun y => (y 0, y 1)) x ↔ x.1 2 ≠ 0 := by
  have hx := sum_sq_eq_one x
  have hT := mem_tangentSpace_sphere x
  have hfd : ∀ v, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1)) x.1 v = (v 0, v 1) :=
    fun v => congrArg (· v)
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).fderiv
  constructor
  · rintro ⟨-, h⟩ h0
    obtain ⟨v, hv, hvw⟩ := h (x.1 0, x.1 1)
    rw [hfd, Prod.mk.injEq] at hvw
    have h1 := (hT v).1 hv
    rw [hvw.1, hvw.2, h0] at h1
    rw [h0] at hx
    nlinarith
  · refine fun h => ⟨by fun_prop, fun w =>
      ⟨!₂[w.1, w.2, -(x.1 0 * w.1 + x.1 1 * w.2) / x.1 2], (hT _).2 ?_, ?_⟩⟩
    · simp
      field_simp
      ring
    · rw [hfd]
      simp

/-- Example: the real part cuts the unit circle transversally over the interval `[a, b]` exactly
when neither `1` nor `-1` lies in it. -/
theorem isCutTransversally_re_iff (a b : ℝ) :
    IsCutTransversally circle (k := fun _ : Fin 1 => 0) (fun z _ => z.re)
      (fun _ => (fun _ => a, fun _ => b)) ↔ 1 ∉ Set.Icc a b ∧ -1 ∉ Set.Icc a b := by
  have hfd : ∀ z v, fderiv ℝ (fun (z : ℂ) (_ : Set.Ici (0 : Fin 1)) => z.re) z v =
      fun _ => v.re := fun z v =>
    congrArg (· v) (ContinuousLinearMap.pi fun _ : Set.Ici (0 : Fin 1) => Complex.reCLM).fderiv
  constructor
  · intro h
    have hpole : ∀ s : ℝ, s * s = 1 → s ∉ Set.Icc a b := fun s hs hab => by
      obtain ⟨v, hv, h1⟩ := (h 0 0 ⟨s, mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_real, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg s) zero_le_one, sq_abs]
        linarith)⟩ hab.1 hab.2).2 fun _ => 1
      have h2 := congrFun ((hfd _ _).symm.trans h1) ⟨0, Set.mem_Ici.2 le_rfl⟩
      have h3 := (mem_tangentSpace_circle (mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_real, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg s) zero_le_one, sq_abs]
        linarith))).1 hv
      simp at h3 h2
      rcases h3 with h3 | h3
      · rw [h3] at hs
        norm_num at hs
      · rw [h3] at h2
        norm_num at h2
    exact ⟨hpole 1 (one_mul 1), hpole (-1) (by norm_num)⟩
  · rintro ⟨h1, h2⟩ i j z ha hb
    obtain rfl := Fin.fin_one_eq_zero i
    have hz := re_sq_add_im_sq z.2
    have him : (z : ℂ).im ≠ 0 := fun h0 => by
      rw [h0] at hz
      rcases mul_self_eq_one_iff.1 (show (z : ℂ).re * (z : ℂ).re = 1 by linarith) with h | h
      · exact h1 (h ▸ ⟨ha, hb⟩)
      · exact h2 (h ▸ ⟨ha, hb⟩)
    refine ⟨by fun_prop, fun w => ⟨_, mul_I_mul_mem z.2
      (-(w ⟨0, Set.mem_Ici.2 le_rfl⟩) / (z : ℂ).im), ?_⟩⟩
    rw [hfd]
    funext m
    obtain rfl : m = ⟨0, Set.mem_Ici.2 le_rfl⟩ := Subtype.ext (Fin.fin_one_eq_zero _)
    simp
    field_simp

/-- Example: the horizontal coordinates of the unit sphere, in this order, cut it transversally over
`[a, b]` and `[c, d]` exactly when `[a, b]` does not meet `[-1, 1]` and `[c, d]` contains neither
`1` nor `-1`: over `[a, b]` both coordinates have to be submersive together, over `[c, d]` only the
second. -/
theorem isCutTransversally_sphere_iff (a b c d : ℝ) :
    IsCutTransversally (k := fun _ : Fin 2 => 0)
      ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, isSubmanifold_unitSphere⟩
      (fun y i => y i.castSucc) (fun i => (fun _ => ![a, c] i, fun _ => ![b, d] i)) ↔
      Disjoint (Set.Icc a b) (Set.Icc (-1) 1) ∧ 1 ∉ Set.Icc c d ∧ -1 ∉ Set.Icc c d := by
  have hfd : ∀ (i : Fin 2) (x v : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun (y : EuclideanSpace ℝ (Fin 3)) (m : Set.Ici i) => y (m : Fin 2).castSucc) x v =
        fun m : Set.Ici i => v (m : Fin 2).castSucc := fun i x v =>
    congrArg (· v) (ContinuousLinearMap.pi fun m : Set.Ici i =>
      (EuclideanSpace.proj (m : Fin 2).castSucc : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).fderiv
  have hmem : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 →
      u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u hu => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa using hu
  constructor
  · intro h
    refine ⟨Set.disjoint_left.2 fun s hs hs' => ?_, ?_⟩
    · have hx : !₂[s, √(1 - s ^ 2), 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        hmem _ (by simp [Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith [hs'.1, hs'.2])])
      obtain ⟨v, hv, hvw⟩ := (h 0 0 ⟨_, hx⟩ hs.1 hs.2).2 fun m =>
        (!₂[s, √(1 - s ^ 2), 0] : EuclideanSpace ℝ (Fin 3)) (m : Fin 2).castSucc
      rw [hfd] at hvw
      have h0 : v 0 = s := congrFun hvw ⟨0, Set.mem_Ici.2 le_rfl⟩
      have h1 : v 1 = √(1 - s ^ 2) := congrFun hvw ⟨1, Set.mem_Ici.2 (Fin.zero_le _)⟩
      have h2 := (mem_tangentSpace_sphere ⟨_, hx⟩ v).1 hv
      have h3 := sum_sq_eq_one ⟨_, hx⟩
      rw [h0, h1] at h2
      simp at h2 h3
      nlinarith
    · have hpole : ∀ s : ℝ, s ^ 2 = 1 → s ∉ Set.Icc c d := fun s hs hcd => by
        have hx : !₂[0, s, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
          hmem _ (by simpa using hs)
        obtain ⟨v, hv, hvw⟩ := (h 1 0 ⟨_, hx⟩ hcd.1 hcd.2).2 fun _ => 1
        rw [hfd] at hvw
        have h1 : v 1 = 1 := congrFun hvw ⟨1, Set.mem_Ici.2 le_rfl⟩
        have h2 := (mem_tangentSpace_sphere ⟨_, hx⟩ v).1 hv
        simp [h1] at h2
        rw [h2] at hs
        norm_num at hs
      exact ⟨hpole 1 (one_pow 2), hpole (-1) (by norm_num)⟩
  · rintro ⟨hab, h1, h2⟩ i j x ha hb
    have hx := sum_sq_eq_one x
    have hT := mem_tangentSpace_sphere x
    refine ⟨by fun_prop, fun w => ?_⟩
    simp only [hfd]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact absurd ⟨by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)],
        by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]⟩
        (Set.disjoint_left.1 hab (show x.1 0 ∈ Set.Icc a b from ⟨ha, hb⟩))
    · have h3 : x.1 0 ≠ 0 ∨ x.1 2 ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hx
        rcases mul_self_eq_one_iff.1 (show x.1 1 * x.1 1 = 1 by linarith) with h4 | h4
        · exact h1 (h4 ▸ ⟨ha, hb⟩)
        · exact h2 (h4 ▸ ⟨ha, hb⟩)
      have hw : ∀ v : EuclideanSpace ℝ (Fin 3), v 1 = w ⟨1, Set.mem_Ici.2 le_rfl⟩ →
          (fun m : Set.Ici (1 : Fin 2) => v (m : Fin 2).castSucc) = w := fun v hv => by
        funext m
        obtain rfl : m = ⟨1, Set.mem_Ici.2 le_rfl⟩ :=
          Subtype.ext (le_antisymm (Fin.le_last _) m.2)
        exact hv
      rcases h3 with h3 | h3
      · refine ⟨!₂[-(x.1 1 * w ⟨1, Set.mem_Ici.2 le_rfl⟩) / x.1 0, w ⟨1, Set.mem_Ici.2 le_rfl⟩, 0],
          (hT _).2 ?_, hw _ rfl⟩
        simp
        field_simp
        ring
      · refine ⟨!₂[0, w ⟨1, Set.mem_Ici.2 le_rfl⟩, -(x.1 1 * w ⟨1, Set.mem_Ici.2 le_rfl⟩) / x.1 2],
          (hT _).2 ?_, hw _ rfl⟩
        simp
        field_simp
        ring

end Examples

end Published3.Submanifold.SubmersiveSanity
