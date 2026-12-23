/-
Tests for ambient isotopies with compact support.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Links2.AmbientIsotopy.Examples
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Manifold.CompactIsotopy
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Skein.AmbientIsotopyB
import Canon.Skein.MultiCurve.DehnThurston
import Canon.Topology.Knot.Khovanov.BarNatan.Movie
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for ambient isotopies with compact support

* The twists of the plane, `z ↦ exp (i t b(z)) z` with `b` a smooth function of `|z|` that is `1` on
  the unit disc and `0` outside the disc of radius `√2`, form an ambient isotopy with compact
  support, which carries `1` to `-1` at the time `π`.
* The translation `x ↦ x + 1` of the line is the end of an ambient isotopy, but not of one with
  compact support.
* Agreement with `Manifold.IsCompactlySupportedIsotopy` and with `Skein.AmbientIsotopic`, and what
  follows for the isotopies by homeomorphisms and for those that fix the points outside `U`.
-/

namespace Published2.AmbientIsotopySanity

open AmbientIsotopy
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Links with the library -/

/-- Link with `Manifold.IsCompactlySupportedIsotopy`: an ambient isotopy is compactly supported in
the whole manifold exactly when its stages are a compactly supported isotopy. -/
theorem isCompactlySupportedIn_univ_iff (F : AmbientIsotopy I M) :
    F.IsCompactlySupportedIn Set.univ ↔ Manifold.IsCompactlySupportedIsotopy I F.stage :=
  ⟨fun ⟨K, _, hK, h⟩ => ⟨F.contMDiff_stage, F.stage_zero, K, hK, h⟩,
    fun ⟨_, _, K, hK, h⟩ => ⟨K, Set.subset_univ K, hK, h⟩⟩

/-- Link with the support: on a Hausdorff manifold, an ambient isotopy is compactly supported in `U`
exactly when its support is a compact subset of `U`. -/
theorem isCompactlySupportedIn_iff_support [T2Space M] (F : AmbientIsotopy I M) (U : Set M) :
    F.IsCompactlySupportedIn U ↔ IsCompact F.support ∧ F.support ⊆ U := by
  constructor
  · rintro ⟨K, hKU, hK, h⟩
    have hsub : F.support ⊆ K := closure_minimal (fun x ⟨t, ht⟩ => by
      by_contra hx
      exact ht (h t x hx)) hK.isClosed
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub, hsub.trans hKU⟩
  · rintro ⟨hK, hU⟩
    refine ⟨_, hU, hK, fun t x hx => ?_⟩
    by_contra h
    exact hx (subset_closure ⟨t, h⟩)

/-- Link with `Skein.AmbientIsotopic`: it is ambient isotopy of subsets in the whole manifold. -/
theorem setIsotopicIn_univ_iff (S T : Set M) :
    SetIsotopicIn I Set.univ S T ↔ Skein.AmbientIsotopic I S T := by
  constructor
  · rintro ⟨F, ⟨K, -, hK, h⟩, rfl⟩
    exact ⟨F.track, F.fst_track, F.track_zero, ⟨K, hK, fun t x hx => by rw [F.track_apply, h t x hx]⟩,
      rfl⟩
  · rintro ⟨Φ, h1, h0, ⟨K, hK, h⟩, rfl⟩
    exact ⟨⟨Φ, h1, h0⟩, ⟨K, Set.subset_univ K, hK, fun t x hx => congrArg Prod.snd (h t x hx)⟩, rfl⟩

/-- Link with `SimpleCurveSystem.IsotopicRel`: an ambient isotopy that fixes `Z` carries a subset to
one that is isotopic to it relative to `Z` by homeomorphisms. -/
theorem isotopicRel_stage_image (F : AmbientIsotopy I M) {Z : Set M}
    (hZ : ∀ t, ∀ z ∈ Z, F.stage t z = z) (S : Set M) :
    SimpleCurveSystem.IsotopicRel Z S (F.stage 1 '' S) := by
  refine ⟨fun t => (F.stage t).toHomeomorph, F.contMDiff_stage.continuous.comp
    (continuous_subtype_val.prodMap continuous_id), ?_, fun t x hx => hZ t x hx, rfl⟩
  ext x
  exact DFunLike.congr_fun F.stage_zero x

/-- Link with `Knot.AmbientIsotopic`: subsets that are ambient isotopic in `U` are so by
homeomorphisms. -/
theorem ambientIsotopic_of_setIsotopicIn {U S T : Set M} (h : SetIsotopicIn I U S T) :
    Knot.AmbientIsotopic S T := by
  obtain ⟨F, -, rfl⟩ := h
  obtain ⟨k, hk, h0, -, h1⟩ := isotopicRel_stage_image F (Z := ∅) (by simp) S
  exact ⟨k, hk, h0, h1⟩

/-- Link with `BarNatan.IsotopicIn`: in `Y × ℝ` the stages and their inverses are the two maps of
that relation, which asks only that points outside `U` do not move. -/
theorem isotopicIn_of_setIsotopicIn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U S T : Set (Y × ℝ)} (h : SetIsotopicIn 𝓘(ℝ, Y × ℝ) U S T) : BarNatan.IsotopicIn U S T := by
  obtain ⟨F, ⟨K, hKU, -, hF⟩, rfl⟩ := h
  have key : ∀ {B : Type _} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ × B → B},
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) 𝓘(ℝ, B) ∞ f → ContDiff ℝ ∞ f := fun hf => by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf
  exact ⟨fun p => F.stage p.1 p.2, fun p => (F.stage p.1).symm p.2, key F.contMDiff_stage,
    key F.contMDiff_stage_symm, fun s x => ⟨(F.stage s).symm_apply_apply x,
      (F.stage s).apply_symm_apply x⟩, fun x => DFunLike.congr_fun F.stage_zero x,
    fun s x hx => hF s x fun h => hx (hKU h), rfl⟩

/-! ### The twists of the plane -/

/-- The angle by which the twist turns the point `z` in unit time: a smooth function of `|z|`. -/
noncomputable def twistAngle (z : ℂ) : ℝ := Real.smoothTransition (2 - Complex.normSq z)

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  have h : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub h)

theorem twistAngle_exp_mul (θ : ℝ) (z : ℂ) :
    twistAngle (Complex.exp (θ * Complex.I) * z) = twistAngle z := by
  rw [twistAngle, twistAngle, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The twists of the plane: at the time `t` the point `z` turns about `0` by `t` times its angle. -/
noncomputable def twist : AmbientIsotopy 𝓘(ℝ, ℂ) ℂ where
  track :=
    { toFun := fun p => (p.1, Complex.exp ((p.1 * twistAngle p.2 : ℝ) * Complex.I) * p.2)
      invFun := fun p => (p.1, Complex.exp ((-(p.1 * twistAngle p.2) : ℝ) * Complex.I) * p.2)
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        dsimp only
        rw [twistAngle_exp_mul, ← mul_assoc, ← Complex.exp_add]
        simp
      right_inv := fun p => by
        refine Prod.ext rfl ?_
        dsimp only
        rw [twistAngle_exp_mul, ← mul_assoc, ← Complex.exp_add]
        simp
      contMDiff_toFun := contMDiff_fst.prodMk (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        refine ContDiff.contMDiff ?_
        exact (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
          (contDiff_twistAngle.comp contDiff_snd))).mul contDiff_const).cexp).mul contDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        refine ContDiff.contMDiff ?_
        exact (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
          (contDiff_twistAngle.comp contDiff_snd)).neg).mul contDiff_const).cexp).mul
            contDiff_snd) }
  fst_track _ := rfl
  track_zero z := Prod.ext rfl (by
    show Complex.exp ((0 * twistAngle z : ℝ) * Complex.I) * z = z
    simp)

/-- Value: on the unit disc the twist at the time `t` is the rotation by the angle `t`. -/
theorem twist_stage_of_le (t : ℝ) {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    twist.stage t z = Complex.exp (t * Complex.I) * z := by
  change Complex.exp ((t * twistAngle z : ℝ) * Complex.I) * z = _
  rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Property: the twist fixes every point outside the open disc of radius `√2`. -/
theorem twist_stage_of_ge (t : ℝ) {z : ℂ} (hz : 2 ≤ Complex.normSq z) : twist.stage t z = z := by
  change Complex.exp ((t * twistAngle z : ℝ) * Complex.I) * z = _
  rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- Example: the twist of the plane is compactly supported in the disc of radius `2`. -/
theorem isCompactlySupportedIn_twist : twist.IsCompactlySupportedIn (Metric.ball 0 2) := by
  refine ⟨Metric.closedBall 0 (3 / 2), Metric.closedBall_subset_ball (by norm_num),
    isCompact_closedBall 0 (3 / 2), fun t z hz => twist_stage_of_ge t ?_⟩
  rw [mem_closedBall_zero_iff, not_le] at hz
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- Example: run `π` times as fast, the twist carries the point `1` to the point `-1`. -/
theorem setIsotopicIn_one_neg_one :
    SetIsotopicIn 𝓘(ℝ, ℂ) (Metric.ball 0 2) ({1} : Set ℂ) {-1} := by
  have hθ : ContDiff ℝ ∞ fun t : ℝ => t * Real.pi := contDiff_id.mul contDiff_const
  refine ⟨twist.reparam _ hθ (zero_mul _), ?_, ?_⟩
  · obtain ⟨K, hKU, hK, h⟩ := isCompactlySupportedIn_twist
    exact ⟨K, hKU, hK, fun t => h (t * Real.pi)⟩
  · rw [Set.image_singleton, Set.singleton_eq_singleton_iff]
    change twist.stage (1 * Real.pi) 1 = -1
    rw [twist_stage_of_le _ (by simp), one_mul, Complex.exp_pi_mul_I, mul_one]

/-- Non-example: inside the disc about `1` of radius `1`, no ambient isotopy carries `1` to `-1`. -/
theorem not_setIsotopicIn_one_neg_one :
    ¬ SetIsotopicIn 𝓘(ℝ, ℂ) (Metric.ball 1 1) ({1} : Set ℂ) {-1} := by
  rintro ⟨F, ⟨K, hKU, -, h⟩, h1⟩
  rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at h1
  have hmem : (-1 : ℂ) ∉ K := fun hm => by
    have := hKU hm
    rw [Metric.mem_ball, dist_eq_norm] at this
    norm_num at this
  have h2 : F.stage 1 (-1) = -1 := h 1 _ hmem
  have h3 : (1 : ℂ) = -1 := (F.stage 1).injective (h1.trans h2.symm)
  norm_num at h3

/-! ### Maps isotopic to the identity -/

/-- Link: on a compact manifold every map isotopic to the identity is so with compact support. -/
theorem isIsotopicToId_iff [CompactSpace M] (g : M → M) :
    IsIsotopicToId I g ↔ IsIsotopicToIdIn I Set.univ g :=
  ⟨fun ⟨F, hF⟩ => ⟨F, ⟨Set.univ, subset_rfl, isCompact_univ, fun _ _ hx => (hx trivial).elim⟩, hF⟩,
    fun ⟨F, _, hF⟩ => ⟨F, hF⟩⟩

/-- Example: the translation `x ↦ x + 1` of the line is isotopic to the identity. -/
theorem isIsotopicToId_add_one : IsIsotopicToId 𝓘(ℝ, ℝ) fun x : ℝ => x + 1 :=
  ⟨AmbientIsotopyExamples.translation, rfl⟩

/-- Non-example: a constant map of the line has no inverse, so it is not isotopic to the identity. -/
theorem not_isIsotopicToId_const : ¬ IsIsotopicToId 𝓘(ℝ, ℝ) fun _ : ℝ => (0 : ℝ) := by
  rintro ⟨F, hF⟩
  exact zero_ne_one ((F.stage 1).injective ((congrFun hF 0).trans (congrFun hF 1).symm))

/-- Property: a map isotopic to the identity with compact support in `U` is the identity outside a
compact subset of `U`. -/
theorem exists_isCompact_eq_self {U : Set M} {g : M → M} (h : IsIsotopicToIdIn I U g) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, g x = x := by
  obtain ⟨F, ⟨K, hKU, hK, h⟩, rfl⟩ := h
  exact ⟨K, hKU, hK, h 1⟩

/-- Example: the half turn of the circle, which has no fixed point, is isotopic to the identity with
compact support, as the circle is compact. -/
theorem isIsotopicToIdIn_neg :
    IsIsotopicToIdIn (𝓡 1) Set.univ fun z : Circle => Circle.exp Real.pi * z :=
  ⟨AmbientIsotopyExamples.rotation.reparam (fun t => Real.pi * t) (contDiff_const.mul contDiff_id)
    (mul_zero _), ⟨Set.univ, subset_rfl, isCompact_univ, fun _ _ hx => (hx trivial).elim⟩,
    funext fun z => by
      change Circle.exp (Real.pi * 1) * z = _
      rw [mul_one]⟩

/-- Property: only the identity is isotopic to the identity with empty support. -/
theorem eq_id_of_isIsotopicToIdIn_empty {g : M → M} (h : IsIsotopicToIdIn I ∅ g) : g = id := by
  obtain ⟨K, hK, -, h⟩ := exists_isCompact_eq_self h
  exact funext fun x => h x fun hx => hK hx

/-- Non-example: the translation `x ↦ x + 1` of the line has no fixed point, so it is not isotopic to
the identity with compact support. -/
theorem not_isIsotopicToIdIn_add_one :
    ¬ IsIsotopicToIdIn 𝓘(ℝ, ℝ) Set.univ fun x : ℝ => x + 1 := by
  intro h
  obtain ⟨K, -, hK, h⟩ := exists_isCompact_eq_self h
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).1 fun h' => noncompact_univ ℝ (h' ▸ hK)
  linarith [h x hx]

/-- Property: the identity is isotopic to the identity, even with empty support. -/
theorem isIsotopicToIdIn_id : IsIsotopicToIdIn I (∅ : Set M) id :=
  ⟨AmbientIsotopy.refl I M, ⟨∅, subset_rfl, isCompact_empty, fun _ _ _ => rfl⟩, rfl⟩

/-- Property: maps isotopic to the identity with compact support in `U` are closed under
composition. -/
theorem isIsotopicToIdIn_comp {U : Set M} {g k : M → M} (hg : IsIsotopicToIdIn I U g)
    (hk : IsIsotopicToIdIn I U k) : IsIsotopicToIdIn I U (k ∘ g) := by
  obtain ⟨F, ⟨K, hKU, hK, hF⟩, rfl⟩ := hg
  obtain ⟨G, ⟨L, hLU, hL, hG⟩, rfl⟩ := hk
  have hs : ∀ t x, (F.trans G).stage t x = G.stage t (F.stage t x) := fun t x =>
    congrArg (fun p => (G.track p).2) (F.track_apply t x)
  refine ⟨F.trans G, ⟨K ∪ L, Set.union_subset hKU hLU, hK.union hL, fun t x hx => ?_⟩,
    funext fun x => hs 1 x⟩
  rw [hs, hF t x fun h => hx (Or.inl h), hG t x fun h => hx (Or.inr h)]

/-- Property: ambient isotopy of subsets is symmetric. -/
theorem setIsotopicIn_symm {U S T : Set M} (h : SetIsotopicIn I U S T) :
    SetIsotopicIn I U T S := by
  obtain ⟨F, ⟨K, hKU, hK, h⟩, rfl⟩ := h
  refine ⟨F.symm, ⟨K, hKU, hK, fun t x hx => ?_⟩, ?_⟩
  · conv_lhs => rw [← h t x hx]
    exact (F.stage t).symm_apply_apply x
  · rw [Set.image_image]
    exact (Set.image_congr fun x _ => (F.stage 1).symm_apply_apply x).trans (Set.image_id' S)

/-! ### Isotopies fixed near a subset -/

/-- Example: the twist of the plane is fixed near the point `2`. -/
theorem fixesNear_twist : twist.FixesNear {2} := by
  rw [FixesNear, nhdsSet_singleton]
  have h : ∀ᶠ z : ℂ in 𝓝 2, 2 < Complex.normSq z :=
    Complex.continuous_normSq.continuousAt.eventually_const_lt (by norm_num [Complex.normSq_apply])
  exact h.mono fun z hz t => twist_stage_of_ge t hz.le

/-- Non-example: the scalings of the line fix the point `0`, but are not fixed near it. -/
theorem not_fixesNear_scaling : ¬ AmbientIsotopyExamples.scaling.FixesNear {0} := by
  intro h
  rw [FixesNear, nhdsSet_singleton] at h
  obtain ⟨x, hx, h0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, (∀ t, AmbientIsotopyExamples.scaling.stage t x = x) ∧ x ≠ 0).exists
  have h1 : Real.exp 1 * x = x := hx 1
  exact one_ne_zero (Real.exp_eq_one_iff 1 |>.1 (mul_right_cancel₀ h0 (h1.trans (one_mul x).symm)))

/-- Non-example: the twist of the plane fixes the point `0`, but is not fixed near it. -/
theorem not_fixesNear_twist : (∀ t, twist.stage t 0 = 0) ∧ ¬ twist.FixesNear {0} := by
  refine ⟨fun t => by rw [twist_stage_of_le _ (by simp), mul_zero], fun h => ?_⟩
  rw [FixesNear, nhdsSet_singleton] at h
  have h' : ∀ᶠ z : ℂ in 𝓝[≠] 0, twist.stage Real.pi z = z ∧ Complex.normSq z < 1 ∧ z ≠ 0 :=
    ((h.filter_mono nhdsWithin_le_nhds).mono fun z hz => hz Real.pi).and
      (((Complex.continuous_normSq.continuousAt.eventually_lt_const (by simp)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨z, hz, hz1, hz0⟩ := h'.exists
  rw [twist_stage_of_le _ hz1.le, Complex.exp_pi_mul_I, neg_one_mul] at hz
  exact hz0 (self_eq_neg.1 hz.symm)

end Published2.AmbientIsotopySanity
