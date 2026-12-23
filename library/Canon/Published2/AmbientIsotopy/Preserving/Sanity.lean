/-
Tests for ambient isotopies that preserve a subset.
-/
import Canon.Published2.AmbientIsotopy.Family
import Canon.Published2.AmbientIsotopy.Preserving
import Canon.Published2.AmbientIsotopy.Supported.Sanity

/-!
# Tests for ambient isotopies that preserve a subset

* The twists of the plane preserve every disc about `0`, whose points move.
* The half-twist is isotopic to the identity through diffeomorphisms that preserve the unit disc and
  fix all points outside the disc of radius `2`.
* The half-turn of the circle exchanges `1` and `-1`.  It preserves the set of these two points and
  is isotopic to the identity, but not through diffeomorphisms that preserve this set.
-/

namespace Published2.AmbientIsotopyPreservingTests

open AmbientIsotopy AmbientIsotopySanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Isotopies that preserve a subset -/

/-- Property: every ambient isotopy preserves the whole manifold. -/
theorem preserves_univ (F : AmbientIsotopy I M) : F.Preserves Set.univ := fun t =>
  Set.image_univ_of_surjective (F.stage t).surjective

/-- Property: an ambient isotopy preserves the complement of every subset that it preserves. -/
theorem preserves_compl {F : AmbientIsotopy I M} {S : Set M} (h : F.Preserves S) :
    F.Preserves Sᶜ := fun t => by
  conv_rhs => rw [← h t]
  exact Set.image_compl_eq (F.stage t).bijective

/-- Property: a point of a preserved subset never leaves it. -/
theorem stage_mem {F : AmbientIsotopy I M} {S : Set M} (h : F.Preserves S) (t : ℝ) {x : M}
    (hx : x ∈ S) : F.stage t x ∈ S :=
  h t ▸ Set.mem_image_of_mem _ hx

/-- Link: an ambient isotopy preserves the levels of a map exactly when it preserves every level. -/
theorem preservesLevels_iff (F : AmbientIsotopy I M) {B : Type*} (h : M → B) :
    F.PreservesLevels h ↔ ∀ b, F.Preserves (h ⁻¹' {b}) := by
  refine ⟨fun hF b t => ?_, fun hF t x => stage_mem (hF (h x)) t rfl⟩
  have hb : h ⁻¹' {b} = F.stage t ⁻¹' (h ⁻¹' {b}) :=
    Set.ext fun x => (congrArg (· = b) (hF t x).symm).to_iff
  exact (congrArg (F.stage t '' ·) hb).trans (Set.image_preimage_eq _ (F.stage t).surjective)

/-- The twists of the plane do not change the absolute value. -/
theorem norm_twist_stage (t : ℝ) (z : ℂ) : ‖twist.stage t z‖ = ‖z‖ := by
  change ‖Complex.exp ((t * twistAngle z : ℝ) * Complex.I) * z‖ = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Example: the twists of the plane preserve the discs about `0`. -/
theorem preserves_twist (r : ℝ) : twist.Preserves (Metric.closedBall 0 r) := fun t => by
  refine Set.Subset.antisymm ?_ fun z hz => ⟨(twist.stage t).symm z, ?_, by simp⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_twist_stage]
  · rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [← norm_twist_stage t, (twist.stage t).apply_symm_apply]

/-- Non-example: the twists of the plane do not preserve the set of the one point `1`. -/
theorem not_preserves_twist : ¬ twist.Preserves {1} := fun h => by
  have := stage_mem h Real.pi (Set.mem_singleton 1)
  rw [twist_stage_of_le _ (by simp), Complex.exp_pi_mul_I, mul_one, Set.mem_singleton_iff] at this
  norm_num at this

/-! ### Maps isotopic to the identity -/

/-- Agreement: without condition on the subsets, the maps are those that end an ambient isotopy with
compact support. -/
theorem isIsotopicToIdPreserving_univ_empty_iff (g : M → M) :
    IsIsotopicToIdPreserving I Set.univ ∅ g ↔ IsIsotopicToIdIn I Set.univ g :=
  ⟨fun ⟨F, h, _, _, h1⟩ => ⟨F, h, h1⟩, fun ⟨F, h, h1⟩ =>
    ⟨F, h, preserves_univ F, fun _ _ hz => hz.elim, h1⟩⟩

/-- Property: the map preserves the subset and fixes the points of the other one. -/
theorem image_eq_and_eq_self {S Z : Set M} {g : M → M} (h : IsIsotopicToIdPreserving I S Z g) :
    g '' S = S ∧ ∀ z ∈ Z, g z = z := by
  obtain ⟨F, -, hS, hZ, rfl⟩ := h
  exact ⟨hS 1, hZ 1⟩

/-- Property: these maps are closed under composition. -/
theorem isIsotopicToIdPreserving_comp {S Z : Set M} {g k : M → M}
    (hg : IsIsotopicToIdPreserving I S Z g) (hk : IsIsotopicToIdPreserving I S Z k) :
    IsIsotopicToIdPreserving I S Z (k ∘ g) := by
  obtain ⟨F, ⟨K, -, hK, hF⟩, hFS, hFZ, rfl⟩ := hg
  obtain ⟨G, ⟨L, -, hL, hG⟩, hGS, hGZ, rfl⟩ := hk
  have hs : ∀ t x, (F.trans G).stage t x = G.stage t (F.stage t x) := fun t x =>
    congrArg (fun p => (G.track p).2) (F.track_apply t x)
  refine ⟨F.trans G, ⟨K ∪ L, Set.subset_univ _, hK.union hL, fun t x hx => ?_⟩, fun t => ?_,
    fun t z hz => ?_, funext fun x => hs 1 x⟩
  · rw [hs, hF t x fun h => hx (Or.inl h), hG t x fun h => hx (Or.inr h)]
  · rw [Set.image_congr fun x _ => hs t x, ← Set.image_image (G.stage t), hFS t, hGS t]
  · rw [hs, hFZ t z hz, hGZ t z hz]

/-- The half-twists of the plane: at the time `1` the unit disc has made half a turn. -/
noncomputable def halfTwist : AmbientIsotopy 𝓘(ℝ, ℂ) ℂ :=
  twist.reparam (fun t => t * Real.pi) (contDiff_id.mul contDiff_const) (zero_mul _)

/-- Example: the half-twist is isotopic to the identity through diffeomorphisms that preserve the
unit disc and fix all points outside the disc of radius `2`. -/
theorem isIsotopicToIdPreserving_halfTwist :
    IsIsotopicToIdPreserving 𝓘(ℝ, ℂ) (Metric.closedBall 0 1) (Metric.ball 0 2)ᶜ
      (halfTwist.stage 1) := by
  obtain ⟨K, -, hK, h⟩ := isCompactlySupportedIn_twist
  refine ⟨halfTwist, ⟨K, Set.subset_univ K, hK, fun t => h (t * Real.pi)⟩,
    fun t => preserves_twist 1 (t * Real.pi), fun t z hz => twist_stage_of_ge (t * Real.pi) ?_, rfl⟩
  rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- Non-example: the half-turn of the circle preserves the set of the points `1` and `-1` and is
isotopic to the identity, but not through diffeomorphisms that preserve this set, since it exchanges
the two points. -/
theorem not_isIsotopicToIdPreserving_neg :
    ¬ IsIsotopicToIdPreserving (𝓡 1) {1, -1} ∅ fun z : Circle => -z := by
  rintro ⟨F, -, hF, -, h1⟩
  have hc : Continuous fun t : ℝ => ((F.stage t 1 : Circle) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp (F.contMDiff_stage.continuous.comp
      (continuous_id.prodMk continuous_const)))
  have hmem : ∀ t, F.stage t 1 = 1 ∨ F.stage t 1 = -1 := fun t =>
    stage_mem hF t (Set.mem_insert 1 _)
  have h0 : ((F.stage 0 1 : Circle) : ℂ).re = 1 := by rw [F.stage_zero]; rfl
  have h1' : ((F.stage 1 1 : Circle) : ℂ).re = -1 := by rw [h1]; simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h0, h1']; norm_num)
  rcases hmem t with h | h <;> simp [h] at ht

end Published2.AmbientIsotopyPreservingTests
