/-
Tests for colourings, triple points and the state sum of broken surface diagrams.
-/
import Canon.SurfaceKnot.StateSum
import Canon.SurfaceKnot.Projection.Sanity
import Canon.Lemmas.SurfaceKnot.ThreeSpheres
import Canon.Lemmas.SurfaceKnot.TwistSpun.Coboundary
import Canon.Lemmas.SurfaceKnot.TwistSpun.ExampleModel
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests for colourings and state sums

* Three round spheres through the origin at three heights: their colourings follow the rule along
  double curves, and the origin is a triple point with the expected sign and weight.
* A connected diagram without crossings has one colour, so its state sum counts the quandle; for
  the trivial cocycle the state sum counts colourings.
* A diagram of the twist-spun trefoil, with its triple points, has state sum `3 + 6t²` for the
  dihedral cocycle and its reverse `3 + 6t`; changing the cocycle by a coboundary changes neither.
-/

noncomputable section

namespace SurfaceKnot

namespace StateSumSanity

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold BasicSanity ProjectionSanity Module Filter Quandles
open ThreeSpheres (S Three centre level pt threeSpheres placed_apply shadow_threeSpheres
  height_threeSpheres extChartAt_symm_inl extChartAt_symm_inr)

attribute [local instance] fact_finrank_euclideanSpace_succ

/-! ### Three spheres through the origin -/

/-- The orientation of the three spheres is the outward one on each. -/
theorem normal_threeSpheres (a : Three) :
    threeSpheres.normal a = (flatSphere 0).normal (pt a) := by
  unfold normal
  rw [ThreeSpheres.shadowDeriv_threeSpheres, ThreeSpheres.shadowDeriv_threeSpheres,
    shadowDeriv_flatSphere, shadowDeriv_flatSphere]
  rcases a with a | a | a <;> rfl

/-- The normal of the round sphere is a positive multiple of the point. -/
theorem exists_normal_flatSphere (a : S) :
    ∃ l : ℝ, 0 < l ∧ (flatSphere 0).normal a = l • a.1 := by
  obtain ⟨N, hN⟩ : ∃ N, (flatSphere 0).normal a = N := ⟨_, rfl⟩
  have hperp : ∀ w, ⟪a.1, w⟫ = 0 → ⟪N, w⟫ = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := exists_dIncl_eq a w hw
    rw [← hN, ← hv, ← shadowDeriv_flatSphere 0]
    exact inner_normal_shadowDeriv _ _ _
  have ha : ⟪a.1, a.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hz : N - ⟪a.1, N⟫ • a.1 = 0 := by
    have h0 : ⟪a.1, N - ⟪a.1, N⟫ • a.1⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, ha, mul_one, sub_self]
    have h1 := hperp _ h0
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, real_inner_smul_left, h0, mul_zero,
      sub_zero]
    exact h1
  exact ⟨⟪a.1, N⟫, hN ▸ normal_flatSphere 0 a, hN.trans (sub_eq_zero.1 hz)⟩

/-- How far a point of three-space is outside the sphere of centre `c`. -/
def excess (c p : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖p - c‖ ^ 2 - 1

/-- A point of a sphere has no excess over it. -/
theorem excess_self (a : Three) : excess (centre a) (threeSpheres.shadow a) = 0 := by
  rw [shadow_threeSpheres, excess, add_sub_cancel_left, norm_eq_of_mem_sphere]
  norm_num

/-- A point is on a sphere exactly when it has no excess. -/
theorem exists_of_excess_eq_zero (c p : EuclideanSpace ℝ (Fin 3)) (h : excess c p = 0) :
    ∃ a : S, c + a.1 = p := by
  refine ⟨⟨p - c, ?_⟩, by simp⟩
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  rw [excess] at h
  linarith

/-- The points above. -/
theorem mem_overPoints_threeSpheres (a b : Three) :
    b ∈ threeSpheres.overPoints a ↔
      centre b + (pt b).1 = threeSpheres.shadow a ∧ level a < level b := by
  show _ ∧ _ ↔ _
  rw [shadow_threeSpheres b, height_threeSpheres, height_threeSpheres]

variable {X : Type*} [Quandle X]

open Classical in
/-- A colour crossed to the outside of a sphere: kept inside and on the sphere. -/
def crossed (c : EuclideanSpace ℝ (Fin 3)) (y x : X) (p : EuclideanSpace ℝ (Fin 3)) : X :=
  if 0 < excess c p then y ◃ x else x

/-- The colours of the three spheres from colours `x`, `y`, `z` of the innermost pieces: leaving a
higher sphere multiplies by its colour. -/
def colours (x y z : X) : Three → X
  | .inr (.inr _) => z
  | .inr (.inl a) => crossed (-EuclideanSpace.single 0 1) z y
      (threeSpheres.shadow (Sum.inr (Sum.inl a)))
  | .inl a => crossed (-EuclideanSpace.single 0 1) z
      (crossed (-EuclideanSpace.single 1 1) y x (threeSpheres.shadow (Sum.inl a)))
      (threeSpheres.shadow (Sum.inl a))

/-- Being outside is constant where the excess does not vanish. -/
theorem pos_iff_of_mem_connectedComponentIn {T : Type*} [TopologicalSpace T] {U : Set T}
    {f : T → ℝ} (hf : Continuous f) (h : ∀ t ∈ U, f t ≠ 0) {a b : T}
    (hb : b ∈ connectedComponentIn U a) : 0 < f b ↔ 0 < f a := by
  by_cases ha : a ∈ U
  · have hs := isPreconnected_connectedComponentIn (F := U) (x := a)
    have hab := mem_connectedComponentIn ha
    constructor <;> intro hp
    · by_contra hn
      obtain ⟨t, ht, hft⟩ := hs.intermediate_value hab hb hf.continuousOn
        ⟨not_lt.1 hn, hp.le⟩
      exact h t (connectedComponentIn_subset U a ht) hft
    · by_contra hn
      obtain ⟨t, ht, hft⟩ := hs.intermediate_value hb hab hf.continuousOn
        ⟨not_lt.1 hn, hp.le⟩
      exact h t (connectedComponentIn_subset U a ht) hft
  · rw [connectedComponentIn_eq_empty ha] at hb
    exact hb.elim

/-- Along a short segment from a point the excess over a sphere changes sign with the normal
component of the segment. -/
theorem eventually_excess {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] (K : SurfaceKnot M) (a : M) (v : EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (excess c (K.shadow a) < 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), excess c (K.shadow (nearby a v s)) < 0) ∧
    (0 < excess c (K.shadow a) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < excess c (K.shadow (nearby a v s))) ∧
    (excess c (K.shadow a) = 0 →
      (⟪K.shadow a - c, K.shadowDeriv a v⟫ < 0 →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), excess c (K.shadow (nearby a v s)) < 0) ∧
      (0 < ⟪K.shadow a - c, K.shadowDeriv a v⟫ →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < excess c (K.shadow (nearby a v s)))) := by
  let f : ℝ → ℝ := fun s => excess c (K.shadow (nearby a v s))
  have hp : HasDerivAt (fun s : ℝ => K.shadow (nearby a v s))
      (K.shadowDeriv a v) 0 := by
    have hd : DifferentiableAt ℝ (K.localShadow a) (extChartAt (𝓡 2) a a) := by
      have h1 := (contMDiffAt_iff.1 (K.contMDiff a)).2
      have h2 : ContDiffAt ℝ ∞ (K.toFun ∘ (extChartAt (𝓡 2) a).symm)
          (extChartAt (𝓡 2) a a) := by
        simpa [chartAt_self_eq, contDiffWithinAt_univ, Function.comp_def] using h1
      exact (projection.contDiff.contDiffAt.comp _ h2).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => extChartAt (𝓡 2) a a + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (extChartAt (𝓡 2) a a)
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h0 : K.shadow (nearby a v 0) = K.shadow a := by
    simp only [nearby, zero_smul, add_zero, extChartAt_to_inv]
  have hd : HasDerivAt f (2 * ⟪K.shadow a - c, K.shadowDeriv a v⟫) 0 := by
    have := ((hp.sub_const c).norm_sq).sub_const 1
    simpa [f, excess, h0] using this
  have hf0 : f 0 = excess c (K.shadow a) := by simp only [f, h0]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · exact eventually_nhdsWithin_of_eventually_nhds
      (hd.continuousAt.eventually_lt continuousAt_const (show f 0 < 0 by rw [hf0]; exact h))
  · exact eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt hd.continuousAt (show 0 < f 0 by rw [hf0]; exact h))
  all_goals
    have hs := (hasDerivWithinAt_iff_tendsto_slope'
      (Set.self_notMem_Ioi (a := (0 : ℝ)))).1 (hd.hasDerivWithinAt (s := Set.Ioi 0))
  · filter_upwards [hs.eventually_lt_const (show _ < (0 : ℝ) by linarith),
      self_mem_nhdsWithin] with s hs (hpos : 0 < s)
    rw [slope_def_field, hf0, h, sub_zero, sub_zero, div_neg_iff] at hs
    rcases hs with hs | hs
    · linarith [hs.2]
    · exact hs.1
  · filter_upwards [hs.eventually_const_lt (show (0 : ℝ) < _ by linarith),
      self_mem_nhdsWithin] with s hs (hpos : 0 < s)
    rw [slope_def_field, hf0, h, sub_zero, sub_zero, lt_div_iff₀ hpos, zero_mul] at hs
    exact hs

/-- Points near a point are on the same sphere. -/
theorem nearby_sphere (a : Three) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ∀ b, nearby a v s = b →
      (∀ x, a = Sum.inl x → ∃ y, b = Sum.inl y) ∧
      (∀ x, a = Sum.inr (Sum.inl x) → ∃ y, b = Sum.inr (Sum.inl y)) ∧
      (∀ x, a = Sum.inr (Sum.inr x) → ∃ y, b = Sum.inr (Sum.inr y)) := by
  rintro b rfl
  refine ⟨?_, ?_, ?_⟩ <;> rintro x rfl
  · exact ⟨_, extChartAt_symm_inl x _⟩
  · exact ⟨_, (extChartAt_symm_inr _ _).trans (congrArg Sum.inr (extChartAt_symm_inl x _))⟩
  · exact ⟨_, (extChartAt_symm_inr _ _).trans (congrArg Sum.inr (extChartAt_symm_inr x _))⟩

/-- The sign of the normal component, read on the sphere of a point above. -/
theorem inner_normal_over (a b : Three) (hb : centre b + (pt b).1 = threeSpheres.shadow a)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (⟪threeSpheres.normal b, threeSpheres.shadowDeriv a v⟫ < 0 →
      ⟪threeSpheres.shadow a - centre b, threeSpheres.shadowDeriv a v⟫ < 0) ∧
    (0 < ⟪threeSpheres.normal b, threeSpheres.shadowDeriv a v⟫ →
      0 < ⟪threeSpheres.shadow a - centre b, threeSpheres.shadowDeriv a v⟫) := by
  obtain ⟨l, hl, hn⟩ := exists_normal_flatSphere (pt b)
  rw [normal_threeSpheres, hn, ← hb, add_sub_cancel_left, real_inner_smul_left]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-- Along a segment that is on the negative sides of the sheets above, a higher sphere is crossed
from no piece to another. -/
theorem eventually_crossed (a : Three) (v : EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (B : S → Three)
    (hB : ∀ t, centre (B t) = c ∧ level (B t) = l ∧ pt (B t) = t) (hl : level a < l)
    (hv : ∀ b ∈ threeSpheres.overPoints a,
      ⟪threeSpheres.normal b, threeSpheres.shadowDeriv a v⟫ < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < excess c (threeSpheres.shadow (nearby a v s)) ↔
      0 < excess c (threeSpheres.shadow a)) := by
  obtain ⟨hn, hp, hz⟩ := eventually_excess threeSpheres a v c
  rcases lt_trichotomy (excess c (threeSpheres.shadow a)) 0 with h | h | h
  · filter_upwards [hn h] with s hs
    exact iff_of_false hs.not_gt h.not_gt
  · obtain ⟨t, ht⟩ := exists_of_excess_eq_zero _ _ h
    obtain ⟨h1, h2, h3⟩ := hB t
    have hmem : B t ∈ threeSpheres.overPoints a :=
      (mem_overPoints_threeSpheres a _).2 ⟨by rw [h1, h3, ht], h2 ▸ hl⟩
    have := (inner_normal_over a (B t) (by rw [h1, h3, ht]) v).1 (hv _ hmem)
    rw [h1] at this
    filter_upwards [(hz h).1 this] with s hs
    exact iff_of_false hs.not_gt (by rw [h]; exact lt_irrefl _)
  · filter_upwards [hp h] with s hs
    exact iff_of_true hs h

/-- Across the only sheet above, a higher sphere is left exactly when it is that sheet. -/
theorem eventually_crossed_positive (a b : Three) (hab : threeSpheres.overPoints a = {b})
    (v : EuclideanSpace ℝ (Fin 2))
    (hv : 0 < ⟪threeSpheres.normal b, threeSpheres.shadowDeriv a v⟫)
    (c : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (B : S → Three)
    (hB : ∀ t, centre (B t) = c ∧ level (B t) = l ∧ pt (B t) = t) (hl : level a < l) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < excess c (threeSpheres.shadow (nearby a v s)) ↔
      (0 < excess c (threeSpheres.shadow a) ∨ level b = l)) ∧
      (level b = l → excess c (threeSpheres.shadow a) = 0) := by
  obtain ⟨hb1, hb2⟩ := (mem_overPoints_threeSpheres a b).1 (hab.symm ▸ Set.mem_singleton b)
  obtain ⟨hn, hp, hz⟩ := eventually_excess threeSpheres a v c
  have hbl : level b = l → centre b = c := by
    intro h
    obtain ⟨t⟩ : Nonempty S := ⟨pt a⟩
    obtain ⟨h1, h2, -⟩ := hB t
    rcases b with b | b | b <;> rcases hB' : B t with u | u | u <;>
      simp only [hB'] at h1 h2 <;> rw [← h2] at h <;>
      first | exact h1 | (exfalso; revert h; norm_num [level])
  have he : level b = l → excess c (threeSpheres.shadow a) = 0 := fun h => by
    rw [← hbl h, ← hb1, excess, add_sub_cancel_left, norm_eq_of_mem_sphere]
    norm_num
  rcases lt_trichotomy (excess c (threeSpheres.shadow a)) 0 with h | h | h
  · filter_upwards [hn h] with s hs
    exact ⟨iff_of_false hs.not_gt (not_or.2 ⟨h.not_gt, fun e => h.ne (he e)⟩), he⟩
  · obtain ⟨t, ht⟩ := exists_of_excess_eq_zero _ _ h
    obtain ⟨h1, h2, h3⟩ := hB t
    have hmem : B t ∈ threeSpheres.overPoints a :=
      (mem_overPoints_threeSpheres a _).2 ⟨by rw [h1, h3, ht], h2 ▸ hl⟩
    rw [hab] at hmem
    have hbt : B t = b := hmem
    have := (inner_normal_over a b hb1 v).2 hv
    rw [← hbt, h1] at this
    filter_upwards [(hz h).2 this] with s hs
    exact ⟨iff_of_true hs (.inr (hbt ▸ h2)), he⟩
  · filter_upwards [hp h] with s hs
    exact ⟨iff_of_true hs (.inl h), he⟩

/-- The bottom and middle spheres lie under the middle and top ones where they meet. -/
theorem mem_underPoints_of_excess (a : Three) (B : S → Three) (c : EuclideanSpace ℝ (Fin 3))
    (hB : ∀ t, centre (B t) = c ∧ level a < level (B t) ∧ pt (B t) = t)
    (h : excess c (threeSpheres.shadow a) = 0) : a ∈ threeSpheres.underPoints := by
  obtain ⟨t, ht⟩ := exists_of_excess_eq_zero _ _ h
  obtain ⟨h1, h2, h3⟩ := hB t
  exact ⟨B t, (mem_overPoints_threeSpheres a _).2 ⟨by rw [h1, h3, ht], h2⟩⟩

/-- A colouring of the three spheres from the colours of the innermost pieces. -/
def threeColouring (x y z : X) : threeSpheres.Colouring X where
  colour := colours x y z
  colour_sheet := by
    intro a ha b hb
    have hcont : Continuous threeSpheres.shadow :=
      projection.continuous.comp threeSpheres.contMDiff.continuous
    have hc : ∀ c, Continuous fun t : Three => excess c (threeSpheres.shadow t) := fun c => by
      unfold excess
      fun_prop
    have hsame : ∀ {T : Set Three}, IsClopen T → a ∈ T → b ∈ T := fun hT haT =>
      isPreconnected_connectedComponentIn.subset_isClopen hT
        ⟨a, mem_connectedComponentIn ha, haT⟩ hb
    rcases a with a | a | a
    · obtain ⟨b, rfl⟩ := hsame isClopen_range_inl ⟨a, rfl⟩
      have key : ∀ (c : EuclideanSpace ℝ (Fin 3)) (B : S → Three),
          (∀ t, centre (B t) = c ∧ 0 < level (B t) ∧ pt (B t) = t) →
          (0 < excess c (threeSpheres.shadow (Sum.inl b)) ↔
            0 < excess c (threeSpheres.shadow (Sum.inl a))) := by
        intro c B hB
        let φ : Three → ℝ :=
          Sum.elim (fun t => excess c (threeSpheres.shadow (Sum.inl t))) (fun _ => 1)
        have hφ : Continuous φ := ((hc c).comp continuous_inl).sumElim continuous_const
        refine pos_iff_of_mem_connectedComponentIn hφ ?_ hb
        rintro (t | t) ht
        · exact fun e => ht (mem_underPoints_of_excess (Sum.inl t) B c hB e)
        · exact one_ne_zero
      show crossed _ _ (crossed _ _ _ _) _ = crossed _ _ (crossed _ _ _ _) _
      simp only [crossed, key (-EuclideanSpace.single 0 1) (fun t => Sum.inr (Sum.inr t))
          (fun t => ⟨rfl, by norm_num [level], rfl⟩),
        key (-EuclideanSpace.single 1 1) (fun t => Sum.inr (Sum.inl t))
          (fun t => ⟨rfl, by norm_num [level], rfl⟩)]
    · have hcl : IsClopen (Set.range fun t : S => (Sum.inr (Sum.inl t) : Three)) :=
        ⟨(Topology.IsClosedEmbedding.inr.comp Topology.IsClosedEmbedding.inl).isClosed_range,
          (Topology.IsOpenEmbedding.inr.comp Topology.IsOpenEmbedding.inl).isOpen_range⟩
      obtain ⟨b, rfl⟩ := hsame hcl ⟨a, rfl⟩
      let φ : Three → ℝ := Sum.elim (fun _ => 1) (Sum.elim
        (fun t => excess (-EuclideanSpace.single 0 1) (threeSpheres.shadow (Sum.inr (Sum.inl t))))
        (fun _ => 1))
      have hφ : Continuous φ := continuous_const.sumElim
        (((hc _).comp (continuous_inr.comp continuous_inl)).sumElim continuous_const)
      have e : 0 < φ (Sum.inr (Sum.inl b)) ↔ 0 < φ (Sum.inr (Sum.inl a)) := by
        refine pos_iff_of_mem_connectedComponentIn hφ ?_ hb
        rintro (t | t | t) ht
        · exact one_ne_zero
        · exact fun e => ht (mem_underPoints_of_excess (Sum.inr (Sum.inl t))
            (fun t => Sum.inr (Sum.inr t)) _ (fun t => ⟨rfl, by norm_num [level], rfl⟩) e)
        · exact one_ne_zero
      show crossed _ _ _ _ = crossed _ _ _ _
      simp only [φ, Sum.elim_inr, Sum.elim_inl] at e
      simp only [crossed, e]
    · have hcl : IsClopen (Set.range fun t : S => (Sum.inr (Sum.inr t) : Three)) :=
        ⟨(Topology.IsClosedEmbedding.inr.comp Topology.IsClosedEmbedding.inr).isClosed_range,
          (Topology.IsOpenEmbedding.inr.comp Topology.IsOpenEmbedding.inr).isOpen_range⟩
      obtain ⟨b, rfl⟩ := hsame hcl ⟨a, rfl⟩
      rfl
  colour_negative := by
    rintro (a | a | a) - v hv
    · have hT := eventually_crossed (Sum.inl a) v (-EuclideanSpace.single 0 1) 2
        (fun t => Sum.inr (Sum.inr t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level]) hv
      have hM := eventually_crossed (Sum.inl a) v (-EuclideanSpace.single 1 1) 1
        (fun t => Sum.inr (Sum.inl t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level]) hv
      filter_upwards [hT, hM] with s h1 h2
      obtain ⟨b, hb⟩ := (nearby_sphere _ v s _ rfl).1 a rfl
      rw [hb] at h1 h2 ⊢
      show crossed _ _ (crossed _ _ _ _) _ = crossed _ _ (crossed _ _ _ _) _
      simp only [crossed, h1, h2]
    · have hT := eventually_crossed (Sum.inr (Sum.inl a)) v (-EuclideanSpace.single 0 1) 2
        (fun t => Sum.inr (Sum.inr t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level]) hv
      filter_upwards [hT] with s h1
      obtain ⟨b, hb⟩ := (nearby_sphere _ v s _ rfl).2.1 a rfl
      rw [hb] at h1 ⊢
      show crossed _ _ _ _ = crossed _ _ _ _
      simp only [crossed, h1]
    · refine Eventually.of_forall fun s => ?_
      obtain ⟨b, hb⟩ := (nearby_sphere _ v s _ rfl).2.2 a rfl
      rw [hb]
      rfl
  colour_positive := by
    intro a b hab v hv
    obtain ⟨hb1, hb2⟩ := (mem_overPoints_threeSpheres a b).1 (hab.symm ▸ Set.mem_singleton b)
    rcases a with a | a | a
    · have hT := eventually_crossed_positive _ b hab v hv (-EuclideanSpace.single 0 1) 2
        (fun t => Sum.inr (Sum.inr t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level])
      have hM := eventually_crossed_positive _ b hab v hv (-EuclideanSpace.single 1 1) 1
        (fun t => Sum.inr (Sum.inl t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level])
      filter_upwards [hT, hM] with s ⟨h1, e1⟩ ⟨h2, e2⟩
      obtain ⟨c, hc⟩ := (nearby_sphere _ v s _ rfl).1 a rfl
      rw [hc] at h1 h2 ⊢
      rcases b with b | b | b
      · norm_num [level] at hb2
      · have e0 := e2 rfl
        have hs : threeSpheres.shadow (Sum.inr (Sum.inl b)) = threeSpheres.shadow (Sum.inl a) := by
          rw [shadow_threeSpheres]; exact hb1
        simp only [show level (Sum.inr (Sum.inl b) : Three) = 1 from rfl, e0] at h1 h2
        norm_num at h1 h2
        show crossed _ _ (crossed _ _ _ _) _ =
          crossed _ _ _ _ ◃ crossed _ _ (crossed _ _ _ _) _
        simp only [crossed, h1, h2, hs, e0, lt_irrefl, if_true, if_false]
        split_ifs
        · exact Shelf.self_distrib
        · rfl
      · have e0 := e1 rfl
        simp only [show level (Sum.inr (Sum.inr b) : Three) = 2 from rfl, e0] at h1 h2
        norm_num at h1 h2
        show crossed _ _ (crossed _ _ _ _) _ = z ◃ crossed _ _ (crossed _ _ _ _) _
        simp only [crossed, h1, h2, e0, lt_irrefl, if_true, if_false]
    · have hT := eventually_crossed_positive _ b hab v hv (-EuclideanSpace.single 0 1) 2
        (fun t => Sum.inr (Sum.inr t)) (fun t => ⟨rfl, rfl, rfl⟩) (by norm_num [level])
      filter_upwards [hT] with s ⟨h1, e1⟩
      obtain ⟨c, hc⟩ := (nearby_sphere _ v s _ rfl).2.1 a rfl
      rw [hc] at h1 ⊢
      rcases b with b | b | b
      · norm_num [level] at hb2
      · norm_num [level] at hb2
      · have e0 := e1 rfl
        show crossed _ _ _ _ = z ◃ crossed _ _ _ _
        simp only [crossed, h1, e0, or_true, lt_irrefl, if_true, if_false,
          show level (Sum.inr (Sum.inr b) : Three) = 2 from rfl]
    · rcases b with b | b | b <;> norm_num [level] at hb2

/-- The point of the sphere on a coordinate axis. -/
def axisPoint (i : Fin 3) : S := ⟨EuclideanSpace.single i 1, by simp⟩

/-- The triple point of the three spheres at the origin. -/
def origin : threeSpheres.TriplePoint where
  bottom := Sum.inl (axisPoint 2)
  middle := Sum.inr (Sum.inl (axisPoint 1))
  top := Sum.inr (Sum.inr (axisPoint 0))
  middle_mem := by
    rw [mem_overPoints_threeSpheres, shadow_threeSpheres]
    simp [centre, pt, axisPoint, level]
  top_mem := by
    rw [mem_overPoints_threeSpheres, shadow_threeSpheres]
    simp [centre, pt, axisPoint, level]
  eq_or d hd := by
    rw [shadow_threeSpheres, shadow_threeSpheres] at hd
    simp only [centre, pt, axisPoint, neg_add_cancel] at hd
    rcases d with d | d | d <;>
      simp only [centre, pt] at hd <;>
      have hd' := eq_of_neg_add_eq_zero_aux hd
    · exact .inl (congrArg Sum.inl (Subtype.ext hd'))
    · exact .inr (.inl (congrArg (fun t => Sum.inr (Sum.inl t)) (Subtype.ext hd')))
    · exact .inr (.inr (congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext hd')))
where
  eq_of_neg_add_eq_zero_aux {p q : EuclideanSpace ℝ (Fin 3)} (h : -p + q = 0) : q = p :=
    (neg_add_eq_zero.1 h).symm

/-- The triple point at the origin, with the top, middle and bottom normals along the three axes,
is positive. -/
theorem sign_origin : origin.sign = 1 := by
  obtain ⟨l, hl, h0⟩ := exists_normal_flatSphere (axisPoint 0)
  obtain ⟨m, hm, h1⟩ := exists_normal_flatSphere (axisPoint 1)
  obtain ⟨n, hn, h2⟩ := exists_normal_flatSphere (axisPoint 2)
  have hd : (Matrix.of ![⇑(threeSpheres.normal origin.top),
      ⇑(threeSpheres.normal origin.middle), ⇑(threeSpheres.normal origin.bottom)]).det =
      l * m * n := by
    simp only [normal_threeSpheres, origin, pt, h0, h1, h2]
    simp [Matrix.det_fin_three, axisPoint]
  rw [TriplePoint.sign, hd, sign_pos (by positivity)]
  rfl

/-- The weight at the origin: `θ` at the bottom, middle and top colours of the innermost pieces. -/
theorem weight_origin {G : Type*} [CommGroup G] (θ : X → X → X → G) (x y z : X) :
    (threeColouring x y z).weight θ origin = θ x y z := by
  have e : ∀ c, excess c 0 = ‖c‖ ^ 2 - 1 := fun c => by simp [excess]
  rw [Colouring.weight, sign_origin, zpow_one]
  simp [threeColouring, colours, origin, crossed, shadow_threeSpheres, centre, pt, axisPoint, e]

/-- Outside the top sphere the middle sphere has the colour `y * z`, and outside both higher
spheres the bottom one has `(x * y) * z`. -/
theorem colour_outer (x y z : X) :
    (threeColouring x y z).colour
      (Sum.inr (Sum.inl ⟨EuclideanSpace.single 1 (-1), by simp⟩)) = z ◃ y ∧
    (threeColouring x y z).colour (Sum.inl ⟨EuclideanSpace.single 2 (-1), by simp⟩) =
      z ◃ (y ◃ x) := by
  norm_num (config := {decide := true}) [threeColouring, colours, crossed, excess,
    shadow_threeSpheres, centre, pt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-! ### Properties of every surface-knot shaped as the three spheres -/

/-- Three spheres through the origin at the heights `0`, `1` and `2`, oriented outwards. -/
theorem normal_eq_of_outward (K : SurfaceKnot Three)
    (hK : K.toFun = Sum.elim (fun a => !₂[a.1 0, a.1 1, a.1 2 - 1, 0])
      (Sum.elim (fun a => !₂[a.1 0, a.1 1 - 1, a.1 2, 1]) (fun a => !₂[a.1 0 - 1, a.1 1, a.1 2, 2])))
    (ho : ∀ a, 0 < ⟪(Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
      EuclideanSpace ℝ (Fin 3)), K.normal a⟫) :
    K.toFun = threeSpheres.toFun ∧ K.normal = threeSpheres.normal := by
  have hf : K.toFun = threeSpheres.toFun := by
    rw [hK]
    funext a
    rcases a with a | a | a <;> ext i <;> fin_cases i <;>
      simp [threeSpheres, placed_apply] <;> ring
  refine ⟨hf, funext fun a => ?_⟩
  have hD : K.shadowDeriv a = threeSpheres.shadowDeriv a := by
    unfold shadowDeriv localShadow shadow
    rw [hf]
  have h1 := ho a
  obtain ⟨l, hl, hn⟩ := exists_normal_flatSphere (pt a)
  have h2 : 0 < ⟪(Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
      EuclideanSpace ℝ (Fin 3)), threeSpheres.normal a⟫ := by
    have e : (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
        EuclideanSpace ℝ (Fin 3)) = (pt a).1 := by rcases a with a | a | a <;> rfl
    rw [normal_threeSpheres, hn, e, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    simpa using hl
  revert h1 h2
  unfold normal
  rw [hD]
  simp only [real_inner_smul_right]
  split_ifs <;> intro h1 h2 <;> first | rfl | (exfalso; linarith)

/-- The points above others are those of the three spheres. -/
theorem overPoints_eq_of_toFun_eq (K : SurfaceKnot Three)
    (hf : K.toFun = threeSpheres.toFun) : K.overPoints = threeSpheres.overPoints := by
  unfold overPoints shadow height
  rw [hf]

/-- Where the bottom sphere passes under the middle one the two may have different colours. -/
theorem exists_colouring_crossing : ∀ K : SurfaceKnot Three,
    K.toFun = Sum.elim (fun a => !₂[a.1 0, a.1 1, a.1 2 - 1, 0])
      (Sum.elim (fun a => !₂[a.1 0, a.1 1 - 1, a.1 2, 1])
        (fun a => !₂[a.1 0 - 1, a.1 1, a.1 2, 2])) →
    (∀ a, 0 < ⟪(Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
      EuclideanSpace ℝ (Fin 3)), K.normal a⟫) →
    ∀ p q : S, p.1 = EuclideanSpace.single 1 (-1) → q.1 = EuclideanSpace.single 2 (-1) →
      ∃ C : K.Colouring (Quandle.Dihedral 3),
        C.colour (Sum.inl p) ≠ C.colour (Sum.inr (Sum.inl q)) := by
  intro K hK ho p q hp hq
  obtain ⟨hf, hn⟩ := normal_eq_of_outward K hK ho
  have ho' := overPoints_eq_of_toFun_eq K hf
  have hu : K.underPoints = threeSpheres.underPoints := by simp only [underPoints, ho']
  have hD : ∀ a, K.shadowDeriv a = threeSpheres.shadowDeriv a := fun a => by
    unfold shadowDeriv localShadow shadow
    rw [hf]
  let C := threeColouring (X := Quandle.Dihedral 3) (0 : ZMod 3) (1 : ZMod 3) (2 : ZMod 3)
  refine ⟨⟨C.colour, fun a ha => ?_, fun a ha v hv => C.colour_negative a (hu ▸ ha) v ?_,
    fun a b hab v hv => C.colour_positive a b (ho' ▸ hab) v ?_⟩, ?_⟩
  · rw [hu]
    exact C.colour_sheet a (hu ▸ ha)
  · rwa [← ho', ← hn, ← hD]
  · rwa [← hn, ← hD]
  · show C.colour (Sum.inl p) ≠ C.colour (Sum.inr (Sum.inl q))
    norm_num (config := {decide := true}) [C, threeColouring, colours, crossed, excess,
      shadow_threeSpheres, centre, pt, hp, hq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    exact show ¬ (2 * (2 : ZMod 3) - 0 = 2 * (2 : ZMod 3) - 1) by decide

/-- The weight at the origin takes the colours from the bottom up, with exponent one. -/
theorem weight_bottom_to_top : ∀ K : SurfaceKnot Three,
    K.toFun = Sum.elim (fun a => !₂[a.1 0, a.1 1, a.1 2 - 1, 0])
      (Sum.elim (fun a => !₂[a.1 0, a.1 1 - 1, a.1 2, 1])
        (fun a => !₂[a.1 0 - 1, a.1 1, a.1 2, 2])) →
    (∀ a, 0 < ⟪(Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
      EuclideanSpace ℝ (Fin 3)), K.normal a⟫) →
    ∀ (τ : K.TriplePoint) (p q r : S), p.1 = EuclideanSpace.single 2 1 →
      q.1 = EuclideanSpace.single 1 1 → r.1 = EuclideanSpace.single 0 1 →
      τ.bottom = Sum.inl p → τ.middle = Sum.inr (Sum.inl q) → τ.top = Sum.inr (Sum.inr r) →
      ∀ (C : K.Colouring (Quandle.Dihedral 2))
        (θ : Quandle.Dihedral 2 → Quandle.Dihedral 2 → Quandle.Dihedral 2 →
          Multiplicative (ZMod 3)),
        C.weight θ τ = θ (C.colour τ.bottom) (C.colour τ.middle) (C.colour τ.top) := by
  intro K hK ho τ p q r hp hq hr hb hm ht C θ
  obtain ⟨-, hn⟩ := normal_eq_of_outward K hK ho
  have e : τ.sign = origin.sign := by
    rw [TriplePoint.sign, TriplePoint.sign, hn, hb, hm, ht,
      show p = axisPoint 2 from Subtype.ext hp, show q = axisPoint 1 from Subtype.ext hq,
      show r = axisPoint 0 from Subtype.ext hr]
    rfl
  rw [Colouring.weight, e, sign_origin, zpow_one]

/-- The second common point of the three spheres, at `(-2/3, -2/3, -2/3)`, read on the sphere with
centre `-e i`. -/
def antipodePoint (i : Fin 3) : S :=
  ⟨![!₂[1 / 3, -2 / 3, -2 / 3], !₂[-2 / 3, 1 / 3, -2 / 3], !₂[-2 / 3, -2 / 3, 1 / 3]] i, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]⟩

/-- The second triple point of the three spheres. -/
def antipode : threeSpheres.TriplePoint where
  bottom := Sum.inl (antipodePoint 2)
  middle := Sum.inr (Sum.inl (antipodePoint 1))
  top := Sum.inr (Sum.inr (antipodePoint 0))
  middle_mem := by
    rw [mem_overPoints_threeSpheres, shadow_threeSpheres]
    refine ⟨?_, by norm_num [level]⟩
    ext k
    fin_cases k <;> norm_num [centre, pt, antipodePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]
  top_mem := by
    rw [mem_overPoints_threeSpheres, shadow_threeSpheres]
    refine ⟨?_, by norm_num [level]⟩
    ext k
    fin_cases k <;> norm_num [centre, pt, antipodePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]
  eq_or d hd := by
    rw [shadow_threeSpheres, shadow_threeSpheres] at hd
    simp only [centre, pt, antipodePoint] at hd
    rcases d with d | d | d
    · exact .inl (congrArg Sum.inl (Subtype.ext (add_left_cancel hd)))
    · refine .inr (.inl (congrArg (fun t => Sum.inr (Sum.inl t)) (Subtype.ext ?_)))
      refine add_left_cancel (hd.trans ?_)
      ext k
      fin_cases k <;> norm_num [centre, pt, antipodePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]
    · refine .inr (.inr (congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext ?_)))
      refine add_left_cancel (hd.trans ?_)
      ext k
      fin_cases k <;> norm_num [centre, pt, antipodePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

/-- The second triple point is negative. -/
theorem sign_antipode : antipode.sign = -1 := by
  obtain ⟨l, hl, h0⟩ := exists_normal_flatSphere (antipodePoint 0)
  obtain ⟨m, hm, h1⟩ := exists_normal_flatSphere (antipodePoint 1)
  obtain ⟨n, hn, h2⟩ := exists_normal_flatSphere (antipodePoint 2)
  have hd : (Matrix.of ![⇑(threeSpheres.normal antipode.top),
      ⇑(threeSpheres.normal antipode.middle), ⇑(threeSpheres.normal antipode.bottom)]).det =
      -(l * m * n) := by
    simp only [normal_threeSpheres, antipode, pt, h0, h1, h2]
    simp [Matrix.det_fin_three, antipodePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [TriplePoint.sign, hd, sign_neg (by nlinarith [mul_pos (mul_pos hl hm) hn])]
  rfl

/-- At a negative triple point the weight is the inverse of `θ` at the three colours. -/
theorem weight_negative : ∀ K : SurfaceKnot Three,
    K.toFun = Sum.elim (fun a => !₂[a.1 0, a.1 1, a.1 2 - 1, 0])
      (Sum.elim (fun a => !₂[a.1 0, a.1 1 - 1, a.1 2, 1])
        (fun a => !₂[a.1 0 - 1, a.1 1, a.1 2, 2])) →
    (∀ a, 0 < ⟪(Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) a :
      EuclideanSpace ℝ (Fin 3)), K.normal a⟫) →
    ∀ (τ : K.TriplePoint) (p q r : S),
      p.1 = !₂[-2 / 3, -2 / 3, 1 / 3] →
      q.1 = !₂[-2 / 3, 1 / 3, -2 / 3] →
      r.1 = !₂[1 / 3, -2 / 3, -2 / 3] →
      τ.bottom = Sum.inl p → τ.middle = Sum.inr (Sum.inl q) → τ.top = Sum.inr (Sum.inr r) →
      ∀ (C : K.Colouring (Quandle.Dihedral 2))
        (θ : Quandle.Dihedral 2 → Quandle.Dihedral 2 → Quandle.Dihedral 2 →
          Multiplicative (ZMod 3)),
        C.weight θ τ = (θ (C.colour τ.bottom) (C.colour τ.middle) (C.colour τ.top))⁻¹ := by
  intro K hK ho τ p q r hp hq hr hb hm ht C θ
  obtain ⟨-, hn⟩ := normal_eq_of_outward K hK ho
  have e : τ.sign = antipode.sign := by
    rw [TriplePoint.sign, TriplePoint.sign, hn, hb, hm, ht,
      show p = antipodePoint 2 from Subtype.ext hp, show q = antipodePoint 1 from Subtype.ext hq,
      show r = antipodePoint 0 from Subtype.ext hr]
    rfl
  rw [Colouring.weight, e, sign_antipode, zpow_neg_one]

/-- The bottom and middle points of a triple point are different. -/
theorem bottom_ne_middle : ∀ (K : SurfaceKnot Three) (τ : K.TriplePoint),
    τ.bottom ≠ τ.middle := fun _ τ h => lt_irrefl _ (h ▸ τ.middle_mem.2)

/-- The sign of a triple point in general position is `1` or `-1`. -/
theorem sign_eq_one_or_neg_one : ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] (K : SurfaceKnot M) (τ : K.TriplePoint),
    K.IsGenericOver (K.shadow τ.bottom) → τ.sign = 1 ∨ τ.sign = -1 := by
  intro M _ _ _ _ _ K τ h
  obtain ⟨hm, hlow⟩ := τ.middle_mem
  obtain ⟨ht, hhigh⟩ := τ.top_mem
  have hli := h.triple τ.top τ.middle τ.bottom (fun e => (e ▸ hhigh).false)
    (fun e => (e ▸ hlow).false) (fun e => (e ▸ hlow.trans hhigh).false) (ht.trans hm) hm rfl
  have hli' : LinearIndependent ℝ (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
      ⇑(K.normal τ.bottom)]).row := by
    have := hli.map' (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.ker
    rw [show (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
        ⇑(K.normal τ.bottom)]).row = ⇑(EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap ∘
          ![K.normal τ.top, K.normal τ.middle, K.normal τ.bottom] from
      funext fun i => by fin_cases i <;> rfl]
    exact this
  have hd : IsUnit (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
      ⇑(K.normal τ.bottom)]).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli')
  rcases hd.ne_zero.lt_or_gt with hneg | hpos
  · exact Or.inr (by rw [TriplePoint.sign, sign_neg hneg]; rfl)
  · exact Or.inl (by rw [TriplePoint.sign, sign_pos hpos]; rfl)

/-- The top sphere, under nothing, has a single colour. -/
theorem top_one_colour : ∀ K : SurfaceKnot Three,
    K.toFun = Sum.elim (fun a => !₂[a.1 0, a.1 1, a.1 2 - 1, 0])
      (Sum.elim (fun a => !₂[a.1 0, a.1 1 - 1, a.1 2, 1])
        (fun a => !₂[a.1 0 - 1, a.1 1, a.1 2, 2])) →
    ∀ (C : K.Colouring (Quandle.Dihedral 2)) (p q : S),
      C.colour (Sum.inr (Sum.inr p)) = C.colour (Sum.inr (Sum.inr q)) := by
  intro K hK C p q
  have hlev : ∀ b, K.height b ≤ 2 := fun b => by
    rw [height, hK]
    rcases b with b | b | b <;> simp
  have hu : ∀ t : S, (Sum.inr (Sum.inr t) : Three) ∉ K.underPoints := fun t ⟨b, _, hb⟩ => by
    have : K.height (Sum.inr (Sum.inr t) : Three) = 2 := by rw [height, hK]; simp
    linarith [hlev b]
  have hconn : IsPreconnected (Set.range fun t : S => (Sum.inr (Sum.inr t) : Three)) := by
    have : PreconnectedSpace S := Subtype.preconnectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
    exact isPreconnected_range (continuous_inr.comp continuous_inr)
  refine C.colour_sheet _ (hu q) _ ?_
  exact hconn.subset_connectedComponentIn ⟨q, rfl⟩ (Set.range_subset_iff.2 hu) ⟨p, rfl⟩

/-! ### Diagrams without crossings -/

/-- On the round sphere a colouring is one colour. -/
def roundColouringEquiv (c : ℝ) : (flatSphere c).Colouring X ≃ X where
  toFun C := C.colour (axisPoint 0)
  invFun x :=
    { colour := fun _ => x
      colour_sheet := fun _ _ _ _ => rfl
      colour_negative := fun _ _ _ _ => Eventually.of_forall fun _ => rfl
      colour_positive := fun a b hab => absurd hab.symm
        (by rw [overPoints_flatSphere]; exact Set.singleton_ne_empty b) }
  left_inv C := by
    have hu : (flatSphere c).underPointsᶜ = Set.univ := by
      rw [Set.compl_univ_iff]
      exact Set.eq_empty_iff_forall_notMem.2 fun a ha => by
        obtain ⟨b, hb⟩ := ha
        rw [overPoints_flatSphere] at hb
        exact hb
    have hconn : PreconnectedSpace S := Subtype.preconnectedSpace
      (isConnected_sphere (by rw [rank_real_euclidean]; norm_num) 0 zero_le_one).isPreconnected
    ext a
    refine (C.colour_sheet (axisPoint 0) ?_ a ?_).symm
    · rw [← Set.mem_compl_iff, hu]; trivial
    · rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      trivial
  right_inv _ := rfl
where
  rank_real_euclidean : Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; rfl

/-- The round sphere has no triple points. -/
theorem isEmpty_triplePoint_flatSphere (c : ℝ) : IsEmpty (flatSphere c).TriplePoint :=
  ⟨fun τ => by
    have h := τ.middle_mem
    rw [overPoints_flatSphere] at h
    exact h⟩

/-- The state sum of the round sphere counts the elements of the quandle. -/
theorem stateSum_flatSphere [Fintype X] {G : Type*} [CommGroup G] (θ : X → X → X → G) (c : ℝ) :
    (flatSphere c).stateSum θ = MonoidAlgebra.single 1 (Fintype.card X : ℤ) := by
  have := isEmpty_triplePoint_flatSphere c
  simp only [stateSum, finprod_of_isEmpty]
  rw [finsum_eq_of_bijective (g := fun _ : X => MonoidAlgebra.single (1 : G) (1 : ℤ)) _
    (roundColouringEquiv c).bijective fun _ => rfl, finsum_eq_sum_of_fintype, Finset.sum_const,
    MonoidAlgebra.smul_single, Finset.card_univ]
  simp

/-- For the trivial cocycle every weight is `1`, so the state sum counts the colourings. -/
theorem stateSum_one {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (K : SurfaceKnot M) {G : Type*}
    [CommGroup G] [Fintype (K.Colouring X)] :
    K.stateSum (fun _ _ _ : X => (1 : G)) =
      MonoidAlgebra.single 1 (Fintype.card (K.Colouring X) : ℤ) := by
  simp only [stateSum, Colouring.weight, one_zpow, finprod_one]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, MonoidAlgebra.smul_single, Finset.card_univ]
  simp

/-- With trivial weights the round sphere has state sum `3` in the dihedral quandle of order
three. -/
theorem stateSum_round_dihedral :
    ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2, 0]) → K.orientation = sphereOrientation 2 →
        K.stateSum (fun _ _ _ : Quandle.Dihedral 3 => (1 : Multiplicative ℤ)) =
          MonoidAlgebra.single 1 3 := by
  intro K hf ho
  have hK : K = flatSphere 0 := by
    obtain ⟨o, f, _, _, _⟩ := K
    have e : (flatSphere 0).toFun = f := by
      change f = _ at hf
      rw [hf]
      funext b
      exact flatSphere_apply 0 b
    cases ho
    subst e
    rfl
  subst hK
  have : Fintype (Quandle.Dihedral 3) := inferInstanceAs (Fintype (ZMod 3))
  rw [stateSum_flatSphere]
  congr 1
  exact congrArg (Nat.cast : ℕ → ℤ) ((@Fintype.card_congr _ (ZMod 3) this (ZMod.fintype 3) (Equiv.refl _)).trans (ZMod.card 3))

/-! ### A diagram with triple points and a cocycle that is not trivial -/

-- The numerals are those of the ring `ZMod 3`, not of the field.
attribute [local instance 10] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

open Quandle Multiplicative in
/-- The twist-spun trefoil has a generic diagram with state sum `3 + 6t²` for the dihedral
cocycle, and the reversed one gives `3 + 6t`. -/
theorem exists_stateSum_twistSpunTrefoil :
    ∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      L.HasGenericProjection ∧ L.reverse.HasGenericProjection ∧
        L.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 ∧
        L.reverse.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6 :=
  let ⟨_, L, _, _, _, h⟩ := TwistSpun.exists_stateSum_exampleArc
  ⟨L, h⟩

open Quandle Multiplicative in
/-- **The products of the weights are the exponents of the terms**: on a diagram with state sum
`3 + 6t²` some colouring has the product `t²` of its weights, and so none of the terms is `t`. -/
theorem exists_colouring_weight_twistSpunTrefoil :
    ∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      L.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 ∧
        ∃ C : L.Colouring (Quandle.Dihedral 3),
          ∏ᶠ τ : L.TriplePoint, C.weight dihedralThreeCocycle τ = ofAdd (1 : ZMod 3) ^ 2 := by
  obtain ⟨L, -, -, h, -⟩ := exists_stateSum_twistSpunTrefoil
  refine ⟨L, h, ?_⟩
  by_contra hC
  push Not at hC
  have hne : (1 : Multiplicative (ZMod 3)) ≠ ofAdd (1 : ZMod 3) ^ 2 := by decide
  have h0 : (L.stateSum dihedralThreeCocycle).coeff (ofAdd (1 : ZMod 3) ^ 2) = 0 := by
    rw [stateSum]
    refine finsum_induction (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) =>
      f.coeff (ofAdd (1 : ZMod 3) ^ 2) = 0) (by simp) (fun f g hf hg => by simp [hf, hg])
      fun C => by simp [hC C]
  rw [h] at h0
  simp [hne] at h0

open Quandle Multiplicative in
/-- On that diagram the state sum sees only the cohomology class of the function: multiplying
the dihedral cocycle by a coboundary leaves the value `3 + 6t²`. -/
theorem exists_stateSum_cohomologous :
    ∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      L.HasGenericProjection ∧
        ∀ ψ : Quandle.Dihedral 3 → Quandle.Dihedral 3 → Multiplicative (ZMod 3),
          (∀ x, ψ x x = 1) →
            L.stateSum (fun p q r => dihedralThreeCocycle p q r *
                (ψ p r * ψ (r ◃ p) (r ◃ q) * (ψ p q * ψ (q ◃ p) r)⁻¹)) =
              MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 :=
  let ⟨_, L, _, _, _, hL, _⟩ := TwistSpun.exists_isModel_exampleArc
  ⟨L, hL.hasGenericProjection, fun ψ hψ => (hL.stateSum_mul_coboundary _ ψ hψ).trans
    (by simpa using hL.stateSum_eq (pos := true) (by simp))⟩

end StateSumSanity

end SurfaceKnot

end
