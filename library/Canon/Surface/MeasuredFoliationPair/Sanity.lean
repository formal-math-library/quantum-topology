/-
Tests for transverse pairs of measured foliations and pseudo-Anosov homeomorphisms.
-/
import Canon.Surface.MeasuredFoliationPair
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.ConfocalFoliation
import Canon.Lemmas.Surface.FoliationComplexStructure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Surface.Punctured
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for measured foliations

The horizontal and vertical lines of the plane form a pair stretched by `(x, y) ↦ (2 x, y / 2)`
and by `(x, y) ↦ (2 x, - y / 2)`.
The eigendirections of the matrix with rows `(2, 1)` and `(1, 1)` give a pair on the torus, and
one on the torus without the origin whose puncture has two prongs; the map of the matrix is
pseudo-Anosov for both, and on the torus without an orbit of period two, a surface of genus one
with two punctures.  The identity is never pseudo-Anosov, nor is the stretch of the plane, which is no
closed surface, and a point with two prongs is no singular point.  The completion is a Hausdorff
surface, the marked points and the singular points are finitely many, and no natural coordinate has
a pole at a marked point.  The coordinates squaring to `z ^ p` give `p` prongs: `p ≥ 3` at a
singular point, and one at a puncture, where the stretch of square roots is pseudo-Anosov.
Confocal ellipses and hyperbolas form a pair with the foci as marked points.
A pair induces exactly one complex structure, and natural coordinates agree about distances and
areas.
-/

namespace Surface.MeasuredFoliationSanity

open Set Filter Complex
open scoped Topology Manifold ContDiff

noncomputable section

/-! ### The plane -/

/-- The pair of horizontal and vertical lines of the plane. -/
def planePair : TransverseMeasuredFoliations (id : ℂ → ℂ) where
  t2Space := inferInstance
  isOpenEmbedding := Topology.IsOpenEmbedding.id
  finite_punctures := by simp
  singular := ∅
  charts := {OpenPartialHomeomorph.refl ℂ}
  finite_singular := finite_empty
  disjoint_singular _ _ := disjoint_empty _
  exists_chart x _ := ⟨_, rfl, mem_univ x⟩
  compatible e he e' he' x _ := by
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact ⟨1, 0, Eventually.of_forall fun w => by simp⟩
  prongs q hq := by simp at hq

/-- The map `(x, y) ↦ (2 x, y / 2)`. -/
def stretch : ℂ ≃ₜ ℂ where
  toFun z := ⟨2 * z.re, z.im / 2⟩
  invFun z := ⟨z.re / 2, 2 * z.im⟩
  left_inv z := Complex.ext (show 2 * z.re / 2 = z.re by ring) (show 2 * (z.im / 2) = z.im by ring)
  right_inv z := Complex.ext (show 2 * (z.re / 2) = z.re by ring) (show 2 * z.im / 2 = z.im by ring)
  continuous_toFun := by
    have : (fun z : ℂ => (⟨2 * z.re, z.im / 2⟩ : ℂ)) =
        fun z => equivRealProdCLM.symm (2 * z.re, z.im / 2) := rfl
    rw [this]
    fun_prop
  continuous_invFun := by
    have : (fun z : ℂ => (⟨z.re / 2, 2 * z.im⟩ : ℂ)) =
        fun z => equivRealProdCLM.symm (z.re / 2, 2 * z.im) := rfl
    rw [this]
    fun_prop

/-- The map `(x, y) ↦ (2 x, y / 2)` multiplies one measure by `2`, the other by `1 / 2`. -/
theorem planePair_isStretchedBy : planePair.IsStretchedBy stretch 2 := by
  refine ⟨image_empty _, fun e he e' he' x _ _ => ⟨1, 1, 0, 0, Eventually.of_forall fun w => ?_⟩⟩
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  have he' : e' = OpenPartialHomeomorph.refl ℂ := he'
  subst he he'
  simp [stretch]
  ring

/-- A stretch may reverse the orientation: so does `(x, y) ↦ (2 x, - y / 2)`. -/
theorem planePair_isStretchedBy_conj :
    planePair.IsStretchedBy (stretch.trans conjCLE.toHomeomorph) 2 := by
  refine ⟨image_empty _, fun e he e' he' x _ _ => ⟨1, -1, 0, 0, Eventually.of_forall fun w => ?_⟩⟩
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  have he' : e' = OpenPartialHomeomorph.refl ℂ := he'
  subst he he'
  simp [stretch]
  ring

/-- The plane is not a closed surface, so this stretch is no pseudo-Anosov homeomorphism. -/
theorem not_isPseudoAnosovMap_stretch : ¬ IsPseudoAnosovMap (id : ℂ → ℂ) stretch := by
  rintro ⟨⟨g, n, hS, -⟩, -⟩
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℂ) hS.compactSpace

/-- The identity is not pseudo-Anosov, on any infinite space and for any punctures. -/
theorem not_isPseudoAnosovMap_refl {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Infinite S] (ι : S → Sbar) : ¬ IsPseudoAnosovMap ι (Homeomorph.refl S) := by
  rintro ⟨-, c, F, hc, -, hstr⟩
  obtain ⟨x, hx⟩ := F.finite_singular.infinite_compl.nonempty
  obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
  obtain ⟨σ, τ, a, b, hev⟩ := hstr e he e he x hxe hxe
  have hz : ∀ᶠ z in 𝓝 (e x), z.re = ((σ : ℤ) : ℝ) * c * z.re + a := by
    filter_upwards [(e.tendsto_symm hxe).eventually hev,
      e.open_target.mem_nhds (e.map_source hxe)] with z hz hzt
    have := hz.1
    simp only [Homeomorph.refl_apply, id_eq, e.right_inv hzt] at this
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hz
  have h0 := hball (show dist (e x) (e x) < ε by simpa using hε)
  have h1 := hball (show dist (e x + ((ε / 2 : ℝ) : ℂ)) (e x) < ε by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith)
  simp only [add_re, ofReal_re] at h1
  rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h0 h1 <;> nlinarith

/-- The completion is a surface: a marked point isolated in it has no coordinate, so then no
pair exists. -/
theorem isEmpty_pair_isolated_puncture :
    IsEmpty (TransverseMeasuredFoliations (Sum.inl : ℂ → ℂ ⊕ Unit)) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨p, h, -, -, hs, -, -⟩ := F.prongs (Sum.inr ()) (Or.inr (by simp))
  have hopen : IsOpen ({Sum.inr ()} : Set (ℂ ⊕ Unit)) := by
    simpa using isOpenMap_inr (X := ℂ) _ (isOpen_discrete ({()} : Set Unit))
  have := h.isOpen_image_of_subset_source hopen (by simpa using hs)
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

/-- A punctured disc around the origin is preconnected. -/
theorem isPreconnected_ball_diff {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (Metric.ball (0 : ℂ) ε \ {0}) := by
  have hP : Metric.ball (0 : ℂ) ε \ {0} =
      (fun z : ℂ => (ε : ℂ) * z) '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hz0⟩
      refine ⟨z / ε, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
        positivity
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε]
        exact hz
      · field_simp [Complex.ofReal_ne_zero.2 hε.ne']
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (norm_pos_iff.1 hu0)⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε hu1
  rw [hP]
  exact PuncturedPlane.isPreconnected_punctured_ball.image _ (by fun_prop)

/-- The chart of the plane without the origin. -/
def offOrigin : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofSet {0}ᶜ isOpen_compl_singleton

/-- The origin, near which the pair of coordinate lines has two prongs, is no singular point. -/
theorem not_singular_two_prongs :
    ¬ ∃ F : TransverseMeasuredFoliations (id : ℂ → ℂ),
      F.singular = {0} ∧ offOrigin ∈ F.charts := by
  rintro ⟨F, hsing, hchart⟩
  obtain ⟨p, h, -, hp3, h0s, hh0, hpr⟩ := F.prongs 0 (Or.inl (by simp [hsing]))
  have hp : 3 ≤ p := hp3 (by simp [hsing])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.open_target 0 (hh0 ▸ h.map_source h0s)
  have hg0 : h.symm 0 = 0 := by
    conv_lhs => rw [← hh0]
    exact h.left_inv h0s
  let P : Set ℂ := Metric.ball 0 ε \ {0}
  have hPt : ∀ v ∈ P, v ∈ h.target := fun v hv => hball hv.1
  have hgne : ∀ v ∈ P, h.symm v ≠ 0 := fun v hv hg => by
    have := h.right_inv (hPt v hv)
    rw [hg, hh0] at this
    exact hv.2 this.symm
  have hloc : ∀ v ∈ P, ∃ a : ℂ, ∀ᶠ w in 𝓝 v, (h.symm w - a) ^ 2 = w ^ p := fun v hv => by
    obtain ⟨a, ha⟩ := hpr offOrigin hchart (h.symm v) (hgne v hv) (h.map_target (hPt v hv))
    refine ⟨a, ?_⟩
    filter_upwards [(h.continuousAt_symm (hPt v hv)).eventually ha,
      h.open_target.mem_nhds (hPt v hv)] with w hw hwt
    simpa [offOrigin, h.right_inv hwt] using hw
  choose A hA using hloc
  have hopen : IsOpen P := Metric.isOpen_ball.sdiff isClosed_singleton
  have huniq : ∀ (v : ℂ) (a b : ℂ), v ∈ P → (∀ᶠ w in 𝓝 v, (h.symm w - a) ^ 2 = w ^ p) →
      (∀ᶠ w in 𝓝 v, (h.symm w - b) ^ 2 = w ^ p) → a = b := fun v a b hv ha hb => by
    by_contra hne
    have hev : ∀ᶠ w in 𝓝 v, h.symm w = (a + b) / 2 := by
      filter_upwards [ha, hb] with w h1 h2
      have : (b - a) * (2 * h.symm w - a - b) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (sub_eq_zero.1 h').symm hne
      · linear_combination h' / 2
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1
      (hev.and (h.open_target.mem_nhds (hPt v hv)))
    have hnear : dist (v + ((δ / 2 : ℝ) : ℂ)) v < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨e1, t1⟩ := hd hnear
    obtain ⟨e2, t2⟩ := hd (show dist v v < δ by simpa using hδ)
    have := h.symm.injOn t1 t2 (e1.trans e2.symm)
    simp [ne_of_gt hδ] at this
  have hconn : IsPreconnected P := isPreconnected_ball_diff hε
  have hlc : IsLocallyConstant fun v : P => A v.1 v.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have h1 := (hA v.1 v.2).eventually_nhds.and (hopen.mem_nhds v.2)
    rw [nhds_subtype_eq_comap]
    filter_upwards [preimage_mem_comap h1] with w hw
    exact huniq w.1 _ _ w.2 (hA w.1 w.2) hw.1
  have hpc : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hconn
  have hv0 : ((ε / 2 : ℝ) : ℂ) ∈ P := by
    refine ⟨?_, by simp [hε.ne']⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let a := A _ hv0
  have hall : ∀ v ∈ P, (h.symm v - a) ^ 2 = v ^ p := fun v hv => by
    have he : A v hv = a :=
      hlc.apply_eq_of_preconnectedSpace
        (⟨v, hv⟩ : P) ⟨_, hv0⟩
    exact he ▸ (hA v hv).self_of_nhds
  have ha : a = 0 := by
    have hc : Tendsto (fun v : ℂ => (h.symm v - a) ^ 2 - v ^ p) (𝓝[≠] 0)
        (𝓝 ((0 - a) ^ 2 - (0 : ℂ) ^ p)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc0 := h.continuousAt_symm (hball (Metric.mem_ball_self hε))
      refine ((hg0 ▸ hc0.tendsto).sub_const a |>.pow 2).sub ?_
      exact (continuous_pow p).tendsto 0
    have hz : Tendsto (fun v : ℂ => (h.symm v - a) ^ 2 - v ^ p) (𝓝[≠] 0) (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε),
        self_mem_nhdsWithin] with v hv hv'
      rw [hall v ⟨hv, hv'⟩, sub_self]
    have := tendsto_nhds_unique hc hz
    simpa [zero_pow (by omega : p ≠ 0)] using this
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  let r : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hr : r ≠ 0 := by simp [r, hε.ne']
  have hmem : ∀ i : ℕ, r * ζ ^ i ∈ P := fun i => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_pow,
        Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega), one_pow, mul_one]
      simp only [r, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ε / 2)]
      linarith
    · exact mul_ne_zero hr (pow_ne_zero _ (hζ.ne_zero (by omega)))
  have hsq : ∀ i : ℕ, h.symm (r * ζ ^ i) ^ 2 = r ^ p := fun i => by
    have := hall _ (hmem i)
    rwa [ha, sub_zero, mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow,
      mul_one] at this
  have hdist : ∀ i j, i < p → j < p → i ≠ j → h.symm (r * ζ ^ i) ≠ h.symm (r * ζ ^ j) :=
    fun i j hi hj hij he => hij (hζ.pow_inj hi hj (mul_left_cancel₀ hr
      (h.symm.injOn (hPt _ (hmem i)) (hPt _ (hmem j)) he)))
  have key : ∀ i j, i < p → j < p → i ≠ j → h.symm (r * ζ ^ i) = -h.symm (r * ζ ^ j) := by
    intro i j hi hj hij
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq i).trans (hsq j).symm) with e | e
    · exact absurd e (hdist i j hi hj hij)
    · exact e
  have e01 := key 0 1 (by omega) (by omega) (by omega)
  have e21 := key 2 1 (by omega) (by omega) (by omega)
  exact hdist 0 2 (by omega) (by omega) (by omega) (e01.trans e21.symm)

/-- The plane without the origin, whose puncture has two prongs. -/
theorem exists_pair_punctured_plane :
    ∃ F : TransverseMeasuredFoliations (Subtype.val : {z : ℂ // z ≠ 0} → ℂ),
      ∃ e ∈ F.charts, e.source = univ ∧ ∀ w, e w = (w : ℂ) := by
  have : Nonempty {z : ℂ // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let e₀ := (isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : {z : ℂ // z ≠ 0} → ℂ)
  refine ⟨{
    t2Space := inferInstance
    isOpenEmbedding := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    finite_punctures := (finite_singleton 0).subset fun q hq =>
      by_contra fun hne => hq ⟨⟨q, hne⟩, rfl⟩
    singular := ∅
    charts := {e₀}
    finite_singular := finite_empty
    disjoint_singular := fun _ _ => disjoint_empty _
    exists_chart := fun x _ => ⟨e₀, rfl, mem_univ x⟩
    compatible := ?_
    prongs := ?_ }, e₀, rfl, rfl, fun _ => rfl⟩
  · intro e (he : e = e₀) e' (he' : e' = e₀) x _
    subst he he'
    exact ⟨1, 0, Eventually.of_forall fun w => by simp⟩
  · intro q hq
    obtain rfl : q = 0 := by
      by_contra hne
      rcases hq with ⟨x, hx, -⟩ | hq
      · exact hx
      · exact hq ⟨⟨q, hne⟩, rfl⟩
    refine ⟨2, OpenPartialHomeomorph.refl ℂ, one_le_two, ?_, mem_univ _, rfl,
      fun e he x _ _ => ⟨0, ?_⟩⟩
    · rintro ⟨x, hx, -⟩
      exact hx.elim
    · have he : e = e₀ := he
      subst he
      exact Eventually.of_forall fun w => by
        show ((w : ℂ) - 0) ^ 2 = (w : ℂ) ^ 2
        rw [sub_zero]

/-- A marked point is no pole of a natural coordinate: near it `(e - a) ^ 2` tends to zero. -/
theorem not_exists_pair_pole :
    ¬ ∃ F : TransverseMeasuredFoliations (Subtype.val : {z : ℂ // z ≠ 0} → ℂ),
      ∃ e ∈ F.charts, e.source = univ ∧ ∀ w, e w = (w : ℂ)⁻¹ := by
  rintro ⟨F, e, he, hsrc, hval⟩
  obtain ⟨p, h, hp1, -, h0s, hh0, hpr⟩ := F.prongs 0 (Or.inr fun ⟨x, hx⟩ => x.2 hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.open_source 0 h0s
  let P : Set ℂ := Metric.ball 0 ε \ {0}
  have hopen : IsOpen P := Metric.isOpen_ball.sdiff isClosed_singleton
  have hloc : ∀ v ∈ P, ∃ a : ℂ, ∀ᶠ w in 𝓝 v, (w⁻¹ - a) ^ 2 = h w ^ p := fun v hv => by
    obtain ⟨a, ha⟩ := hpr e he ⟨v, hv.2⟩ (hsrc ▸ mem_univ _) (hball hv.1)
    refine ⟨a, ?_⟩
    rw [← (isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv.2⟩,
      eventually_map]
    exact ha.mono fun w hw => hval w ▸ hw
  choose A hA using hloc
  have huniq : ∀ (v a b : ℂ), (∀ᶠ w in 𝓝 v, (w⁻¹ - a) ^ 2 = h w ^ p) →
      (∀ᶠ w in 𝓝 v, (w⁻¹ - b) ^ 2 = h w ^ p) → a = b := fun v a b ha hb => by
    by_contra hne
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (ha.and hb)
    have key : ∀ w, dist w v < δ → w⁻¹ = (a + b) / 2 := fun w hw => by
      obtain ⟨h1, h2⟩ := hd hw
      have : (b - a) * (2 * w⁻¹ - a - b) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (sub_eq_zero.1 h').symm hne
      · linear_combination h' / 2
    have h1 := key v (by simpa using hδ)
    have h2 := key (v + ((δ / 2 : ℝ) : ℂ)) (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    have := inv_injective (h1.trans h2.symm)
    simp [hδ.ne'] at this
  have hlc : IsLocallyConstant fun v : P => A v.1 v.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have h1 := (hA v.1 v.2).eventually_nhds.and (hopen.mem_nhds v.2)
    rw [nhds_subtype_eq_comap]
    filter_upwards [preimage_mem_comap h1] with w hw
    exact huniq w.1 _ _ (hA w.1 w.2) hw.1
  have : PreconnectedSpace P :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_ball_diff hε)
  have hv0 : ((ε / 2 : ℝ) : ℂ) ∈ P := by
    refine ⟨?_, by simp [hε.ne']⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let a := A _ hv0
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖h w ^ p‖ < 1 := by
    have hc := ((h.continuousAt h0s).pow p).norm
    refine hc.eventually (gt_mem_nhds ?_)
    simp [hh0, zero_pow (show p ≠ 0 by omega)]
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨r, hr0, hr⟩ := exists_between
    (show (0 : ℝ) < min (min δ ε) (‖a‖ + 2)⁻¹ by positivity)
  simp only [lt_min_iff] at hr
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmem : (r : ℂ) ∈ P := ⟨mem_ball_zero_iff.2 (hrn.trans_lt hr.1.2), by simp [hr0.ne']⟩
  have he' : A _ hmem = a :=
    hlc.apply_eq_of_preconnectedSpace (⟨_, hmem⟩ : P) ⟨_, hv0⟩
  have hsq : ‖((r : ℂ))⁻¹ - a‖ ^ 2 < 1 := by
    have h1 := (hA _ hmem).self_of_nhds
    rw [he'] at h1
    rw [← norm_pow, h1]
    exact hd (by rw [dist_zero_right, hrn]; exact hr.1.1)
  have hbig : ‖a‖ + 2 < ‖((r : ℂ))⁻¹‖ := by
    rw [norm_inv, hrn]
    exact (lt_inv_comm₀ (by positivity) hr0).2 hr.2
  have := norm_sub_norm_le ((r : ℂ))⁻¹ a
  nlinarith [norm_nonneg a]

/-- The punctured surface is embedded: the plane without the origin does not lie in the plane by
squaring. -/
theorem isEmpty_pair_squaring :
    IsEmpty (TransverseMeasuredFoliations fun w : {z : ℂ // z ≠ 0} => (w : ℂ) ^ 2) := by
  refine ⟨fun F => ?_⟩
  have := F.isOpenEmbedding.injective
    (a₁ := ⟨1, one_ne_zero⟩) (a₂ := ⟨-1, neg_ne_zero.2 one_ne_zero⟩) (by norm_num)
  norm_num at this

/-- There are finitely many marked points: the plane without the integers carries no pair. -/
theorem isEmpty_pair_infinite_punctures :
    IsEmpty (TransverseMeasuredFoliations
      (Subtype.val : {z : ℂ // ∀ n : ℤ, z ≠ n} → ℂ)) := by
  refine ⟨fun F => ?_⟩
  refine infinite_range_of_injective (f := fun n : ℤ => (n : ℂ)) Int.cast_injective
    (F.finite_punctures.subset ?_)
  rintro _ ⟨n, rfl⟩ ⟨w, hw⟩
  exact w.2 n hw

/-- There are finitely many singular points: no pair on the plane is singular exactly at the zeros
of the sine, as the natural coordinates with the values of the cosine would suggest. -/
theorem not_exists_pair_infinite_singular :
    ¬ ∃ F : TransverseMeasuredFoliations (id : ℂ → ℂ), F.singular = {z | Complex.sin z = 0} := by
  rintro ⟨F, hF⟩
  refine infinite_range_of_injective (f := fun n : ℤ => (n : ℂ) * Real.pi)
    (fun m n h => ?_) (F.finite_singular.subset ?_)
  · exact Int.cast_injective (mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) h)
  · rintro _ ⟨n, rfl⟩
    rw [hF]
    exact Complex.sin_int_mul_pi n

/-- The plane with the origin doubled. -/
def DoubledPlane : Type :=
  Quot fun a b : ℂ × Bool => a.1 = b.1 ∧ a.1 ≠ 0

instance : TopologicalSpace DoubledPlane :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The plane without the origin inside the plane with two origins. -/
def intoDoubled (w : {z : ℂ // z ≠ 0}) : DoubledPlane :=
  Quot.mk _ ((w : ℂ), false)

/-- The surface is Hausdorff: two origins are no two marked points. -/
theorem isEmpty_pair_doubled_origin : IsEmpty (TransverseMeasuredFoliations intoDoubled) := by
  refine ⟨fun F => ?_⟩
  have := F.t2Space
  let j : Bool → ℂ → DoubledPlane := fun b z => Quot.mk _ (z, b)
  have hj : ∀ b, Continuous (j b) := fun b =>
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  let sep : DoubledPlane → Bool :=
    Quot.lift (fun a => by classical exact if a.1 = 0 then a.2 else false)
      fun a b ⟨h1, h2⟩ => by simp [← h1, h2]
  have hne : j false 0 ≠ j true 0 := fun h => by simpa [j, sep] using congrArg sep h
  obtain ⟨U, V, hU, hV, h1, h2, hd⟩ := t2_separation hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((hU.preimage (hj false)).inter (hV.preimage (hj true))) 0 ⟨h1, h2⟩
  have hz := hball (show ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith)
  have he : j false ((δ / 2 : ℝ) : ℂ) = j true ((δ / 2 : ℝ) : ℂ) :=
    Quot.sound ⟨rfl, by simp [hδ.ne']⟩
  exact disjoint_left.1 hd hz.1 (he ▸ hz.2)

/-- The surface with its marked points has a coordinate at every point. -/
theorem exists_coordinate {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (F : TransverseMeasuredFoliations ι) (q : Sbar) :
    ∃ h : OpenPartialHomeomorph Sbar ℂ, q ∈ h.source := by
  by_cases hq : q ∈ ι '' F.singular ∪ (range ι)ᶜ
  · obtain ⟨p, h, -, -, hs, -⟩ := F.prongs q hq
    exact ⟨h, hs⟩
  · simp only [mem_union, mem_image, mem_compl_iff, not_or, not_not, not_exists, not_and] at hq
    obtain ⟨hq, x, rfl⟩ := hq
    obtain ⟨e, he, hxe⟩ := F.exists_chart x fun h => hq x h rfl
    have : Nonempty S := ⟨x⟩
    refine ⟨(F.isOpenEmbedding.toOpenPartialHomeomorph ι).symm.trans e, ?_, ?_⟩
    · simp
    · simpa [F.isOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hxe

/-! ### The torus -/

open Manifold

/-- The matrix with rows `(2, 1)` and `(1, 1)`. -/
def catMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The larger eigenvalue of the matrix. -/
def factor : ℝ := (3 + Real.sqrt 5) / 2

theorem one_lt_factor : 1 < factor := by
  have := Real.sqrt_nonneg 5
  rw [factor]
  linarith

theorem factor_sq : factor ^ 2 = 3 * factor - 1 := by
  rw [factor]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  ring_nf
  linarith

theorem inv_factor : factor⁻¹ = 3 - factor := by
  refine inv_eq_of_mul_eq_one_right ?_
  linarith [factor_sq, show factor * (3 - factor) = 3 * factor - factor ^ 2 by ring]

theorem two_mul_factor_sub_ne_zero : 2 * factor - 3 ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  rw [factor]
  linarith

/-- The eigencoordinates of the matrix on the plane. -/
def eigen : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun x := ⟨x 0 + (factor - 2) * x 1, x 0 + (1 - factor) * x 1⟩
  invFun z := !₂[z.re - (factor - 2) * ((z.re - z.im) / (2 * factor - 3)),
    (z.re - z.im) / (2 * factor - 3)]
  left_inv x := by
    have h : 2 * factor - 3 ≠ 0 := two_mul_factor_sub_ne_zero
    have h1 : ((factor - 2) * x 1 - (1 - factor) * x 1) / (2 * factor - 3) = x 1 := by
      rw [div_eq_iff h]
      ring
    ext i
    fin_cases i <;> simp [h1]
  right_inv z := by
    have h : 2 * factor - 3 ≠ 0 := two_mul_factor_sub_ne_zero
    have h1 : (z.re - z.im) / (2 * factor - 3) * (2 * factor - 3) = z.re - z.im :=
      div_mul_cancel₀ _ h
    apply Complex.ext
    · simp
    · simp
      linear_combination -h1
  continuous_toFun := by
    have : (fun x : EuclideanSpace ℝ (Fin 2) =>
        (⟨x 0 + (factor - 2) * x 1, x 0 + (1 - factor) * x 1⟩ : ℂ)) =
        fun x => equivRealProdCLM.symm (x 0 + (factor - 2) * x 1, x 0 + (1 - factor) * x 1) := rfl
    rw [this]
    fun_prop
  continuous_invFun := by fun_prop

theorem eigen_add (x y : EuclideanSpace ℝ (Fin 2)) : eigen (x + y) = eigen x + eigen y := by
  apply Complex.ext <;> simp [eigen] <;> ring

theorem eigen_latticeMap (x : EuclideanSpace ℝ (Fin 2)) :
    eigen (FlatTorus.latticeMap catMatrix.1 x) =
      ⟨factor * (eigen x).re, factor⁻¹ * (eigen x).im⟩ := by
  have h0 : FlatTorus.latticeMap catMatrix.1 x 0 = 2 * x 0 + x 1 := by
    rw [FlatTorus.latticeMap_apply]
    simp [catMatrix, Fin.sum_univ_two]
  have h1 : FlatTorus.latticeMap catMatrix.1 x 1 = x 0 + x 1 := by
    rw [FlatTorus.latticeMap_apply]
    simp [catMatrix, Fin.sum_univ_two]
  apply Complex.ext <;> simp [eigen, h0, h1, inv_factor]
  · linear_combination (-(x 1)) * factor_sq
  · linear_combination (-(x 1)) * factor_sq

variable {S : Type} [TopologicalSpace S] (ι : S → FlatTorus 2)

/-- A lift of `ι` to the plane given in eigencoordinates. -/
def IsLift (e : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ w ∈ e.source, FlatTorus.proj (eigen.symm (e w)) = ι w

theorem eventually_eq_add {X : Type*} [TopologicalSpace X] {x : X}
    (u v : X → EuclideanSpace ℝ (Fin 2)) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (h : ∀ᶠ w in 𝓝 x, FlatTorus.proj (u w) = FlatTorus.proj (v w)) :
    ∀ᶠ w in 𝓝 x, v w = u w + (v x - u x) := by
  have hc : ∀ i : Fin 2, ContinuousAt (fun w => (v w - u w) i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (hv.sub hu)
  have hi : ∀ i : Fin 2, ∀ᶠ w in 𝓝 x, (v w - u w) i = (v x - u x) i := fun i => by
    filter_upwards [h, (hc i).eventually (Metric.ball_mem_nhds _ one_pos)] with w hw hball
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hw i
    obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 h.self_of_nhds i
    rw [Real.dist_eq] at hball
    simp only [PiLp.sub_apply] at hball ⊢
    rw [hn, hm] at hball ⊢
    norm_cast at hball ⊢
    have := abs_lt.1 hball
    omega
  filter_upwards [hi 0, hi 1] with w h0 h1
  have : v w - u w = v x - u x := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  rw [← this]
  abel

theorem exists_isLift (hι : Topology.IsOpenEmbedding ι) (x : S) :
    ∃ e, IsLift ι e ∧ x ∈ e.source := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨y, hy⟩ := FlatTorus.proj_surjective (ι x)
  obtain ⟨H, hyH, hH⟩ := FlatTorus.isLocalHomeomorph_proj (d := 2) y
  refine ⟨(hι.toOpenPartialHomeomorph ι).trans (H.symm.trans eigen.toOpenPartialHomeomorph),
    fun w hw => ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hw
    have hwt : ι w ∈ H.target := hw.2.1
    show FlatTorus.proj (eigen.symm (eigen (H.symm (ι w)))) = ι w
    rw [eigen.symm_apply_apply]
    conv_lhs => rw [hH]
    exact H.right_inv hwt
  · refine ⟨mem_univ _, ?_, mem_univ _⟩
    show ι x ∈ H.target
    rw [← hy, hH]
    exact H.map_source hyH

theorem continuousAt_lift {e : OpenPartialHomeomorph S ℂ} {x : S} (hx : x ∈ e.source) :
    ContinuousAt (fun w => eigen.symm (e w)) x :=
  eigen.symm.continuous.continuousAt.comp (e.continuousAt hx)

/-- The pair of foliations of the eigendirections on an open subset of the torus with finite
complement: no singular point, and two prongs at each puncture. -/
def torusPair (hι : Topology.IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) :
    TransverseMeasuredFoliations ι where
  t2Space := inferInstance
  isOpenEmbedding := hι
  finite_punctures := hfin
  singular := ∅
  charts := {e | IsLift ι e}
  finite_singular := finite_empty
  disjoint_singular _ _ := disjoint_empty _
  exists_chart x _ := exists_isLift ι hι x
  compatible e he e' he' x hx := by
    refine ⟨1, eigen (eigen.symm (e' x) - eigen.symm (e x)), ?_⟩
    have hp : ∀ᶠ w in 𝓝 x, FlatTorus.proj (eigen.symm (e w)) =
        FlatTorus.proj (eigen.symm (e' w)) := by
      filter_upwards [e.open_source.mem_nhds hx.1, e'.open_source.mem_nhds hx.2] with w h1 h2
      rw [he w h1, he' w h2]
    filter_upwards [eventually_eq_add _ _ (continuousAt_lift hx.1) (continuousAt_lift hx.2) hp]
      with w hw
    have := congrArg eigen hw
    rw [eigen_add, eigen.apply_symm_apply, eigen.apply_symm_apply] at this
    simpa using this
  prongs q hq := by
    obtain ⟨y, hy⟩ := FlatTorus.proj_surjective q
    obtain ⟨H, hyH, hH⟩ := FlatTorus.isLocalHomeomorph_proj (d := 2) y
    let h : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
      H.symm.trans (eigen.trans (Homeomorph.addRight (-(eigen y)))).toOpenPartialHomeomorph
    have hqt : q ∈ H.target := by
      rw [← hy, hH]
      exact H.map_source hyH
    refine ⟨2, h, one_le_two, fun h' => by simp at h', ⟨hqt, mem_univ _⟩, ?_,
      fun e he x hx hxh => ?_⟩
    · show eigen (H.symm q) + -(eigen y) = 0
      rw [← hy, hH, H.left_inv hyH, add_neg_cancel]
    · have hxt : ι x ∈ H.target := hxh.1
      refine ⟨eigen (eigen.symm (e x) - H.symm (ι x)) + eigen y, ?_⟩
      have hc : ContinuousAt (fun w => H.symm (ι w)) x :=
        (H.continuousAt_symm hxt).comp hι.continuous.continuousAt
      have hp : ∀ᶠ w in 𝓝 x, FlatTorus.proj (H.symm (ι w)) =
          FlatTorus.proj (eigen.symm (e w)) := by
        filter_upwards [e.open_source.mem_nhds hx,
          hι.continuous.continuousAt.eventually (H.open_target.mem_nhds hxt)] with w h1 h2
        rw [he w h1]
        conv_lhs => rw [hH]
        exact H.right_inv h2
      filter_upwards [eventually_eq_add _ _ hc (continuousAt_lift hx) hp] with w hw
      have := congrArg eigen hw
      rw [eigen_add, eigen.apply_symm_apply] at this
      show (e w - _) ^ 2 = (eigen (H.symm (ι w)) + -(eigen y)) ^ 2
      rw [this]
      ring

/-- A homeomorphism covered by the matrix is pseudo-Anosov. -/
theorem isPseudoAnosovMap_cat {g n : ℕ} (hS : IsPuncturedSurface ι g n) (φ : S ≃ₜ S)
    (hφ : ∀ w, ι (φ w) = FlatTorus.matrixMap catMatrix.1 (ι w)) : IsPseudoAnosovMap ι φ := by
  refine ⟨⟨g, n, hS⟩, factor, torusPair ι hS.2.1 hS.2.2.1, one_lt_factor, image_empty _,
    fun e he e' he' x hx hx' => ?_⟩
  let n : ℂ := eigen (eigen.symm (e' (φ x)) - FlatTorus.latticeMap catMatrix.1 (eigen.symm (e x)))
  refine ⟨1, 1, n.re, n.im, ?_⟩
  have hp : ∀ᶠ w in 𝓝 x, FlatTorus.proj (FlatTorus.latticeMap catMatrix.1 (eigen.symm (e w))) =
      FlatTorus.proj (eigen.symm (e' (φ w))) := by
    filter_upwards [e.open_source.mem_nhds hx,
      φ.continuous.continuousAt.eventually (e'.open_source.mem_nhds hx')] with w h1 h2
    rw [← FlatTorus.matrixMap_proj, he w h1, he' _ h2, hφ]
  filter_upwards [eventually_eq_add _ _
    ((FlatTorus.latticeMap catMatrix.1).continuous.continuousAt.comp (continuousAt_lift hx))
    ((continuousAt_lift hx').comp φ.continuous.continuousAt) hp] with w hw
  have := congrArg eigen hw
  simp only [Function.comp_apply, eigen.apply_symm_apply, eigen_add, eigen_latticeMap] at this
  rw [this]
  simp [n]

/-- The square torus is a closed surface of genus one. -/
theorem isOfType_flatTorus : IsOfType (FlatTorus 2) 1 0 0 :=
  isOfType_of_homeomorph_standard
    (((Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).trans
      ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
        (AddCircle.homeomorphCircle one_ne_zero))).trans torusHomeomorphStandard)

/-- The torus without the finite set `V` is a surface of genus one with the points of `V` as
punctures. -/
theorem isPuncturedSurface_compl (V : Set (FlatTorus 2)) (hV : V.Finite) :
    IsPuncturedSurface (Subtype.val : {q : FlatTorus 2 // q ∉ V} → FlatTorus 2) 1 V.ncard := by
  have hr : (range (Subtype.val : {q : FlatTorus 2 // q ∉ V} → FlatTorus 2))ᶜ = V := by
    rw [Subtype.range_coe_subtype]
    exact compl_compl _
  exact ⟨isOfType_flatTorus, hV.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal,
    by rw [hr]; exact hV, by rw [hr]⟩

/-- The closed torus, without marked points. -/
theorem isPuncturedSurface_torus :
    IsPuncturedSurface (id : FlatTorus 2 → FlatTorus 2) 1 0 :=
  ⟨isOfType_flatTorus, Topology.IsOpenEmbedding.id, by simp, by simp⟩

/-- The identity of the closed torus is not pseudo-Anosov. -/
theorem not_isPseudoAnosovMap_refl_torus :
    ¬ IsPseudoAnosovMap (id : FlatTorus 2 → FlatTorus 2) (Homeomorph.refl _) := by
  rintro ⟨-, c, F, hc, hφ⟩
  have : Infinite (FlatTorus 2) := by
    refine Infinite.of_injective
      (fun n : ℕ => FlatTorus.proj (EuclideanSpace.single (0 : Fin 2) ((1 : ℝ) / (n + 2)))) ?_
    intro m n h
    obtain ⟨k, hk⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
    simp at hk
    have hm : (1 : ℝ) / (m + 2) ≤ 1 / 2 := by gcongr; simp
    have hn : (1 : ℝ) / (n + 2) ≤ 1 / 2 := by gcongr; simp
    have hm' : (0 : ℝ) < 1 / (m + 2) := by positivity
    have hn' : (0 : ℝ) < 1 / (n + 2) := by positivity
    obtain rfl : k = 0 := by
      simp only [one_div] at hm hn hm' hn'
      have h1 : (-1 : ℝ) < k := by linarith
      have h2 : (k : ℝ) < 1 := by linarith
      norm_cast at h1 h2
      omega
    rw [Int.cast_zero, sub_eq_zero, inv_inj, add_left_inj, Nat.cast_inj] at hk
    exact hk.symm
  exact not_isPseudoAnosovMap_refl id ⟨⟨1, 0, isPuncturedSurface_torus⟩, c, F, hc, hφ⟩

/-- The map of the matrix on the torus. -/
def catHomeo : FlatTorus 2 ≃ₜ FlatTorus 2 := (FlatTorus.matrixDiffeo catMatrix).toHomeomorph

/-- The map of the matrix on the closed torus is pseudo-Anosov. -/
theorem isPseudoAnosovMap_catHomeo : IsPseudoAnosovMap (id : FlatTorus 2 → FlatTorus 2) catHomeo :=
  isPseudoAnosovMap_cat id isPuncturedSurface_torus catHomeo fun _ => rfl

/-- The map of the matrix on the torus without the origin is pseudo-Anosov. -/
theorem exists_isPseudoAnosovMap_punctured :
    ∃ φ : {q : FlatTorus 2 // q ≠ 0} ≃ₜ {q : FlatTorus 2 // q ≠ 0},
      IsPseudoAnosovMap (Subtype.val : {q : FlatTorus 2 // q ≠ 0} → FlatTorus 2) φ := by
  have hS : IsPuncturedSurface (Subtype.val : {q : FlatTorus 2 // q ≠ 0} → FlatTorus 2) 1 1 := by
    have h := isPuncturedSurface_compl {0} (finite_singleton 0)
    rwa [Set.ncard_singleton] at h
  have h0 : catHomeo 0 = 0 := by
    funext i
    change ∑ j, catMatrix.1 i j • (0 : AddCircle (1 : ℝ)) = 0
    simp
  refine ⟨catHomeo.subtype fun q => ?_, isPseudoAnosovMap_cat _ hS _ fun w => rfl⟩
  exact ⟨fun hq h => hq (catHomeo.injective (h.trans h0.symm)),
    fun hq h => hq (h ▸ h0)⟩

/-- The matrix exchanges the points `(1/5, 2/5)` and `(4/5, 3/5)` of the torus, and on the torus
without them, a surface of genus one with two punctures, so with `3 g - 3 + n = 2`, its map is
pseudo-Anosov. -/
theorem exists_isPseudoAnosovMap_twicePunctured :
    ∃ (V : Set (FlatTorus 2)) (φ : {q : FlatTorus 2 // q ∉ V} ≃ₜ {q : FlatTorus 2 // q ∉ V}),
      IsPuncturedSurface (Subtype.val : {q : FlatTorus 2 // q ∉ V} → FlatTorus 2) 1 2 ∧
      IsPseudoAnosovMap (Subtype.val : {q : FlatTorus 2 // q ∉ V} → FlatTorus 2) φ := by
  classical
  let a : FlatTorus 2 := fun i => ((![1 / 5, 2 / 5] i : ℝ) : AddCircle (1 : ℝ))
  let b : FlatTorus 2 := fun i => ((![4 / 5, 3 / 5] i : ℝ) : AddCircle (1 : ℝ))
  have hmap : ∀ (x y : Fin 2 → ℝ), (∀ i, ∃ k : ℤ, ((catMatrix.1 i 0 : ℤ) : ℝ) * x 0 +
      ((catMatrix.1 i 1 : ℤ) : ℝ) * x 1 = y i + k) →
      catHomeo (fun i => (x i : AddCircle (1 : ℝ))) = fun i => (y i : AddCircle (1 : ℝ)) := by
    intro x y hxy
    funext i
    change ∑ j, catMatrix.1 i j • (x j : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ))
    obtain ⟨k, hk⟩ := hxy i
    rw [Fin.sum_univ_two, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
      zsmul_eq_mul, zsmul_eq_mul, hk, AddCircle.coe_add,
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (k : ℝ))).2 ⟨k, by simp⟩, add_zero]
  have hab : catHomeo a = b := hmap _ _ fun i => by
    fin_cases i <;> refine ⟨0, ?_⟩ <;> norm_num [catMatrix]
  have hba : catHomeo b = a := hmap _ _ fun i => by
    fin_cases i
    · exact ⟨2, by norm_num [catMatrix]⟩
    · exact ⟨1, by norm_num [catMatrix]⟩
  have hne : a ≠ b := fun h => by
    have := congrFun h 0
    simp only [a, b, Matrix.cons_val_zero] at this
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))] at this 
    · norm_num at this
    all_goals norm_num
  have hS : IsPuncturedSurface
      (Subtype.val : {q : FlatTorus 2 // q ∉ ({a, b} : Set (FlatTorus 2))} → FlatTorus 2) 1 2 := by
    simpa [Set.ncard_pair hne] using isPuncturedSurface_compl {a, b} (toFinite _)
  refine ⟨{a, b}, catHomeo.subtype fun q => ?_, hS, isPseudoAnosovMap_cat _ hS _ fun w => rfl⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (catHomeo.injective (h.trans hba.symm)),
    fun h => h1 (catHomeo.injective (h.trans hab.symm))⟩, fun ⟨h1, h2⟩ =>
    ⟨fun h => h2 (h ▸ hab), fun h => h1 (h ▸ hba)⟩⟩

/-! ### The two foliations -/

variable {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar] {κ : X → Xbar}

/-- The natural coordinates turned by a right angle: the two foliations of a pair exchanged. -/
def exchange (F : TransverseMeasuredFoliations κ) : TransverseMeasuredFoliations κ where
  t2Space := F.t2Space
  isOpenEmbedding := F.isOpenEmbedding
  finite_punctures := F.finite_punctures
  singular := F.singular
  charts := (fun e => e.transHomeomorph (Homeomorph.mulLeft₀ I I_ne_zero)) '' F.charts
  finite_singular := F.finite_singular
  disjoint_singular := by
    rintro _ ⟨e, he, rfl⟩
    exact F.disjoint_singular e he
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, hxe⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x hx
    refine ⟨σ, I * c, h.mono fun w hw => ?_⟩
    show I * e' w = _ * (I * e w) + I * c
    rw [hw]
    ring
  prongs q hq := by
    obtain ⟨p, h, hp, hp3, hs, h0, hev⟩ := F.prongs q hq
    refine ⟨p, h.transHomeomorph (Homeomorph.mulLeft₀ (Complex.exp (Real.pi * I / p))
      (Complex.exp_ne_zero _)), hp, hp3, hs, ?_, ?_⟩
    · show _ * h q = 0
      rw [h0, mul_zero]
    · rintro _ ⟨e, he, rfl⟩ x hx hxh
      obtain ⟨a, ha⟩ := hev e he x hx hxh
      refine ⟨I * a, ha.mono fun w hw => ?_⟩
      show (I * e w - I * a) ^ 2 = (Complex.exp (Real.pi * I / p) * h (κ w)) ^ p
      rw [mul_pow, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (show p ≠ 0 by omega)), Complex.exp_pi_mul_I, ← hw,
        ← mul_sub, mul_pow, I_sq]

/-- Exchanging the foliations inverts the factor of a stretch. -/
theorem isStretchedBy_exchange {F : TransverseMeasuredFoliations κ} {φ : X ≃ₜ X} {c : ℝ}
    (h : F.IsStretchedBy φ c) : (exchange F).IsStretchedBy φ c⁻¹ := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
  obtain ⟨σ, τ, a, b, hev⟩ := h.2 e he e' he' x hx hx'
  refine ⟨τ, σ, -b, a, hev.mono fun w hw => ?_⟩
  show (I * e' (φ w)).re = _ * (I * e w).re + _ ∧ (I * e' (φ w)).im = _ * (I * e w).im + _
  simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add,
    inv_inv, hw.1, hw.2]
  exact ⟨by ring, trivial⟩

/-- The inverse of a stretch by `c` is a stretch of the same pair by `c⁻¹`. -/
theorem isStretchedBy_symm {F : TransverseMeasuredFoliations κ} {φ : X ≃ₜ X} {c : ℝ}
    (hc : c ≠ 0) (h : F.IsStretchedBy φ c) : F.IsStretchedBy φ.symm c⁻¹ := by
  refine ⟨?_, fun e he e' he' x hx hx' => ?_⟩
  · conv_lhs => rw [← h.1]
    simp [image_image]
  obtain ⟨σ, τ, a, b, hev⟩ := h.2 e' he' e he (φ.symm x) hx' (by simpa using hx)
  refine ⟨σ, τ, -((σ : ℤ) * c⁻¹ * a), -((τ : ℤ) * c * b),
    (φ.symm.continuous.continuousAt.eventually hev).mono fun w hw => ?_⟩
  simp only [φ.apply_symm_apply] at hw
  rw [inv_inv]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, hw.1, hw.2] <;>
    constructor <;> field_simp <;> ring

/-- It does not matter which foliation is stretched: the inverse of a pseudo-Anosov homeomorphism
is pseudo-Anosov. -/
theorem isPseudoAnosovMap_symm {φ : X ≃ₜ X} (h : IsPseudoAnosovMap κ φ) :
    IsPseudoAnosovMap κ φ.symm := by
  obtain ⟨hS, c, F, hc, hφ⟩ := h
  have := isStretchedBy_exchange (isStretchedBy_symm (zero_lt_one.trans hc).ne' hφ)
  rw [inv_inv] at this
  exact ⟨hS, c, exchange F, hc, this⟩

/-- The setting of the definition: a closed connected surface with finitely many marked points. -/
theorem compact_of_isPseudoAnosovMap {φ : X ≃ₜ X} (h : IsPseudoAnosovMap κ φ) :
    CompactSpace Xbar ∧ ConnectedSpace Xbar ∧ (range κ)ᶜ.Finite := by
  obtain ⟨⟨g, n, hS, -, hfin, -⟩, -⟩ := h
  exact ⟨hS.compactSpace, hS.connectedSpace, hfin⟩

/-- A pseudo-Anosov homeomorphism is a homeomorphism of the marked surface: it extends to the
closed surface and permutes the marked points. -/
theorem exists_extension_of_isPseudoAnosovMap {φ : X ≃ₜ X} (h : IsPseudoAnosovMap κ φ) :
    ∃ Φ : Xbar ≃ₜ Xbar, (∀ x, Φ (κ x) = κ (φ x)) ∧ Φ '' (range κ)ᶜ = (range κ)ᶜ := by
  obtain ⟨-, c, F, -, -⟩ := id h
  obtain ⟨hc, -, hfin⟩ := compact_of_isPseudoAnosovMap h
  have := F.t2Space
  have hr : Topology.IsEmbedding κ := F.isOpenEmbedding.isEmbedding
  let e : X ≃ₜ ↥(range κ)ᶜᶜ :=
    hr.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  obtain ⟨H, hH, hQ⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hE hE hfin hfin
    (fun q _ => exists_coordinate F q) (fun q _ => exists_coordinate F q)
    ((e.symm.trans φ).trans e)
  refine ⟨H, fun x => ?_, hQ⟩
  have := hH (e x)
  simp only [Homeomorph.trans_apply, e.symm_apply_apply] at this
  have he : ∀ y, (e y : Xbar) = κ y := fun y => by
    show ((hr.toHomeomorph y : ↥(range κ)) : Xbar) = κ y
    rfl
  rwa [he, he] at this

/-! ### The structures that a pair induces -/

/-- A pair induces exactly one complex structure on the surface with its marked points: the one of
which the natural coordinates are charts. -/
theorem existsUnique_complexStructure (F : TransverseMeasuredFoliations κ) :
    ∃! A : Set (OpenPartialHomeomorph Xbar ℂ),
      (∃ _ : ChartedSpace ℂ Xbar, IsManifold 𝓘(ℂ) ω Xbar ∧
        IsManifold.maximalAtlas 𝓘(ℂ) ω Xbar = A) ∧
      ∀ e ∈ F.charts, e.lift_openEmbedding F.isOpenEmbedding ∈ A :=
  F.existsUnique_complexStructure

/-- A pair gives a Euclidean structure away from its singular points: natural coordinates agree
about the distances and the areas near a point. -/
theorem eventually_euclidean (F : TransverseMeasuredFoliations κ) {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ F.charts) (he' : e' ∈ F.charts) {x : X} (hx : x ∈ e.source ∩ e'.source) :
    ∀ᶠ A in (𝓝 x).smallSets, (∀ v ∈ A, ∀ w ∈ A, dist (e' v) (e' w) = dist (e v) (e w)) ∧
      MeasureTheory.volume (e' '' A) = MeasureTheory.volume (e '' A) := by
  obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x hx
  have hσ : ‖((σ : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  filter_upwards [h.smallSets] with A hA
  have hd : ∀ v ∈ A, ∀ w ∈ A, dist (e' v) (e' w) = dist (e v) (e w) := fun v hv w hw => by
    rw [hA v hv, hA w hw, dist_add_right, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hσ,
      one_mul]
  have hA' : e' '' A = (fun z => z + c) '' ((fun z => ((σ : ℤ) : ℂ) * z) '' (e '' A)) := by
    rw [image_image, image_image]
    exact image_congr hA
  refine ⟨hd, ?_⟩
  rw [hA', image_add_right, MeasureTheory.measure_preimage_add_right]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [image_neg_eq_neg]

/-! ### Prongs -/

/-- Two functions with one square differ near a non-zero value by a constant sign. -/
theorem eventually_eq_sign_mul {X : Type*} [TopologicalSpace X] {x : X} (u v : X → ℂ)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hx : u x ≠ 0)
    (h : ∀ᶠ w in 𝓝 x, v w ^ 2 = u w ^ 2) :
    ∃ σ : ℤˣ, ∀ᶠ w in 𝓝 x, v w = ((σ : ℤ) : ℂ) * u w := by
  have hne : ∀ᶠ w in 𝓝 x, u w ≠ 0 := hu.eventually_ne hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h.self_of_nhds with hp | hn
  · refine ⟨1, ?_⟩
    have hd : ∀ᶠ w in 𝓝 x, v w + u w ≠ 0 :=
      (hv.add hu).eventually_ne (by
        show v x + u x ≠ 0
        rw [hp, ← two_mul]
        exact mul_ne_zero two_ne_zero hx)
    filter_upwards [h, hd] with w hw hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with e | e
    · simp [e]
    · exact absurd (by rw [e]; ring) hd
  · refine ⟨-1, ?_⟩
    have hd : ∀ᶠ w in 𝓝 x, v w - u w ≠ 0 :=
      (hv.sub hu).eventually_ne (by
        show v x - u x ≠ 0
        rw [hn, ← neg_add', neg_ne_zero, ← two_mul]
        exact mul_ne_zero two_ne_zero hx)
    filter_upwards [h, hd] with w hw hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with e | e
    · exact absurd (by rw [e]; ring) hd
    · simp [e]

/-- Near a non-zero point there is a coordinate whose square is `z ^ p`. -/
theorem exists_powBranch {p : ℕ} (hp : p ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ ∀ w ∈ e.source, w ≠ 0 ∧ e w ^ 2 = w ^ p := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
  have hu0 : u ≠ 0 := fun h => hx (by rw [← hu, h]; ring)
  have h2 := (hasStrictDerivAt_pow 2 u).hasStrictFDerivAt_equiv
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hu0))
  have hp' := (hasStrictDerivAt_pow p u).hasStrictFDerivAt_equiv
    (mul_ne_zero (Nat.cast_ne_zero.2 hp) (pow_ne_zero _ hu0))
  let e₂ := h2.toOpenPartialHomeomorph _
  let eₚ := hp'.toOpenPartialHomeomorph _
  let e := ((e₂.symm.trans eₚ).restrOpen {0}ᶜ isOpen_compl_singleton)
  have hx2 : e₂ u = x := hu
  refine ⟨e, ⟨⟨?_, ?_⟩, hx⟩, fun w hw => ⟨hw.2, ?_⟩⟩
  · rw [← hx2]
    exact e₂.map_source (h2.mem_toOpenPartialHomeomorph_source)
  · show e₂.symm x ∈ eₚ.source
    rw [← hx2, e₂.left_inv h2.mem_toOpenPartialHomeomorph_source]
    exact hp'.mem_toOpenPartialHomeomorph_source
  · have h3 : e₂.symm w ^ 2 = w := e₂.right_inv hw.1.1
    show (e₂.symm w ^ p) ^ 2 = w ^ p
    conv_rhs => rw [← h3]
    rw [← pow_mul, ← pow_mul, mul_comm]

/-- The pair of `z ^ (p - 2) dz ^ 2`: its natural coordinates square to `z ^ p`, and it has `p`
prongs at the origin. -/
def powPair (ι : S → ℂ) (hι : Topology.IsOpenEmbedding ι) (sing : Set S) (hfin : sing.Finite)
    (hs : ∀ x, x ∈ sing ↔ ι x = 0) (hout : ∀ q ∉ range ι, q = 0) (p : ℕ) (hp : 1 ≤ p)
    (h3 : sing.Nonempty → 3 ≤ p) : TransverseMeasuredFoliations ι where
  t2Space := inferInstance
  isOpenEmbedding := hι
  finite_punctures := (finite_singleton (0 : ℂ)).subset fun q hq => hout q hq
  singular := sing
  charts := {e | ∀ w ∈ e.source, w ∉ sing ∧ e w ^ 2 = ι w ^ p}
  finite_singular := hfin
  disjoint_singular e he := disjoint_left.2 fun w hw => (he w hw).1
  exists_chart x hx := by
    have : Nonempty S := ⟨x⟩
    obtain ⟨e, hxe, he⟩ := exists_powBranch (show p ≠ 0 by omega) fun h => hx ((hs x).2 h)
    exact ⟨(hι.toOpenPartialHomeomorph ι).trans e, fun w hw =>
      ⟨fun h => (he _ hw.2).1 ((hs w).1 h), (he _ hw.2).2⟩, mem_univ _, hxe⟩
  compatible e he e' he' x hx := by
    have hne : e x ≠ 0 := fun h => (he x hx.1).1 ((hs x).2 <| by
      have := (he x hx.1).2
      rw [h, zero_pow two_ne_zero] at this
      exact eq_zero_of_pow_eq_zero this.symm)
    obtain ⟨σ, hσ⟩ := eventually_eq_sign_mul _ _ (e.continuousAt hx.1) (e'.continuousAt hx.2) hne
      (by filter_upwards [e.open_source.mem_nhds hx.1, e'.open_source.mem_nhds hx.2] with w h h'
          rw [(he' w h').2, (he w h).2])
    exact ⟨σ, 0, by simpa using hσ⟩
  prongs q hq := by
    obtain rfl : q = 0 := by
      rcases hq with ⟨x, hx, rfl⟩ | hq
      · exact (hs x).1 hx
      · exact hout q hq
    refine ⟨p, OpenPartialHomeomorph.refl ℂ, hp, fun ⟨x, hx, _⟩ => h3 ⟨x, hx⟩, mem_univ _, rfl,
      fun e he x hx _ => ⟨0, ?_⟩⟩
    filter_upwards [e.open_source.mem_nhds hx] with w hw
    simpa using (he w hw).2

/-- Every number `p ≥ 3` of prongs occurs at a singular point, all branches of `z ^ (p / 2)`
being natural coordinates. -/
theorem exists_pair_singular (p : ℕ) (hp : 3 ≤ p) :
    ∃ F : TransverseMeasuredFoliations (id : ℂ → ℂ), F.singular = {0} ∧
      ∀ e : OpenPartialHomeomorph ℂ ℂ, (∀ w ∈ e.source, w ≠ 0 ∧ e w ^ 2 = w ^ p) →
        e ∈ F.charts :=
  ⟨powPair id Topology.IsOpenEmbedding.id {0} (finite_singleton 0) (fun _ => Iff.rfl)
    (fun q hq => absurd ⟨q, rfl⟩ hq) p (by omega) fun _ => hp, rfl, fun _ h => h⟩

/-- A puncture may have one prong: all branches of the square root are natural coordinates of
the plane without the origin. -/
theorem exists_pair_one_prong :
    ∃ F : TransverseMeasuredFoliations (Subtype.val : {z : ℂ // z ≠ 0} → ℂ), F.singular = ∅ ∧
      ∀ e : OpenPartialHomeomorph {z : ℂ // z ≠ 0} ℂ, (∀ w ∈ e.source, e w ^ 2 = (w : ℂ)) →
        e ∈ F.charts :=
  ⟨powPair _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal ∅ finite_empty
    (fun x => iff_of_false (notMem_empty x) x.2)
    (fun q hq => by_contra fun h => hq ⟨⟨q, h⟩, rfl⟩) 1 le_rfl (by simp), rfl,
    fun _ h w hw => ⟨notMem_empty w, by rw [h w hw, pow_one]⟩⟩

/-- **Confocal ellipses and hyperbolas** are the leaves of a pair on the plane with the two foci as
marked points, which have one prong each.  All ellipses are closed leaves. -/
theorem exists_pair_confocal :
    ∃ F : TransverseMeasuredFoliations (Subtype.val : {z : ℂ // z ^ 2 ≠ 1} → ℂ), F.singular = ∅ ∧
      ∀ e ∈ F.charts, ∀ w ∈ e.source,
        ‖(w : ℂ) - 1‖ + ‖(w : ℂ) + 1‖ = 2 * Real.cosh (e w).im ∧
          ‖(w : ℂ) + 1‖ - ‖(w : ℂ) - 1‖ = 2 * Real.cos (e w).re :=
  ⟨Confocal.pair, rfl, fun e he w hw => he w hw ▸ Confocal.norm_cos_foci (e w)⟩

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The map that the stretch of square roots induces. -/
def rootStretchFun (w : ℂ) : ℂ := ⟨(15 * ‖w‖ + 17 * w.re) / 8, w.im⟩

/-- The inverse of that map. -/
def rootShrinkFun (w : ℂ) : ℂ := ⟨(-15 * ‖w‖ + 17 * w.re) / 8, w.im⟩

theorem norm_rootStretchFun (w : ℂ) : ‖rootStretchFun w‖ = (17 * ‖w‖ + 15 * w.re) / 8 := by
  have h : 0 ≤ (17 * ‖w‖ + 15 * w.re) / 8 := by
    linarith [abs_le.1 (Complex.abs_re_le_norm w), norm_nonneg w]
  rw [← sq_eq_sq₀ (norm_nonneg _) h, norm_sq_eq]
  simp only [rootStretchFun]
  linear_combination (-1 : ℝ) * norm_sq_eq w

theorem norm_rootShrinkFun (w : ℂ) : ‖rootShrinkFun w‖ = (17 * ‖w‖ - 15 * w.re) / 8 := by
  have h : 0 ≤ (17 * ‖w‖ - 15 * w.re) / 8 := by
    linarith [abs_le.1 (Complex.abs_re_le_norm w), norm_nonneg w]
  rw [← sq_eq_sq₀ (norm_nonneg _) h, norm_sq_eq]
  simp only [rootShrinkFun]
  linear_combination (-1 : ℝ) * norm_sq_eq w

/-- The homeomorphism of the plane whose square roots are stretched by `2`. -/
def rootStretch : ℂ ≃ₜ ℂ where
  toFun := rootStretchFun
  invFun := rootShrinkFun
  left_inv w := Complex.ext (by
    show (-15 * ‖rootStretchFun w‖ + 17 * (rootStretchFun w).re) / 8 = w.re
    rw [norm_rootStretchFun]
    simp [rootStretchFun]
    ring) rfl
  right_inv w := Complex.ext (by
    show (15 * ‖rootShrinkFun w‖ + 17 * (rootShrinkFun w).re) / 8 = w.re
    rw [norm_rootShrinkFun]
    simp [rootShrinkFun]
    ring) rfl
  continuous_toFun := by
    have : rootStretchFun = fun w : ℂ =>
      equivRealProdCLM.symm ((15 * ‖w‖ + 17 * w.re) / 8, w.im) := rfl
    rw [this]
    fun_prop
  continuous_invFun := by
    have : rootShrinkFun = fun w : ℂ =>
      equivRealProdCLM.symm ((-15 * ‖w‖ + 17 * w.re) / 8, w.im) := rfl
    rw [this]
    fun_prop

theorem rootStretch_eq_zero {w : ℂ} : rootStretch w = 0 ↔ w = 0 := by
  have h0 : rootStretch 0 = 0 := by
    apply Complex.ext <;> simp [rootStretch, rootStretchFun]
  exact ⟨fun h => rootStretch.injective (h.trans h0.symm), fun h => h ▸ h0⟩

/-- The local model of a pseudo-Anosov map at a puncture with one prong, where natural
coordinates change by signs: square roots of the coordinate are stretched. -/
theorem exists_isStretchedBy_one_prong :
    ∃ φ : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0},
      (∀ u : ℂ, ∀ hu : u ^ 2 ≠ 0, (φ ⟨u ^ 2, hu⟩ : ℂ) = stretch u ^ 2) ∧
      ∃ F : TransverseMeasuredFoliations (Subtype.val : {z : ℂ // z ≠ 0} → ℂ),
        F.IsStretchedBy φ 2 := by
  have hval : ∀ u : ℂ, rootStretch (u ^ 2) = stretch u ^ 2 := fun u => by
    apply Complex.ext
    · show (15 * ‖u ^ 2‖ + 17 * (u ^ 2).re) / 8 = _
      rw [norm_pow, norm_sq_eq]
      simp [sq, stretch]
      ring
    · show (u ^ 2).im = _
      simp [sq, stretch]
      ring
  let φ : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} :=
    rootStretch.subtype fun w => not_congr rootStretch_eq_zero.symm
  refine ⟨φ, fun u hu => hval u,
    powPair _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal ∅ finite_empty
      (fun x => iff_of_false (notMem_empty x) x.2)
      (fun q hq => by_contra fun h => hq ⟨⟨q, h⟩, rfl⟩) 1 le_rfl (by simp),
    image_empty _, fun e he e' he' x hx hx' => ?_⟩
  have hsq : ∀ w ∈ e.source, e w ^ 2 = (w : ℂ) := fun w hw => by
    simpa using (he w hw).2
  have hne : stretch (e x) ≠ 0 := fun h => x.2 (by
    have h0 : stretch (e x) = stretch 0 := h.trans (Complex.ext (by simp [stretch]) (by simp [stretch]))
    rw [← hsq x hx, stretch.injective h0]
    ring)
  obtain ⟨σ, hσ⟩ := eventually_eq_sign_mul (fun w => stretch (e w)) (fun w => e' (φ w))
    (stretch.continuous.continuousAt.comp (e.continuousAt hx))
    ((e'.continuousAt hx').comp φ.continuous.continuousAt) hne (by
      filter_upwards [e.open_source.mem_nhds hx,
        φ.continuous.continuousAt.eventually (e'.open_source.mem_nhds hx')] with w h h'
      have h'' := (he' _ h').2
      rw [pow_one] at h''
      rw [h'', ← hval, hsq w h]
      rfl)
  refine ⟨σ, σ, 0, 0, ?_⟩
  filter_upwards [hσ] with w hw
  rw [hw]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [stretch] <;> ring

end

end Surface.MeasuredFoliationSanity
