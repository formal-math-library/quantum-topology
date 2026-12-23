import Canon.Topology.Knot.Khovanov.BarNatan.DiscCobordism
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tests for tangle diagrams in the disc and their cobordisms

* The empty tangle and the round circle present diagrams; a vertical segment, a point and two
  circles over one another do not.
* Over every diagram stands the product cobordism.
* A circle is capped off by a smooth surface with one exceptional time, the moment at which the
  circle is a point, whereas the cone over it is no cobordism.
* Cobordisms are stacked: one played after the other is a cobordism.
-/

noncomputable section

open Set Metric
open scoped ContDiff

namespace BarNatan.DiscCobordismSanity

/-- The empty set presents the empty diagram. -/
theorem isDiscTangle_empty : IsDiscTangle ∅ (∅ : Set (ℂ × ℝ)) :=
  ⟨isCompact_empty, empty_subset _, by ext; simp, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim⟩

/-- The circle of radius `r` about the centre at height `h`. -/
def circleAt (r h : ℝ) : Set (ℂ × ℝ) := {x | ‖x.1‖ = r ∧ x.2 = h}

/-- A velocity along a circle is orthogonal to the radius. -/
theorem radial_deriv_eq_zero {r : ℝ} {T : Set (ℂ × ℝ)} (hT : ∀ x ∈ T, ‖x.1‖ = r) (hr : r < 1)
    {p : ℂ × ℝ} (hp : p ∈ T) {γ : ℝ → ℂ × ℝ} (hγ : IsArcChart T p γ) :
    p.1.re * (deriv γ 0).1.re + p.1.im * (deriv γ 0).1.im = 0 := by
  obtain ⟨hs, h0, -, -, ε, hε, -, V, hV, hpV, hTV⟩ := hγ
  have hd : HasDerivAt γ (deriv γ 0) 0 := ((hs.differentiable (by simp)) 0).hasDerivAt
  have hlt : ‖(γ 0).1‖ < 1 := by rw [h0, hT p hp]; exact hr
  have hev : ∀ᶠ u in nhds (0 : ℝ), ‖(γ u).1‖ = r := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hε,
      hs.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds (h0.symm ▸ hpV)),
      (hs.continuous.fst.norm.continuousAt).eventually_lt_const hlt] with u hu huV hu1
    exact hT _ ((hTV.symm.subset ⟨⟨mem_image_of_mem γ hu, huV⟩, hu1.le⟩).1)
  have h1 : HasDerivAt (fun u => (γ u).1.re) (deriv γ 0).1.re 0 :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : HasDerivAt (fun u => (γ u).1.im) (deriv γ 0).1.im 0 :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have h3 := (h1.fun_pow 2).fun_add (h2.fun_pow 2)
  have h4 : HasDerivAt (fun u => (γ u).1.re ^ 2 + (γ u).1.im ^ 2) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (r ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    rw [← hu, Complex.sq_norm, Complex.normSq_apply]
    ring
  have h5 := h3.unique h4
  rw [h0] at h5
  norm_num at h5
  linarith

/-- Every radius below `1` gives a diagram without crossings and without ends. -/
theorem isDiscTangle_circle {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    IsDiscTangle ∅ (circleAt r 0) := by
  refine ⟨?_, fun x hx => hx.1.le.trans h1.le, ?_, fun p hp => ?_, ?_, ?_⟩
  · have : circleAt r 0 = sphere (0 : ℂ) r ×ˢ {(0 : ℝ)} := by ext; simp [circleAt]
    rw [this]
    exact (isCompact_sphere _ _).prod isCompact_singleton
  · ext x
    simp only [circleAt, mem_ofPred_eq, empty_prod, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h, -⟩, h'⟩
    linarith
  · obtain ⟨hp1, hp2⟩ := hp
    have hp0 : p.1 ≠ 0 := fun h => by simp [h] at hp1; linarith
    have hc : ContDiff ℝ ∞ fun u : ℝ => Complex.exp (u * Complex.I) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    have hd : HasDerivAt (fun u : ℝ => ((p.1 * Complex.exp (u * Complex.I), (0 : ℝ)) : ℂ × ℝ))
        (p.1 * Complex.I, 0) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul p.1
      simpa using this.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    refine ⟨fun u : ℝ => ((p.1 * Complex.exp (u * Complex.I), (0 : ℝ)) : ℂ × ℝ),
      (contDiff_const.mul hc).prodMk contDiff_const, ?_, ?_, fun h => ?_, 1, one_pos,
      ?_, {x | 0 < (x.1 / p.1).re ∧ |(x.1 / p.1).arg| < 1}, ?_, ?_, ?_⟩
    · ext <;> simp [hp2]
    · rw [hd.deriv]
      exact mul_ne_zero hp0 Complex.I_ne_zero
    · linarith
    · intro u hu v hv huv
      have h := mul_left_cancel₀ hp0 (congrArg Prod.fst huv)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hu hv
      have hπ := Real.pi_gt_three
      have h' := congrArg Complex.arg h
      rw [Complex.arg_exp, Complex.arg_exp, (toIocMod_eq_self _).2, (toIocMod_eq_self _).2] at h'
      · simpa using h'
      all_goals constructor <;> simp <;> linarith
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      have hx0 : ContinuousAt (fun y : ℂ × ℝ => y.1 / p.1) x := by fun_prop
      exact Filter.inter_mem ((Complex.continuous_re.continuousAt.comp hx0).eventually_const_lt hx.1)
        (((ContinuousAt.comp (g := Complex.arg) (f := fun y : ℂ × ℝ => y.1 / p.1)
          (Complex.continuousAt_arg (.inl hx.1)) hx0)).abs.eventually_lt_const hx.2)
    · simp [hp0]
    · ext ⟨z, h⟩
      constructor
      · rintro ⟨⟨hz, hh⟩, hV⟩
        refine ⟨⟨⟨(z / p.1).arg, by simpa using hV.2.le, ?_⟩, hV⟩, hz.le.trans h1.le⟩
        have := Complex.norm_mul_exp_arg_mul_I (z / p.1)
        rw [norm_div, show ‖z‖ = r from hz, hp1, div_self h0.ne', Complex.ofReal_one, one_mul] at this
        exact Prod.ext (show p.1 * Complex.exp _ = z by rw [this, mul_div_cancel₀ _ hp0]) hh.symm
      · rintro ⟨⟨⟨u, -, hu⟩, hV⟩, -⟩
        refine ⟨?_, hV⟩
        rw [← hu]
        exact ⟨by simp [Complex.norm_exp_ofReal_mul_I, hp1], rfl⟩
  · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ _ _ hpq _
    exact .inl (Prod.ext hpq (hp.trans hq.symm))
  · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ hpq hne
    exact (hne (Prod.ext hpq (hp.trans hq.symm))).elim

/-- Two circles one above the other give no diagram: their branches are tangent. -/
theorem not_isDiscTangle_stacked {B : Set ℂ} :
    ¬ IsDiscTangle B (circleAt (1 / 2) 0 ∪ circleAt (1 / 2) 1) := by
  rintro ⟨-, -, -, hs, -, ht⟩
  have hT : ∀ x ∈ circleAt (1 / 2) 0 ∪ circleAt (1 / 2) 1, ‖x.1‖ = 1 / 2 := fun x hx =>
    hx.elim And.left And.left
  have hp : (((1 / 2 : ℝ) : ℂ), (0 : ℝ)) ∈ circleAt (1 / 2) 0 ∪ circleAt (1 / 2) 1 :=
    .inl ⟨by simp, rfl⟩
  have hq : (((1 / 2 : ℝ) : ℂ), (1 : ℝ)) ∈ circleAt (1 / 2) 0 ∪ circleAt (1 / 2) 1 :=
    .inr ⟨by simp, rfl⟩
  obtain ⟨γ, hγ⟩ := hs _ hp
  obtain ⟨δ, hδ⟩ := hs _ hq
  have a := radial_deriv_eq_zero hT (by norm_num) hp hγ
  have b := radial_deriv_eq_zero hT (by norm_num) hq hδ
  norm_num at a b
  refine ht _ hp _ hq rfl (by simp) γ δ hγ hδ ?_
  simp [a, b]

/-- A vertical segment gives no diagram: more than two of its points lie over the centre. -/
theorem not_isDiscTangle_vertical {B : Set ℂ} :
    ¬ IsDiscTangle B {x : ℂ × ℝ | x.1 = 0 ∧ |x.2| ≤ 1} := by
  rintro ⟨-, -, -, -, h, -⟩
  have := h (0, -1) ⟨rfl, by norm_num⟩ (0, 0) ⟨rfl, by norm_num⟩ (0, 1) ⟨rfl, by norm_num⟩ rfl rfl
  norm_num [Prod.ext_iff] at this

/-- The product surface over a diagram is a cobordism from it to itself. -/
def cylinder {B : Set ℂ} {T : Set (ℂ × ℝ)} (hT : IsDiscTangle B T) :
    TangleCobordism B ⟨T, hT⟩ ⟨T, hT⟩ where
  carrier := T ×ˢ Icc 0 1
  isCompact := hT.1.prod isCompact_Icc
  side := by
    ext ⟨⟨z, h⟩, t⟩
    constructor
    · rintro ⟨⟨hp, ht⟩, hn⟩
      obtain ⟨hB, h0⟩ := hT.2.2.1.subset ⟨hp, hn⟩
      exact ⟨hB, h0, ht⟩
    · rintro ⟨hB, h0, ht⟩
      obtain ⟨hp, hn⟩ := hT.2.2.1.symm.subset (show (z, h) ∈ B ×ˢ {0} from ⟨hB, h0⟩)
      exact ⟨⟨hp, ht⟩, hn⟩
  collar := ⟨1 / 2, by norm_num, fun t => ⟨fun ht => by
      ext x; simp only [mem_ofPred_eq, mem_prod]
      exact ⟨And.left, fun h => ⟨h, ht.1, by linarith [ht.2]⟩⟩, fun ht => by
      ext x; simp only [mem_ofPred_eq, mem_prod]
      exact ⟨And.left, fun h => ⟨h, by linarith [ht.1], ht.2⟩⟩⟩⟩
  generic := by
    refine finite_empty.subset fun t ht => ht.2 ?_
    have : {x | (x, t) ∈ T ×ˢ Icc (0 : ℝ) 1} = T := by
      ext x; simp only [mem_ofPred_eq, mem_prod]; exact ⟨And.left, fun h => ⟨h, ht.1⟩⟩
    rwa [this]
  smooth := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨γ, hs, h0, hne, hrim, ε, hε, hinj, V, hV, hxV, hTV⟩ := hT.2.2.2.1 x hx
    let f : ℝ × ℝ → (ℂ × ℝ) × ℝ := fun u => (γ u.1, t + u.2)
    have hd : HasFDerivAt f (((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ 0)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
      (HasFDerivAt.comp (0 : ℝ × ℝ) ((hs.differentiable (by simp)) 0).hasDerivAt.hasFDerivAt
        hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_add t)
    refine ⟨f, (hs.comp contDiff_fst).prodMk (contDiff_const.add contDiff_snd), by simp [f, h0],
      ?_, fun h => ⟨(1, 0), by rw [hd.fderiv]; simpa using hrim h⟩, ε, hε, ?_,
      V ×ˢ ball t ε, hV.prod isOpen_ball, ⟨hxV, mem_ball_self hε⟩, ?_⟩
    · rw [hd.fderiv, injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hab
      have ha' : a • (deriv γ 0).1 = 0 := congrArg Prod.fst ha
      exact Prod.ext ((smul_eq_zero.1 ha').resolve_right hne) hb
    · rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      rw [mem_closedBall_zero_iff] at ha ha'
      have e := Prod.ext_iff.1 h
      refine Prod.ext (hinj ?_ ?_ e.1) (add_left_cancel e.2) <;> rw [mem_closedBall_zero_iff]
      exacts [(norm_fst_le _).trans ha, (norm_fst_le _).trans ha']
    · ext ⟨y, s⟩
      constructor
      · rintro ⟨⟨hy, hs'⟩, hyV, hst⟩
        obtain ⟨⟨⟨u, hu, rfl⟩, -⟩, -⟩ := hTV.subset ⟨hy, hyV⟩
        refine ⟨⟨⟨(u, s - t), ?_, by simp [f]⟩, hyV, hst⟩, hT.2.1 hy, hs'⟩
        rw [mem_closedBall_zero_iff] at hu ⊢
        exact max_le hu (by simpa [Real.dist_eq] using (mem_ball.1 hst).le)
      · rintro ⟨⟨⟨⟨u, v⟩, huv, he⟩, hyV, hst⟩, hy, hs'⟩
        rw [mem_closedBall_zero_iff] at huv
        refine ⟨⟨(hTV.symm.subset ⟨⟨⟨u, ?_, congrArg Prod.fst he⟩, hyV⟩, hy⟩).1, hs'⟩, hyV, hst⟩
        exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans huv)

/-- The profile of the cap: `0` up to time `1/4`, then increasing, and `t - 1/4` from `3/8` on. -/
def capProfile (t : ℝ) : ℝ := (t - 1 / 4) * Real.smoothTransition (8 * (t - 1 / 4))

theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  (contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem capProfile_of_le {t : ℝ} (h : t ≤ 1 / 4) : capProfile t = 0 := by
  rw [capProfile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem capProfile_of_ge {t : ℝ} (h : 3 / 8 ≤ t) : capProfile t = t - 1 / 4 := by
  rw [capProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem capProfile_lt {t : ℝ} (h : t < 1 / 2) : capProfile t < 1 / 4 := by
  rcases le_total t (1 / 4) with h4 | h4
  · rw [capProfile_of_le h4]; norm_num
  · have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (8 * (t - 1 / 4)))
      (sub_nonneg.2 h4)
    unfold capProfile
    linarith

/-- The cap: at time `t` the circle of squared radius `1/4` less the profile. -/
def capSurface : Set ((ℂ × ℝ) × ℝ) :=
  {p | p.1.2 = 0 ∧ p.2 ∈ Icc 0 1 ∧ ‖p.1.1‖ ^ 2 + capProfile p.2 = 1 / 4}

theorem norm_le_half {p : (ℂ × ℝ) × ℝ} (hp : p ∈ capSurface) : ‖p.1.1‖ ≤ 1 / 2 := by
  obtain ⟨-, ht, h⟩ := hp
  have : 0 ≤ capProfile p.2 := by
    rcases le_total p.2 (1 / 4) with h4 | h4
    · rw [capProfile_of_le h4]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  nlinarith [norm_nonneg p.1.1]

theorem capLevel_of_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t < 1 / 2) :
    {x | (x, t) ∈ capSurface} = circleAt (Real.sqrt (1 / 4 - capProfile t)) 0 := by
  ext ⟨z, s⟩
  simp only [capSurface, circleAt, mem_ofPred_eq, ht, true_and]
  have := capProfile_lt h
  rw [eq_comm (a := ‖z‖), Real.sqrt_eq_iff_eq_sq (by linarith) (norm_nonneg _)]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by linarith, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, by linarith⟩

theorem capLevel_of_gt {t : ℝ} (h : 1 / 2 < t) : {x | (x, t) ∈ capSurface} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have := hx.2.2
  rw [capProfile_of_ge (by linarith)] at this
  nlinarith [sq_nonneg ‖x.1‖]

/-- At the last moment the circle is a point, and a point is no diagram. -/
theorem not_isDiscTangle_capLevel_half :
    ¬ IsDiscTangle ∅ {x | (x, (1 / 2 : ℝ)) ∈ capSurface} := by
  have hlev : {x | (x, (1 / 2 : ℝ)) ∈ capSurface} = {((0 : ℂ), (0 : ℝ))} := by
    ext ⟨z, s⟩
    simp only [capSurface, mem_ofPred_eq, mem_singleton_iff, Prod.ext_iff, mem_Icc]
    rw [capProfile_of_ge (by norm_num)]
    constructor
    · rintro ⟨a, -, b⟩; exact ⟨norm_eq_zero.1 (by nlinarith [norm_nonneg z]), a⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  rw [hlev]
  rintro ⟨-, -, -, hs, -, -⟩
  obtain ⟨γ, hγ, h0, hne, -, ε, hε, -, V, hV, hpV, hTV⟩ := hs _ rfl
  have hev : γ =ᶠ[nhds 0] fun _ => ((0 : ℂ), (0 : ℝ)) := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hε,
      hγ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds (h0.symm ▸ hpV)),
      (hγ.continuous.fst.norm.continuousAt (x := (0 : ℝ))).eventually_lt_const
        (show ‖(γ 0).1‖ < 1 by simp [h0])] with u hu huV hu1
    exact (hTV.symm.subset ⟨⟨mem_image_of_mem γ hu, huV⟩, hu1.le⟩).1
  rw [hev.deriv_eq, deriv_const] at hne
  exact hne rfl

/-- The object given by the circle of radius `1 / 2`. -/
def unknotDiagram : DiscTangle ∅ :=
  ⟨circleAt (1 / 2) 0, isDiscTangle_circle (by norm_num) (by norm_num)⟩

/-- The object given by the empty diagram. -/
def emptyDiagram : DiscTangle ∅ := ⟨∅, isDiscTangle_empty⟩

/-- A circle is capped off by a smooth generic surface. -/
def cap : TangleCobordism ∅ unknotDiagram emptyDiagram where
  carrier := capSurface
  isCompact := by
    refine IsCompact.of_isClosed_subset (((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_Icc.preimage continuous_snd).inter (isClosed_eq
          ((continuous_fst.fst.norm.pow 2).add (contDiff_capProfile.continuous.comp continuous_snd))
          continuous_const))
    · exact fun p hp => ⟨⟨mem_closedBall_zero_iff.2 ((norm_le_half hp).trans (by norm_num)),
        hp.1⟩, hp.2.1⟩
  side := by
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, false_and, iff_false]
    rintro ⟨hp, h⟩
    have := norm_le_half hp
    linarith
  collar := by
    refine ⟨1 / 4, by norm_num, fun t => ⟨fun ht => ?_, fun ht => capLevel_of_gt ?_⟩⟩
    · rw [capLevel_of_lt ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]), capProfile_of_le ht.2,
        sub_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rfl
    · linarith [ht.1]
  generic := by
    refine (finite_singleton (1 / 2 : ℝ)).subset fun t ht => ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine ht.2 ?_
      rw [capLevel_of_lt ht.1 h]
      have h' := capProfile_lt h
      refine isDiscTangle_circle (Real.sqrt_pos.2 (by linarith)) ?_
      have h'' : 0 ≤ capProfile t := by
        rcases le_total t (1 / 4) with h4 | h4
        · rw [capProfile_of_le h4]
        · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
      exact (Real.sqrt_lt' one_pos).2 (by linarith)
    · exact ht.2 (by rw [capLevel_of_gt h]; exact isDiscTangle_empty)
  smooth := by
    rintro ⟨⟨z₀, h₀⟩, t₀⟩ hp
    obtain ⟨hh, ht, he⟩ := hp
    obtain rfl : h₀ = 0 := hh
    simp only at ht he
    rcases eq_or_ne z₀ 0 with rfl | hz
    · have ht₀ : t₀ = 1 / 2 := by
        rw [norm_zero] at he
        rcases lt_or_ge t₀ (1 / 2) with h | h
        · linarith [capProfile_lt h]
        · rw [capProfile_of_ge (by linarith)] at he; linarith
      subst ht₀
      let f : ℝ × ℝ → (ℂ × ℝ) × ℝ := fun u =>
        ((((u.1 : ℂ) + (u.2 : ℂ) * Complex.I), 0), 1 / 2 - (u.1 ^ 2 + u.2 ^ 2))
      have hd : HasFDerivAt f (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).prod 0).prod
          (0 : ℝ × ℝ →L[ℝ] ℝ)) 0 := by
        refine ((Complex.equivRealProdCLM.symm.hasFDerivAt (x := (0 : ℝ × ℝ))).congr_of_eventuallyEq
          (.of_forall fun u => ?_)).prodMk (hasFDerivAt_const _ _) |>.prodMk ?_
        · simp [Complex.equivRealProdCLM_symm_apply]
        · have h1 : HasFDerivAt (fun u : ℝ × ℝ => u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
              (0 : ℝ × ℝ) := hasFDerivAt_fst
          have h2 : HasFDerivAt (fun u : ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
              (0 : ℝ × ℝ) := hasFDerivAt_snd
          have h := (h1.pow 2).add (h2.pow 2)
          exact (h.const_sub (1 / 2)).congr_fderiv (by ext <;> simp)
      refine ⟨f, ?_, by ext <;> simp [f], ?_, fun h => by simp at h, 1, one_pos, ?_,
        {x | |x.1.1.re| < 1 ∧ |x.1.1.im| < 1 ∧ 3 / 8 < x.2}, ?_,
        by norm_num, ?_⟩
      · exact ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).prodMk
          contDiff_const).prodMk
          (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
      · rw [hd.fderiv]
        exact fun a b h => Complex.equivRealProdCLM.symm.injective (congrArg (·.1.1) h)
      · intro a _ b _ h
        exact Prod.ext (by simpa [f] using congrArg (·.1.1.re) h)
          (by simpa [f] using congrArg (·.1.1.im) h)
      · exact (isOpen_lt (f := fun x : (ℂ × ℝ) × ℝ => |x.1.1.re|) (by fun_prop) continuous_const).inter
          ((isOpen_lt (f := fun x : (ℂ × ℝ) × ℝ => |x.1.1.im|) (by fun_prop) continuous_const).inter
            (isOpen_lt continuous_const continuous_snd))
      · ext ⟨⟨z, h⟩, t⟩
        constructor
        · rintro ⟨hx, hV⟩
          obtain ⟨hh, ht', he'⟩ := hx
          refine ⟨⟨⟨(z.re, z.im), ?_, ?_⟩, hV⟩,
            (norm_le_half (p := ((z, h), t)) ⟨hh, ht', he'⟩).trans (by norm_num), ht'⟩
          · rw [mem_closedBall_zero_iff]
            exact max_le hV.1.le hV.2.1.le
          · simp only at hh he'
            rw [capProfile_of_ge hV.2.2.le, Complex.sq_norm, Complex.normSq_apply] at he'
            refine Prod.ext (Prod.ext (Complex.re_add_im z) hh.symm) ?_
            simp only [f]
            linarith
        · rintro ⟨⟨⟨⟨a, b⟩, -, hu⟩, hV⟩, -, ht'⟩
          refine ⟨⟨?_, ht', ?_⟩, hV⟩
          · exact (congrArg (·.1.2) hu).symm
          · have h1 : (a : ℂ) + b * Complex.I = z := congrArg (·.1.1) hu
            have h2 : 1 / 2 - (a ^ 2 + b ^ 2) = t := congrArg Prod.snd hu
            show ‖z‖ ^ 2 + capProfile t = 1 / 4
            rw [capProfile_of_ge hV.2.2.le, ← h1, ← h2, Complex.sq_norm, Complex.normSq_add_mul_I]
            ring
    · have hn : 0 < ‖z₀‖ := norm_pos_iff.2 hz
      have hlt : t₀ < 1 / 2 := by
        by_contra h
        rw [capProfile_of_ge (by linarith)] at he
        nlinarith
      set δ : ℝ := (1 / 2 - t₀) / 2 with hδ
      have hδ0 : 0 < δ := by linarith
      let τ : ℝ → ℝ := fun s => t₀ + δ * Real.sin s
      have hτ : ∀ s, τ s < 1 / 2 := fun s => by
        have := mul_le_mul_of_nonneg_left (Real.sin_le_one s) hδ0.le
        simp only [τ]; linarith
      let ρ : ℝ → ℝ := fun s => Real.sqrt (1 / 4 - capProfile (τ s))
      have hpos : ∀ s, 0 < 1 / 4 - capProfile (τ s) := fun s => by linarith [capProfile_lt (hτ s)]
      have hτc : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
      have hρc : ContDiff ℝ ∞ ρ :=
        (contDiff_const.sub (contDiff_capProfile.comp hτc)).sqrt fun s => (hpos s).ne'
      have hρ0 : ρ 0 = ‖z₀‖ := by
        simp only [ρ, τ, Real.sin_zero, mul_zero, add_zero]
        rw [show 1 / 4 - capProfile t₀ = ‖z₀‖ ^ 2 by linarith, Real.sqrt_sq hn.le]
      let c : ℂ := z₀ / (‖z₀‖ : ℂ)
      have hc : ‖c‖ = 1 := by simp [c, hn.ne']
      have hcz : (‖z₀‖ : ℂ) * c = z₀ := by
        simp [c, hn.ne', mul_div_cancel₀]
      let f : ℝ × ℝ → (ℂ × ℝ) × ℝ := fun u =>
        (((ρ u.2 : ℂ) * (c * Complex.exp (u.1 * Complex.I)), 0), τ u.2)
      have hec : ContDiff ℝ ∞ fun u : ℝ => c * Complex.exp (u * Complex.I) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
      have hfc : ContDiff ℝ ∞ f :=
        (((Complex.ofRealCLM.contDiff.comp (hρc.comp contDiff_snd)).mul
          (hec.comp contDiff_fst)).prodMk contDiff_const).prodMk (hτc.comp contDiff_snd)
      have hd : HasFDerivAt f (fderiv ℝ f 0) 0 := ((hfc.differentiable (by simp)) 0).hasFDerivAt
      have hτd : HasDerivAt τ δ 0 := by
        simpa [τ] using ((Real.hasDerivAt_sin 0).const_mul δ).const_add t₀
      have ha : fderiv ℝ f 0 (1, 0) = ((z₀ * Complex.I, 0), 0) := by
        have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) rfl
        have hexp := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp.const_mul c |>.const_mul (ρ 0 : ℂ)
        have h2 := (hexp.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) (τ 0))
        refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => by simp [f]))).trans ?_
        simp [hρ0, ← mul_assoc, hcz]
      have hb : (fderiv ℝ f 0 (0, 1)).2 = δ := by
        have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))) rfl
        have h2 := (ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
        exact h2.unique hτd
      have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos
        (by linarith [Real.pi_gt_three])
      refine ⟨f, hfc, ?_, ?_, fun h => ?_, 1, one_pos, ?_,
        {x | 0 < (x.1.1 / c).re ∧ |(x.1.1 / c).arg| < 1 ∧ |x.2 - t₀| < δ * Real.sin 1}, ?_, ?_, ?_⟩
      · refine Prod.ext (Prod.ext ?_ rfl) ?_
        · simp [f, hρ0, hcz]
        · simp [f, τ]
      · rw [injective_iff_map_eq_zero]
        rintro ⟨a, b⟩ hab
        have hsplit : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
        rw [hsplit, map_add, map_smul, map_smul, ha] at hab
        have h2 := congrArg Prod.snd hab
        simp only [Prod.snd_add, Prod.smul_snd, hb, smul_eq_mul, Prod.snd_zero, mul_zero,
          zero_add, mul_eq_zero, hδ0.ne', or_false] at h2
        subst h2
        have h1 := congrArg (·.1.1) hab
        simp only [zero_smul, add_zero, Prod.smul_fst, Prod.fst_zero, smul_eq_zero, mul_eq_zero,
          hz, Complex.I_ne_zero, or_false] at h1
        exact Prod.ext h1 rfl
      · have := norm_le_half (p := ((z₀, 0), t₀)) ⟨rfl, ht, he⟩
        simp only at this h
        linarith
      · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
        rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_le, abs_le] at hab hab'
        have hπ := Real.pi_gt_three
        have hbb : b = b' := by
          refine Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
          simpa [f, τ, hδ0.ne'] using congrArg Prod.snd h
        subst hbb
        have hρb : (ρ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hpos b)).ne'
        have hc0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc]; norm_num)
        have h' := congrArg Complex.arg
          (mul_left_cancel₀ hc0 (mul_left_cancel₀ hρb (congrArg (·.1.1) h)))
        rw [Complex.arg_exp, Complex.arg_exp, (toIocMod_eq_self _).2, (toIocMod_eq_self _).2] at h'
        · exact Prod.ext (by simpa using h') rfl
        all_goals constructor <;> simp <;> linarith
      · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
        have hx0 : ContinuousAt (fun y : (ℂ × ℝ) × ℝ => y.1.1 / c) x := by fun_prop
        exact Filter.inter_mem
          ((Complex.continuous_re.continuousAt.comp hx0).eventually_const_lt hx.1)
          (Filter.inter_mem
            (((ContinuousAt.comp (g := Complex.arg) (f := fun y : (ℂ × ℝ) × ℝ => y.1.1 / c)
              (Complex.continuousAt_arg (.inl hx.1)) hx0)).abs.eventually_lt_const hx.2.1)
            ((continuous_snd.sub continuous_const).abs.continuousAt.eventually_lt_const hx.2.2))
      · have hzc : z₀ / c = (‖z₀‖ : ℂ) := by
          rw [div_eq_iff (norm_pos_iff.1 (by rw [hc]; norm_num))]
          exact hcz.symm
        simp [hzc, hn, hδ0, hsin, Complex.arg_ofReal_of_nonneg hn.le]
      · ext ⟨⟨z, h⟩, t⟩
        constructor
        · rintro ⟨hx, hV⟩
          have hle := norm_le_half hx
          obtain ⟨hh, ht', he'⟩ := hx
          simp only at hh he'
          have hq : |(t - t₀) / δ| ≤ Real.sin 1 := by
            rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
            linarith [hV.2.2]
          have hq' := abs_le.1 (hq.trans (Real.sin_le_one 1))
          have hτs : τ (Real.arcsin ((t - t₀) / δ)) = t := by
            simp only [τ, Real.sin_arcsin hq'.1 hq'.2]
            field_simp
            ring
          refine ⟨⟨⟨((z / c).arg, Real.arcsin ((t - t₀) / δ)), ?_, ?_⟩, hV⟩,
            hle.trans (by norm_num), ht'⟩
          · rw [mem_closedBall_zero_iff]
            refine max_le hV.2.1.le ?_
            show |Real.arcsin _| ≤ 1
            rw [abs_le] at hq ⊢
            have hπ := Real.pi_gt_three
            have e1 := Real.arcsin_sin (x := 1) (by linarith) (by linarith)
            constructor
            · have := Real.monotone_arcsin hq.1
              rw [Real.arcsin_neg, e1] at this; exact this
            · exact (Real.monotone_arcsin hq.2).trans_eq e1
          · refine Prod.ext (Prod.ext ?_ hh.symm) hτs
            have hρ : ρ (Real.arcsin ((t - t₀) / δ)) = ‖z / c‖ := by
              simp only [ρ, hτs]
              rw [show 1 / 4 - capProfile t = ‖z‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _),
                norm_div, hc, div_one]
            show (ρ _ : ℂ) * (c * Complex.exp _) = z
            rw [hρ, mul_left_comm, Complex.norm_mul_exp_arg_mul_I,
              mul_div_cancel₀ _ (norm_pos_iff.1 (by rw [hc]; norm_num))]
        · rintro ⟨⟨⟨⟨a, b⟩, -, hu⟩, hV⟩, -, ht'⟩
          refine ⟨⟨(congrArg (·.1.2) hu).symm, ht', ?_⟩, hV⟩
          have h1 : (ρ b : ℂ) * (c * Complex.exp (a * Complex.I)) = z := congrArg (·.1.1) hu
          have h2 : τ b = t := congrArg Prod.snd hu
          show ‖z‖ ^ 2 + capProfile t = 1 / 4
          rw [← h1, ← h2, norm_mul, norm_mul, hc, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul, mul_one, Real.sq_sqrt (hpos b).le]
          ring

/-- Between the circle and the empty diagram there is a cobordism, and from the circle to itself. -/
theorem nonempty_tangleCobordism :
    Nonempty (TangleCobordism ∅ unknotDiagram emptyDiagram) ∧
      Nonempty (TangleCobordism ∅ unknotDiagram unknotDiagram) :=
  ⟨⟨cap⟩, ⟨cylinder unknotDiagram.2⟩⟩

/-- The cap has a time at which its level is no diagram, so it is no movie of diagrams at every
time. -/
theorem cap_exceptional :
    {t ∈ Icc (0 : ℝ) 1 | ¬ IsDiscTangle ∅ {x | (x, t) ∈ cap.carrier}}.Nonempty :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, show ¬ IsDiscTangle ∅ {x | (x, (1 / 2 : ℝ)) ∈ capSurface} from
    not_isDiscTangle_capLevel_half⟩

/-- A horizontal disc in the middle level is a smooth surface at its centre. -/
theorem exists_isSheetChart_flat :
    ∃ f, IsSheetChart {p : (ℂ × ℝ) × ℝ | p.1.2 = 0 ∧ p.2 = 1 / 2 ∧ ‖p.1.1‖ ≤ 1}
      ((0, 0), 1 / 2) f := by
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hd : HasFDerivAt (fun u => (((L u, 0), 1 / 2) : (ℂ × ℝ) × ℝ)) ((L.prod 0).prod 0) 0 :=
    (L.hasFDerivAt.prodMk (hasFDerivAt_const _ _)).prodMk (hasFDerivAt_const _ _)
  refine ⟨fun u => ((L u, 0), 1 / 2), (L.contDiff.prodMk contDiff_const).prodMk contDiff_const,
    by simp, ?_, fun h => by simp at h, 1, one_pos, ?_,
    {x | |x.1.1.re| < 1 ∧ |x.1.1.im| < 1}, ?_, by simp, ?_⟩
  · rw [hd.fderiv]
    exact fun a b h => Complex.equivRealProdCLM.symm.injective (congrArg (·.1.1) h)
  · exact fun a _ b _ h => Complex.equivRealProdCLM.symm.injective (congrArg (·.1.1) h)
  · exact (isOpen_lt (f := fun x : (ℂ × ℝ) × ℝ => |x.1.1.re|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun x : (ℂ × ℝ) × ℝ => |x.1.1.im|) (by fun_prop) continuous_const)
  · ext ⟨⟨z, h⟩, t⟩
    constructor
    · rintro ⟨⟨hh, ht, hz⟩, hV⟩
      refine ⟨⟨⟨(z.re, z.im), mem_closedBall_zero_iff.2 (max_le hV.1.le hV.2.le), ?_⟩, hV⟩,
        hz, ?_⟩
      · exact Prod.ext (Prod.ext (Complex.equivRealProdCLM.symm_apply_apply z) hh.symm) ht.symm
      · simp only at ht
        subst ht
        exact ⟨by norm_num, by norm_num⟩
    · rintro ⟨⟨⟨u, -, hu⟩, hV⟩, hz, -⟩
      exact ⟨⟨(congrArg (·.1.2) hu).symm, (congrArg Prod.snd hu).symm, hz⟩, hV⟩

/-- A cobordism lies over the disc and between the bottom and the top. -/
theorem carrier_subset {B : Set ℂ} {T₀ T₁ : DiscTangle B} (C : TangleCobordism B T₀ T₁) :
    C.carrier ⊆ {p | ‖p.1.1‖ ≤ 1 ∧ p.2 ∈ Icc 0 1} := by
  intro p hp
  obtain ⟨f, -, -, -, -, ε, -, -, V, -, hpV, h⟩ := C.smooth p hp
  exact (h.subset ⟨hp, hpV⟩).2

/-- A cobordism stays within bounded height, as in `D × (-ε, ε) × [0, 1]`. -/
theorem height_bounded :
    ∀ C : TangleCobordism ∅ emptyDiagram emptyDiagram, ∃ M, ∀ p ∈ C.carrier, |p.1.2| ≤ M := by
  intro C
  obtain ⟨M, hM⟩ := C.isCompact.bddAbove_image
    (f := fun p : (ℂ × ℝ) × ℝ => |p.1.2|) (by fun_prop)
  exact ⟨M, fun p hp => hM (mem_image_of_mem _ hp)⟩

/-- The cone over the circle with vertex at time `3/4`, a product up to time `1/4`. -/
def cone : Set ((ℂ × ℝ) × ℝ) :=
  {p | p.1.2 = 0 ∧ p.2 ∈ Icc 0 (3 / 4) ∧ ‖p.1.1‖ = min (1 / 2) (3 / 4 - p.2)}

/-- A cone over the circle is no cobordism from it to the empty diagram, though a topological
disc: it is not smooth at its vertex. So a knot does not bound by coning. -/
theorem cone_ne_carrier (C : TangleCobordism ∅ unknotDiagram emptyDiagram) : C.carrier ≠ cone := by
  intro hC
  have hp : (((0 : ℂ), (0 : ℝ)), (3 / 4 : ℝ)) ∈ C.carrier := by rw [hC]; norm_num [cone]
  obtain ⟨f, hf, h0, hinj, -, ε, hε, -, V, hV, hpV, hSV⟩ := C.smooth _ hp
  have hc := hf.continuous
  have hev : ∀ᶠ u in nhds (0 : ℝ × ℝ), f u ∈ cone ∧ 1 / 4 < (f u).2 := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ × ℝ) hε,
      hc.continuousAt.preimage_mem_nhds (hV.mem_nhds (h0.symm ▸ hpV)),
      (hc.fst.fst.norm.continuousAt (x := (0 : ℝ × ℝ))).eventually_lt_const
        (show ‖(f 0).1.1‖ < 1 by simp [h0]),
      (hc.snd.continuousAt (x := (0 : ℝ × ℝ))).eventually_lt_const
        (show (f 0).2 < 1 by norm_num [h0]),
      (hc.snd.continuousAt (x := (0 : ℝ × ℝ))).eventually_const_lt
        (show 1 / 4 < (f 0).2 by norm_num [h0])] with u hu huV h1 h2 h3
    exact ⟨hC ▸ (hSV.symm.subset ⟨⟨mem_image_of_mem f hu, huV⟩, h1.le, by linarith, h2.le⟩).1,
      h3⟩
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 := ((hf.differentiable (by simp)) 0).hasFDerivAt
  set D := fderiv ℝ f 0
  have hnorm : ∀ᶠ u in nhds (0 : ℝ × ℝ), (f u).1.2 = 0 ∧ ‖(f u).1.1‖ = 3 / 4 - (f u).2 := by
    filter_upwards [hev] with u hu
    obtain ⟨⟨ha, -, hb⟩, h3⟩ := hu
    exact ⟨ha, hb.trans (min_eq_right (by linarith))⟩
  have htime : HasFDerivAt (fun u => (f u).2)
      ((ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℝ).comp D) 0 := hd.snd
  have hmax : IsLocalMax (fun u => (f u).2) 0 := by
    filter_upwards [hev] with u hu
    exact hu.1.2.1.2.trans_eq (by norm_num [h0])
  have htime0 := hmax.hasFDerivAt_eq_zero htime
  rw [htime0, hasFDerivAt_iff_isLittleO] at htime
  have hz : HasFDerivAt (fun u => (f u).1.1) (0 : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_norm_left.1
      ((Asymptotics.isLittleO_norm_left.2 htime).congr' ?_ .rfl)
    filter_upwards [hnorm] with u hu
    have h34 : (f u).2 ≤ 3 / 4 := by linarith [norm_nonneg (f u).1.1]
    simp only [h0, zero_apply, sub_zero, hu.2]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hh : HasFDerivAt (fun u => (f u).1.2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    refine (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnorm] with u hu
    exact hu.1
  have h10 : D (1, 0) = 0 := by
    have e1 := hd.fst.fst.unique hz
    have e2 := hd.fst.snd.unique hh
    exact Prod.ext (Prod.ext (DFunLike.congr_fun e1 (1, 0)) (DFunLike.congr_fun e2 (1, 0)))
      (DFunLike.congr_fun htime0 (1, 0))
  have := hinj (h10.trans (map_zero D).symm)
  simp at this

/-- A surface that is played at double speed, from the time `b / 2` on, stays smooth. -/
theorem exists_isSheetChart_rescale {S S' W : Set ((ℂ × ℝ) × ℝ)} {p : (ℂ × ℝ) × ℝ} {b : ℝ}
    (h : ∃ f, IsSheetChart S (p.1, 2 * p.2 - b) f) (hW : IsOpen W) (hp : p ∈ W)
    (hS : ∀ x ∈ W, x ∈ S' ↔ (x.1, 2 * x.2 - b) ∈ S)
    (hI : ∀ x ∈ W, 2 * x.2 - b ∈ Icc (0 : ℝ) 1 ↔ x.2 ∈ Icc (0 : ℝ) 1) :
    ∃ f, IsSheetChart S' p f := by
  obtain ⟨f, hf, h0, hinj, hrim, ε, hε, hfinj, V, hV, hpV, hSV⟩ := h
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 := ((hf.differentiable (by simp)) 0).hasFDerivAt
  have hg : HasFDerivAt (fun u => ((f u).1, ((f u).2 + b) / 2))
      (((ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ).comp (fderiv ℝ f 0)).prod
        ((2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℝ).comp (fderiv ℝ f 0))) 0 := by
    refine hd.fst.prodMk ?_
    exact ((hd.snd.add_const b).const_smul (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun u => by simp [div_eq_inv_mul])
  refine ⟨fun u => ((f u).1, ((f u).2 + b) / 2),
    hf.fst.prodMk ((hf.snd.add contDiff_const).div_const 2), ?_, ?_, fun h1 => ?_, ε, hε, ?_,
    W ∩ (fun x => (x.1, 2 * x.2 - b)) ⁻¹' V, hW.inter (hV.preimage (by fun_prop)), ⟨hp, hpV⟩, ?_⟩
  · simp [h0]
  · rw [hg.fderiv]
    intro u v huv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huv
    exact hinj (Prod.ext h1 (by simpa using h2))
  · obtain ⟨v, hv⟩ := hrim h1
    exact ⟨v, by rw [hg.fderiv]; exact hv⟩
  · intro u hu v hv huv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huv
    exact hfinj hu hv (Prod.ext h1 (by simpa using h2))
  · ext x
    constructor
    · rintro ⟨hx, hxW, hxV⟩
      obtain ⟨⟨⟨u, hu, hux⟩, -⟩, hx1, hx2⟩ := hSV.subset ⟨(hS x hxW).1 hx, hxV⟩
      refine ⟨⟨⟨u, hu, ?_⟩, hxW, hxV⟩, hx1, (hI x hxW).1 hx2⟩
      simp [hux]
    · rintro ⟨⟨⟨u, hu, hux⟩, hxW, hxV⟩, hx1, hx2⟩
      refine ⟨(hS x hxW).2 (hSV.symm.subset ⟨⟨⟨u, hu, ?_⟩, hxV⟩, hx1, (hI x hxW).2 hx2⟩).1, hxW,
        hxV⟩
      rw [← hux]
      refine Prod.ext rfl ?_
      simp only
      ring

/-- Being a smooth surface near a point depends only on the set near that point. -/
theorem exists_isSheetChart_congr {S S' W : Set ((ℂ × ℝ) × ℝ)} {p : (ℂ × ℝ) × ℝ}
    (h : ∃ f, IsSheetChart S p f) (hW : IsOpen W) (hp : p ∈ W)
    (hS : ∀ x ∈ W, x ∈ S' ↔ x ∈ S) : ∃ f, IsSheetChart S' p f := by
  obtain ⟨f, hf, h0, hinj, hrim, ε, hε, hfinj, V, hV, hpV, hSV⟩ := h
  refine ⟨f, hf, h0, hinj, hrim, ε, hε, hfinj, V ∩ W, hV.inter hW, ⟨hpV, hp⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxV, hxW⟩
    obtain ⟨⟨hu, -⟩, hx1⟩ := hSV.subset ⟨(hS x hxW).1 hx, hxV⟩
    exact ⟨⟨hu, hxV, hxW⟩, hx1⟩
  · rintro ⟨⟨hu, hxV, hxW⟩, hx1⟩
    exact ⟨(hS x hxW).2 (hSV.symm.subset ⟨⟨hu, hxV⟩, hx1⟩).1, hxV, hxW⟩

/-- Near the bottom and near the top a cobordism shows its two diagrams. -/
theorem mem_carrier_iff_of_collar {B : Set ℂ} {T₀ T₁ : DiscTangle B} (C : TangleCobordism B T₀ T₁) :
    ∃ ε > (0 : ℝ), ∀ x t, (t ∈ Icc 0 ε → ((x, t) ∈ C.carrier ↔ x ∈ T₀.1)) ∧
      (t ∈ Icc (1 - ε) 1 → ((x, t) ∈ C.carrier ↔ x ∈ T₁.1)) := by
  obtain ⟨ε, hε, h⟩ := C.collar
  exact ⟨ε, hε, fun x t => ⟨fun ht => Set.ext_iff.1 ((h t).1 ht) x,
    fun ht => Set.ext_iff.1 ((h t).2 ht) x⟩⟩

/-- Two surfaces one after the other: `S` in the first half of the time, `S'` in the second. -/
def stackSet (S S' : Set ((ℂ × ℝ) × ℝ)) : Set ((ℂ × ℝ) × ℝ) :=
  {p | (p.1, 2 * p.2) ∈ S ∨ (p.1, 2 * p.2 - 1) ∈ S'}

section

variable {B : Set ℂ} {T₀ T₁ T₂ : DiscTangle B} (C : TangleCobordism B T₀ T₁)
  (D : TangleCobordism B T₁ T₂)

theorem mem_stackSet_of_lt {x : ℂ × ℝ} {t : ℝ} (ht : t < 1 / 2) :
    (x, t) ∈ stackSet C.carrier D.carrier ↔ (x, 2 * t) ∈ C.carrier :=
  or_iff_left fun h => by linarith [(carrier_subset D h).2.1]

theorem mem_stackSet_of_gt {x : ℂ × ℝ} {t : ℝ} (ht : 1 / 2 < t) :
    (x, t) ∈ stackSet C.carrier D.carrier ↔ (x, 2 * t - 1) ∈ D.carrier :=
  or_iff_right fun h => by linarith [(carrier_subset C h).2.2]

/-- About the time `1 / 2` the diagram in the middle is shown. -/
theorem exists_mem_stackSet_iff : ∃ δ > (0 : ℝ), ∀ x t, |t - 1 / 2| < δ →
    ((x, t) ∈ stackSet C.carrier D.carrier ↔ x ∈ T₁.1) := by
  obtain ⟨ε, hε, h⟩ := mem_carrier_iff_of_collar C
  obtain ⟨ε', hε', h'⟩ := mem_carrier_iff_of_collar D
  refine ⟨min (ε / 2) (ε' / 2), by positivity, fun x t ht => ?_⟩
  have h1 := abs_lt.1 (ht.trans_le (min_le_left _ _))
  have h2 := abs_lt.1 (ht.trans_le (min_le_right _ _))
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · rw [mem_stackSet_of_lt C D hlt]
    exact (h x _).2 ⟨by linarith, by linarith⟩
  · have hC : (x, 2 * (1 / 2 : ℝ)) ∈ C.carrier ↔ x ∈ T₁.1 := (h x _).2 ⟨by linarith, by norm_num⟩
    have hD : (x, 2 * (1 / 2 : ℝ) - 1) ∈ D.carrier ↔ x ∈ T₁.1 :=
      (h' x _).1 ⟨by norm_num, by linarith⟩
    exact (or_congr hC hD).trans (or_self_iff)
  · rw [mem_stackSet_of_gt C D hgt]
    exact (h' x _).1 ⟨by linarith, by linarith⟩

/-- Cobordisms are stacked: `C` is played in the first half of the time, `D` in the second. -/
def stack : TangleCobordism B T₀ T₂ where
  carrier := stackSet C.carrier D.carrier
  isCompact := by
    have h : stackSet C.carrier D.carrier =
        (fun p => (p.1, p.2 / 2)) '' C.carrier ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' D.carrier := by
      ext ⟨x, t⟩
      refine or_congr ⟨fun h => ⟨_, h, Prod.ext rfl (by simp)⟩, ?_⟩
        ⟨fun h => ⟨_, h, Prod.ext rfl (by simp)⟩, ?_⟩
      · rintro ⟨⟨y, s⟩, h, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa [mul_div_cancel₀] using h
      · rintro ⟨⟨y, s⟩, h, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa [mul_div_cancel₀] using h
    rw [h]
    exact (C.isCompact.image (by fun_prop)).union (D.isCompact.image (by fun_prop))
  smooth := by
    rintro ⟨x, t⟩ hp
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · rw [mem_stackSet_of_lt C D hlt] at hp
      refine exists_isSheetChart_rescale (S := C.carrier) (W := {p | p.2 < 1 / 2}) (b := 0)
        (by simpa using C.smooth _ hp) (isOpen_lt continuous_snd continuous_const) hlt
        (fun y hy => by simpa using mem_stackSet_of_lt C D hy) fun y hy => ?_
      have : y.2 < 1 / 2 := hy
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · obtain ⟨δ, hδ, h⟩ := exists_mem_stackSet_iff C D
      have hx : x ∈ T₁.1 := (h x _ (by simpa using hδ)).1 hp
      refine exists_isSheetChart_congr (W := {p | |p.2 - 1 / 2| < δ} ∩ Prod.snd ⁻¹' Ioo 0 1)
        ((cylinder T₁.2).smooth (x, 1 / 2) ⟨hx, by norm_num, by norm_num⟩)
        ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd))
        ⟨by simpa using hδ, by norm_num, by norm_num⟩ fun y hy => (h y.1 y.2 hy.1).trans ?_
      exact ⟨fun hy' => ⟨hy', hy.2.1.le, hy.2.2.le⟩, And.left⟩
    · rw [mem_stackSet_of_gt C D hgt] at hp
      refine exists_isSheetChart_rescale (S := D.carrier) (W := {p | 1 / 2 < p.2}) (b := 1)
        (D.smooth _ hp) (isOpen_lt continuous_const continuous_snd) hgt
        (fun y hy => mem_stackSet_of_gt C D hy) fun y hy => ?_
      have : 1 / 2 < y.2 := hy
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  side := by
    have hC := Set.ext_iff.1 C.side
    have hD := Set.ext_iff.1 D.side
    ext ⟨⟨z, h⟩, t⟩
    have hC' := hC ((z, h), 2 * t)
    have hD' := hD ((z, h), 2 * t - 1)
    simp only [mem_ofPred_eq] at hC' hD' ⊢
    change (_ ∨ _) ∧ _ ↔ _
    rw [or_and_right, hC', hD', ← and_or_left, ← and_or_left]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases le_total t (1 / 2) with h3 | h3
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
  collar := by
    obtain ⟨ε, hε, h⟩ := mem_carrier_iff_of_collar C
    obtain ⟨ε', hε', h'⟩ := mem_carrier_iff_of_collar D
    refine ⟨min (1 / 4) (min (ε / 2) (ε' / 2)), by positivity, fun t =>
      ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have h1 := ht.2.trans (min_le_left _ _)
      have h2 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      ext x
      exact (mem_stackSet_of_lt C D (by linarith)).trans
        ((h x _).1 ⟨by linarith [ht.1], by linarith⟩)
    · have h1 := (sub_le_sub_left (min_le_left (1 / 4) (min (ε / 2) (ε' / 2))) 1).trans ht.1
      have h2 := (sub_le_sub_left ((min_le_right (1 / 4) (min (ε / 2) (ε' / 2))).trans
        (min_le_right _ _)) 1).trans ht.1
      ext x
      exact (mem_stackSet_of_gt C D (by linarith)).trans
        ((h' x _).2 ⟨by linarith, by linarith [ht.2]⟩)
  generic := by
    refine ((C.generic.image fun t => t / 2).union
      (D.generic.image fun t => (t + 1) / 2)).subset ?_
    rintro t ⟨ht, hlev⟩
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · refine .inl ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith⟩, fun h => hlev ?_⟩, by simp⟩
      simpa only [mem_stackSet_of_lt C D hlt] using h
    · obtain ⟨δ, hδ, h⟩ := exists_mem_stackSet_iff C D
      have he : {x | (x, 1 / 2) ∈ stackSet C.carrier D.carrier} = T₁.1 :=
        Set.ext fun x => h x _ (by simpa using hδ)
      exact absurd (he ▸ T₁.2) hlev
    · refine .inr ⟨2 * t - 1, ⟨⟨by linarith, by linarith [ht.2]⟩, fun h => hlev ?_⟩, by simp⟩
      simpa only [mem_stackSet_of_gt C D hgt] using h

end

end BarNatan.DiscCobordismSanity

end
