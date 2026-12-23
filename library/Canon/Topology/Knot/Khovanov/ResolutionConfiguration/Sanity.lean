import Canon.Topology.Knot.Khovanov.ResolutionConfiguration
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

open Set Topology

noncomputable section

namespace Khovanov.ResolutionConfiguration.Sanity

/-- The coordinates of a point of `S²` have square sum one. -/
theorem sq_sum (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Points of `S²` with equal coordinates are equal. -/
theorem ext3 {x y : S2} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) :
    x = y :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)

/-- A coordinate is continuous on `S²`. -/
theorem continuous_coord (i : Fin 3) : Continuous fun x : S2 => x.1 i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val

/-- A continuous injection from a compact space into `S²` is an embedding. -/
theorem isEmbedding_of_inj {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → S2}
    (hf : Continuous f) (hi : Function.Injective f) : IsEmbedding f :=
  (hf.isClosedEmbedding hi).toIsEmbedding

/-- `a = 1 ∨ a = -1` from `a ^ 2 = 1`. -/
theorem pm_one {a : ℝ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem r3_sq : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

theorem r3_pos : (0 : ℝ) < √3 / 2 := by positivity

theorem circ_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linear_combination h

theorem flat_sq (r c : ℝ) (h : r ^ 2 + c ^ 2 = 1) (z : Circle) :
    (r * (z : ℂ).re) ^ 2 + (r * (z : ℂ).im) ^ 2 + c ^ 2 = 1 := by
  linear_combination r ^ 2 * circ_sq z + h

theorem trig_sq (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 + 0 ^ 2 = 1 := by
  rw [Real.cos_sq_add_sin_sq]; norm_num

theorem u_sq (t : unitInterval) : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]

theorem v_sq (t : unitInterval) : ((t : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [t.2.1, t.2.2]

theorem r3_inner (t : unitInterval) : 0 ≤ 3 / 4 - (√3 / 2 * (2 * (t : ℝ) - 1)) ^ 2 := by
  rw [mul_pow, r3_sq]; nlinarith [u_sq t]

theorem gA1_sq (t : unitInterval) :
    (2 * (t : ℝ) - 1) ^ 2 + 0 ^ 2 + √(1 - (2 * (t : ℝ) - 1) ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith [u_sq t])]; ring

theorem gA2_sq (t : unitInterval) :
    0 ^ 2 + (2 * (t : ℝ) - 1) ^ 2 + (-√(1 - (2 * (t : ℝ) - 1) ^ 2)) ^ 2 = 1 := by
  rw [neg_sq, Real.sq_sqrt (by linarith [u_sq t])]; ring

theorem gA2u_sq (t : unitInterval) :
    (√3 / 2 * (2 * (t : ℝ) - 1)) ^ 2 + (1 / 2) ^ 2 +
      (-√(3 / 4 - (√3 / 2 * (2 * (t : ℝ) - 1)) ^ 2)) ^ 2 = 1 := by
  rw [neg_sq, Real.sq_sqrt (r3_inner t)]; ring

theorem gA3_sq (t : unitInterval) :
    (√3 / 2 * (2 * (t : ℝ) - 1)) ^ 2 + (-1 / 2) ^ 2 +
      √(3 / 4 - (√3 / 2 * (2 * (t : ℝ) - 1)) ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (r3_inner t)]; ring

theorem gBL_sq (t : unitInterval) :
    √(1 - ((t : ℝ) - 1 / 2) ^ 2) ^ 2 + 0 ^ 2 + ((t : ℝ) - 1 / 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith [v_sq t])]; ring

theorem gBR_sq (t : unitInterval) :
    (-√(1 - ((t : ℝ) - 1 / 2) ^ 2)) ^ 2 + 0 ^ 2 + ((t : ℝ) - 1 / 2) ^ 2 = 1 := by
  rw [neg_sq]; exact gBL_sq t

theorem r3_mono : StrictMono fun t : ℝ => √3 / 2 * (2 * t - 1) :=
  fun a b (h : a < b) => mul_lt_mul_of_pos_left (by linarith) r3_pos

/-- The parameter of a point with `x 0 ^ 2 ≤ 3/4`. -/
theorem r3_param (a : ℝ) (ha : a ^ 2 ≤ 3 / 4) :
    (0 ≤ (a / (√3 / 2) + 1) / 2 ∧ (a / (√3 / 2) + 1) / 2 ≤ 1) ∧
      √3 / 2 * (2 * ((a / (√3 / 2) + 1) / 2) - 1) = a := by
  have hr := r3_pos
  have hr2 := r3_sq
  have hu : a ≤ √3 / 2 := by nlinarith
  have hl : -a ≤ √3 / 2 := by nlinarith
  have h1 : a / (√3 / 2) ≤ 1 := (div_le_one hr).2 hu
  have h2 : -(a / (√3 / 2)) ≤ 1 := by rw [← neg_div]; exact (div_le_one hr).2 hl
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h3 : (√3 / 2 : ℝ) ≠ 0 := hr.ne'
  field_simp
  ring

theorem v_mono : StrictMono fun t : ℝ => t - 1 / 2 :=
  fun a b (h : a < b) => show a - 1 / 2 < b - 1 / 2 by linarith

/-- An injective path whose `i`-th coordinate is strictly monotone: its image is embedded and its
endpoints (points whose removal leaves it connected) are the two extreme points. -/
theorem arc_facts (g : unitInterval → S2) (hg : Continuous g) (i : Fin 3) (φ : ℝ → ℝ)
    (hφ : StrictMono φ) (hgi : ∀ t : unitInterval, (g t).1 i = φ t) :
    IsEmbedding g ∧ {x ∈ range g | IsPreconnected (range g \ {x})} =
      {x ∈ range g | x.1 i = φ 0 ∨ x.1 i = φ 1} := by
  have hinj : Function.Injective g := fun s t hst => Subtype.ext (hφ.injective
    ((hgi s).symm.trans ((congrArg (fun x : S2 => x.1 i) hst).trans (hgi t))))
  refine ⟨isEmbedding_of_inj hg hinj, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [hgi]
    by_contra hne
    rw [not_or] at hne
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => hne.1 (congrArg φ h.symm))
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => hne.2 (congrArg φ h))
    have hS := ht.image _ (continuous_coord i).continuousOn
    have hm0 : φ 0 ∈ (fun x : S2 => x.1 i) '' (range g \ {g t}) :=
      ⟨g 0, ⟨⟨0, rfl⟩, fun h => h0.ne (congrArg Subtype.val (hinj h))⟩, hgi 0⟩
    have hm1 : φ 1 ∈ (fun x : S2 => x.1 i) '' (range g \ {g t}) :=
      ⟨g 1, ⟨⟨1, rfl⟩, fun h => h1.ne' (congrArg Subtype.val (hinj h))⟩, hgi 1⟩
    obtain ⟨y, ⟨⟨s, rfl⟩, hy⟩, hys⟩ :=
      hS.Icc_subset hm0 hm1 ⟨hφ.monotone h0.le, hφ.monotone h1.le⟩
    exact hy (congrArg g (Subtype.ext (hφ.injective ((hgi s).symm.trans hys))))
  · rintro ⟨⟨t, rfl⟩, ht⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [hgi] at ht
    rcases ht with ht | ht
    · have ht0 : t = 0 := Subtype.ext (hφ.injective ht)
      subst ht0
      have : range g \ {g 0} = (g ∘ projIcc 0 1 zero_le_one) '' Ioc 0 1 := by
        ext y
        constructor
        · rintro ⟨⟨s, rfl⟩, hs⟩
          have hs0 : (0 : ℝ) < s :=
            lt_of_le_of_ne s.2.1 (fun h => hs (congrArg g (Subtype.ext h.symm)))
          exact ⟨s, ⟨hs0, s.2.2⟩, by rw [Function.comp_apply, projIcc_of_mem _ s.2]⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨_, rfl⟩, fun h => ?_⟩
          have h' := congrArg Subtype.val (hinj h)
          rw [projIcc_of_mem _ (Ioc_subset_Icc_self hr)] at h'
          exact hr.1.ne' h'
      rw [this]
      exact isPreconnected_Ioc.image _ (hg.comp continuous_projIcc).continuousOn
    · have ht1 : t = 1 := Subtype.ext (hφ.injective ht)
      subst ht1
      have : range g \ {g 1} = (g ∘ projIcc 0 1 zero_le_one) '' Ico 0 1 := by
        ext y
        constructor
        · rintro ⟨⟨s, rfl⟩, hs⟩
          have hs1 : (s : ℝ) < 1 :=
            lt_of_le_of_ne s.2.2 (fun h => hs (congrArg g (Subtype.ext h)))
          exact ⟨s, ⟨s.2.1, hs1⟩, by rw [Function.comp_apply, projIcc_of_mem _ s.2]⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨_, rfl⟩, fun h => ?_⟩
          have h' := congrArg Subtype.val (hinj h)
          rw [projIcc_of_mem _ (Ico_subset_Icc_self hr)] at h'
          exact hr.2.ne h'
      rw [this]
      exact isPreconnected_Ico.image _ (hg.comp continuous_projIcc).continuousOn

/-- Packaging of `arc_facts` for an arc `A` whose endpoints are `A ∩ Z`. -/
theorem arc_of (A Z : Set S2) (g : unitInterval → S2) (hg : Continuous g) (i : Fin 3)
    (φ : ℝ → ℝ) (hφ : StrictMono φ) (hgi : ∀ t : unitInterval, (g t).1 i = φ t)
    (hr : range g = A) (lo hi : ℝ) (h0 : φ 0 = lo) (h1 : φ 1 = hi)
    (he : {x ∈ A | x.1 i = lo ∨ x.1 i = hi} = A ∩ Z) :
    (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = A) ∧
      {x ∈ A | IsPreconnected (A \ {x})} = A ∩ Z := by
  obtain ⟨hemb, hd⟩ := arc_facts g hg i φ hφ hgi
  subst hr
  rw [h0, h1] at hd
  exact ⟨⟨g, hemb, rfl⟩, hd.trans he⟩

theorem inter_eq_of {n : ℕ} (arcs : Fin n → Set S2) (Z : Set S2)
    (h : ∀ i, {x ∈ arcs i | IsPreconnected (arcs i \ {x})} = arcs i ∩ Z) :
    (⋃ i, arcs i) ∩ Z = ⋃ i, {x ∈ arcs i | IsPreconnected (arcs i \ {x})} := by
  simp only [h, iUnion_inter]

/-- Points of `F` on opposite sides of `x i = 0` lie in different components of `F` when `F` avoids
`x i = 0`. -/
theorem cc_ne (F : Set S2) (i : Fin 3) (x y : S2) (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x.1 i * y.1 i < 0) (hF : ∀ z ∈ F, z.1 i ≠ 0) :
    connectedComponentIn F x ≠ connectedComponentIn F y := by
  intro h
  have hyx : y ∈ connectedComponentIn F x := by rw [h]; exact mem_connectedComponentIn hy
  have hS := (isPreconnected_connectedComponentIn (x := x) (F := F)).image _
    (continuous_coord i).continuousOn
  have hx' : x.1 i ∈ (fun z : S2 => z.1 i) '' connectedComponentIn F x :=
    ⟨x, mem_connectedComponentIn hx, rfl⟩
  have hy' : y.1 i ∈ (fun z : S2 => z.1 i) '' connectedComponentIn F x := ⟨y, hyx, rfl⟩
  rcases le_total (x.1 i) (y.1 i) with hle | hle
  · obtain ⟨z, hz, hz0⟩ := hS.Icc_subset hx' hy'
      (show (0 : ℝ) ∈ Icc (x.1 i) (y.1 i) from ⟨by nlinarith, by nlinarith⟩)
    exact hF z (connectedComponentIn_subset _ _ hz) hz0
  · obtain ⟨z, hz, hz0⟩ := hS.Icc_subset hy' hx'
      (show (0 : ℝ) ∈ Icc (y.1 i) (x.1 i) from ⟨by nlinarith, by nlinarith⟩)
    exact hF z (connectedComponentIn_subset _ _ hz) hz0

/-- The point `(a, b, c)` of `S²`. -/
def pt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨!₂[a, b, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs] using h⟩

/-- A map into `S²` with continuous coordinates is continuous. -/
theorem continuous_pt {Y : Type*} [TopologicalSpace Y] {a b c : Y → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (h : ∀ y, a y ^ 2 + b y ^ 2 + c y ^ 2 = 1) :
    Continuous fun y => pt (a y) (b y) (c y) (h y) := by
  refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_)
  refine continuous_pi fun i => ?_
  fin_cases i <;> first | exact ha | exact hb | exact hc

/-- The point `a + b i` of `Circle`. -/
def cpt (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle where
  val := ⟨a, b⟩
  property := mem_sphere_zero_iff_norm.2 (by
    have h2 := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [Complex.normSq_mk] at h2
    nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)])

/-- The horizontal circle of radius `r` at height `c`, parametrised by `Circle`. -/
def flat (r c : ℝ) (h : r ^ 2 + c ^ 2 = 1) (z : Circle) : S2 := pt _ _ _ (flat_sq r c h z)

/-- The horizontal circle at height `c` is the image of an embedding of `Circle`. -/
theorem flat_circle (r c : ℝ) (h : r ^ 2 + c ^ 2 = 1) (hr : 0 < r) :
    ∃ f : Circle → S2, IsEmbedding f ∧ range f = {x | x.1 2 = c} := by
  have hcont : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨flat r c h, isEmbedding_of_inj ?_ ?_, ?_⟩
  · exact continuous_pt (h := flat_sq r c h)
      (continuous_const.mul (Complex.continuous_re.comp hcont))
      (continuous_const.mul (Complex.continuous_im.comp hcont)) continuous_const
  · intro z w hzw
    have h0 : r * (z : ℂ).re = r * (w : ℂ).re := congrArg (fun x : S2 => x.1 0) hzw
    have h1 : r * (z : ℂ).im = r * (w : ℂ).im := congrArg (fun x : S2 => x.1 1) hzw
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hr0 h0) (mul_left_cancel₀ hr0 h1))
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact rfl
    · intro hx
      have hx' : x.1 2 = c := hx
      have hs := sq_sum x
      have hq : (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr0)]
        rw [hx'] at hs
        linarith
      refine ⟨cpt _ _ hq, ext3 ?_ ?_ hx'.symm⟩
      · show r * (x.1 0 / r) = x.1 0
        field_simp
      · show r * (x.1 1 / r) = x.1 1
        field_simp

/-- The equator `x 2 = 0`. -/
def Zeq : Set S2 := {x | x.1 2 = 0}
/-- The meridian `x 1 = 0`. -/
def Mer : Set S2 := {x | x.1 1 = 0}
/-- The circle `x 2 = 1/2`. -/
def N : Set S2 := {x | x.1 2 = 1 / 2}
/-- The circle `x 2 = -1/2`. -/
def S : Set S2 := {x | x.1 2 = -1 / 2}

theorem circle_Zeq : ∃ f : Circle → S2, IsEmbedding f ∧ range f = Zeq :=
  flat_circle 1 0 (by norm_num) one_pos

theorem circle_N : ∃ f : Circle → S2, IsEmbedding f ∧ range f = N :=
  flat_circle (√3 / 2) (1 / 2) (by rw [r3_sq]; norm_num) r3_pos

theorem circle_S : ∃ f : Circle → S2, IsEmbedding f ∧ range f = S :=
  flat_circle (√3 / 2) (-1 / 2) (by rw [r3_sq]; norm_num) r3_pos

/-- The arc `x 1 = 0, x 2 ≥ 0`. -/
def A1 : Set S2 := {x | x.1 1 = 0 ∧ 0 ≤ x.1 2}
/-- The arc `x 1 = 0, x 2 ≤ 0`. -/
def A1' : Set S2 := {x | x.1 1 = 0 ∧ x.1 2 ≤ 0}
/-- The arc `x 0 = 0, x 2 ≤ 0`. -/
def A2 : Set S2 := {x | x.1 0 = 0 ∧ x.1 2 ≤ 0}
/-- The arc `x 1 = 1/2, x 2 ≤ 0`. -/
def A2u : Set S2 := {x | x.1 1 = 1 / 2 ∧ x.1 2 ≤ 0}
/-- The arc `x 1 = -1/2, x 2 ≥ 0`. -/
def A3 : Set S2 := {x | x.1 1 = -1 / 2 ∧ 0 ≤ x.1 2}
/-- The arc `x 1 = 0, x 0 > 0, |x 2| ≤ 1/2`. -/
def BL : Set S2 := {x | x.1 1 = 0 ∧ 0 < x.1 0 ∧ |x.1 2| ≤ 1 / 2}
/-- The arc `x 1 = 0, x 0 < 0, |x 2| ≤ 1/2`. -/
def BR : Set S2 := {x | x.1 1 = 0 ∧ x.1 0 < 0 ∧ |x.1 2| ≤ 1 / 2}

/-- A parametrisation of `A1`. -/
def gA1 (t : unitInterval) : S2 := pt _ _ _ (gA1_sq t)

theorem arcA1 : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = A1) ∧
    {x ∈ A1 | IsPreconnected (A1 \ {x})} = A1 ∩ Zeq := by
  refine arc_of A1 Zeq gA1 (continuous_pt (h := gA1_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    0 (fun t => 2 * t - 1) (fun a b (h : a < b) => show 2 * a - 1 < 2 * b - 1 by linarith)
    (fun t => rfl) ?_ (-1) 1 (by norm_num) (by norm_num) ?_
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, Real.sqrt_nonneg _⟩
    · rintro ⟨h1, h2⟩
      have hs := sq_sum x
      rw [h1] at hs
      refine ⟨⟨(x.1 0 + 1) / 2, ⟨by nlinarith, by nlinarith⟩⟩, ext3 ?_ h1.symm ?_⟩
      · show 2 * ((x.1 0 + 1) / 2) - 1 = x.1 0
        ring
      · show √(1 - (2 * ((x.1 0 + 1) / 2) - 1) ^ 2) = x.1 2
        rw [show 1 - (2 * ((x.1 0 + 1) / 2) - 1) ^ 2 = x.1 2 ^ 2 by linear_combination -hs,
          Real.sqrt_sq h2]
  · ext x
    have hs := sq_sum x
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h0' : x.1 0 ^ 2 = 1 := by rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num
      show x.1 2 = 0
      rw [h1] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      rw [h1, hz'] at hs
      refine ⟨⟨h1, h2⟩, ?_⟩
      rcases pm_one (a := x.1 0) (by linear_combination hs) with h | h
      · exact Or.inr h
      · exact Or.inl h

/-- A parametrisation of `A2`. -/
def gA2 (t : unitInterval) : S2 := pt _ _ _ (gA2_sq t)

theorem arcA2 : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = A2) ∧
    {x ∈ A2 | IsPreconnected (A2 \ {x})} = A2 ∩ Zeq := by
  refine arc_of A2 Zeq gA2 (continuous_pt (h := gA2_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    1 (fun t => 2 * t - 1) (fun a b (h : a < b) => show 2 * a - 1 < 2 * b - 1 by linarith)
    (fun t => rfl) ?_ (-1) 1 (by norm_num) (by norm_num) ?_
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    · rintro ⟨h0, h2⟩
      have hs := sq_sum x
      rw [h0] at hs
      refine ⟨⟨(x.1 1 + 1) / 2, ⟨by nlinarith, by nlinarith⟩⟩, ext3 h0.symm ?_ ?_⟩
      · show 2 * ((x.1 1 + 1) / 2) - 1 = x.1 1
        ring
      · show -√(1 - (2 * ((x.1 1 + 1) / 2) - 1) ^ 2) = x.1 2
        rw [show 1 - (2 * ((x.1 1 + 1) / 2) - 1) ^ 2 = x.1 2 ^ 2 by linear_combination -hs,
          Real.sqrt_sq_eq_abs, abs_of_nonpos h2, neg_neg]
  · ext x
    have hs := sq_sum x
    constructor
    · rintro ⟨⟨h0, h2⟩, h1⟩
      refine ⟨⟨h0, h2⟩, ?_⟩
      have h1' : x.1 1 ^ 2 = 1 := by rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
      show x.1 2 = 0
      rw [h0] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · rintro ⟨⟨h0, h2⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      rw [h0, hz'] at hs
      refine ⟨⟨h0, h2⟩, ?_⟩
      rcases pm_one (a := x.1 1) (by linear_combination hs) with h | h
      · exact Or.inr h
      · exact Or.inl h

/-- A parametrisation of `A2u`. -/
def gA2u (t : unitInterval) : S2 := pt _ _ _ (gA2u_sq t)

/-- A parametrisation of `A3`. -/
def gA3 (t : unitInterval) : S2 := pt _ _ _ (gA3_sq t)

theorem arcA2u : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = A2u) ∧
    {x ∈ A2u | IsPreconnected (A2u \ {x})} = A2u ∩ Zeq := by
  refine arc_of A2u Zeq gA2u
    (continuous_pt (h := gA2u_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    0 _ r3_mono (fun t => rfl) ?_ (-(√3 / 2)) (√3 / 2)
    (show √3 / 2 * (2 * 0 - 1) = -(√3 / 2) by ring) (show √3 / 2 * (2 * 1 - 1) = √3 / 2 by ring) ?_
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    · rintro ⟨h1, h2⟩
      have hs := sq_sum x
      rw [h1] at hs
      obtain ⟨ht, hu⟩ := r3_param (x.1 0) (by nlinarith)
      refine ⟨⟨_, ht⟩, ext3 hu h1.symm ?_⟩
      show -√(3 / 4 - (√3 / 2 * (2 * ((x.1 0 / (√3 / 2) + 1) / 2) - 1)) ^ 2) = x.1 2
      rw [hu, show 3 / 4 - x.1 0 ^ 2 = x.1 2 ^ 2 by linear_combination -hs,
        Real.sqrt_sq_eq_abs, abs_of_nonpos h2, neg_neg]
  · ext x
    have hs := sq_sum x
    have hr2 := r3_sq
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h0' : x.1 0 ^ 2 = 3 / 4 := by
        rcases h0 with h0 | h0 <;> rw [h0] <;> [rw [neg_sq, r3_sq]; rw [r3_sq]]
      show x.1 2 = 0
      rw [h1] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      rw [h1, hz'] at hs
      refine ⟨⟨h1, h2⟩, ?_⟩
      have : (x.1 0 - √3 / 2) * (x.1 0 + √3 / 2) = 0 := by linear_combination hs - hr2
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

theorem arcA3 : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = A3) ∧
    {x ∈ A3 | IsPreconnected (A3 \ {x})} = A3 ∩ Zeq := by
  refine arc_of A3 Zeq gA3
    (continuous_pt (h := gA3_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    0 _ r3_mono (fun t => rfl) ?_ (-(√3 / 2)) (√3 / 2)
    (show √3 / 2 * (2 * 0 - 1) = -(√3 / 2) by ring) (show √3 / 2 * (2 * 1 - 1) = √3 / 2 by ring) ?_
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, Real.sqrt_nonneg _⟩
    · rintro ⟨h1, h2⟩
      have hs := sq_sum x
      rw [h1] at hs
      obtain ⟨ht, hu⟩ := r3_param (x.1 0) (by nlinarith)
      refine ⟨⟨_, ht⟩, ext3 hu h1.symm ?_⟩
      show √(3 / 4 - (√3 / 2 * (2 * ((x.1 0 / (√3 / 2) + 1) / 2) - 1)) ^ 2) = x.1 2
      rw [hu, show 3 / 4 - x.1 0 ^ 2 = x.1 2 ^ 2 by linear_combination -hs, Real.sqrt_sq h2]
  · ext x
    have hs := sq_sum x
    have hr2 := r3_sq
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h0' : x.1 0 ^ 2 = 3 / 4 := by
        rcases h0 with h0 | h0 <;> rw [h0] <;> [rw [neg_sq, r3_sq]; rw [r3_sq]]
      show x.1 2 = 0
      rw [h1] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      rw [h1, hz'] at hs
      refine ⟨⟨h1, h2⟩, ?_⟩
      have : (x.1 0 - √3 / 2) * (x.1 0 + √3 / 2) = 0 := by linear_combination hs - hr2
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- A parametrisation of `BL`. -/
def gBL (t : unitInterval) : S2 := pt _ _ _ (gBL_sq t)
/-- A parametrisation of `BR`. -/
def gBR (t : unitInterval) : S2 := pt _ _ _ (gBR_sq t)

/-- Test for `gA1` (R9): at `t = 1/2` the guard holds and the last coordinate is `1`, not `0`. -/
theorem gA1_half : 0 ≤ 1 - (2 * (1 / 2 : ℝ) - 1) ^ 2 ∧
    (gA1 ⟨1 / 2, by norm_num, by norm_num⟩).1 2 = 1 := by
  refine ⟨by norm_num, ?_⟩
  show √(1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) = 1
  norm_num

/-- Test for `gA2` (R9): at `t = 1/2` the guard holds and the last coordinate is `-1`, not
`0`. -/
theorem gA2_half : 0 ≤ 1 - (2 * (1 / 2 : ℝ) - 1) ^ 2 ∧
    (gA2 ⟨1 / 2, by norm_num, by norm_num⟩).1 2 = -1 := by
  refine ⟨by norm_num, ?_⟩
  show -√(1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) = -1
  norm_num

/-- Test for `gA2u` (R9): at `t = 1/2` the guard holds and the last coordinate is `-√3/2`,
not `0`. -/
theorem gA2u_half : 0 ≤ 3 / 4 - (√3 / 2 * (2 * (1 / 2 : ℝ) - 1)) ^ 2 ∧
    (gA2u ⟨1 / 2, by norm_num, by norm_num⟩).1 2 = -(√3 / 2) := by
  refine ⟨by norm_num, ?_⟩
  show -√(3 / 4 - (√3 / 2 * (2 * (1 / 2 : ℝ) - 1)) ^ 2) = -(√3 / 2)
  rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, mul_zero, ← r3_sq]
  norm_num [Real.sqrt_sq r3_pos.le]

/-- Test for `gA3` (R9): at `t = 1/2` the guard holds and the last coordinate is `√3/2`, not
`0`. -/
theorem gA3_half : 0 ≤ 3 / 4 - (√3 / 2 * (2 * (1 / 2 : ℝ) - 1)) ^ 2 ∧
    (gA3 ⟨1 / 2, by norm_num, by norm_num⟩).1 2 = √3 / 2 := by
  refine ⟨by norm_num, ?_⟩
  show √(3 / 4 - (√3 / 2 * (2 * (1 / 2 : ℝ) - 1)) ^ 2) = √3 / 2
  rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, mul_zero, ← r3_sq]
  norm_num [Real.sqrt_sq r3_pos.le]

/-- Test for `gBL` (R9): at `t = 1/2` the guard holds and the first coordinate is `1`, not
`0`. -/
theorem gBL_half : 0 ≤ 1 - ((1 / 2 : ℝ) - 1 / 2) ^ 2 ∧
    (gBL ⟨1 / 2, by norm_num, by norm_num⟩).1 0 = 1 := by
  refine ⟨by norm_num, ?_⟩
  show √(1 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) = 1
  norm_num

/-- Test for `gBR` (R9): at `t = 1/2` the guard holds and the first coordinate is `-1`, not
`0`. -/
theorem gBR_half : 0 ≤ 1 - ((1 / 2 : ℝ) - 1 / 2) ^ 2 ∧
    (gBR ⟨1 / 2, by norm_num, by norm_num⟩).1 0 = -1 := by
  refine ⟨by norm_num, ?_⟩
  show -√(1 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) = -1
  norm_num

theorem ends_B (B : Set S2) :
    {x ∈ B | x.1 2 = -1 / 2 ∨ x.1 2 = 1 / 2} = B ∩ (N ∪ S) := by
  ext x
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, Or.inr h'⟩
    · exact ⟨h, Or.inl h'⟩
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, Or.inr h'⟩
    · exact ⟨h, Or.inl h'⟩

theorem arcBL : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = BL) ∧
    {x ∈ BL | IsPreconnected (BL \ {x})} = BL ∩ (N ∪ S) := by
  refine arc_of BL (N ∪ S) gBL
    (continuous_pt (h := gBL_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    2 _ v_mono (fun t => rfl) ?_ (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (ends_B BL)
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have := v_sq t
    exact ⟨rfl, Real.sqrt_pos.2 (by linarith),
      abs_le.2 ⟨show -(1 / 2) ≤ (t : ℝ) - 1 / 2 by linarith [t.2.1],
        show (t : ℝ) - 1 / 2 ≤ 1 / 2 by linarith [t.2.2]⟩⟩
  · rintro ⟨h1, h0, h2⟩
    have hs := sq_sum x
    rw [h1] at hs
    obtain ⟨h2l, h2r⟩ := abs_le.1 h2
    refine ⟨⟨x.1 2 + 1 / 2, ⟨by linarith, by linarith⟩⟩, ext3 ?_ h1.symm ?_⟩
    · show √(1 - (x.1 2 + 1 / 2 - 1 / 2) ^ 2) = x.1 0
      rw [show 1 - (x.1 2 + 1 / 2 - 1 / 2) ^ 2 = x.1 0 ^ 2 by linear_combination -hs,
        Real.sqrt_sq h0.le]
    · show x.1 2 + 1 / 2 - 1 / 2 = x.1 2
      ring

theorem arcBR : (∃ g : unitInterval → S2, IsEmbedding g ∧ range g = BR) ∧
    {x ∈ BR | IsPreconnected (BR \ {x})} = BR ∩ (N ∪ S) := by
  refine arc_of BR (N ∪ S) gBR
    (continuous_pt (h := gBR_sq) (by fun_prop) (by fun_prop) (by fun_prop))
    2 _ v_mono (fun t => rfl) ?_ (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (ends_B BR)
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have := v_sq t
    exact ⟨rfl, neg_neg_of_pos (Real.sqrt_pos.2 (by linarith)),
      abs_le.2 ⟨show -(1 / 2) ≤ (t : ℝ) - 1 / 2 by linarith [t.2.1],
        show (t : ℝ) - 1 / 2 ≤ 1 / 2 by linarith [t.2.2]⟩⟩
  · rintro ⟨h1, h0, h2⟩
    have hs := sq_sum x
    rw [h1] at hs
    obtain ⟨h2l, h2r⟩ := abs_le.1 h2
    refine ⟨⟨x.1 2 + 1 / 2, ⟨by linarith, by linarith⟩⟩, ext3 ?_ h1.symm ?_⟩
    · show -√(1 - (x.1 2 + 1 / 2 - 1 / 2) ^ 2) = x.1 0
      rw [show 1 - (x.1 2 + 1 / 2 - 1 / 2) ^ 2 = x.1 0 ^ 2 by linear_combination -hs,
        Real.sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]
    · show x.1 2 + 1 / 2 - 1 / 2 = x.1 2
      ring

theorem pd_two (A B : Set S2) (h : Disjoint A B) : ({A, B} : Set (Set S2)).PairwiseDisjoint id := by
  rintro C (rfl | rfl) D (rfl | rfl) hne
  · exact absurd rfl hne
  · exact h
  · exact h.symm
  · exact absurd rfl hne

theorem pw_one (A : Set S2) : Pairwise fun i j : Fin 1 => Disjoint ((fun _ => A) i) ((fun _ => A) j) :=
  fun i j h => absurd (Subsingleton.elim i j) h

theorem pw_two (A B : Set S2) (h : Disjoint A B) :
    Pairwise fun i j : Fin 2 => Disjoint (![A, B] i) (![A, B] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h.symm
  · exact absurd rfl hij

theorem pw_three (A B C : Set S2) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Pairwise fun i j : Fin 3 => Disjoint (![A, B, C] i) (![A, B, C] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hAB | exact hAB.symm | exact hAC | exact hAC.symm | exact hBC | exact hBC.symm

theorem disj_A1_A2 : Disjoint A1 A2 := Set.disjoint_left.2 fun x h1 h2 => by
  obtain ⟨h11, h12⟩ := h1
  obtain ⟨h20, h22⟩ := h2
  have hs := sq_sum x
  rw [h11, h20, le_antisymm h22 h12] at hs
  norm_num at hs

theorem disj_A1_A2u : Disjoint A1 A2u := Set.disjoint_left.2 fun x h1 h2 => by
  have a : x.1 1 = 0 := h1.1
  have b : x.1 1 = 1 / 2 := h2.1
  linarith

theorem disj_A1_A3 : Disjoint A1 A3 := Set.disjoint_left.2 fun x h1 h2 => by
  have a : x.1 1 = 0 := h1.1
  have b : x.1 1 = -1 / 2 := h2.1
  linarith

theorem disj_A2_A3 : Disjoint A2 A3 := Set.disjoint_left.2 fun x h2 h3 => by
  obtain ⟨h20, h22⟩ := h2
  obtain ⟨h31, h32⟩ := h3
  have hs := sq_sum x
  rw [h20, h31, le_antisymm h22 h32] at hs
  norm_num at hs

theorem disj_BL_BR : Disjoint BL BR := Set.disjoint_left.2 fun x h1 h2 => by
  have a : 0 < x.1 0 := h1.2.1
  have b : x.1 0 < 0 := h2.2.1
  linarith

theorem disj_N_S : Disjoint N S := Set.disjoint_left.2 fun x h1 h2 => by
  have a : x.1 2 = 1 / 2 := h1
  have b : x.1 2 = -1 / 2 := h2
  linarith

theorem disj_Zeq_S : Disjoint Zeq S := Set.disjoint_left.2 fun x h1 h2 => by
  have a : x.1 2 = 0 := h1
  have b : x.1 2 = -1 / 2 := h2
  linarith

/-- `LB`: the equator with the arcs `A1` (upper, in `x 1 = 0`) and `A2` (lower, in `x 0 = 0`),
a ladybug configuration as Definition 5.6 prints it. -/
def LB : ResolutionConfiguration where
  circles := {Zeq}
  finite_circles := finite_singleton _
  isEmbedding_circles := by rintro C rfl; exact circle_Zeq
  pairwiseDisjoint_circles := pairwiseDisjoint_singleton _ _
  index := 2
  arcs := ![A1, A2]
  isEmbedding_arcs := by intro i; fin_cases i; exacts [arcA1.1, arcA2.1]
  pairwise_disjoint_arcs := pw_two _ _ disj_A1_A2
  inter_eq_endpoints := by
    rw [sUnion_singleton]
    exact inter_eq_of _ _ (by intro i; fin_cases i; exacts [arcA1.2, arcA2.2])

/-- `T2`: the equator, no arcs. -/
def T2 : ResolutionConfiguration where
  circles := {Zeq}
  finite_circles := finite_singleton _
  isEmbedding_circles := by rintro C rfl; exact circle_Zeq
  pairwiseDisjoint_circles := pairwiseDisjoint_singleton _ _
  index := 0
  arcs := ![]
  isEmbedding_arcs := fun i => i.elim0
  pairwise_disjoint_arcs := fun i => i.elim0
  inter_eq_endpoints := by simp

/-- `T3`: the equator with the arc `A1`. -/
def T3 : ResolutionConfiguration where
  circles := {Zeq}
  finite_circles := finite_singleton _
  isEmbedding_circles := by rintro C rfl; exact circle_Zeq
  pairwiseDisjoint_circles := pairwiseDisjoint_singleton _ _
  index := 1
  arcs := fun _ => A1
  isEmbedding_arcs := fun _ => arcA1.1
  pairwise_disjoint_arcs := pw_one A1
  inter_eq_endpoints := by
    rw [sUnion_singleton]
    exact inter_eq_of _ _ fun _ => arcA1.2

theorem A1_inter_Zeq_S : A1 ∩ Zeq = A1 ∩ (Zeq ∪ S) := by
  ext x
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨h, Or.inl hz⟩
  · rintro ⟨h, hz | hs⟩
    · exact ⟨h, hz⟩
    · have hs' : x.1 2 = -1 / 2 := hs
      have h2 : 0 ≤ x.1 2 := h.2
      linarith

/-- `T4`: the equator and the circle `S`, with the arc `A1`. -/
def T4 : ResolutionConfiguration where
  circles := {Zeq, S}
  finite_circles := (finite_singleton S).insert Zeq
  isEmbedding_circles := by rintro C (rfl | rfl); exacts [circle_Zeq, circle_S]
  pairwiseDisjoint_circles := pd_two _ _ disj_Zeq_S
  index := 1
  arcs := fun _ => A1
  isEmbedding_arcs := fun _ => arcA1.1
  pairwise_disjoint_arcs := pw_one A1
  inter_eq_endpoints := by
    rw [sUnion_insert, sUnion_singleton]
    exact inter_eq_of _ _ fun _ => arcA1.2.trans A1_inter_Zeq_S

/-- `T5`: the equator with the arcs `A1` and `A2u` (unlinked). -/
def T5 : ResolutionConfiguration where
  circles := {Zeq}
  finite_circles := finite_singleton _
  isEmbedding_circles := by rintro C rfl; exact circle_Zeq
  pairwiseDisjoint_circles := pairwiseDisjoint_singleton _ _
  index := 2
  arcs := ![A1, A2u]
  isEmbedding_arcs := by intro i; fin_cases i; exacts [arcA1.1, arcA2u.1]
  pairwise_disjoint_arcs := pw_two _ _ disj_A1_A2u
  inter_eq_endpoints := by
    rw [sUnion_singleton]
    exact inter_eq_of _ _ (by intro i; fin_cases i; exacts [arcA1.2, arcA2u.2])

/-- `T7`: the circles `N` and `S` with the arcs `BL` and `BR`. -/
def T7 : ResolutionConfiguration where
  circles := {N, S}
  finite_circles := (finite_singleton S).insert N
  isEmbedding_circles := by rintro C (rfl | rfl); exacts [circle_N, circle_S]
  pairwiseDisjoint_circles := pd_two _ _ disj_N_S
  index := 2
  arcs := ![BL, BR]
  isEmbedding_arcs := by intro i; fin_cases i; exacts [arcBL.1, arcBR.1]
  pairwise_disjoint_arcs := pw_two _ _ disj_BL_BR
  inter_eq_endpoints := by
    rw [sUnion_insert, sUnion_singleton]
    exact inter_eq_of _ _ (by intro i; fin_cases i; exacts [arcBL.2, arcBR.2])

/-- `T9`: the equator with the arcs `A1`, `A2`, `A3`. -/
def T9 : ResolutionConfiguration where
  circles := {Zeq}
  finite_circles := finite_singleton _
  isEmbedding_circles := by rintro C rfl; exact circle_Zeq
  pairwiseDisjoint_circles := pairwiseDisjoint_singleton _ _
  index := 3
  arcs := ![A1, A2, A3]
  isEmbedding_arcs := by intro i; fin_cases i; exacts [arcA1.1, arcA2.1, arcA3.1]
  pairwise_disjoint_arcs := pw_three _ _ _ disj_A1_A2 disj_A1_A3 disj_A2_A3
  inter_eq_endpoints := by
    rw [sUnion_singleton]
    exact inter_eq_of _ _ (by intro i; fin_cases i; exacts [arcA1.2, arcA2.2, arcA3.2])

/-- The point `(1, 0, 0)`. -/
def e1 : S2 := pt 1 0 0 (by norm_num)

/-- Extensionality, and the fact that it needs the arcs. First, two configurations with the same
circles, index and arcs are equal. Second, `LB` and `T5` have the same circles `{Zeq}` and the same
index `2`, the point `(0, -1, 0)` lies on an arc of `LB` (on `A2`) and on no arc of `T5` (`A1` asks
`x 1 = 0`, `A2u` asks `x 1 = 1/2`), and so `LB ≠ T5`. -/
theorem ext' :
    (∀ {D E : ResolutionConfiguration}, D.circles = E.circles → ∀ hi : D.index = E.index,
      (∀ i, D.arcs i = E.arcs (Fin.cast hi i)) → D = E) ∧
    (LB.circles = T5.circles ∧ LB.index = T5.index ∧
      pt 0 (-1) 0 (by norm_num) ∈ ⋃ i, LB.arcs i ∧ pt 0 (-1) 0 (by norm_num) ∉ ⋃ i, T5.arcs i ∧
      LB ≠ T5) := by
  have hA2 : pt 0 (-1) 0 (by norm_num) ∈ LB.arcs ⟨1, by decide⟩ :=
    show pt 0 (-1) 0 (by norm_num) ∈ A2 from ⟨rfl, le_rfl⟩
  have hLB : pt 0 (-1) 0 (by norm_num) ∈ ⋃ i, LB.arcs i := mem_iUnion.2 ⟨_, hA2⟩
  have hT5 : pt 0 (-1) 0 (by norm_num) ∉ ⋃ i, T5.arcs i := by
    intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    fin_cases i
    · have hA : pt 0 (-1) 0 (by norm_num) ∈ A1 := hi
      have h1 : (-1 : ℝ) = 0 := hA.1
      norm_num at h1
    · have hA : pt 0 (-1) 0 (by norm_num) ∈ A2u := hi
      have h1 : (-1 : ℝ) = 1 / 2 := hA.1
      norm_num at h1
  refine ⟨?_, rfl, rfl, hLB, hT5, fun h => hT5 (h ▸ hLB)⟩
  intro D E hc hi ha
  obtain ⟨c, _, _, _, n, a, _, _, _⟩ := D
  obtain ⟨c', _, _, _, n', a', _, _, _⟩ := E
  dsimp only at hc hi ha
  subst hc hi
  have : a = a' := funext ha
  subst this
  rfl

/-- R2 (kills M8): no configuration has the crossing circles `Zeq` and `Mer`. -/
theorem not_exists_circles_Zeq_Mer : ¬ ∃ D : ResolutionConfiguration, D.circles = {Zeq, Mer} := by
  rintro ⟨D, hD⟩
  have hpd := D.pairwiseDisjoint_circles
  rw [hD] at hpd
  have hne : Zeq ≠ Mer := by
    intro h
    have hm : pt 0 0 1 (by norm_num) ∈ Mer := (rfl : (0 : ℝ) = 0)
    rw [← h] at hm
    have h10 : (1 : ℝ) = 0 := hm
    norm_num at h10
  have hd : Disjoint Zeq Mer := hpd (mem_insert _ _) (mem_insert_of_mem _ rfl) hne
  exact Set.disjoint_left.1 hd (show e1 ∈ Zeq from rfl) (show e1 ∈ Mer from rfl)

/-- R3 (kills M9): no configuration has the arcs `A1`, `A1'`, which share both endpoints. -/
theorem not_exists_arcs_A1_A1' : ¬ ∃ D : ResolutionConfiguration, ∃ h : D.index = 2,
    D.circles = {Zeq} ∧ D.arcs ⟨0, by omega⟩ = A1 ∧ D.arcs ⟨1, by omega⟩ = A1' := by
  rintro ⟨D, h, -, h0, h1⟩
  have hne : (⟨0, by omega⟩ : Fin D.index) ≠ ⟨1, by omega⟩ := fun he =>
    absurd (congrArg Fin.val he) Nat.zero_ne_one
  have hd : Disjoint (D.arcs ⟨0, by omega⟩) (D.arcs ⟨1, by omega⟩) :=
    D.pairwise_disjoint_arcs hne
  rw [h0, h1] at hd
  exact Set.disjoint_left.1 hd (show e1 ∈ A1 from ⟨rfl, le_rfl⟩)
    (show e1 ∈ A1' from ⟨rfl, le_rfl⟩)

theorem T4_core_circles : T4.core.circles = {Zeq} := by
  ext C
  constructor
  · rintro ⟨hC | rfl, i, x, hxC, hxA⟩
    · exact hC
    · have h1 : x.1 2 = -1 / 2 := hxC
      have h2 : x ∈ A1 := hxA
      linarith [h2.2]
  · intro hC
    have hC' : C = Zeq := hC
    rw [hC']
    have hA : e1 ∈ A1 := ⟨rfl, le_rfl⟩
    exact ⟨Or.inl rfl, ⟨0, by decide⟩, e1, rfl, hA⟩

/-- R4 (kills M10): the core of `T4` is `T3`. -/
theorem T4_core_eq : T4.core = T3 :=
  ext'.1 T4_core_circles rfl fun _ => rfl

/-- R4: the core of `T4` is not `T4`. -/
theorem T4_core_ne : T4.core ≠ T4 := by
  intro h
  have hS : S ∈ T4.core.circles := by rw [h]; exact mem_insert_of_mem _ rfl
  rw [T4_core_circles] at hS
  have hm : pt (√3 / 2) 0 (-1 / 2) (by rw [r3_sq]; norm_num) ∈ S := (rfl : (-1 / 2 : ℝ) = -1 / 2)
  have hSZ : S = Zeq := hS
  rw [hSZ] at hm
  have h' : (-1 / 2 : ℝ) = 0 := hm
  norm_num at h'

/-- R5: `LB` is basic. -/
theorem LB_isBasic : LB.IsBasic := by
  rintro C rfl
  have hA : e1 ∈ LB.arcs ⟨0, by decide⟩ := show e1 ∈ A1 from ⟨rfl, le_rfl⟩
  exact ⟨⟨0, by decide⟩, e1, rfl, hA⟩

/-- R5 (kills M1): `T2`, a circle without arcs, is not basic. -/
theorem T2_not_isBasic : ¬ T2.IsBasic := by
  intro h
  obtain ⟨i, -⟩ := h Zeq (mem_singleton _)
  exact Fin.elim0 i

/-- R5: `T4` is not basic (the circle `S` meets no arc). -/
theorem T4_not_isBasic : ¬ T4.IsBasic := by
  intro h
  obtain ⟨i, x, hxS, hxA⟩ := h S (mem_insert_of_mem _ rfl)
  have h1 : x.1 2 = -1 / 2 := hxS
  have h2 : x ∈ A1 := hxA
  linarith [h2.2]

/-- R6 (D6): basic iff equal to its core. -/
theorem isBasic_iff_core_eq (D : ResolutionConfiguration) : D.IsBasic ↔ D.core = D := by
  constructor
  · intro h
    exact ext'.1 (Set.ext fun C => ⟨fun hC => hC.1, fun hC => ⟨hC, h C hC⟩⟩) rfl fun _ => rfl
  · intro h C hC
    have : C ∈ D.core.circles := by rw [h]; exact hC
    exact this.2

/-- Beside `endpoints_disjoint`: in `LB` the endpoints of arc 0 (`A1`) are exactly
`(1, 0, 0)` and `(-1, 0, 0)`, those of arc 1 (`A2`) are exactly `(0, 1, 0)` and `(0, -1, 0)`, and
`(1, 0, 0)` is not an endpoint of arc 1. -/
theorem LB_endpoints :
    {x ∈ LB.arcs ⟨0, by decide⟩ | IsPreconnected (LB.arcs ⟨0, by decide⟩ \ {x})} =
        {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num)} ∧
      {x ∈ LB.arcs ⟨1, by decide⟩ | IsPreconnected (LB.arcs ⟨1, by decide⟩ \ {x})} =
        {pt 0 1 0 (by norm_num), pt 0 (-1) 0 (by norm_num)} ∧
      pt 1 0 0 (by norm_num) ∉
        {x ∈ LB.arcs ⟨1, by decide⟩ | IsPreconnected (LB.arcs ⟨1, by decide⟩ \ {x})} := by
  refine ⟨?_, ?_, fun hm => ?_⟩
  · show {x ∈ A1 | IsPreconnected (A1 \ {x})} = _
    rw [arcA1.2]
    ext x
    constructor
    · rintro ⟨⟨h1, -⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      have hs := sq_sum x
      rw [h1, hz'] at hs
      rcases pm_one (a := x.1 0) (by linear_combination hs) with h | h
      · exact Or.inl (ext3 h h1 hz')
      · exact Or.inr (ext3 h h1 hz')
    · rintro (rfl | rfl)
      · exact ⟨⟨rfl, le_rfl⟩, rfl⟩
      · exact ⟨⟨rfl, le_rfl⟩, rfl⟩
  · show {x ∈ A2 | IsPreconnected (A2 \ {x})} = _
    rw [arcA2.2]
    ext x
    constructor
    · rintro ⟨⟨h0, -⟩, hz⟩
      have hz' : x.1 2 = 0 := hz
      have hs := sq_sum x
      rw [h0, hz'] at hs
      rcases pm_one (a := x.1 1) (by linear_combination hs) with h | h
      · exact Or.inl (ext3 h0 h hz')
      · exact Or.inr (ext3 h0 h hz')
    · rintro (rfl | rfl)
      · exact ⟨⟨rfl, le_rfl⟩, rfl⟩
      · exact ⟨⟨rfl, le_rfl⟩, rfl⟩
  · have hA : pt 1 0 0 (by norm_num) ∈ A2 := hm.1
    have h10 : (1 : ℝ) = 0 := hA.1
    norm_num at h10

/-- R1: `LB` is a resolution configuration of index 2 whose two arcs meet its circle, the equator,
in exactly the four points `(1, 0, 0)`, `(-1, 0, 0)` (the ends of `A1`) and `(0, 1, 0)`,
`(0, -1, 0)` (the ends of `A2`); and `LB`, being basic, is its own core. -/
theorem LB_index :
    LB.index = 2 ∧
      (⋃ i, LB.arcs i) ∩ ⋃₀ LB.circles =
        {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num), pt 0 1 0 (by norm_num),
          pt 0 (-1) 0 (by norm_num)} ∧
      LB.core = LB := by
  refine ⟨rfl, ?_, (isBasic_iff_core_eq LB).1 LB_isBasic⟩
  rw [LB.inter_eq_endpoints]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · rcases (Set.ext_iff.1 LB_endpoints.1 x).1 hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases (Set.ext_iff.1 LB_endpoints.2.1 x).1 hi with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact mem_iUnion.2 ⟨⟨0, by decide⟩, (Set.ext_iff.1 LB_endpoints.1 _).2 (Or.inl rfl)⟩
    · exact mem_iUnion.2 ⟨⟨0, by decide⟩, (Set.ext_iff.1 LB_endpoints.1 _).2 (Or.inr rfl)⟩
    · exact mem_iUnion.2 ⟨⟨1, by decide⟩, (Set.ext_iff.1 LB_endpoints.2.1 _).2 (Or.inl rfl)⟩
    · exact mem_iUnion.2 ⟨⟨1, by decide⟩, (Set.ext_iff.1 LB_endpoints.2.1 _).2 (Or.inr rfl)⟩

/-- Beside `inter_arc_nonempty_iff`: in `T4` the equator meets the arc `A1` exactly in
its endpoints `(1, 0, 0)` and `(-1, 0, 0)`, while the circle `S` (height `-1/2`) meets neither the
arc nor its endpoints. -/
theorem T4_inter_arc :
    Zeq ∩ T4.arcs ⟨0, by decide⟩ = {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num)} ∧
      S ∩ T4.arcs ⟨0, by decide⟩ = ∅ ∧
      S ∩ {x ∈ T4.arcs ⟨0, by decide⟩ | IsPreconnected (T4.arcs ⟨0, by decide⟩ \ {x})} = ∅ := by
  have hS : ∀ x ∈ S, x ∉ A1 := fun x hxS hxA => by
    have h1 : x.1 2 = -1 / 2 := hxS
    have h2 : 0 ≤ x.1 2 := hxA.2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · show Zeq ∩ A1 = _
    rw [inter_comm, ← arcA1.2]
    exact LB_endpoints.1
  · exact eq_empty_of_forall_notMem fun x hx => hS x hx.1 hx.2
  · exact eq_empty_of_forall_notMem fun x hx => hS x hx.1 hx.2.1

/-- R7 (D7): a circle meets an arc iff it meets its endpoints; and in `T4` the equator meets the
arc `A1` exactly in `(1, 0, 0)` and `(-1, 0, 0)`, while the circle `S` (height `-1/2`) meets
neither the arc nor its endpoints. -/
theorem inter_arc_nonempty_iff :
    (∀ (D : ResolutionConfiguration) (C : Set S2), C ∈ D.circles → ∀ i : Fin D.index,
      ((C ∩ D.arcs i).Nonempty ↔
        (C ∩ {x ∈ D.arcs i | IsPreconnected (D.arcs i \ {x})}).Nonempty)) ∧
    (Zeq ∩ T4.arcs ⟨0, by decide⟩ = {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num)} ∧
      S ∩ T4.arcs ⟨0, by decide⟩ = ∅ ∧
      S ∩ {x ∈ T4.arcs ⟨0, by decide⟩ | IsPreconnected (T4.arcs ⟨0, by decide⟩ \ {x})} = ∅) := by
  refine ⟨fun D C hC i => ?_, T4_inter_arc⟩
  constructor
  · rintro ⟨x, hxC, hxA⟩
    have hx : x ∈ (⋃ j, D.arcs j) ∩ ⋃₀ D.circles :=
      ⟨mem_iUnion.2 ⟨i, hxA⟩, mem_sUnion.2 ⟨C, hC, hxC⟩⟩
    rw [D.inter_eq_endpoints] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (D.pairwise_disjoint_arcs hne) hj.1 hxA
    subst hji
    exact ⟨x, hxC, hj⟩
  · rintro ⟨x, hxC, hxA, -⟩
    exact ⟨x, hxC, hxA⟩

/-- `LB` and `T5` have the same circles `{Zeq}` and the same index `2`, yet
they differ, since the point `(0, -1, 0)` lies on an arc of `LB` (on `A2`) and on no arc of `T5`
(`A1` asks `x 1 = 0`, `A2u` asks `x 1 = 1/2`). -/
theorem LB_ne_T5 : LB.circles = T5.circles ∧ LB.index = T5.index ∧ LB ≠ T5 := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hA : pt 0 (-1) 0 (by norm_num) ∈ LB.arcs ⟨1, by decide⟩ :=
    show pt 0 (-1) 0 (by norm_num) ∈ A2 from ⟨rfl, le_rfl⟩
  have hp : pt 0 (-1) 0 (by norm_num) ∈ ⋃ i, LB.arcs i := mem_iUnion.2 ⟨_, hA⟩
  rw [h] at hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  fin_cases i
  · have hA : pt 0 (-1) 0 (by norm_num) ∈ A1 := hi
    have h1 : (-1 : ℝ) = 0 := hA.1
    norm_num at h1
  · have hA : pt 0 (-1) 0 (by norm_num) ∈ A2u := hi
    have h1 : (-1 : ℝ) = 1 / 2 := hA.1
    norm_num at h1

/-- R8 (negative half; kills M5): `LB` is not a surgery of itself along arc 0. -/
theorem LB_not_isSurgery_self : ¬ LB.IsSurgery {⟨0, by decide⟩} LB := by
  rintro ⟨⟨e, -⟩, -⟩
  have key : ∀ j, ((e j).1 : ℕ) = 1 := by
    intro j
    have h := (e j).2
    have hlt := (e j).1.2
    have : ((e j).1 : ℕ) ≠ 0 := fun h' => h (Finset.mem_singleton.2 (Fin.ext h'))
    change _ < 2 at hlt
    omega
  have := e.injective (Subtype.ext (Fin.ext ((key ⟨0, by decide⟩).trans (key ⟨1, by decide⟩).symm)))
  exact absurd (congrArg Fin.val this) (by decide)

/-- The identity of the arc indices of LB onto those outside the empty set. -/
def eEmpty : Fin LB.index ≃o {i : Fin LB.index // i ∉ (∅ : Finset (Fin LB.index))} where
  toFun j := ⟨j, fun h => by simp at h⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- R9 (kills M7): `LB` is a surgery of itself along no arcs. -/
theorem LB_isSurgery_empty : LB.IsSurgery ∅ LB := by
  refine ⟨⟨eEmpty, fun _ => rfl⟩, fun _ _ => e1, by simp, by simp, by simp, by simp, by simp,
    by simp⟩

/-- R10 (negative half; kills M11): `T3` is not a maximal surgery of itself. -/
theorem T3_not_isMaximalSurgery_self : ¬ T3.IsMaximalSurgery T3 := by
  rintro ⟨⟨e, -⟩, -⟩
  exact (e ⟨0, by decide⟩).2 (Finset.mem_univ _)

/-- R11 (D9; kills M4): `LB` is a ladybug configuration. -/
theorem LB_isLadybug : LB.IsLadybug := by
  refine ⟨rfl, LB_isBasic, Zeq, rfl, ?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ A2 ∩ Zeq := by rw [← arcA2.2]; exact hx
  have hy' : y ∈ A2 ∩ Zeq := by rw [← arcA2.2]; exact hy
  obtain ⟨⟨hx0, -⟩, hxz⟩ := hx'
  obtain ⟨⟨hy0, -⟩, hyz⟩ := hy'
  have hxz' : x.1 2 = 0 := hxz
  have hyz' : y.1 2 = 0 := hyz
  have hxs := sq_sum x
  have hys := sq_sum y
  rw [hx0, hxz'] at hxs
  rw [hy0, hyz'] at hys
  have hF : ∀ z ∈ Zeq \ {p ∈ LB.arcs ⟨0, by decide⟩ | IsPreconnected (LB.arcs ⟨0, by decide⟩ \ {p})},
      z.1 1 ≠ 0 := by
    rintro z ⟨hzZ, hzn⟩ hz1
    apply hzn
    have hmem : z ∈ {p ∈ A1 | IsPreconnected (A1 \ {p})} := by
      rw [arcA1.2]
      exact ⟨⟨hz1, le_of_eq (hzZ : z.1 2 = 0).symm⟩, hzZ⟩
    exact hmem
  have hnotA1 : ∀ w : S2, w.1 1 ^ 2 = 1 →
      w ∉ {p ∈ LB.arcs ⟨0, by decide⟩ | IsPreconnected (LB.arcs ⟨0, by decide⟩ \ {p})} := by
    intro w hw hm
    have hA : w ∈ A1 := hm.1
    have : w.1 1 = 0 := hA.1
    rw [this] at hw
    norm_num at hw
  have hx1 : x.1 1 ^ 2 = 1 := by linear_combination hxs
  have hy1 : y.1 1 ^ 2 = 1 := by linear_combination hys
  refine cc_ne _ 1 x y ?_ ?_ ?_ hF
  · exact ⟨hxz, hnotA1 x hx1⟩
  · exact ⟨hyz, hnotA1 y hy1⟩
  rcases pm_one hx1 with h | h <;> rcases pm_one hy1 with h' | h'
  · exact absurd (ext3 (hx0.trans hy0.symm) (h.trans h'.symm) (hxz'.trans hyz'.symm)) hxy
  · rw [h, h']; norm_num
  · rw [h, h']; norm_num
  · exact absurd (ext3 (hx0.trans hy0.symm) (h.trans h'.symm) (hxz'.trans hyz'.symm)) hxy

/-- The point of the equator at angle `θ`. -/
def eqPt (θ : ℝ) : S2 := pt _ _ _ (trig_sq θ)

/-- R12 (D12; kills M4): `T5` (two unlinked arcs) is not a ladybug configuration. -/
theorem T5_not_isLadybug : ¬ T5.IsLadybug := by
  rintro ⟨h, -, Z, hZ, hl⟩
  have hZ' : Zeq = Z := Set.singleton_eq_singleton_iff.1 hZ
  subst hZ'
  have hp2 : (√3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = 1 := by rw [r3_sq]; norm_num
  have hq2 : (-(√3 / 2)) ^ 2 + (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = 1 := by rw [neg_sq, r3_sq]; norm_num
  set p := pt _ _ _ hp2
  set q := pt _ _ _ hq2
  have hpq : p ≠ q := by
    intro he
    have h0 : √3 / 2 = -(√3 / 2) := congrArg (fun x : S2 => x.1 0) he
    linarith [r3_pos]
  have hmem : ∀ w : S2, w.1 1 = 1 / 2 → w.1 2 = 0 →
      w ∈ {r ∈ T5.arcs ⟨1, by decide⟩ | IsPreconnected (T5.arcs ⟨1, by decide⟩ \ {r})} := by
    intro w h1 h2
    show w ∈ {r ∈ A2u | IsPreconnected (A2u \ {r})}
    rw [arcA2u.2]
    exact ⟨⟨h1, h2.le⟩, h2⟩
  apply hl p (hmem p rfl rfl) q (hmem q rfl rfl) hpq
  have hcont : Continuous eqPt :=
    continuous_pt (h := trig_sq) Real.continuous_cos Real.continuous_sin continuous_const
  have hK := isPreconnected_Icc.image _ (hcont.continuousOn (s := Icc (Real.pi / 6) (Real.pi - Real.pi / 6)))
  have hpi := Real.pi_pos
  have hpK : p ∈ eqPt '' Icc (Real.pi / 6) (Real.pi - Real.pi / 6) :=
    ⟨Real.pi / 6, ⟨le_rfl, by linarith⟩, ext3 Real.cos_pi_div_six Real.sin_pi_div_six rfl⟩
  have hqK : q ∈ eqPt '' Icc (Real.pi / 6) (Real.pi - Real.pi / 6) :=
    ⟨Real.pi - Real.pi / 6, ⟨by linarith, le_rfl⟩, ext3
      (by show Real.cos (Real.pi - Real.pi / 6) = -(√3 / 2); rw [Real.cos_pi_sub, Real.cos_pi_div_six])
      (by show Real.sin (Real.pi - Real.pi / 6) = 1 / 2; rw [Real.sin_pi_sub, Real.sin_pi_div_six]) rfl⟩
  have hKF : eqPt '' Icc (Real.pi / 6) (Real.pi - Real.pi / 6) ⊆
      Zeq \ {r ∈ T5.arcs ⟨0, by decide⟩ | IsPreconnected (T5.arcs ⟨0, by decide⟩ \ {r})} := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨rfl, fun hm => ?_⟩
    have hA : eqPt θ ∈ A1 := hm.1
    have h1 : Real.sin θ = 0 := hA.1
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
    linarith
  exact connectedComponentIn_eq (hK.subset_connectedComponentIn hpK hKF hqK)

/-- R12 (D12; kills M3): `T7` (two circles) is not a ladybug configuration. -/
theorem T7_not_isLadybug : ¬ T7.IsLadybug := by
  rintro ⟨h, -, Z, hZ, -⟩
  have hN : N = Z := by
    have : N ∈ T7.circles := mem_insert _ _
    rw [hZ] at this
    exact this
  have hS : S = Z := by
    have : S ∈ T7.circles := mem_insert_of_mem _ rfl
    rw [hZ] at this
    exact this
  have hm : pt (√3 / 2) 0 (1 / 2) (by rw [r3_sq]; norm_num) ∈ N := (rfl : (1 / 2 : ℝ) = 1 / 2)
  rw [hN, ← hS] at hm
  have h' : (1 / 2 : ℝ) = -1 / 2 := hm
  norm_num at h'

/-- R12 (D12; kills M2): `T9` (three arcs) is not a ladybug configuration. -/
theorem T9_not_isLadybug : ¬ T9.IsLadybug := by
  rintro ⟨h, -⟩
  have h3 : (3 : ℕ) = 2 := h
  omega

/-- R13 (Definition 2.1, reading 5a: disjoint endpoints included; kills M1): two distinct arcs of a
configuration have no common endpoint. The second conjunct is the value at `LB`: the endpoints of
arc 0 (`A1`) are exactly `(1, 0, 0)` and `(-1, 0, 0)`, those of arc 1 (`A2`) are exactly
`(0, 1, 0)` and `(0, -1, 0)`, and `(1, 0, 0)` is not an endpoint of arc 1. -/
theorem endpoints_disjoint :
    (∀ (D : ResolutionConfiguration) (i j : Fin D.index), i ≠ j →
      Disjoint {x ∈ D.arcs i | IsPreconnected (D.arcs i \ {x})}
        {x ∈ D.arcs j | IsPreconnected (D.arcs j \ {x})}) ∧
    ({x ∈ LB.arcs ⟨0, by decide⟩ | IsPreconnected (LB.arcs ⟨0, by decide⟩ \ {x})} =
        {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num)} ∧
      {x ∈ LB.arcs ⟨1, by decide⟩ | IsPreconnected (LB.arcs ⟨1, by decide⟩ \ {x})} =
        {pt 0 1 0 (by norm_num), pt 0 (-1) 0 (by norm_num)} ∧
      pt 1 0 0 (by norm_num) ∉
        {x ∈ LB.arcs ⟨1, by decide⟩ | IsPreconnected (LB.arcs ⟨1, by decide⟩ \ {x})}) :=
  ⟨fun D _ _ hij => (D.pairwise_disjoint_arcs hij).mono (sep_subset _ _) (sep_subset _ _),
    LB_endpoints⟩

/-- R14 (the index is the number of arcs; kills M2): the numbering lists each arc once, so the
range of the numbering has `ind(D)` elements. The second conjunct gives values: `T9` numbers three
distinct arcs; `T4` has two circles and its core one (a core keeping every circle would give two).
-/
theorem ncard_range_arcs :
    (∀ D : ResolutionConfiguration, (range D.arcs).ncard = D.index) ∧
      ((range T9.arcs).ncard = 3 ∧ T4.circles.ncard = 2 ∧ T4.core.circles.ncard = 1) := by
  have gen : ∀ D : ResolutionConfiguration, (range D.arcs).ncard = D.index := by
    intro D
    have hne : ∀ i, (D.arcs i).Nonempty := fun i => by
      obtain ⟨g, -, hg⟩ := D.isEmbedding_arcs i
      exact hg ▸ range_nonempty g
    have hinj : Function.Injective D.arcs := fun i j h => by
      by_contra hij
      have hd : Disjoint (D.arcs i) (D.arcs j) := D.pairwise_disjoint_arcs hij
      rw [h] at hd
      obtain ⟨x, hx⟩ := hne j
      exact Set.disjoint_left.1 hd hx hx
    rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨gen, gen T9, ?_, ?_⟩
  · have he : e1 ∈ Zeq := rfl
    have hne : Zeq ≠ S := fun h => Set.disjoint_left.1 disj_Zeq_S he (h ▸ he)
    exact ncard_pair hne
  · rw [T4_core_circles, ncard_singleton]

/-- R15 (Definition 2.4; kills M4): the core `c(D)` is basic. -/
theorem core_isBasic (D : ResolutionConfiguration) : D.core.IsBasic := fun _ hC => hC.2

/-- R16 (Definition 2.5, the induced order; kills M5): a surgery along the empty set of arcs keeps
the arcs of `D` in their order. -/
theorem isSurgery_empty_arcs (D E : ResolutionConfiguration) (h : D.IsSurgery ∅ E) :
    ∃ h : E.index = D.index, ∀ j, E.arcs j = D.arcs (Fin.cast h j) := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  let f : Fin E.index ≃o Fin D.index :=
    { toEquiv := e.toEquiv.trans (Equiv.subtypeUnivEquiv fun i => Finset.notMem_empty i)
      map_rel_iff' := fun {a b} => e.le_iff_le }
  have hn : E.index = D.index := Fin.equiv_iff_eq.1 ⟨f.toEquiv⟩
  refine ⟨hn, fun j => ?_⟩
  rw [he j]
  congr 1
  exact Fin.ext (Fin.coe_orderIso_apply f j)

/-- R17 (D5; kills M6): a maximal surgery has no arcs left. -/
theorem isMaximalSurgery_index (D E : ResolutionConfiguration) (h : D.IsMaximalSurgery E) :
    E.index = 0 := by
  obtain ⟨⟨e, -⟩, -⟩ := h
  by_contra hne
  exact (e ⟨0, Nat.pos_of_ne_zero hne⟩).2 (Finset.mem_univ _)

/-- R18 (Definition 5.6; kills M7): a ladybug configuration has exactly one circle. -/
theorem ncard_circles_of_isLadybug (D : ResolutionConfiguration) (h : D.IsLadybug) :
    D.circles.ncard = 1 := by
  obtain ⟨-, -, Z, hZ, -⟩ := h
  rw [hZ, ncard_singleton]

/-- R19 (Definition 2.1, reading 5a: disjoint endpoints included; kills M1): two arcs meeting in one
common endpoint on a circle are refused. On the equator `x 2 = 0`, the arc `x 1 = 0, x 2 ≥ 0` (ends
`(±1, 0, 0)`) and the arc `x 0 - x 1 = 1, x 2 ≤ 0` (ends `(1, 0, 0)` and `(0, -1, 0)`) share the
end `(1, 0, 0)` and no other point; their interiors lie on the two sides of the equator. The
second conjunct is the positive value: the same circle and first arc with the arc `x 0 = 0, x 2 ≤ 0`
(ends `(0, ±1, 0)`, apart from the first arc) ARE a resolution configuration, and that configuration
is a ladybug configuration (`IsLadybug`, Definition 5.6): it is basic, and the ends `(0, ±1, 0)` of
the second arc lie in different components of the equator minus the ends `(±1, 0, 0)` of the first.
Its proof builds the configuration, with embeddings of the circle and the arcs and the endpoint
clause `A(D) ∩ Z(D) = ∂A(D)` computed, and decides the module's `IsLadybug` on it. Every set is
written out, so the statement names no test object of this file. -/
theorem not_exists_arcs_common_endpoint : (¬ ∃ D : ResolutionConfiguration, ∃ h : D.index = 2,
    D.circles = {{x : S2 | x.1 2 = 0}} ∧ D.arcs ⟨0, by omega⟩ = {x | x.1 1 = 0 ∧ 0 ≤ x.1 2} ∧
      D.arcs ⟨1, by omega⟩ = {x | x.1 0 - x.1 1 = 1 ∧ x.1 2 ≤ 0}) ∧
    ∃ D : ResolutionConfiguration, ∃ h : D.index = 2,
      D.circles = {{x : S2 | x.1 2 = 0}} ∧ D.arcs ⟨0, by omega⟩ = {x | x.1 1 = 0 ∧ 0 ≤ x.1 2} ∧
        D.arcs ⟨1, by omega⟩ = {x | x.1 0 = 0 ∧ x.1 2 ≤ 0} ∧ D.IsLadybug := by
  refine ⟨?_, LB, rfl, rfl, rfl, rfl, LB_isLadybug⟩
  rintro ⟨D, h, -, h0, h1⟩
  have hne : (⟨0, by omega⟩ : Fin D.index) ≠ ⟨1, by omega⟩ := fun he =>
    absurd (congrArg Fin.val he) Nat.zero_ne_one
  have hd : Disjoint (D.arcs ⟨0, by omega⟩) (D.arcs ⟨1, by omega⟩) :=
    D.pairwise_disjoint_arcs hne
  rw [h0, h1] at hd
  have he0 : e1.1 0 - e1.1 1 = 1 := by show (1 : ℝ) - 0 = 1; norm_num
  exact Set.disjoint_left.1 hd (show e1 ∈ {x : S2 | x.1 1 = 0 ∧ 0 ≤ x.1 2} from ⟨rfl, le_rfl⟩)
    (show e1 ∈ {x : S2 | x.1 0 - x.1 1 = 1 ∧ x.1 2 ≤ 0} from ⟨he0, le_rfl⟩)

/-- R20 (the index is the number of arcs; kills M2): a numbering of index `2` listing the same arc
twice is no resolution configuration. The arc is `x 1 = 0, x 2 ≥ 0`, on the equator `x 2 = 0`; a
numbering that asks disjointness of its range only accepts it, with one arc and index `2`. The
second conjunct is the positive value: the same arc on the same circle listed ONCE, index `1`, IS a
resolution configuration; it is basic (`IsBasic`: the equator meets the arc, at `(1, 0, 0)`) and,
with one arc, it is not a ladybug configuration (`IsLadybug` asks index `2`, two arcs). Its proof
builds the configuration, with embeddings of the circle and the arc and the endpoint clause
`A(D) ∩ Z(D) = ∂A(D)` computed (the ends `(±1, 0, 0)` lie on the equator), and decides the module's
`IsBasic` and `IsLadybug` on it. Every set is written out, so the statement names no test object of
this file. -/
theorem not_exists_arc_listed_twice : (¬ ∃ D : ResolutionConfiguration, ∃ h : D.index = 2,
    D.circles = {{x : S2 | x.1 2 = 0}} ∧ D.arcs ⟨0, by omega⟩ = {x | x.1 1 = 0 ∧ 0 ≤ x.1 2} ∧
      D.arcs ⟨1, by omega⟩ = {x | x.1 1 = 0 ∧ 0 ≤ x.1 2}) ∧
    ∃ D : ResolutionConfiguration, ∃ h : D.index = 1,
      D.circles = {{x : S2 | x.1 2 = 0}} ∧ D.arcs ⟨0, by omega⟩ = {x | x.1 1 = 0 ∧ 0 ≤ x.1 2} ∧
        D.IsBasic ∧ ¬ D.IsLadybug := by
  have hB : T3.IsBasic := by
    rintro C rfl
    have hA : e1 ∈ T3.arcs ⟨0, by decide⟩ := show e1 ∈ A1 from ⟨rfl, le_rfl⟩
    exact ⟨⟨0, by decide⟩, e1, rfl, hA⟩
  have hL : ¬ T3.IsLadybug := by
    rintro ⟨h, -⟩
    have h1 : (1 : ℕ) = 2 := h
    omega
  refine ⟨?_, T3, rfl, rfl, rfl, hB, hL⟩
  rintro ⟨D, h, -, h0, h1⟩
  have hne : (⟨0, by omega⟩ : Fin D.index) ≠ ⟨1, by omega⟩ := fun he =>
    absurd (congrArg Fin.val he) Nat.zero_ne_one
  have hd : Disjoint (D.arcs ⟨0, by omega⟩) (D.arcs ⟨1, by omega⟩) :=
    D.pairwise_disjoint_arcs hne
  rw [h0, h1] at hd
  have he : e1 ∈ {x : S2 | x.1 1 = 0 ∧ 0 ≤ x.1 2} := ⟨rfl, le_rfl⟩
  exact Set.disjoint_left.1 hd he he

/-- Compare `ncard_range_arcs`: `T9` numbers three distinct arcs; the core of `T4`
keeps its one arc and one of its two circles (a core keeping every circle would give two). -/
theorem ncard_arcs_circles_test :
    (range T9.arcs).ncard = 3 ∧ (range T4.core.arcs).ncard = 1 ∧ T4.circles.ncard = 2 ∧
      T4.core.circles.ncard = 1 := by
  refine ⟨ncard_range_arcs.1 T9, ncard_range_arcs.1 T4.core, ?_, ?_⟩
  · have he : e1 ∈ Zeq := rfl
    have hne : Zeq ≠ S := fun h => Set.disjoint_left.1 disj_Zeq_S he (h ▸ he)
    exact ncard_pair hne
  · rw [T4_core_circles, ncard_singleton]

/-- The index is fixed by the arcs: two configurations whose arcs form the same set have the same
index. The second conjunct gives two configurations with the same arcs, one with one circle and one
with two circles.
Catalogue: qt-aux-index-of-a-resolution-configuration. -/
theorem index_eq_of_range_arcs_eq :
    (∀ D E : ResolutionConfiguration, range D.arcs = range E.arcs → D.index = E.index) ∧
      ∃ D E : ResolutionConfiguration, range D.arcs = range E.arcs ∧
        D.circles.ncard = 1 ∧ E.circles.ncard = 2 := by
  refine ⟨fun D E h => ?_, T3, T4, rfl, ?_, ncard_range_arcs.2.2.1⟩
  · rw [← ncard_range_arcs.1 D, ← ncard_range_arcs.1 E, h]
  · exact ncard_singleton Zeq

/-- The endpoints `A(D) ∩ Z(D)` of a configuration number exactly `2 · ind(D)`: each arc has two
endpoints (the two ends of its parametrisation by `[0, 1]`) and distinct arcs share none.
Catalogue: qt-aux-index-of-a-resolution-configuration. -/
theorem ncard_endpoints_eq_two_mul_index (D : ResolutionConfiguration) :
    ((⋃ i, D.arcs i) ∩ ⋃₀ D.circles).ncard = 2 * D.index := by
  have ends : ∀ g : unitInterval → S2, IsEmbedding g →
      {x ∈ range g | IsPreconnected (range g \ {x})} = {g 0, g 1} := by
    intro g hg
    have key : ∀ t : unitInterval, IsPreconnected (range g \ {g t}) ↔ (t = 0 ∨ t = 1) := by
      intro t
      have h1 : range g \ {g t} = g '' {t}ᶜ := by
        rw [← image_univ, ← image_singleton, ← image_sdiff hg.injective, compl_eq_univ_sdiff]
      rw [h1, hg.isInducing.isPreconnected_image, ← IsInducing.subtypeVal.isPreconnected_image,
        isPreconnected_iff_ordConnected]
      constructor
      · intro h
        by_contra hne
        rw [not_or] at hne
        have h0 : (0 : ℝ) ∈ Subtype.val '' ({t}ᶜ : Set unitInterval) :=
          ⟨0, fun h' => hne.1 h'.symm, rfl⟩
        have h1 : (1 : ℝ) ∈ Subtype.val '' ({t}ᶜ : Set unitInterval) :=
          ⟨1, fun h' => hne.2 h'.symm, rfl⟩
        obtain ⟨s, hs, hst⟩ := h.out h0 h1 t.2
        exact hs (Subtype.ext hst)
      · intro ht
        refine ⟨?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hz1, hz2⟩
        have hz : z ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hz1, hz2.trans b.2.2⟩
        refine ⟨⟨z, hz⟩, fun hzt => ?_, rfl⟩
        have hzt' : z = (t : ℝ) := congrArg Subtype.val hzt
        rcases ht with rfl | rfl
        · apply ha
          exact Subtype.ext (le_antisymm (hz1.trans hzt'.le) a.2.1)
        · apply hb
          exact Subtype.ext (le_antisymm b.2.2 (hzt'.symm.le.trans hz2))
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      rcases (key t).1 h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, rfl⟩, (key 0).2 (Or.inl rfl)⟩
      · exact ⟨⟨1, rfl⟩, (key 1).2 (Or.inr rfl)⟩
  choose g hg hr using D.isEmbedding_arcs
  have hends : ∀ i, {x ∈ D.arcs i | IsPreconnected (D.arcs i \ {x})} = {g i 0, g i 1} := by
    intro i
    rw [← hr i]
    exact ends (g i) (hg i)
  let f : Fin D.index × Bool → S2 := fun p => g p.1 (if p.2 then 1 else 0)
  have hrange : (⋃ i, D.arcs i) ∩ ⋃₀ D.circles = range f := by
    rw [D.inter_eq_endpoints]
    ext x
    simp only [mem_iUnion, hends, mem_insert_iff, mem_singleton_iff, mem_range, Prod.exists]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, false, rfl⟩
      · exact ⟨i, true, rfl⟩
    · rintro ⟨i, k, rfl⟩
      refine ⟨i, ?_⟩
      cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have hij : i = j := by
      by_contra hne
      have hi : f (i, k) ∈ D.arcs i := by rw [← hr i]; exact mem_range_self _
      have hj : f (j, l) ∈ D.arcs j := by rw [← hr j]; exact mem_range_self _
      rw [← h] at hj
      exact Set.disjoint_left.1 (D.pairwise_disjoint_arcs hne) hi hj
    subst hij
    have hkl := congrArg Subtype.val ((hg i).injective h)
    cases k <;> cases l
    · rfl
    · simp at hkl
    · simp at hkl
    · rfl
  rw [hrange, ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- A maximal surgery is a surgery along all the arcs and along no smaller set: if `E` is a maximal
surgery of `D` and also a surgery of `D` along `A'`, then `A'` is the set of all arcs.
Catalogue: qt-aux-maximal-surgery-of-a-resolution-configuration. -/
theorem eq_univ_of_isMaximalSurgery_of_isSurgery (D E : ResolutionConfiguration)
    (A' : Finset (Fin D.index)) (hE : D.IsMaximalSurgery E) (hA : D.IsSurgery A' E) :
    A' = Finset.univ := by
  have h0 := isMaximalSurgery_index D E hE
  obtain ⟨⟨e, -⟩, -⟩ := hA
  refine Finset.eq_univ_of_forall fun i => ?_
  by_contra hi
  have := (e.symm ⟨i, hi⟩).2
  omega

end Khovanov.ResolutionConfiguration.Sanity
