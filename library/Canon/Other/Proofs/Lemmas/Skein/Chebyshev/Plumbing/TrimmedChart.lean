import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.PositiveFrame
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Trimming the chart of a Kauffman triple

A diffeomorphism of space onto the open cube that fixes the middle cube of half-side `3/4` turns
the chart of a Kauffman triple into one whose whole image lies where the three links are known.
In the new chart the links still agree with the models, which are the two axes away from the
middle cube.
-/

noncomputable section

open Real Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

/-- The share of the identity in `trim`. -/
def trimWeight (x : ℝ) : ℝ := smoothTransition ((49 / 64 - x ^ 2) * (64 / 13))

/-- The bounded share of `trim`. -/
def trimTail (x : ℝ) : ℝ := 3 * x / √(1 + 9 * x ^ 2)

/-- An increasing function onto `(-1, 1)` that fixes `[-3/4, 3/4]`. -/
def trim (x : ℝ) : ℝ := trimWeight x * x + (1 - trimWeight x) * trimTail x

lemma contDiff_trimWeight : ContDiff ℝ ∞ trimWeight :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma contDiff_trimTail : ContDiff ℝ ∞ trimTail :=
  (contDiff_const.mul contDiff_id).div
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun x => by
      simp only [id]; positivity) fun x => by positivity

lemma contDiff_trim : ContDiff ℝ ∞ trim :=
  (contDiff_trimWeight.mul contDiff_id).add
    ((contDiff_const.sub contDiff_trimWeight).mul contDiff_trimTail)

lemma trim_eq_self {x : ℝ} (hx : |x| ≤ 3 / 4) : trim x = x := by
  have h : trimWeight x = 1 :=
    smoothTransition.one_of_one_le (by nlinarith [abs_nonneg x, sq_abs x])
  simp [trim, h]

lemma abs_trimTail_lt (x : ℝ) : |trimTail x| < 1 := by
  have hs : (0 : ℝ) < √(1 + 9 * x ^ 2) := by positivity
  rw [trimTail, abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

lemma abs_trim_lt (x : ℝ) : |trim x| < 1 := by
  have h0 : 0 ≤ trimWeight x := smoothTransition.nonneg _
  have h1 : trimWeight x ≤ 1 := smoothTransition.le_one _
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_trimTail_lt x)
  rcases h0.eq_or_lt with h | h
  · simpa [trim, ← h] using abs_trimTail_lt x
  · have hpos : 0 < (49 / 64 - x ^ 2) * (64 / 13) := by
      by_contra hc
      exact h.ne' (smoothTransition.zero_of_nonpos (not_lt.1 hc))
    have hx : |x| < 7 / 8 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
    obtain ⟨a1, a2⟩ := abs_lt.1 hx
    rw [trim, abs_lt]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left a1 h, mul_lt_mul_of_pos_left a2 h,
      mul_le_mul_of_nonneg_left b1.le (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left b2.le (sub_nonneg.2 h1)]

lemma hasDerivAt_trimTail (x : ℝ) :
    HasDerivAt trimTail (3 / (√(1 + 9 * x ^ 2) * (1 + 9 * x ^ 2))) x := by
  have hpos : (0 : ℝ) < 1 + 9 * x ^ 2 := by positivity
  have hb : HasDerivAt (fun y : ℝ => 1 + 9 * y ^ 2) (18 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul 9).const_add 1).congr_deriv (by norm_num; ring)
  have hd := ((hasDerivAt_id x).const_mul 3).fun_div (hb.sqrt hpos.ne') (by positivity)
  refine hd.congr_deriv ?_
  simp only [id, mul_one]
  rw [Real.sq_sqrt hpos.le]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 * 9 by positivity)]
  ring

lemma deriv_trim_pos (x : ℝ) : 0 < deriv trim x := by
  have hu : HasDerivAt (fun y : ℝ => (49 / 64 - y ^ 2) * (64 / 13)) (-(2 * x) * (64 / 13)) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_sub (49 / 64)).mul_const (64 / 13)
  have hw := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((49 / 64 - x ^ 2) * (64 / 13))).hasDerivAt.comp x hu
  have hd : HasDerivAt trim _ x := (hw.fun_mul (hasDerivAt_id x)).fun_add
    ((hw.const_sub 1).fun_mul (hasDerivAt_trimTail x))
  rw [hd.deriv]
  have hσ : 0 ≤ deriv smoothTransition ((49 / 64 - x ^ 2) * (64 / 13)) :=
    smoothTransition.monotone.deriv_nonneg
  have hcross : 0 ≤ deriv smoothTransition ((49 / 64 - x ^ 2) * (64 / 13)) *
      (-(2 * x) * (64 / 13)) * (x - trimTail x) := by
    rcases le_or_gt (x ^ 2) (8 / 9) with hx | hx
    · have hs : √(1 + 9 * x ^ 2) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hpos : (0 : ℝ) < √(1 + 9 * x ^ 2) := by positivity
      have hle : x * (x - trimTail x) ≤ 0 := by
        have e : x * trimTail x = 3 * x ^ 2 / √(1 + 9 * x ^ 2) := by rw [trimTail]; ring
        have : x ^ 2 ≤ x * trimTail x := by
          rw [e, le_div_iff₀ hpos]; nlinarith [sq_nonneg x]
        nlinarith
      nlinarith [mul_nonneg hσ (neg_nonneg.2 hle)]
    · have hneg : (49 / 64 - x ^ 2) * (64 / 13) < 0 := by nlinarith
      have he : smoothTransition =ᶠ[𝓝 ((49 / 64 - x ^ 2) * (64 / 13))] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hneg] with y hy
        exact smoothTransition.zero_of_nonpos hy.le
      simp [he.deriv_eq]
  have h0 := smoothTransition.nonneg ((49 / 64 - x ^ 2) * (64 / 13))
  have h1 := smoothTransition.le_one ((49 / 64 - x ^ 2) * (64 / 13))
  have ht : (0 : ℝ) < 3 / (√(1 + 9 * x ^ 2) * (1 + 9 * x ^ 2)) := by positivity
  simp only [Function.comp_apply, id, mul_one]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · linarith [mul_nonneg (sub_nonneg.2 h1) ht.le]

lemma trim_strictMono : StrictMono trim := strictMono_of_deriv_pos deriv_trim_pos

lemma trim_injective : Injective trim := trim_strictMono.injective

lemma trim_zero : trim 0 = 0 := trim_eq_self (by norm_num)

lemma trim_eq_zero {x : ℝ} : trim x = 0 ↔ x = 0 :=
  ⟨fun h => trim_injective (h.trans trim_zero.symm), fun h => by rw [h, trim_zero]⟩

lemma abs_trim_lt_iff {x : ℝ} : |trim x| < 3 / 4 ↔ |x| < 3 / 4 := by
  rw [abs_lt, abs_lt, show -(3 / 4 : ℝ) = trim (-(3 / 4)) from (trim_eq_self (by norm_num)).symm,
    show (3 / 4 : ℝ) = trim (3 / 4) from (trim_eq_self (by norm_num)).symm,
    trim_strictMono.lt_iff_lt, trim_strictMono.lt_iff_lt]
  rw [trim_eq_self (x := (3 / 4 : ℝ)) (by norm_num),
    trim_eq_self (x := -(3 / 4 : ℝ)) (by norm_num)]

lemma trim_neg (x : ℝ) : trim (-x) = -trim x := by
  simp [trim, trimWeight, trimTail]
  ring

lemma exists_trim_eq {y : ℝ} (hy : |y| < 1) : ∃ x, trim x = y := by
  obtain ⟨X, hX1, hX⟩ : ∃ X : ℝ, 1 ≤ X ∧ |y| ≤ trimTail X := by
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
    refine ⟨max 1 (|y| / (3 * √(1 - y ^ 2))), le_max_left _ _, ?_⟩
    set X := max 1 (|y| / (3 * √(1 - y ^ 2)))
    have hX : |y| / (3 * √(1 - y ^ 2)) ≤ X := le_max_right _ _
    have hX0 : 1 ≤ X := le_max_left _ _
    rw [div_le_iff₀ (by positivity)] at hX
    have hsq : y ^ 2 ≤ 9 * X ^ 2 * (1 - y ^ 2) := by
      have := pow_le_pow_left₀ (abs_nonneg y) hX 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h1.le] at this
      linarith
    rw [trimTail, le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * X),
      ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw : trimWeight X = 0 :=
    smoothTransition.zero_of_nonpos (by nlinarith)
  have hpos : trim X = trimTail X := by simp [trim, hw]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -X ≤ X by linarith)
    contDiff_trim.continuous.continuousOn (show y ∈ Icc (trim (-X)) (trim X) from by
      rw [trim_neg, hpos]; exact abs_le.1 hX)
  exact ⟨x, hx⟩

/-- The diffeomorphism of space onto the open cube. -/
def trimMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => trim (p i)

@[simp] lemma trimMap_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    trimMap p i = trim (p i) := rfl

lemma trimMap_mem_modelBox (p : EuclideanSpace ℝ (Fin 3)) : trimMap p ∈ modelBox :=
  fun i => abs_trim_lt (p i)

lemma trimMap_injective : Injective trimMap := fun p q h => by
  ext i
  exact trim_injective (congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r i) h)

lemma exists_trimMap_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    ∃ q, trimMap q = p := by
  choose q hq using fun i => exists_trim_eq (hp i)
  exact ⟨WithLp.toLp 2 q, by ext i; exact hq i⟩

lemma trimMap_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, |p i| ≤ 3 / 4) :
    trimMap p = p := by
  ext i; exact trim_eq_self (hp i)

lemma contDiff_trimMap : ContDiff ℝ ∞ trimMap :=
  contDiff_euclidean.2 fun i => contDiff_trim.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma fderiv_trimMap (p v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ trimMap p v i = deriv trim (p i) * v i := by
  have h1 : HasFDerivAt trimMap (fderiv ℝ trimMap p) p :=
    (contDiff_trimMap.differentiable (by simp) p).hasFDerivAt
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p h1
  have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => trim (q i))
      (deriv trim (p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    (contDiff_trim.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact DFunLike.congr_fun (h2.unique h3) v

lemma fderiv_trimMap_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ trimMap p (EuclideanSpace.single i 1) =
      deriv trim (p i) • EuclideanSpace.single i 1 := by
  ext j
  rw [fderiv_trimMap]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- The two horizontal axes. -/
def axesModel : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0 ∧ (p 0 = 0 ∨ p 1 = 0)}

/-- A model that consists of the two axes outside the middle cube. -/
def IsStandardModel (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ modelBox, (∃ i, 3 / 4 ≤ |p i|) → (p ∈ S ↔ p ∈ axesModel)

lemma bend_sq_eq_zero_of_le {x : ℝ} (hx : 1 / 2 ≤ |x|) : bend (x ^ 2) = 0 :=
  bend_eq_zero (by nlinarith [abs_nonneg x, sq_abs x])

/-- A crossing with a bump of either sign consists of the axes away from the middle. -/
lemma mem_signedCrossing_iff (e : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (he : |e| ≤ 1)
    (hp : ∃ i, 3 / 4 ≤ |p i|) :
    (p 1 = 0 ∧ p 2 = e * bend (p 0 ^ 2)) ∨ (p 0 = 0 ∧ p 2 = 0) ↔ p ∈ axesModel := by
  obtain ⟨i, hi⟩ := hp
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · have hb : bend (p 0 ^ 2) = 0 := by
        refine bend_sq_eq_zero_of_le ?_
        fin_cases i
        · exact le_trans (by norm_num) hi
        · simp [h1] at hi
          linarith
        · simp [h2, abs_mul, abs_of_nonneg (bend_nonneg _)] at hi
          nlinarith [bend_le (p 0 ^ 2), bend_nonneg (p 0 ^ 2), abs_nonneg e]
      exact ⟨by rw [h2, hb, mul_zero], .inr h1⟩
    · exact ⟨h2, .inl h0⟩
  · rintro ⟨h2, h0 | h1⟩
    · exact .inr ⟨h0, h2⟩
    · by_cases h0 : p 0 = 0
      · exact .inr ⟨h0, h2⟩
      · refine .inl ⟨h1, ?_⟩
        rw [h2, bend_sq_eq_zero_of_le ?_, mul_zero]
        fin_cases i
        · exact le_trans (by norm_num) hi
        · simp [h1] at hi
          linarith
        · simp [h2] at hi
          linarith

lemma isStandardModel_crossingModel : IsStandardModel crossingModel := fun p _ hi => by
  simpa [crossingModel] using mem_signedCrossing_iff 1 (by norm_num) hi

lemma isStandardModel_loweredModel : IsStandardModel loweredModel := fun p _ hi => by
  simpa [loweredModel] using mem_signedCrossing_iff (-1) (by norm_num) hi

/-- On the bent part of a smoothing both horizontal coordinates are small. -/
lemma abs_lt_of_smoothing {x y : ℝ} (hxy : x * y = -bend ((x + y) ^ 2)) (hs : |x + y| < 1 / 2) :
    |x| < 5 / 8 ∧ |y| < 5 / 8 := by
  have hb := bend_le ((x + y) ^ 2)
  have hb0 := bend_nonneg ((x + y) ^ 2)
  have hd : |x - y| < 3 / 4 := abs_lt_of_sq_lt_sq
    (by nlinarith [abs_nonneg (x + y), sq_abs (x + y)]) (by norm_num)
  obtain ⟨a1, a2⟩ := abs_lt.1 hs
  obtain ⟨b1, b2⟩ := abs_lt.1 hd
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

lemma isStandardModel_smoothingModelA : IsStandardModel smoothingModelA := fun p _ hi => by
  simp only [smoothingModelA, axesModel, mem_ofPred_eq]
  constructor
  · rintro ⟨hxy, h2⟩
    refine ⟨h2, mul_eq_zero.1 ?_⟩
    rcases lt_or_ge |p 0 + p 1| (1 / 2) with hs | hs
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨hx, hy⟩ := abs_lt_of_smoothing hxy hs
      fin_cases i
      · exact absurd hi (by simp; linarith)
      · exact absurd hi (by simp; linarith)
      · simp [h2] at hi
        linarith
    · rw [hxy, bend_sq_eq_zero_of_le hs, neg_zero]
  · rintro ⟨h2, h⟩
    obtain ⟨i, hi⟩ := hi
    refine ⟨?_, h2⟩
    rw [bend_sq_eq_zero_of_le, neg_zero, mul_eq_zero]
    · exact h
    · fin_cases i
      · rcases h with h | h
        · simp [h] at hi; linarith
        · simp [h] at hi ⊢; linarith
      · rcases h with h | h
        · simp [h] at hi ⊢; linarith
        · simp [h] at hi; linarith
      · simp [h2] at hi; linarith

lemma isStandardModel_smoothingModelB : IsStandardModel smoothingModelB := fun p hp hi => by
  have h := isStandardModel_smoothingModelA (WithLp.toLp 2 ![p 0, -p 1, p 2])
    (fun i => by fin_cases i <;> simpa using hp _)
    (hi.imp fun i hi => by fin_cases i <;> simpa using hi)
  simpa [smoothingModelA, smoothingModelB, axesModel, ← sub_eq_add_neg, neg_eq_iff_eq_neg]
    using h

lemma IsStandardModel.abs_two_lt {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsStandardModel S)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) (hbox : p ∈ modelBox) : |p 2| < 3 / 4 := by
  by_contra h
  have h2 := ((hS p hbox ⟨2, not_lt.1 h⟩).1 hp).1
  rw [h2, abs_zero] at h
  norm_num at h

/-- In the trimmed chart a standard model is the model inside the cube and the axes outside. -/
lemma IsStandardModel.trimMap_mem_iff {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsStandardModel S) (p : EuclideanSpace ℝ (Fin 3)) :
    trimMap p ∈ S ↔ p ∈ S ∩ modelBox ∪ axesModel \ modelBox := by
  by_cases h : ∀ i, |p i| ≤ 3 / 4
  · have hbox : p ∈ modelBox := fun i => (h i).trans_lt (by norm_num)
    simp [trimMap_eq_self h, hbox]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : 3 / 4 ≤ |trimMap p i| := by
      rw [trimMap_apply]
      by_contra hlt
      linarith [abs_trim_lt_iff.1 (not_le.1 hlt)]
    have hax : trimMap p ∈ axesModel ↔ p ∈ axesModel := by simp [axesModel, trim_eq_zero]
    rw [hS _ (trimMap_mem_modelBox p) ⟨i, hi'⟩, hax]
    by_cases hbox : p ∈ modelBox
    · simp [hbox, hS p hbox ⟨i, hi.le⟩]
    · simp [hbox]

lemma crossingModel_eq :
    crossingModel = crossingModel ∩ modelBox ∪ axesModel \ modelBox := by
  ext p
  by_cases hbox : p ∈ modelBox
  · simp [hbox]
  · have hex : ∃ i, 1 ≤ |p i| := by simpa [modelBox] using hbox
    have h := mem_signedCrossing_iff 1 (by norm_num) (hex.imp fun i hi => le_trans (by norm_num) hi)
    simpa [hbox, crossingModel] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The standard frame of space goes to positive frames under a positive embedding. -/
lemma _root_.Canon.Skein.IsPositiveEmbedding.isPositiveFrame_triple (hφ : IsPositiveEmbedding o φ)
    (hE : finrank ℝ E = 3) (p : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame (o.orient (φ p)) (triple hE
      (differential (𝓡 3) I φ p (EuclideanSpace.single 0 1))
      (differential (𝓡 3) I φ p (EuclideanSpace.single 1 1))
      (differential (𝓡 3) I φ p (EuclideanSpace.single 2 1))) := by
  obtain ⟨-, -, h, hpos⟩ := hφ
  refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_)) (hpos p)
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
  fin_cases j <;> simp [triple]

lemma bijective_fderiv_trimMap (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ trimMap p) := by
  refine ⟨fun v w h => ?_, fun v => ⟨WithLp.toLp 2 fun i => v i / deriv trim (p i), ?_⟩⟩
  · ext i
    have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r i) h
    simp only [fderiv_trimMap] at this
    exact mul_left_cancel₀ (deriv_trim_pos _).ne' this
  · ext i
    rw [fderiv_trimMap]
    exact mul_div_cancel₀ (v i) (deriv_trim_pos (p i)).ne'

lemma isOpenEmbedding_trimMap : Topology.IsOpenEmbedding trimMap := by
  refine .of_continuous_injective_isOpenMap contDiff_trimMap.continuous trimMap_injective
    (isOpenMap_of_bijective_mfderiv (contDiff_trimMap.contMDiff.of_le (by simp)) fun p => ?_)
  rw [mfderiv_eq_fderiv]
  exact bijective_fderiv_trimMap p

lemma differential_trimmed (hφ : IsPositiveEmbedding o φ) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : differential (𝓡 3) I (φ ∘ trimMap) p (EuclideanSpace.single i 1) =
      deriv trim (p i) • differential (𝓡 3) I φ (trimMap p) (EuclideanSpace.single i 1) := by
  rw [differential, mfderiv_comp p (hφ.2.1.mdifferentiableAt (by simp))
    (contDiff_trimMap.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (congrArg (differential (𝓡 3) I φ (trimMap p)) (fderiv_trimMap_single p i)).trans
    (map_smul _ _ _)

/-- The trimmed chart is again a positive embedding. -/
lemma isPositiveEmbedding_trimmed (hφ : IsPositiveEmbedding o φ) :
    IsPositiveEmbedding o (φ ∘ trimMap) := by
  have hE : finrank ℝ E = 3 := hφ.2.2.1
  refine ⟨hφ.1.comp isOpenEmbedding_trimMap, hφ.2.1.comp contDiff_trimMap.contMDiff, hE,
    fun p => ?_⟩
  refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_))
    (isPositiveFrame_triple_smul (deriv_trim_pos (p 0)) (deriv_trim_pos (p 1))
      (deriv_trim_pos (p 2)) (hφ.isPositiveFrame_triple hE (trimMap p)))
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
  fin_cases j <;> simp [triple, differential_trimmed hφ]

/-- The trimmed chart frames the points of the middle heights as the chart does. -/
lemma tangentMap_trimmed (hφ : IsPositiveEmbedding o φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : |p 2| < 3 / 4) :
    tangentMap (𝓡 3) I (φ ∘ trimMap) ⟨p, vertical⟩ =
      tangentMap (𝓡 3) I φ ⟨trimMap p, vertical⟩ := by
  have h1 : deriv trim (p 2) = 1 := by
    have he : trim =ᶠ[𝓝 (p 2)] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show p 2 ∈ {x | |x| < 3 / 4} from hp)] with x hx using trim_eq_self (le_of_lt hx)
    rw [he.deriv_eq, deriv_id]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential (𝓡 3) I (φ ∘ trimMap) p vertical =
    differential (𝓡 3) I φ (trimMap p) vertical
  rw [vertical, differential_trimmed hφ, h1, one_smul]

variable (I) in
/-- The framed points of the axes outside the cube of the trimmed chart. -/
def outerPiece (φ : EuclideanSpace ℝ (Fin 3) → M) : Set (TangentBundle I M) :=
  (fun p => tangentMap (𝓡 3) I φ ⟨trimMap p, vertical⟩) '' (axesModel \ modelBox)

/-- A standard model in a chart is that model in the trimmed chart and the outer axes. -/
lemma localPiece_eq_trimmed (hφ : IsPositiveEmbedding o φ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsStandardModel S) :
    localPiece (I := I) φ S = localPiece (φ ∘ trimMap) S ∪ outerPiece I φ := by
  ext q
  constructor
  · rintro ⟨r, ⟨hrS, hr⟩, rfl⟩
    obtain ⟨p, rfl⟩ := exists_trimMap_eq hr
    rcases (hS.trimMap_mem_iff p).1 hrS with h | h
    · exact .inl ⟨p, h, tangentMap_trimmed hφ (hS.abs_two_lt h.1 h.2)⟩
    · exact .inr ⟨p, h, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨trimMap p, ⟨(hS.trimMap_mem_iff p).2 (.inl hp), trimMap_mem_modelBox p⟩,
        (tangentMap_trimmed hφ (hS.abs_two_lt hp.1 hp.2)).symm⟩
    · exact ⟨trimMap p, ⟨(hS.trimMap_mem_iff p).2 (.inr hp), trimMap_mem_modelBox p⟩, rfl⟩

/-- Links that agree with a standard model keep doing so in the trimmed chart. -/
lemma _root_.Canon.Skein.AgreesWith.trimmed (hφ : IsPositiveEmbedding o φ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsStandardModel S)
    {K : Set (TangentBundle I M)} {L : FramedLink I M} (h : AgreesWith φ K S L) :
    AgreesWith (φ ∘ trimMap) (K ∪ outerPiece I φ) S L := by
  refine ⟨disjoint_left.2 ?_, by rw [h.2, localPiece_eq_trimmed hφ hS, union_assoc,
    union_comm (outerPiece I φ)]⟩
  rintro _ ⟨q, hq | ⟨p, hp, rfl⟩, rfl⟩ ⟨r, hr, he⟩
  · exact h.1.notMem_of_mem_left ⟨q, hq, rfl⟩ ⟨trimMap r, trimMap_mem_modelBox r, he⟩
  · exact hp.2 (trimMap_injective (hφ.1.injective he) ▸ hr)

/-- The points of a crossing inside the range of the trimmed chart are those of the whole
crossing model, framed vertically. -/
lemma eq_of_proj_trimmed (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)}
    {L : FramedLink I M} (h : AgreesWith φ K crossingModel L) {q : TangentBundle I M}
    (hq : q ∈ L.support) {p : EuclideanSpace ℝ (Fin 3)} (hp : q.proj = φ (trimMap p)) :
    p ∈ crossingModel ∧ q = tangentMap (𝓡 3) I (φ ∘ trimMap) ⟨p, vertical⟩ := by
  rw [h.2] at hq
  rcases hq with hq | ⟨r, ⟨hrS, hr⟩, rfl⟩
  · exact absurd ⟨q, hq, hp⟩
      (h.1.symm.notMem_of_mem_left ⟨trimMap p, trimMap_mem_modelBox p, rfl⟩)
  · obtain rfl : r = trimMap p := hφ.1.injective hp
    have hmem : p ∈ crossingModel := by
      rw [crossingModel_eq]
      exact (isStandardModel_crossingModel.trimMap_mem_iff p).1 hrS
    refine ⟨hmem, (tangentMap_trimmed hφ ?_).symm⟩
    rcases hmem with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    · rw [abs_of_nonneg (bend_nonneg _)]
      linarith [bend_le (p 0 ^ 2)]
    · norm_num

/-- The whole crossing model lies on the link, in the trimmed chart. -/
lemma mem_support_trimmed (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)}
    {L : FramedLink I M} (h : AgreesWith φ K crossingModel L) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ crossingModel) :
    tangentMap (𝓡 3) I (φ ∘ trimMap) ⟨p, vertical⟩ ∈ L.support := by
  have h2 : |p 2| < 3 / 4 := by
    rcases hp with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    · rw [abs_of_nonneg (bend_nonneg _)]
      linarith [bend_le (p 0 ^ 2)]
    · norm_num
  rw [h.2, tangentMap_trimmed hφ h2]
  rw [crossingModel_eq] at hp
  exact .inr ⟨trimMap p, ⟨(isStandardModel_crossingModel.trimMap_mem_iff p).2 hp,
    trimMap_mem_modelBox p⟩, rfl⟩

end Canon.Skein.Plumbing

end
