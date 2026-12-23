/-
The thickened pants with two sutures at each wall.
-/
import Canon.Sutured.Models.ThickPants.Walls

/-!
# The thickened pants with six sutures

At each of the three walls two sutures run, one above and one below the middle plane.  `R₊` is the
top and the bottom pair of pants, where all levels are small, and `R₋` is three middle bands,
where some level is large.  The class of `R` is then also represented by six vertical annuli, so
the structure is not taut, although its ambient manifold is irreducible and `R` incompressible.

## Main definitions

* `Sutured.ThickPants.sutures`: the sutured structure.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Filter

noncomputable section

namespace Sutured

namespace ThickPants

open Shell (Space)

attribute [local instance] finrank_real_complex_fact'

/-- The level along a collar. -/
def collarLevel (t : ℝ) : ℝ := 1 / 4 - t / Real.sqrt (1 + t ^ 2) / 10

theorem abs_heightFun_lt_one (t : ℝ) : |t / Real.sqrt (1 + t ^ 2)| < 1 := by
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hs, div_lt_one hs, Real.lt_sqrt (abs_nonneg t), sq_abs]
  linarith

theorem strictAnti_collarLevel : StrictAnti collarLevel := fun _ _ h =>
  sub_lt_sub_left (div_lt_div_of_pos_right (Sutured.Test.strictMono_heightFun h) (by norm_num)) _

theorem collarLevel_mem (t : ℝ) : collarLevel t ∈ Ioo (3 / 20 : ℝ) (7 / 20) := by
  have h := abs_lt.1 (abs_heightFun_lt_one t)
  unfold collarLevel
  constructor <;> linarith [h.1, h.2]

theorem collarLevel_mem' (t : ℝ) : collarLevel t ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨by linarith [(collarLevel_mem t).1], by linarith [(collarLevel_mem t).2]⟩

theorem continuous_collarLevel : Continuous collarLevel := by
  unfold collarLevel
  exact continuous_const.sub ((continuous_id.div (by fun_prop)
    fun t => (Real.sqrt_pos.2 (by positivity)).ne').div_const _)

theorem exists_collarLevel_eq {l : ℝ} (hl : l ∈ Ioo (3 / 20 : ℝ) (7 / 20)) :
    ∃ t, collarLevel t = l := by
  set h := (1 / 4 - l) * 10 with hh
  have h2 : h ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one h).2 (abs_lt.2 ⟨by linarith [hl.2], by linarith [hl.1]⟩)
  refine ⟨h / Real.sqrt (1 - h ^ 2), ?_⟩
  have e : Real.sqrt (1 + (h / Real.sqrt (1 - h ^ 2)) ^ 2) = 1 / Real.sqrt (1 - h ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_add_div (by linarith), sub_add_cancel,
      Real.sqrt_div' _ (by linarith), Real.sqrt_one]
  rw [collarLevel, e, div_div_div_cancel_right₀ (Real.sqrt_pos.2 (by linarith)).ne', div_one, hh]
  ring

/-- The level where `R₊` ends. -/
def plusLevel : ℝ := collarLevel 1

/-- The level where `R₋` begins. -/
def minusLevel : ℝ := collarLevel (-1)

theorem plusLevel_lt_minusLevel : plusLevel < minusLevel := strictAnti_collarLevel (by norm_num)

theorem plusLevel_mem : plusLevel ∈ Ioo (3 / 20 : ℝ) (7 / 20) := collarLevel_mem 1

theorem minusLevel_mem : minusLevel ∈ Ioo (3 / 20 : ℝ) (7 / 20) := collarLevel_mem (-1)

/-- The wall of a suture. -/
def wallOf (k : Fin 6) : Fin 3 := (finProdFinEquiv.symm k : Fin 3 × Fin 2).1

/-- Whether a suture is the upper or the lower one. -/
def layerOf (k : Fin 6) : Fin 2 := (finProdFinEquiv.symm k : Fin 3 × Fin 2).2

theorem eq_of_wallOf_of_layerOf {j k : Fin 6} (hw : wallOf j = wallOf k)
    (hl : layerOf j = layerOf k) : j = k :=
  finProdFinEquiv.symm.injective (Prod.ext hw hl)

/-- The sign of the vertical share of the upper and the lower sutures. -/
def layerSign (b : Fin 2) : Icc (-1 : ℝ) 1 :=
  if b = 0 then ⟨1, by norm_num, le_rfl⟩ else ⟨-1, le_rfl, by norm_num⟩

theorem layerSign_eq (b : Fin 2) : (layerSign b : ℝ) = if b = 0 then 1 else -1 := by
  unfold layerSign; split_ifs <;> rfl

theorem layerSign_sq (b : Fin 2) : (layerSign b : ℝ) ^ 2 = 1 := by
  rw [layerSign_eq]; split_ifs <;> norm_num

theorem layerSign_injective : Function.Injective layerSign := by
  intro a b h
  have h' := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> simp [layerSign_eq] at h' ⊢ <;> norm_num at h'

/-- The sense of a suture round its wall. -/
def turning (k : Fin 6) : ℝ := if (wallOf k = 0 ↔ layerOf k = 0) then 1 else -1

/-- The circle, reversed where the sense is negative. -/
def turned (k : Fin 6) : Circle ≃ₜ Circle :=
  if (wallOf k = 0 ↔ layerOf k = 0) then Homeomorph.refl Circle else Homeomorph.inv Circle

theorem turning_mul_self (k : Fin 6) : turning k * turning k = 1 := by
  unfold turning; split_ifs <;> norm_num

theorem turning_mul_layerSign_mul_rate_pos (k : Fin 6) :
    0 < turning k * layerSign (layerOf k) * rate (wallOf k) := by
  unfold turning
  rw [layerSign_eq]
  generalize wallOf k = i
  generalize layerOf k = b
  fin_cases i <;> fin_cases b <;> simp [rate]

theorem re_turned (k : Fin 6) (z : Circle) : (turned k z : ℂ).re = (z : ℂ).re := by
  unfold turned; split_ifs <;> simp

theorem im_turned (k : Fin 6) (z : Circle) :
    (turned k z : ℂ).im = turning k * (z : ℂ).im := by
  unfold turned turning; split_ifs <;> simp

/-- The parameters of a point of a collar. -/
def collarParameters (k : Fin 6) (p : Circle × ℝ) : WallSpace :=
  (wallOf k, ⟨collarLevel p.2, collarLevel_mem' p.2⟩, turned k p.1, layerSign (layerOf k))

/-- The collar of a suture. -/
def collar (k : Fin 6) (p : Circle × ℝ) : ThickPants := ofWall (collarParameters k p)

theorem val_collar (k : Fin 6) (p : Circle × ℝ) : (collar k p).val =
    wallPoint (wallOf k) (collarLevel p.2) (turned k p.1) (layerSign (layerOf k)) := rfl

theorem topLevel_collar (k : Fin 6) (p : Circle × ℝ) :
    topLevel (collar k p) = collarLevel p.2 := topLevel_ofWall _

theorem collar_mem_boundary (k : Fin 6) (p : Circle × ℝ) :
    collar k p ∈ (𝓡∂ 3).boundary ThickPants := by
  rw [mem_boundary_iff, val_collar, total_wallPoint _ (collarLevel_mem' p.2).1
    (collarLevel_mem' p.2).2.le, layerSign_sq, one_mul, sub_add_cancel]

theorem contDiff_collarLevel : ContDiff ℝ ∞ collarLevel := by
  refine contDiff_const.sub ((contDiff_id.div ?_ fun t => (Real.sqrt_pos.2
    (by positivity)).ne').div_const _)
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

theorem contDiff_wallRadius_collarLevel (i : Fin 3) :
    ContDiff ℝ ∞ fun t : ℝ => wallRadius i (collarLevel t) :=
  (contDiff_const.add (contDiff_const.mul contDiff_collarLevel)).sqrt fun t =>
    (base_add_rate_mul_pos _ (collarLevel_mem' t).1.le
      ((collarLevel_mem' t).2.le.trans (by norm_num))).ne'

theorem contDiff_wallHeight_collarLevel : ContDiff ℝ ∞ fun t : ℝ => wallHeight (collarLevel t) :=
  (contDiff_const.sub (contDiff_wall.comp contDiff_collarLevel)).sqrt fun t =>
    (sub_pos.2 (wall_lt_one (collarLevel_mem' t).2)).ne'

/-- A collar in coordinates, on the complex plane times the line. -/
def collarFormula (k : Fin 6) (q : ℂ × ℝ) : Space :=
  !₂[centre (wallOf k) + wallRadius (wallOf k) (collarLevel q.2) * q.1.re,
    wallRadius (wallOf k) (collarLevel q.2) * (turning k * q.1.im),
    (layerSign (layerOf k) : ℝ) * wallHeight (collarLevel q.2)]

theorem val_collar_eq (k : Fin 6) (p : Circle × ℝ) :
    (collar k p).val = collarFormula k ((p.1 : ℂ), p.2) := by
  rw [val_collar, wallPoint, re_turned, im_turned, collarFormula]

theorem contDiff_collarFormula (k : Fin 6) : ContDiff ℝ ∞ (collarFormula k) := by
  have hr := (contDiff_wallRadius_collarLevel (wallOf k)).comp
    (contDiff_snd (E := ℂ) (F := ℝ))
  have hh := contDiff_wallHeight_collarLevel.comp (contDiff_snd (E := ℂ) (F := ℝ))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const.add (hr.mul (Complex.reCLM.contDiff.comp contDiff_fst))
  · exact hr.mul (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst))
  · exact contDiff_const.mul hh

theorem contMDiff_val_collar (k : Fin 6) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) ∞ fun p => (collar k p).val := by
  simp only [val_collar_eq]
  exact (contDiff_collarFormula k).contMDiff.comp
    (ContMDiff.prodMk_space (Sutured.Test.contMDiff_circleCoe.comp contMDiff_fst) contMDiff_snd)

theorem contMDiff_collar (k : Fin 6) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (collar k) :=
  contMDiff_mk (contMDiff_val_collar k)

theorem isEmbedding_collarLevel :
    Topology.IsEmbedding fun t : ℝ => (⟨collarLevel t, collarLevel_mem' t⟩ : Ioo (0 : ℝ) (1 / 2)) :=
    by
  refine Topology.IsEmbedding.codRestrict ?_ _ _
  exact (Homeomorph.neg ℝ).isEmbedding.of_comp_iff.1
    ((strictAnti_collarLevel.neg).isEmbedding_of_ordConnected
      (isPreconnected_range continuous_collarLevel.neg).ordConnected)

theorem isEmbedding_collar (k : Fin 6) : Topology.IsEmbedding (collar k) := by
  let inc : Circle × Ioo (0 : ℝ) (1 / 2) → WallSpace := fun a =>
    (wallOf k, a.2, a.1, layerSign (layerOf k))
  have hinv : Function.LeftInverse (fun q : WallSpace => (q.2.2.1, q.2.1)) inc := fun _ => rfl
  have hinc : Topology.IsEmbedding inc := hinv.isEmbedding (by fun_prop) (by fun_prop)
  exact (Topology.IsEmbedding.subtypeVal.comp wallHomeo.isEmbedding).comp
    (hinc.comp ((turned k).isEmbedding.prodMap isEmbedding_collarLevel))

theorem disjoint_range_collar :
    Pairwise fun j k => Disjoint (range (collar j)) (range (collar k)) := by
  intro j k hjk
  refine disjoint_left.2 ?_
  rintro x ⟨p, hp⟩ ⟨q, hq⟩
  have h : collarParameters j p = collarParameters k q :=
    wallHomeo.injective (Subtype.ext (hp.trans hq.symm))
  exact hjk (eq_of_wallOf_of_layerOf (congrArg (fun a : WallSpace => a.1) h)
    (layerSign_injective (congrArg (fun a : WallSpace => a.2.2.2) h)))

theorem exists_collar_eq {x : ThickPants} (hx : x ∈ (𝓡∂ 3).boundary ThickPants)
    (hl : topLevel x ∈ Ioo (3 / 20 : ℝ) (7 / 20)) : ∃ k p, collar k p = x := by
  let y : wallRegion := ⟨x, by linarith [hl.1], by linarith [hl.2]⟩
  obtain ⟨i, ⟨l, hl0⟩, z, ⟨s, hs⟩, he⟩ : ∃ i l z s, toWall y = (i, l, z, s) :=
    ⟨_, _, _, _, rfl⟩
  have hv : ofWall (i, ⟨l, hl0⟩, z, ⟨s, hs⟩) = x := he ▸ ofWall_toWall y
  have hlx : topLevel x = l := hv ▸ topLevel_ofWall _
  obtain ⟨t, ht⟩ := exists_collarLevel_eq (hlx ▸ hl)
  rw [mem_boundary_iff, ← hv] at hx
  have h1 : s ^ 2 * (1 - wall l) + wall l = 1 :=
    (total_wallPoint i hl0.1 hl0.2.le z s).symm.trans hx
  have h2 : s ^ 2 = 1 :=
    mul_right_cancel₀ (sub_pos.2 (wall_lt_one hl0.2)).ne' (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, (layerSign b : ℝ) = s := by
    rcases sq_eq_one_iff.1 h2 with h | h
    exacts [⟨0, by simp [layerSign_eq, h]⟩, ⟨1, by simp [layerSign_eq, h]⟩]
  refine ⟨finProdFinEquiv (i, b), ((turned (finProdFinEquiv (i, b))).symm z, t), ?_⟩
  rw [← hv, collar, collarParameters]
  simp [wallOf, layerOf, ht, ← hb]

/-- The top and the bottom pair of pants. -/
def facePlus : Set ThickPants := {p | p ∈ (𝓡∂ 3).boundary ThickPants ∧ topLevel p ≤ plusLevel}

/-- The three bands. -/
def faceMinus : Set ThickPants := {p | p ∈ (𝓡∂ 3).boundary ThickPants ∧ minusLevel ≤ topLevel p}

theorem isClosed_facePlus : IsClosed facePlus :=
  ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).inter
    (isClosed_le continuous_topLevel continuous_const)

theorem isClosed_faceMinus : IsClosed faceMinus :=
  ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).inter
    (isClosed_le continuous_const continuous_topLevel)

/-- An outward vector, the velocity along a collar and the velocity towards `R₊` make a positive
frame. -/
theorem positive_collar (k : Fin 6) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar k (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (collar k (z, t)) ν) :
    IsPositiveFrame orientation (collar k (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos _ ?_
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  set i := wallOf k
  set η := turning k
  set τ : ℝ := (layerSign (layerOf k) : ℝ)
  set l := collarLevel t with hldef
  set ρ := wallRadius i l
  set h := wallHeight l
  obtain ⟨hl0, hl1⟩ := collarLevel_mem' t
  have hρ : 0 < ρ := wallRadius_pos i hl0.le (hl1.le.trans (by norm_num))
  have hh : 0 < h := wallHeight_pos hl1
  have hη : η * η = 1 := turning_mul_self k
  have hxy : x ^ 2 + y ^ 2 = 1 := sq_re_add_sq_im z
  have hr0 : (rate i) ≠ 0 := rate_ne_zero i
  have hηb : 0 < η * τ * rate i := turning_mul_layerSign_mul_rate_pos k
  set W := wall l / l ^ 2 with hWdef
  have hsqrt2 : HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + s ^ 2))
      ((Real.sqrt (1 + t ^ 2))⁻¹ ^ 3) t := by
    have h1 := (Sutured.Test.hasDerivAt_sqrt_inv t).mul (hasDerivAt_id t)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [div_eq_inv_mul])
    have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hq := Real.sq_sqrt hp.le
    have hs := (Real.sqrt_pos.2 hp).ne'
    simp only [id]
    field_simp
    linear_combination hq
  set dl := -((Real.sqrt (1 + t ^ 2))⁻¹ ^ 3 / 10) with hdldef
  have hdl : dl < 0 := neg_neg_of_pos (div_pos (pow_pos (inv_pos.2 (Real.sqrt_pos.2
    (by positivity))) 3) (by norm_num))
  have hl : HasDerivAt collarLevel dl t := (hsqrt2.div_const 10).const_sub _
  have hρd : HasDerivAt (fun s => wallRadius i (collarLevel s)) (rate i * dl / (2 * ρ)) t :=
    ((hl.const_mul (rate i)).const_add (base i)).sqrt
      (base_add_rate_mul_pos i hl0.le (hl1.le.trans (by norm_num))).ne'
  have hhd : HasDerivAt (fun s => wallHeight (collarLevel s)) (-(W * dl) / (2 * h)) t :=
    (((hasDerivAt_wall l).comp (h₂ := wall) t hl).const_sub 1).sqrt (sub_pos.2 (wall_lt_one hl1)).ne'
  have hv : ∀ s w, (collar k (w, s)).val = !₂[centre i + wallRadius i (collarLevel s) * (w : ℂ).re,
      wallRadius i (collarLevel s) * (η * (w : ℂ).im), τ * wallHeight (collarLevel s)] := by
    intro s w
    simp [val_collar, wallPoint, re_turned, im_turned, i, η, τ]
  have hA : mvfderiv (𝓡∂ 3) val (collar k (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      !₂[-(ρ * y), ρ * (η * x), 0] := by
    refine mvfderiv_val_velocity (by simp) ?_ ?_
    · exact (((contMDiff_collar k).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)
    · refine Sutured.Test.hasDerivAt_euclidean fun j => ?_
      have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by
        simpa using Real.hasDerivAt_cos 0
      have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by
        simpa using Real.hasDerivAt_sin 0
      simp only [hv]
      fin_cases j
      · refine ((((hc.const_mul x).sub (hs.const_mul y)).const_mul ρ).const_add (centre i)
          |>.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · show ρ * (x * 0 - y * 1) = -(ρ * y)
          ring
        · simp [x, y, ρ, l, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
      · refine (((hs.const_mul x).add (hc.const_mul y)).const_mul η |>.const_mul ρ
          |>.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · show ρ * (η * (x * 1 + y * 0)) = ρ * (η * x)
          ring
        · simp [x, y, ρ, l, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
      · simpa using hasDerivAt_const (0 : ℝ) (τ * h)
  have hB : mvfderiv (𝓡∂ 3) val (collar k (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z, s)) t (1 : ℝ)) =
      !₂[rate i * dl / (2 * ρ) * x, rate i * dl / (2 * ρ) * (η * y),
        τ * (-(W * dl) / (2 * h))] := by
    refine mvfderiv_val_velocity (c := fun s : ℝ => collar k (z, s)) (s₀ := t) rfl ?_ ?_
    · exact (((contMDiff_collar k).comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
        (by simp)
    · refine Sutured.Test.hasDerivAt_euclidean fun j => ?_
      simp only [hv]
      fin_cases j
      · simpa using (hρd.mul_const x).const_add (centre i)
      · simpa using hρd.mul_const (η * y)
      · simpa using hhd.const_mul τ
  have hb : gauge (collar k (z, t)).val = 0 :=
    (isBoundaryPoint_iff _).1 (collar_mem_boundary k (z, t))
  have hlev : level i (collar k (z, t)).val = l := level_ofWall _
  have hN := (isOutwardPointing_iff hb ν).1 hν
  set u := mvfderiv (𝓡∂ 3) val (collar k (z, t)) ν
  rw [fderiv_gauge_of_level_pos (hlev.symm ▸ hl0 : 0 < level i (collar k (z, t)).val), hlev,
    ← hWdef, hv t z] at hN
  simp [-Left.neg_neg_iff] at hN
  have hu : 0 < τ * h * u 2 + W * (ρ * (x * u 0 + η * y * u 1) / rate i) := by
    have e : 2 * (τ * h * u 2 + W * (ρ * (x * u 0 + η * y * u 1) / rate i)) =
        2 * (τ * h) * u 2 + W * (2 * (ρ * x * u 0 + ρ * (η * y) * u 1) / rate i) := by ring
    simp only [x, y, ρ, h, l] at *
    linarith
  have e : (fun j => mvfderiv (𝓡∂ 3) val (collar k (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar k (z, s)) t (1 : ℝ)] j)) =
      ![u, !₂[-(ρ * y), ρ * (η * x), 0],
        !₂[rate i * dl / (2 * ρ) * x, rate i * dl / (2 * ρ) * (η * y),
          τ * (-(W * dl) / (2 * h))]] := by
    funext j
    fin_cases j
    exacts [rfl, hA, hB]
  rw [e, spaceDet, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  have hτ : τ * τ = 1 := by rw [← sq]; exact layerSign_sq _
  have h3 : 0 < ρ * (-dl) * (η * τ * rate i) *
      (τ * h * u 2 + W * (ρ * (x * u 0 + η * y * u 1) / rate i)) / (2 * h * ρ) :=
    div_pos (mul_pos (mul_pos (mul_pos hρ (neg_pos.2 hdl)) hηb) hu)
      (mul_pos (mul_pos two_pos hh) hρ)
  rw [← sub_pos]
  refine h3.trans_eq ?_
  clear_value W dl u ρ h x y η τ
  field_simp
  linear_combination (-(ρ * W * dl * τ * u 1 * y)) * hη
    + (h * rate i * dl * η * u 2) * hxy - (dl * η * h * rate i * u 2) * hτ

/-- The thickened pants with two sutures at each wall. -/
def sutures : SuturedManifold orientation where
  numAnnuli := 6
  collar k := ⟨collar k, contMDiff_collar k⟩
  collar_isEmbedding := isEmbedding_collar
  collar_subset k := by
    rintro _ ⟨p, rfl⟩
    exact collar_mem_boundary k p
  collar_disjoint := disjoint_range_collar
  tori := ∅
  rPlus := facePlus
  rMinus := faceMinus
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_facePlus
  isClosed_rMinus := isClosed_faceMinus
  disjoint_rPlus_rMinus := disjoint_left.2 fun _ h1 h2 =>
    (h2.2.trans h1.2).not_gt plusLevel_lt_minusLevel
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt (topLevel x) plusLevel with h1 | h1
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h1⟩))
      rcases le_or_gt minusLevel (topLevel x) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨hx, h2⟩))
      obtain ⟨k, p, rfl⟩ := exists_collar_eq hx
        ⟨plusLevel_mem.1.trans h1, h2.trans minusLevel_mem.2⟩
      rw [topLevel_collar] at h1 h2
      exact Or.inr (mem_iUnion.2 ⟨k, p,
        ⟨strictAnti_collarLevel.lt_iff_gt.1 h2, strictAnti_collarLevel.lt_iff_gt.1 h1⟩, rfl⟩)
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 h
        exact collar_mem_boundary k p]
  mem_rPlus_iff k p := by
    show collar k p ∈ _ ∧ topLevel (collar k p) ≤ plusLevel ↔ _
    rw [and_iff_right (collar_mem_boundary k p), topLevel_collar]
    exact strictAnti_collarLevel.le_iff_ge
  mem_rMinus_iff k p := by
    show collar k p ∈ _ ∧ minusLevel ≤ topLevel (collar k p) ↔ _
    rw [and_iff_right (collar_mem_boundary k p), topLevel_collar]
    exact strictAnti_collarLevel.le_iff_ge
  positive := positive_collar

theorem surfaceR_sutures : sutures.surfaceR = facePlus ∪ faceMinus := rfl

end ThickPants

end Sutured
