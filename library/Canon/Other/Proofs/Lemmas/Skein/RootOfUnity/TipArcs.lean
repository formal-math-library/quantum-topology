import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.ArcReplacement
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.Torus.Chart
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tips in a shell

Space covers the middle heights of the thickened torus, the first two coordinates going to the
angles in turns and the third to the height. A tip is an arc of space that rises along a vertical
leg, runs over the torus at the height zero and descends along a second leg. Along the legs its
framing is the unit vector of the first coordinate, and in between it follows an angle measured
from the vertical in the normal plane of its horizontal direction.

## Main definitions

* `Canon.Skein.ShellTip.shellPoint`: the covering of the middle heights by space.
* `Canon.Skein.ShellTip.cap`: the part of a shell above a height.
* `Canon.Skein.ShellTip.tipArc`, `Canon.Skein.ShellTip.crossArc`: tips.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)
open Torus (squash Window.height toHeight angleMap)

/-- The covering of the middle heights of the thickened torus by space, the angles counted in
turns. -/
def shellPoint (x : Space) : Torus × openUnitInterval :=
  (angleMap 1 (2 * π * x 0, 2 * π * x 1), toHeight (Window.height (squash (x 2))))

/-! ### The covering -/

/-- The covering of the middle heights, before the angles are taken modulo full turns. -/
def planeLift (x : Space) : (ℝ × ℝ) × openUnitInterval :=
  ((2 * π * x 0, 2 * π * x 1), toHeight (Window.height (squash (x 2))))

lemma height_squash_mem (z : ℝ) : Window.height (squash z) ∈ Ioo (0 : ℝ) 1 :=
  Torus.Window.height_mem (Torus.squash_abs_lt z)

lemma contMDiff_planeLift : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ planeLift := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine ((contDiff_const.mul (hp 0)).prodMk (contDiff_const.mul (hp 1))).contMDiff.prodMk
    (contMDiff_iff_val.2 ?_)
  rw [show (fun x : Space => (toHeight (Window.height (squash (x 2))) : ℝ)) =
    fun x => Window.height (squash (x 2)) from
      funext fun x => Torus.coe_toHeight (height_squash_mem _)]
  exact (contDiff_const.add ((Torus.contDiff_squash.comp (hp 2)).div_const 8)).contMDiff

lemma contMDiff_shellPoint :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ shellPoint :=
  Torus.contMDiff_angleCover.comp contMDiff_planeLift

lemma differential_planeLift (x v : Space) :
    differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) planeLift x v =
      ((2 * π * v 0, 2 * π * v 1), deriv squash (x 2) * v 2 / 8) := by
  have h1 : HasFDerivAt (fun x : Space => ((2 * π * x 0, 2 * π * x 1) : ℝ × ℝ))
      (((2 * π) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        ((2 * π) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (2 * π)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (2 * π))
  have h2 : HasFDerivAt (fun x : Space => Window.height (squash (x 2)))
      ((deriv squash (x 2) / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have h := (((Torus.contDiff_squash.differentiable (by simp) (x 2)).hasDerivAt.div_const 8
      ).const_add (1 / 2)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    exact h
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : Space => toHeight (Window.height (squash (x 2))) :=
    fun q => (contMDiff_planeLift q).snd
  have h3 : mfderiv (𝓡 3) 𝓘(ℝ) (fun x : Space => toHeight (Window.height (squash (x 2)))) x v =
      deriv squash (x 2) * v 2 / 8 := by
    have hc := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hH.mdifferentiableAt (by simp) (x := x)) (g := (Subtype.val : openUnitInterval → ℝ))
    rw [Torus.differential_height, show Subtype.val ∘ (fun x : Space =>
      toHeight (Window.height (squash (x 2)))) = fun x => Window.height (squash (x 2)) from
        funext fun x => Torus.coe_toHeight (height_squash_mem _), mfderiv_eq_fderiv,
      h2.fderiv] at hc
    refine (DFunLike.congr_fun hc v).symm.trans ?_
    exact (by ring : deriv squash (x 2) / 8 * v 2 = deriv squash (x 2) * v 2 / 8)
  show mfderiv (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
    (fun x : Space => ((2 * π * x 0, 2 * π * x 1),
      toHeight (Window.height (squash (x 2))))) x v = _
  rw [mfderiv_prodMk h1.differentiableAt.mdifferentiableAt (hH.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, h1.fderiv]
  exact Prod.ext rfl h3

lemma differential_shellPoint (x : Space) :
    differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint x =
      (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) Torus.angleCover
        (planeLift x)).comp (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) planeLift x) :=
  mfderiv_comp x (Torus.contMDiff_angleCover.mdifferentiableAt (by simp))
    (contMDiff_planeLift.mdifferentiableAt (by simp))

lemma injective_mfderiv_shellPoint (x : Space) :
    Function.Injective (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint x) := by
  suffices h : Function.Injective (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) planeLift x) by
    intro v w e
    refine h ((Torus.isOrientationPreserving_angleCover (planeLift x)).bijective.injective ?_)
    exact ((DFunLike.congr_fun (differential_shellPoint x) v).symm.trans e).trans
      (DFunLike.congr_fun (differential_shellPoint x) w)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [differential_planeLift] at hv
  obtain ⟨h01, h2⟩ := Prod.ext_iff.1 hv
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h01
  ext k
  fin_cases k
  · exact (mul_eq_zero.1 h0).resolve_left Real.two_pi_pos.ne'
  · exact (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
  · have := (Torus.deriv_squash_pos (x 2)).ne'
    simpa [this] using h2

/-- Two points of space cover one point exactly when the angles differ by full turns and the
levels agree. -/
lemma shellPoint_eq_iff {x y : Space} :
    shellPoint x = shellPoint y ↔
      ((∃ m : ℤ, x 0 = y 0 + m) ∧ ∃ n : ℤ, x 1 = y 1 + n) ∧ x 2 = y 2 := by
  have hπ := Real.two_pi_pos.ne'
  have key : ∀ a b : ℝ, ∀ m : ℤ, 2 * π * a = 2 * π * b + m * (2 * π) ↔ a = b + m := fun a b m =>
    ⟨fun h => mul_left_cancel₀ hπ (by linarith), fun h => by rw [h]; ring⟩
  simp only [shellPoint, Prod.mk.injEq, Torus.angleMap_one_eq_iff, key]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg (Subtype.val : openUnitInterval → ℝ) h
  rw [Torus.coe_toHeight (height_squash_mem _), Torus.coe_toHeight (height_squash_mem _)] at h'
  simp only [Window.height] at h'
  exact Torus.squash_injective (by linarith)

lemma tangentMap_shellPoint_congr {x y : Space} {v : Space} (h : shellPoint x = shellPoint y) :
    framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint (x, v) =
      framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint (y, v) := by
  obtain ⟨⟨⟨m, hm⟩, n, hn⟩, h2⟩ := shellPoint_eq_iff.1 h
  let a : Space := x - y
  have hT : shellPoint ∘ (fun z => a + z) = shellPoint := funext fun z =>
    shellPoint_eq_iff.2 ⟨⟨⟨m, by simp [a, hm]; ring⟩, n, by simp [a, hn]; ring⟩, by simp [a, h2]⟩
  have ha : HasFDerivAt (fun z => a + z) (ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id y).const_add a
  have hc := mfderiv_comp y (contMDiff_shellPoint.mdifferentiableAt (by simp))
    ha.differentiableAt.mdifferentiableAt (f := fun z => a + z) (I' := 𝓡 3)
  rw [hT, mfderiv_eq_fderiv, ha.fderiv, show a + y = x by simp [a]] at hc
  exact Bundle.TotalSpace.ext h (heq_of_eq (DFunLike.congr_fun hc v).symm)

lemma framed_shellPoint_vertical {x : Space} (h : |x 2| < 1) :
    framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint (x, vertical) =
      Torus.framedPoint (1 / 8) (2 * π * x 0, 2 * π * x 1) (Window.height (x 2)) := by
  have hd : differential (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint x vertical =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 / 8 : ℝ)) := by
    rw [differential_shellPoint, ContinuousLinearMap.comp_apply, differential_planeLift]
    have hc : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        Torus.angleCover (planeLift x) =
        (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (planeLift x).1).prodMap
          (differential 𝓘(ℝ) 𝓘(ℝ) id (planeLift x).2) :=
      (((Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
        (mdifferentiableAt_id (I := 𝓘(ℝ))).hasMFDerivAt (p := planeLift x)).mfderiv
    rw [hc]
    refine Prod.ext ?_ ?_
    · simp [vertical, ← Prod.zero_eq_mk]
    · show differential 𝓘(ℝ) 𝓘(ℝ) id _ _ = _
      rw [show differential 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) (planeLift x).2 =
        ContinuousLinearMap.id ℝ ℝ from mfderiv_id]
      simp [vertical, Torus.deriv_squash_eq_one h]
  have hb : shellPoint x = (angleMap 1 (2 * π * x 0, 2 * π * x 1),
      toHeight (Window.height (x 2))) := by
    rw [shellPoint, Torus.squash_eq_self h.le]
  exact Bundle.TotalSpace.ext hb (heq_of_eq hd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A framed point of space, moved into a shell. -/
def shellFramed (ι : Torus × openUnitInterval → M) (q : Space × Space) : TangentBundle I M :=
  framed I (ι ∘ shellPoint) q

/-- The part of a shell above the lowest level `-(R - 1) / 4` of a tip of half length `R`. -/
def cap (ι : Torus × openUnitInterval → M) (R : ℝ) : Set M :=
  ι '' {q | Window.height (-(R - 1) / 4) < (q.2 : ℝ)}

/-- A smooth ramp, zero up to `0` and the identity from `1` on. -/
def ramp (x : ℝ) : ℝ := x * smoothTransition x

/-- The level along a tip: zero in the middle, descending along both legs. -/
def legHeight (t : ℝ) : ℝ := -(ramp (t - 1) + ramp (-t - 1)) / 4

/-- The progress along a tip from the first leg to the second. -/
def progress (t : ℝ) : ℝ := smoothTransition ((t + 2) / 4)

/-- The side of a tip, from `-1` on the first leg to `1` on the second. -/
def side (t : ℝ) : ℝ := smoothTransition (t - 1) - smoothTransition (-t - 1)

/-- The framing at the angle `θ` from the vertical in the normal plane of the direction `φ`. -/
def tipFrame (φ θ t : ℝ) : Space :=
  !₂[cos θ * side t * cos φ - sin θ * sin φ, cos θ * side t * sin φ + sin θ * cos φ,
    cos θ * (1 - side t ^ 2)]

/-- The angle that is `a` on the first leg, zero in the middle and `b` on the second leg. -/
def legAngle (a b t : ℝ) : ℝ :=
  a * smoothTransition (-t - 1) + b * smoothTransition (t - 1)

/-- The tip over a path `γ` with direction `φ` and angle `θ`. -/
def tipArc (γ : ℝ → ℝ × ℝ) (φ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : Space × Space :=
  (!₂[(γ t).1, (γ t).2, legHeight t], tipFrame φ (θ t) t)

/-- The tip that crosses from `p` by `b` round the core, framed along the core. -/
def crossArc (p : ℝ × ℝ) (b : ℝ) (t : ℝ) : Space × Space :=
  (!₂[p.1, p.2 + progress t * b, legHeight t], EuclideanSpace.single 0 1)

/-- The closed curve of slope `u` through `c` at the level `1 / 2`, framed vertically. -/
def shellLine (u : ℤ × ℤ) (c : ℝ × ℝ) (t : ℝ) : Space × Space :=
  (!₂[c.1 + t * u.1, c.2 + t * u.2, 1 / 2], vertical)

/-! ### The profiles -/

@[fun_prop]
lemma contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul smoothTransition.contDiff

lemma ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  simp [ramp, smoothTransition.zero_of_nonpos h]

lemma ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = x := by
  simp [ramp, smoothTransition.one_of_one_le h]

lemma deriv_ramp_pos {x : ℝ} (h : 0 < x) : 0 < deriv ramp x := by
  have hd : HasDerivAt ramp (1 * smoothTransition x + x * deriv smoothTransition x) x :=
    (hasDerivAt_id x).mul
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  rw [hd.deriv]
  have h1 := smoothTransition.pos_of_pos h
  have h2 : 0 ≤ deriv smoothTransition x := smoothTransition.monotone.deriv_nonneg
  nlinarith

lemma ramp_strictMonoOn : StrictMonoOn ramp (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_ramp.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx
    exact deriv_ramp_pos hx

lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_or_gt x 0 with h | h
  · exact (ramp_of_nonpos h).ge
  · exact mul_nonneg h.le (smoothTransition.nonneg x)

@[fun_prop]
lemma contDiff_legHeight : ContDiff ℝ ∞ legHeight := by unfold legHeight; fun_prop

lemma legHeight_neg (t : ℝ) : legHeight (-t) = legHeight t := by
  simp [legHeight, add_comm]

lemma legHeight_of_nonneg {t : ℝ} (h : 0 ≤ t) : legHeight t = -ramp (t - 1) / 4 := by
  rw [legHeight, ramp_of_nonpos (show -t - 1 ≤ 0 by linarith), add_zero]

lemma legHeight_eq_abs (t : ℝ) : legHeight t = -ramp (|t| - 1) / 4 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, legHeight_of_nonneg h]
  · rw [abs_of_nonpos h, ← legHeight_neg, legHeight_of_nonneg (by linarith)]

lemma legHeight_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : legHeight t = 0 := by
  simp [legHeight_eq_abs, ramp_of_nonpos (show |t| - 1 ≤ 0 by linarith)]

lemma legHeight_of_two_le {t : ℝ} (h : 2 ≤ |t|) : legHeight t = -(|t| - 1) / 4 := by
  rw [legHeight_eq_abs, ramp_of_one_le (by linarith)]

lemma legHeight_nonpos (t : ℝ) : legHeight t ≤ 0 := by
  rw [legHeight_eq_abs]; linarith [ramp_nonneg (|t| - 1)]

lemma lt_legHeight {R t : ℝ} (hR : 2 ≤ R) (h : |t| < R) : -(R - 1) / 4 < legHeight t := by
  rw [legHeight_eq_abs]
  rcases le_or_gt |t| 1 with h1 | h1
  · rw [ramp_of_nonpos (by linarith)]; linarith
  · have := ramp_strictMonoOn (show |t| - 1 ∈ Ici 0 by simp; linarith)
      (show R - 1 ∈ Ici 0 by simp; linarith) (by linarith)
    rw [ramp_of_one_le (show 1 ≤ R - 1 by linarith)] at this
    linarith

lemma legHeight_eq_cases {s t : ℝ} (h : legHeight s = legHeight t) :
    (|s| ≤ 1 ∧ |t| ≤ 1) ∨ s = t ∨ (1 < |t| ∧ s = -t) := by
  rw [legHeight_eq_abs, legHeight_eq_abs] at h
  have hr : ramp (|s| - 1) = ramp (|t| - 1) := by linarith
  have key : ∀ a b : ℝ, ramp (a - 1) = ramp (b - 1) → 1 < b → a = b := fun a b e hb => by
    rcases le_or_gt a 1 with ha | ha
    · rw [ramp_of_nonpos (by linarith)] at e
      have := ramp_strictMonoOn self_mem_Ici (show b - 1 ∈ Ici 0 by simp; linarith)
        (show (0 : ℝ) < b - 1 by linarith)
      rw [ramp_of_nonpos le_rfl] at this
      linarith
    · linarith [ramp_strictMonoOn.injOn (show a - 1 ∈ Ici 0 by simp; linarith)
        (show b - 1 ∈ Ici 0 by simp; linarith) e]
  rcases le_or_gt |t| 1 with ht | ht
  · rcases le_or_gt |s| 1 with hs | hs
    · exact .inl ⟨hs, ht⟩
    · exact absurd (key _ _ hr.symm hs) (by linarith)
  · rcases abs_eq_abs.1 (key _ _ hr ht) with e | e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨ht, e⟩)

lemma deriv_legHeight_of_one_lt {t : ℝ} (h : 1 < t) :
    deriv legHeight t < 0 ∧ 0 < deriv legHeight (-t) := by
  have hd : ∀ x, HasDerivAt ramp (deriv ramp x) x := fun x =>
    (contDiff_ramp.differentiable (by simp) x).hasDerivAt
  have h0 : deriv ramp (-t - 1) = 0 := by
    have : ramp =ᶠ[𝓝 (-t - 1)] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (show -t - 1 < 0 by linarith)] with y hy
      exact ramp_of_nonpos hy.le
    rw [this.deriv_eq, deriv_const]
  have hL : ∀ x, HasDerivAt legHeight
      (-(deriv ramp (x - 1) * 1 + deriv ramp (-x - 1) * -1) / 4) x := fun x =>
    ((((hd _).comp x ((hasDerivAt_id x).sub_const 1)).add
      ((hd _).comp x ((hasDerivAt_id x).neg.sub_const 1))).neg.div_const 4)
  have := deriv_ramp_pos (show 0 < t - 1 by linarith)
  rw [(hL t).deriv, (hL (-t)).deriv, neg_neg, h0]
  constructor <;> linarith

lemma deriv_legHeight_ne_zero {t : ℝ} (h : 1 < |t|) : deriv legHeight t ≠ 0 := by
  rcases lt_abs.1 h with h1 | h1
  · exact (deriv_legHeight_of_one_lt h1).1.ne
  · simpa using (deriv_legHeight_of_one_lt h1).2.ne'

@[fun_prop]
lemma contDiff_progress : ContDiff ℝ ∞ progress :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma progress_nonneg (t : ℝ) : 0 ≤ progress t := smoothTransition.nonneg _

lemma progress_le_one (t : ℝ) : progress t ≤ 1 := smoothTransition.le_one _

lemma progress_of_le {t : ℝ} (h : t ≤ -2) : progress t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma progress_of_ge {t : ℝ} (h : 2 ≤ t) : progress t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma hasDerivAt_progress (t : ℝ) :
    HasDerivAt progress (deriv smoothTransition ((t + 2) / 4) * (1 / 4)) t :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
    (((hasDerivAt_id t).add_const 2).div_const 4)

lemma deriv_progress_pos {t : ℝ} (h : |t| < 2) : 0 < deriv progress t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [(hasDerivAt_progress t).deriv]
  exact mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)

lemma progress_strictMonoOn : StrictMonoOn progress (Icc (-2) 2) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_progress.continuous.continuousOn fun x hx =>
    deriv_progress_pos (abs_lt.2 ⟨by simpa using (interior_Icc (α := ℝ) ▸ hx).1,
      by simpa using (interior_Icc (α := ℝ) ▸ hx).2⟩)

@[fun_prop]
lemma contDiff_side : ContDiff ℝ ∞ side := by
  unfold side
  exact (smoothTransition.contDiff.comp (by fun_prop)).sub
    (smoothTransition.contDiff.comp (by fun_prop))

lemma side_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : side t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [side, smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

lemma side_of_two_le {t : ℝ} (h : 2 ≤ t) : side t = 1 := by
  simp [side, smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
    smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

lemma side_of_le_neg_two {t : ℝ} (h : t ≤ -2) : side t = -1 := by
  simp [side, smoothTransition.one_of_one_le (show 1 ≤ -t - 1 by linarith),
    smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

lemma abs_side_lt_one {t : ℝ} (h : |t| < 2) : |side t| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have a := smoothTransition.lt_one_of_lt_one (show t - 1 < 1 by linarith)
  have b := smoothTransition.lt_one_of_lt_one (show -t - 1 < 1 by linarith)
  have a0 := smoothTransition.nonneg (t - 1)
  have b0 := smoothTransition.nonneg (-t - 1)
  rw [side, abs_lt]
  constructor <;> linarith

/-- The side never points against the descent of the level. -/
lemma deriv_legHeight_mul_side (t : ℝ) : deriv legHeight t * side t ≤ 0 := by
  rcases le_or_gt |t| 1 with h | h
  · simp [side_of_abs_le_one h]
  rcases lt_abs.1 h with h1 | h1
  · refine mul_nonpos_of_nonpos_of_nonneg (deriv_legHeight_of_one_lt h1).1.le ?_
    rw [side, smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith), sub_zero]
    exact smoothTransition.nonneg _
  · refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
    · simpa using (deriv_legHeight_of_one_lt h1).2.le
    · rw [side, smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith), zero_sub]
      exact neg_nonpos.2 (smoothTransition.nonneg _)

/-! ### Tips -/

/-- A tip of half length `R`: an arc of space at the levels of a tip that is immersed, nowhere
tangent to its framing and meets no translate of itself by whole turns. -/
structure IsTip (R : ℝ) (β : ℝ → Space × Space) : Prop where
  smooth : ContDiff ℝ ∞ β
  level : ∀ t, (β t).1 2 = legHeight t
  independent : ∀ t, |t| < R → LinearIndependent ℝ ![deriv (fun u => (β u).1) t, (β t).2]
  injective : ∀ s t, |s| < R → |t| < R → legHeight s = legHeight t →
    (∀ k : Fin 2, ∃ m : ℤ, (β s).1 k.castSucc = (β t).1 k.castSucc + m) → s = t

lemma contDiff_tipFrame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f a t : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun p => tipFrame (f p) (a p) (t p) := by
  have hs : ContDiff ℝ ∞ fun p => side (t p) := contDiff_side.comp ht
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [tipFrame] <;> fun_prop

lemma contDiff_point {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a b c : P → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p => (!₂[a p, b p, c p] : Space) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simpa

lemma contDiff_tipArc {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {γ : P → ℝ → ℝ × ℝ}
    {f : P → ℝ} {θ : P → ℝ → ℝ} (hγ : ContDiff ℝ ∞ fun q : P × ℝ => γ q.1 q.2)
    (hf : ContDiff ℝ ∞ f) (hθ : ContDiff ℝ ∞ fun q : P × ℝ => θ q.1 q.2) :
    ContDiff ℝ ∞ fun q : P × ℝ => tipArc (γ q.1) (f q.1) (θ q.1) q.2 :=
  (contDiff_point hγ.fst hγ.snd (contDiff_legHeight.comp contDiff_snd)).prodMk
    (contDiff_tipFrame (hf.comp contDiff_fst) hθ contDiff_snd)

lemma hasDerivAt_point {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun u => (!₂[a u, b u, c u] : Space)) !₂[a', b', c'] t := by
  have h : HasDerivAt (fun u => ![a u, b u, c u]) ![a', b', c'] t :=
    hasDerivAt_pi.2 fun k => by fin_cases k <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

/-- The velocity and the framing of a tip are independent when in the middle the framing is
vertical over a regular path and nearer the legs the path moves in the direction of the tip. -/
lemma linearIndependent_tip {φ a t : ℝ} {w : ℝ × ℝ}
    (h : |t| < 2 → (|t| ≤ 1 ∧ a = 0 ∧ w ≠ 0) ∨
      ∃ lam : ℝ, 0 < lam ∧ w = (lam * cos φ, lam * sin φ)) :
    LinearIndependent ℝ ![(!₂[w.1, w.2, deriv legHeight t] : Space), tipFrame φ a t] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have e0 : x * w.1 + y * (cos a * side t * cos φ - sin a * sin φ) = 0 := by
    simpa [tipFrame] using congrArg (fun v : Space => v 0) hxy
  have e1 : x * w.2 + y * (cos a * side t * sin φ + sin a * cos φ) = 0 := by
    simpa [tipFrame] using congrArg (fun v : Space => v 1) hxy
  have e2 : x * deriv legHeight t + y * (cos a * (1 - side t ^ 2)) = 0 := by
    simpa [tipFrame] using congrArg (fun v : Space => v 2) hxy
  have hcs := sin_sq_add_cos_sq φ
  have hca := sin_sq_add_cos_sq a
  rcases lt_or_ge |t| 2 with ht | ht
  · rcases h ht with ⟨h1, rfl, hw⟩ | ⟨lam, hlam, rfl⟩
    · have hy : x * deriv legHeight t + y = 0 := by simpa [side_of_abs_le_one h1] using e2
      obtain rfl : x = 0 := by
        by_contra hx
        simp [side_of_abs_le_one h1, hx] at e0 e1
        exact hw (Prod.ext e0 e1)
      exact ⟨rfl, by linarith⟩
    · have eD : x * lam + y * cos a * side t = 0 := by
        linear_combination cos φ * e0 + sin φ * e1 -
          (x * lam + y * cos a * side t) * hcs
      have eN : y * sin a = 0 := by
        linear_combination -sin φ * e0 + cos φ * e1 - y * sin a * hcs
      have hdet : 0 < lam * (1 - side t ^ 2) - deriv legHeight t * side t := by
        have h2 : 0 < 1 - side t ^ 2 := by
          have := abs_side_lt_one ht
          nlinarith [sq_abs (side t), abs_nonneg (side t)]
        linarith [mul_pos hlam h2, deriv_legHeight_mul_side t]
      have eC : y * cos a = 0 := (mul_eq_zero.1 (show y * cos a *
          (lam * (1 - side t ^ 2) - deriv legHeight t * side t) = 0 by
        linear_combination lam * e2 - deriv legHeight t * eD)).resolve_right hdet.ne'
      have hy : y = 0 := by linear_combination sin a * eN + cos a * eC - y * hca
      refine ⟨(mul_eq_zero.1 (show x * lam = 0 by
        linear_combination eD - side t * eC)).resolve_right hlam.ne', hy⟩
  · have hs : side t ^ 2 = 1 := by
      rcases le_abs.1 ht with h' | h'
      · simp [side_of_two_le h']
      · simp [side_of_le_neg_two (show t ≤ -2 by linarith)]
    obtain rfl : x = 0 := by
      rw [hs] at e2
      exact (mul_eq_zero.1 (show x * deriv legHeight t = 0 by linarith)).resolve_right
        (deriv_legHeight_ne_zero (by linarith))
    refine ⟨rfl, (pow_eq_zero_iff two_ne_zero).1 ?_⟩
    linear_combination
      (y * (cos a * side t * cos φ - sin a * sin φ)) * e0 +
      (y * (cos a * side t * sin φ + sin a * cos φ)) * e1 -
      y ^ 2 * (cos a ^ 2 * side t ^ 2 + sin a ^ 2) * hcs - y ^ 2 * cos a ^ 2 * hs - y ^ 2 * hca

/-- A tip over a path is a tip when the path moves in the direction of the tip except in the
middle, where the framing is vertical, and never meets a translate of itself at one level. -/
lemma isTip_tipArc {R φ : ℝ} {γ : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hθ : ContDiff ℝ ∞ θ)
    (hv : ∀ t, |t| < 2 → (|t| ≤ 1 ∧ θ t = 0 ∧ deriv γ t ≠ 0) ∨
      ∃ lam : ℝ, 0 < lam ∧ deriv γ t = (lam * cos φ, lam * sin φ))
    (hinj : ∀ s t, |s| < R → |t| < R → legHeight s = legHeight t →
      (∃ m : ℤ, (γ s).1 = (γ t).1 + m) → (∃ n : ℤ, (γ s).2 = (γ t).2 + n) → s = t) :
    IsTip R (tipArc γ φ θ) where
  smooth := (contDiff_point hγ.fst hγ.snd contDiff_legHeight).prodMk
    (contDiff_tipFrame contDiff_const hθ contDiff_id)
  level t := by simp [tipArc]
  independent t _ := by
    have hg := (hγ.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun u => (tipArc γ φ θ u).1)
        !₂[(deriv γ t).1, (deriv γ t).2, deriv legHeight t] t :=
      hasDerivAt_point ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg)
        (contDiff_legHeight.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv]
    exact linearIndependent_tip (hv t)
  injective s t hs ht hL hk := hinj s t hs ht hL
    (by simpa [tipArc] using hk 0) (by simpa [tipArc] using hk 1)

lemma abs_legHeight_lt_one {R t : ℝ} (hR : 2 ≤ R) (hR' : R ≤ 4) (h : |t| ≤ R) :
    |legHeight t| < 1 := by
  rw [abs_lt]
  refine ⟨?_, (legHeight_nonpos t).trans_lt one_pos⟩
  have := lt_legHeight (R := R + 1 / 2) (by linarith) (show |t| < R + 1 / 2 by linarith)
  linarith


variable [IsManifold I ∞ M]

/-- The relations that filling the inner side of a shell gives a linear functional: next to a
link below the middle height, a meridian counts as a trivial circle and a curve that winds once
in both directions as the longitude with one more twist. -/
structure ShellRelations [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type*}
    [CommRing R] {A : Rˣ} {W : Type*} [AddCommGroup W] [Module R W]
    (ι : Torus × openUnitInterval → M) (G : SkeinModule o R A →ₗ[R] W) : Prop where
  disc : ∀ (c : ℝ × ℝ) (L L' : FramedLink I M), Disjoint L.image (cap ι 1) →
    L'.support = L.support ∪ range (fun t => shellFramed I ι (shellLine (0, 1) c t)) →
    G (SkeinModule.mk o R A L') =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • G (SkeinModule.mk o R A L)
  framed : ∀ (c : ℝ × ℝ) (L L₁ L₀ : FramedLink I M), Disjoint L.image (cap ι 1) →
    L₁.support = L.support ∪ range (fun t => shellFramed I ι (shellLine (1, 1) c t)) →
    L₀.support = L.support ∪ range (fun t => shellFramed I ι (shellLine (1, 0) c t)) →
    G (SkeinModule.mk o R A L₁) = (-(A : R) ^ 3) • G (SkeinModule.mk o R A L₀)

variable {ι : Torus × openUnitInterval → M}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (hd : ∀ q, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι q))

omit [IsManifold I ∞ M] in
include hs in
lemma shellFramed_eq (q : Space × Space) :
    shellFramed I ι q = tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι
      (framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint q) :=
  tangentMap_comp_at _ (hs.mdifferentiableAt (by simp))
    (contMDiff_shellPoint.mdifferentiableAt (by simp))

omit [IsManifold I ∞ M] in
include hs in
/-- A shell does not see whole turns of the angles. -/
lemma shellFramed_congr {x y v : Space} (h : shellPoint x = shellPoint y) :
    shellFramed I ι (x, v) = shellFramed I ι (y, v) := by
  rw [shellFramed_eq hs, shellFramed_eq hs, tangentMap_shellPoint_congr h]

omit [IsManifold I ∞ M] in
lemma proj_shellFramed (q : Space × Space) :
    (shellFramed I ι q).proj = ι (shellPoint q.1) := rfl

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
include hi in
lemma mem_cap_iff {R : ℝ} {x : Space} (h : |x 2| ≤ 1) :
    ι (shellPoint x) ∈ cap ι R ↔ -(R - 1) / 4 < x 2 := by
  rw [cap, hi.mem_set_image]
  show Window.height _ < ((toHeight (Window.height (squash (x 2)))) : ℝ) ↔ _
  rw [Torus.coe_toHeight (height_squash_mem _), Torus.squash_eq_self h]
  simp only [Window.height]
  constructor <;> intro <;> linarith

include hs hi hd in
/-- A tip in a shell is an arc in its cap. -/
lemma IsTip.isArc {R : ℝ} {β : ℝ → Space × Space} (h : IsTip R β) (hR : 2 ≤ R) (hR' : R ≤ 4) :
    IsArc (cap ι R) R fun t => shellFramed I ι (β t) := by
  have hφ : ContMDiff (𝓡 3) I ∞ (ι ∘ shellPoint) := hs.comp contMDiff_shellPoint
  have himm : ∀ p, Function.Injective (mfderiv (𝓡 3) I (ι ∘ shellPoint) p) := fun p => by
    rw [mfderiv_comp p (hs.mdifferentiableAt (by simp))
      (contMDiff_shellPoint.mdifferentiableAt (by simp))]
    exact (hd _).comp (injective_mfderiv_shellPoint p)
  have habs : ∀ t, |t| ≤ R → |(β t).1 2| ≤ 1 := fun t ht => by
    rw [h.level]; exact (abs_legHeight_lt_one hR hR' ht).le
  refine ⟨fun σ hσ => ⟨((LineKink.contMDiff_framed hφ).comp h.smooth.contMDiff) σ, ?_⟩,
    (hφ.continuous.comp h.smooth.fst.continuous), fun σ hσ => ?_, fun σ hσ => ?_, ?_⟩
  · exact LineKink.linearIndependent_framed hφ himm
      ((h.smooth.fst.differentiable (by simp) σ).hasDerivAt) (h.independent σ (abs_lt.2 hσ))
  · rw [proj_shellFramed, mem_cap_iff hi (habs σ (abs_lt.2 hσ).le), h.level]
    exact lt_legHeight hR (abs_lt.2 hσ)
  · rw [proj_shellFramed, mem_cap_iff hi (habs σ hσ.le), h.level,
      legHeight_of_two_le (by linarith), hσ]
    exact lt_irrefl _
  · intro s hs' t ht e
    obtain ⟨hk, hlev⟩ := shellPoint_eq_iff.1 (hi e)
    rw [h.level, h.level] at hlev
    exact h.injective s t (abs_lt.2 hs') (abs_lt.2 ht) hlev fun k => by
      fin_cases k
      exacts [hk.1, hk.2]

include hs hi hd in
/-- A smooth family of tips with the same framed legs in a shell is a family of arcs. -/
lemma isArcFamily_tip {R : ℝ} (hR : 2 ≤ R) (hR' : R ≤ 4) {β : ℝ × ℝ → Space × Space}
    (hβ : ContDiff ℝ ∞ β) (htip : ∀ s, IsTip R fun t => β (s, t))
    (hend : ∀ s t, R - 1 / 4 ≤ |t| → shellPoint (β (s, t)).1 = shellPoint (β (0, t)).1 ∧
      (β (s, t)).2 = (β (0, t)).2) :
    IsArcFamily (cap ι R) R fun p => shellFramed I ι (β p) where
  smooth := (LineKink.contMDiff_framed (hs.comp contMDiff_shellPoint)).comp hβ.contMDiff
  isArc s := (htip s).isArc hs hi hd hR hR'
  ends s σ hσ := by
    obtain ⟨e1, e2⟩ := hend s σ hσ
    rw [← Prod.mk.eta (p := β (s, σ)), ← Prod.mk.eta (p := β (0, σ)), e2]
    exact shellFramed_congr hs e1

end Canon.Skein.ShellTip
