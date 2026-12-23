import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Other.Proofs.Skein.SolidTorus
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# Meridians and parallels in the solid torus

Links in the open solid torus are given by curves and framing vectors in its universal cover. A
framed meridian circle is the trivial circle, and parallels at increasing distances from the core,
twisted alike, are isotopic to the standard parallels of the core.
-/

noncomputable section

open Module Real Set
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

open Skein (IsPositiveEmbedding vertical unknotModel localPiece modelBox)

/-- The image of a point and a vector of the cover. -/
def coverPoint (x w : ℝ × ℂ) : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover ⟨x, w⟩

/-- A point and vector of the cover only matter modulo the deck translations. -/
lemma coverPoint_congr {x y : ℝ × ℂ} (h : cover x = cover y) (w : ℝ × ℂ) :
    coverPoint x w = coverPoint y w := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
  have hx : x = y + ((m * (2 * π) : ℝ), (0 : ℂ)) :=
    Prod.ext (by simp; linarith) (by simpa [cover] using h₂)
  have hshift : cover ∘ (fun z : ℝ × ℂ => z + ((m * (2 * π) : ℝ), (0 : ℂ))) = cover :=
    funext fun z => Prod.ext (by simp [cover, Circle.exp_add]) (by simp [cover])
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (fun z : ℝ × ℂ => z + ((m * (2 * π) : ℝ), (0 : ℂ))) y
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have hc := (contMDiff_cover.mdifferentiableAt (by simp)
    (x := y + ((m * (2 * π) : ℝ), (0 : ℂ)))).hasMFDerivAt.comp y hd
  rw [hshift] at hc
  subst hx
  exact Bundle.TotalSpace.ext h (heq_of_eq (congrArg (fun f => f w) hc.mfderiv).symm)

/-- Smooth points and vectors of the cover give a smooth map to the tangent bundle. -/
lemma contMDiff_coverPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X W : P → ℝ × ℂ} (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W) :
    ContMDiff 𝓘(ℝ, P) ((𝓡 1).prod 𝓘(ℝ, ℂ)).tangent ∞ fun p => coverPoint (X p) (W p) := by
  have h : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
      fun p => ((X p, W p) : ModelProd (ℝ × ℂ) (ℝ × ℂ)) := hX.contMDiff.prodMk hW.contMDiff
  erw [chartedSpaceSelf_prod] at h
  exact (contMDiff_cover.contMDiff_tangentMap (by simp)).comp
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h)

/-- Curves in the cover with framing vectors along them that give a framed link in the solid
torus. -/
structure IsCoverLink {n : ℕ} (X W : Fin n → ℝ → ℝ × ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (X i)
  smooth_framing : ∀ i, ContDiff ℝ ∞ (W i)
  periodic : ∀ i t, cover (X i (t + 1)) = cover (X i t)
  periodic_framing : ∀ i t, W i (t + 1) = W i t
  injective : ∀ i j s t, cover (X i s) = cover (X j t) → i = j ∧ ∃ k : ℤ, t = s + k
  independent : ∀ i t, LinearIndependent ℝ ![deriv (X i) t, W i t]

/-- Curves in the cover with framings give bands of a framed link. -/
lemma IsCoverLink.isFramedLinkBand {n : ℕ} {X W : Fin n → ℝ → ℝ × ℂ} (h : IsCoverLink X W) :
    IsFramedLinkBand fun i t => coverPoint (X i t) (W i t) := by
  refine ⟨fun i => contMDiff_coverPoint (h.smooth i) (h.smooth_framing i), fun i t => ?_,
    fun i j s t hst => h.injective i j s t hst, fun i t => ?_⟩
  · simp only [h.periodic_framing i t]
    exact coverPoint_congr (h.periodic i t) _
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (X i) t :=
      ((h.smooth i).differentiable (by simp) t).mdifferentiableAt
    have hv : curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun u => (coverPoint (X i u) (W i u)).proj) t =
        differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (X i t) (deriv (X i) t) := by
      show mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ X i) t (1 : ℝ) = _
      rw [mfderiv_comp t (contMDiff_cover.mdifferentiableAt (by simp)) hd, mfderiv_eq_fderiv]
      exact congrArg (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (X i t))
        (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := X i) (x := t))
    rw [hv]
    set D := differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (X i t)
    have := (h.independent i t).map' D.toLinearMap
      (LinearMap.ker_eq_bot.2 (bijective_differential_cover _).injective)
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 1) × ℂ) ![D (deriv (X i) t), D (W i t)]
    rwa [show (![D (deriv (X i) t), D (W i t)] : Fin 2 → EuclideanSpace ℝ (Fin 1) × ℂ) =
      D.toLinearMap ∘ ![deriv (X i) t, W i t] by funext j; fin_cases j <;> rfl]

/-- The framed link given in the cover. -/
def coverLink {n : ℕ} {X W : Fin n → ℝ → ℝ × ℂ} (h : IsCoverLink X W) :
    FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  ⟨n, fun i t => coverPoint (X i t) (W i t), h.isFramedLinkBand⟩

/-- The support of a link given in the cover. -/
lemma support_coverLink {n : ℕ} {X W : Fin n → ℝ → ℝ × ℂ} (h : IsCoverLink X W) :
    (coverLink h).support = ⋃ i, range fun t => coverPoint (X i t) (W i t) := rfl

/-- A smooth family in the cover is an isotopy. -/
lemma isIsotopic_coverLink {n : ℕ} {X W X' W' : Fin n → ℝ → ℝ × ℂ} {h : IsCoverLink X W}
    {h' : IsCoverLink X' W'} (Y V : Fin n → ℝ × ℝ → ℝ × ℂ) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsCoverLink (fun i t => Y i (u, t)) fun i t => V i (u, t))
    (h0 : ∀ i t, Y i (0, t) = X i t ∧ V i (0, t) = W i t)
    (h1 : ∀ i t, Y i (1, t) = X' i t ∧ V i (1, t) = W' i t) :
    (coverLink h).IsIsotopic (coverLink h') := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (a p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun i p => coverPoint (Y i (a p.1, p.2)) (V i (a p.1, p.2)),
    fun i => contMDiff_coverPoint ((hY i).comp ha') ((hV i).comp ha'),
    fun s => (hlink _ (ha s)).isFramedLinkBand, fun i t => ?_, fun i t => ?_⟩
  · simp only [a, Real.smoothTransition.zero, h0 i t]
    rfl
  · simp only [a, Real.smoothTransition.one, h1 i t]
    rfl

/-- The direction at angle `2πβt`. -/
def turn (β : ℤ) (t : ℝ) : ℂ := Complex.exp ((β * (2 * π) * Complex.I : ℂ) * t)

/-- The turning direction has period one. -/
lemma turn_add_one (β : ℤ) (t : ℝ) : turn β (t + 1) = turn β t := by
  simp only [turn, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
  rw [mul_assoc (β : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The turning direction is smooth. -/
lemma contDiff_turn (β : ℤ) : ContDiff ℝ ∞ (turn β) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- The derivative of the turning direction. -/
lemma hasDerivAt_turn (β : ℤ) (t : ℝ) :
    HasDerivAt (turn β) (turn β t * (β * (2 * π) * Complex.I)) t := by
  exact ((((hasDerivAt_id t).ofReal_comp).const_mul
    (β * (2 * π) * Complex.I : ℂ)).cexp).congr_deriv (by simp [turn])

/-- The curve of `β` turns at distance `r` from the core while going `α` times along it. -/
def windingCurve (α β : ℤ) (r t : ℝ) : ℝ × ℂ := (2 * π * (α * t), (r : ℂ) * turn β t)

/-- A framing vector turning with the curve. -/
def windingFraming (β : ℤ) (η : ℝ) (w : ℂ) (t : ℝ) : ℝ × ℂ := (η, w * turn β t)

/-- A winding curve is smooth. -/
lemma contDiff_windingCurve (α β : ℤ) (r : ℝ) : ContDiff ℝ ∞ (windingCurve α β r) :=
  (contDiff_const.mul (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.mul (contDiff_turn β))

/-- A winding framing is smooth. -/
lemma contDiff_windingFraming (β : ℤ) (η : ℝ) (w : ℂ) :
    ContDiff ℝ ∞ (windingFraming β η w) :=
  contDiff_const.prodMk (contDiff_const.mul (contDiff_turn β))

/-- The velocity of a winding curve. -/
lemma deriv_windingCurve (α β : ℤ) (r t : ℝ) : deriv (windingCurve α β r) t =
    (2 * π * α, (r : ℂ) * (turn β t * (β * (2 * π) * Complex.I))) := by
  refine ((((hasDerivAt_id t).const_mul (α : ℝ)).const_mul (2 * π)).prodMk
    ((hasDerivAt_turn β t).const_mul (r : ℂ))).deriv.trans ?_
  simp

/-- A winding curve closes up in the solid torus. -/
lemma cover_windingCurve_add_one (α β : ℤ) (r t : ℝ) :
    cover (windingCurve α β r (t + 1)) = cover (windingCurve α β r t) := by
  refine Prod.ext ?_ (by simp [cover, windingCurve, turn_add_one])
  refine Circle.exp_eq_exp.2 ⟨α, ?_⟩
  simp [windingCurve]
  ring

/-- Parallels with `β` turns about the core, at distinct signed distances. -/
lemma isCoverLink_parallel {n : ℕ} (β : ℤ) {r : Fin n → ℝ} (hr : Function.Injective r)
    {w : Fin n → ℂ} (hw : ∀ i, w i ≠ 0) :
    IsCoverLink (fun i => windingCurve 1 β (r i)) fun i => windingFraming β 0 (w i) := by
  refine ⟨fun i => contDiff_windingCurve _ _ _, fun i => contDiff_windingFraming _ _ _,
    fun i => cover_windingCurve_add_one _ _ _, fun i t => by simp [windingFraming, turn_add_one],
    fun i j s t h => ?_, fun i t => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * (((1 : ℤ) : ℝ) * s)) =
      Circle.exp (2 * π * (((1 : ℤ) : ℝ) * t)) from h₁)
    have hts : s = t + m := by
      simp at hm
      nlinarith [Real.pi_pos]
    have ht : turn β s = turn β t := by
      rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨β * m, by rw [hts]; push_cast; ring⟩
    simp only [cover, windingCurve, ht] at h₂
    refine ⟨hr (Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h₂)),
      -m, by push_cast; linarith⟩
  · rw [deriv_windingCurve, LinearIndependent.pair_iff]
    intro a b hab
    simp only [windingFraming, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero] at hab
    obtain rfl : a = 0 := by simpa [pi_ne_zero] using hab.1
    exact ⟨rfl, by simpa [turn, hw i] using hab.2⟩

/-- A meridian circle, framed in the plane through the direction of the core and the radius. -/
lemma isCoverLink_meridian {r η w : ℝ} (hr : 0 < r) (hw : η ≠ 0 ∨ w ≠ 0) :
    IsCoverLink (n := 1) (fun _ => windingCurve 0 1 r) fun _ => windingFraming 1 η (w : ℂ) := by
  refine ⟨fun i => contDiff_windingCurve _ _ _, fun i => contDiff_windingFraming _ _ _,
    fun i => cover_windingCurve_add_one _ _ _, fun i t => by simp [windingFraming, turn_add_one],
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun i t => ?_⟩
  · have h₂ : turn 1 t = turn 1 s := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
      (show (r : ℂ) * turn 1 t = r * turn 1 s from (congrArg Prod.snd h).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h₂
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    nlinarith [Real.pi_pos]
  · rw [deriv_windingCurve, LinearIndependent.pair_iff]
    intro a b hab
    simp only [windingFraming, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Int.cast_zero,
      mul_zero, smul_eq_mul, zero_add] at hab
    obtain ⟨h₁, h₂⟩ := hab
    simp only [Complex.real_smul] at h₂
    have h₃ : ((a : ℂ) * r * (2 * π * Complex.I) + b * w) * turn 1 t = 0 := by
      rw [← h₂]; push_cast; ring
    have h₄ := (mul_eq_zero.1 h₃).resolve_right (Complex.exp_ne_zero _)
    simp [Complex.ext_iff, hr.ne', pi_ne_zero] at h₄
    refine ⟨h₄.2, ?_⟩
    rcases hw with hw | hw
    · exact (mul_eq_zero.1 h₁).resolve_right hw
    · exact h₄.1.resolve_right hw

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Parallels at increasing distances, twisted alike, have the class of the standard ones. -/
theorem mk_parallel {n : ℕ} (β : ℤ) {r : Fin n → ℝ} (hr : StrictMono r)
    {w : Fin n → ℂ} (hw : ∀ i, w i ≠ 0) :
    SkeinModule.mk orientation R A (coverLink (isCoverLink_parallel β hr.injective hw)) =
      SkeinModule.mk orientation R A (framedParallelCores β n) := by
  have hnat : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i j h => by simpa using h
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _
    (coverLink (isCoverLink_parallel β hnat.injective (w := fun _ => 1) fun _ => one_ne_zero)) _
    ?_ (FramedLink.isIsotopic_of_support_eq ?_))
  · refine isIsotopic_coverLink
      (fun i p => windingCurve 1 β ((1 - p.1) * r i + p.1 * (i : ℕ)) p.2)
      (fun i p => windingFraming β 0 (w i * Complex.exp (-(p.1 : ℂ) * Complex.log (w i))) p.2)
      (fun i => ?_) (fun i => ?_)
      (fun u hu => isCoverLink_parallel β (r := fun i => (1 - u) * r i + u * (i : ℕ))
        (w := fun i => w i * Complex.exp (-(u : ℂ) * Complex.log (w i))) ?_ fun i => ?_)
      (fun i t => ⟨by simp, by simp⟩) fun i t => ⟨by simp, ?_⟩
    · exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).prodMk
        ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
          contDiff_const).add (contDiff_fst.mul contDiff_const))).mul
          ((contDiff_turn β).comp contDiff_snd))
    · exact contDiff_const.prodMk ((contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
        contDiff_fst).neg.mul contDiff_const).cexp)).mul ((contDiff_turn β).comp contDiff_snd))
    · refine StrictMono.injective fun i j hij => ?_
      have h1 := hr hij
      have h2 := hnat hij
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simpa using h2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left h2.le hu.1)
    · exact mul_ne_zero (hw i) (Complex.exp_ne_zero _)
    · simp [Complex.exp_neg, Complex.exp_log (hw i), mul_inv_cancel₀ (hw i)]
  · refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    let L : ℝ × ℝ → ℝ × ℂ := fun x => (2 * π * x.1, (((i : ℕ) + x.2 : ℝ) : ℂ) * turn β x.1)
    have hL : ContDiff ℝ ∞ L := (contDiff_const.mul contDiff_fst).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_snd)).mul
        ((contDiff_turn β).comp contDiff_fst))
    have hfun : coreRibbon β i = cover ∘ L := by
      funext x
      simp only [coreRibbon, Function.comp_apply, cover, L, coe_exp_zpow]
      rfl
    have hd : fderiv ℝ L (t, 0) (0, 1) = (0, turn β t) := by
      have hline : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
      have h := (hL.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline rfl
      refine h.unique ?_
      have h2 : HasDerivAt (fun s : ℝ => (((i : ℕ) + s : ℝ) : ℂ) * turn β t) (turn β t) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (((i : ℕ) : ℝ))).ofReal_comp).mul_const
          _).congr_deriv (by simp)
      exact (hasDerivAt_const (0 : ℝ) (2 * π * t)).prodMk h2
    show coverPoint _ _ = tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreRibbon β i)
      ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩
    rw [hfun, tangentMap_comp (contMDiff_cover.mdifferentiable (by simp))
      (hL.contMDiff.mdifferentiable (by simp))]
    refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover)
      (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
    · simp [windingCurve, L, tangentMap]
    · show _ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) L (t, 0) ((0, 1) : ℝ × ℝ)
      rw [mfderiv_eq_fderiv]
      refine Eq.trans ?_ hd.symm
      exact Prod.ext (by simp [windingFraming]) (by simp [windingFraming])

/-- Parallels of the core with any two numbers of turns differ by a power of `-A³`. -/
theorem exists_mk_framedParallelCores_one (β β' : ℤ) :
    ∃ c : R, SkeinModule.mk orientation R A (framedParallelCores β 1) =
      c • SkeinModule.mk orientation R A (framedParallelCores β' 1) := by
  obtain ⟨k, hk⟩ := Skein.mk_isFramingMultiple_of_curve_eq (A := A) orientation R finrank_torus
    (framedParallelCores β 1) (framedParallelCores β' 1) (Equiv.refl _) fun i t => by
      show (coreBand β' 1 i t).proj = (coreBand β 1 i t).proj
      simp [coreBand, tangentMap, coreRibbon, Fin.val_eq_zero i]
  exact ⟨_, hk⟩

/-- A chart of a ball about the unit meridian circle: space goes to the cover with the vertical
direction along the core. -/
def meridianChart (p : EuclideanSpace ℝ (Fin 3)) : Circle × ℂ :=
  cover (Skein.Torus.squash (p 2), ⟨2 * p 0, 2 * p 1⟩)

/-- The lift of `meridianChart` to the cover. -/
def meridianLift (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (Skein.Torus.squash (p 2),
    ((2 * p 0 : ℝ) : ℂ) + ((2 * p 1 : ℝ) : ℂ) * Complex.I)

/-- The chart about the meridian factors through the cover. -/
lemma meridianChart_eq : meridianChart = cover ∘ meridianLift :=
  funext fun p => congrArg cover (Prod.ext rfl (by simp [meridianLift, Complex.ext_iff]))

/-- The lifted chart about the meridian is smooth. -/
lemma contDiff_meridianLift : ContDiff ℝ ∞ meridianLift := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Skein.Torus.contDiff_squash.comp (hp 2)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hp 0))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hp 1))).mul contDiff_const))

/-- The derivative of the lifted chart about the meridian. -/
lemma fderiv_meridianLift (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ meridianLift p v = (deriv Skein.Torus.squash (p 2) * v 2,
      ((2 * v 0 : ℝ) : ℂ) + ((2 * v 1 : ℝ) : ℂ) * Complex.I) := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : HasFDerivAt meridianLift _ p :=
    (((Skein.Torus.contDiff_squash.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt
      (h₂ := Skein.Torus.squash) p (hp 2))).prodMk
      ((Complex.ofRealCLM.hasFDerivAt.comp p ((hp 0).const_mul 2)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp p ((hp 1).const_mul 2)).mul_const Complex.I))
  rw [hd.fderiv]
  simp [mul_comm]

/-- The chart about the meridian is a positively oriented embedding. -/
lemma isPositiveEmbedding_meridianChart : IsPositiveEmbedding orientation meridianChart := by
  rw [meridianChart_eq]
  have hs : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (cover ∘ meridianLift) :=
    contMDiff_cover.comp contDiff_meridianLift.contMDiff
  have hd : ∀ p, differential (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ meridianLift) p =
      (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (meridianLift p)).comp
        (fderiv ℝ meridianLift p) := fun p => by
    rw [differential, mfderiv_comp p (contMDiff_cover.mdifferentiableAt (by simp))
      (contDiff_meridianLift.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hbij : ∀ p, Function.Bijective (fderiv ℝ meridianLift p) := fun p => by
    have hinj : Function.Injective (fderiv ℝ meridianLift p) := fun v w h => by
      simp only [fderiv_meridianLift, Prod.ext_iff, Complex.ext_iff] at h
      simp [(Skein.Torus.deriv_squash_pos (p 2)).ne'] at h
      ext i
      fin_cases i
      exacts [h.2.1, h.2.2, h.1]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ meridianLift p).toLinearMap)
      (finrank_euclideanSpace_fin.trans finrank_cover.symm)).1 hinj⟩
  have hinj : Function.Injective (cover ∘ meridianLift) := by
    intro p q h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hp := abs_lt.1 (Skein.Torus.squash_abs_lt (p 2))
    have hq := abs_lt.1 (Skein.Torus.squash_abs_lt (q 2))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (Skein.Torus.squash (p 2)) =
      Circle.exp (Skein.Torus.squash (q 2)) from h₁)
    have hπ := Real.pi_gt_three
    obtain rfl : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        nlinarith
    simp [cover, meridianLift, Complex.ext_iff] at h₂
    ext i
    fin_cases i
    · exact h₂.1
    · exact h₂.2
    · exact (strictMono_of_deriv_pos Skein.Torus.deriv_squash_pos).injective (by simpa using hm)
  refine ⟨.of_continuous_injective_isOpenMap hs.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) fun p => ?_), hs, finrank_torus,
    fun p => ?_⟩
  · show Function.Bijective (differential (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ meridianLift) p)
    exact (congrArg (fun f : _ →L[ℝ] _ => Function.Bijective f) (hd p)).mpr
      ((bijective_differential_cover _).comp (hbij p))
  · obtain ⟨h', hA⟩ := preserves_orientation_cover (meridianLift p)
    rw [hd]
    refine (hA fun i => fderiv ℝ meridianLift p (EuclideanSpace.single
      (Fin.cast finrank_cover i) (1 : ℝ))).1 ?_
    rw [coverOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
      Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, coverBasis, fderiv_meridianLift]
    exact Skein.Torus.deriv_squash_pos (p 2)

/-- The unit meridian circle adds a trivial circle to the empty link. -/
lemma isTrivialCircleExtension_meridian :
    Skein.IsTrivialCircleExtension orientation (FramedLink.emptyLink _ _)
      (coverLink (isCoverLink_meridian (r := 1) (η := 1) (w := 0) one_pos (.inl one_ne_zero))) := by
  have he : (FramedLink.emptyLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)).support = ∅ :=
    iUnion_eq_empty.2 fun i => i.elim0
  refine ⟨meridianChart, isPositiveEmbedding_meridianChart, by simp [he], ?_⟩
  rw [he, empty_union, meridianChart_eq, localPiece,
    tangentMap_comp (contMDiff_cover.mdifferentiable (by simp))
      (contDiff_meridianLift.contMDiff.mdifferentiable (by simp)), support_coverLink]
  have hpt : ∀ p ∈ unknotModel ∩ modelBox, ∀ t : ℝ,
      2 * p 0 = Real.cos (2 * π * t) → 2 * p 1 = Real.sin (2 * π * t) →
      tangentMap (𝓡 3) 𝓘(ℝ, ℝ × ℂ) meridianLift ⟨p, vertical⟩ =
        ⟨windingCurve 0 1 1 t, windingFraming 1 1 ((0 : ℝ) : ℂ) t⟩ := fun p hp t h0 h1 => by
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show meridianLift p = _
      have e : turn 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
        simp [turn]; ring_nf
      rw [meridianLift, windingCurve, h0, h1, hp.1.2,
        Skein.Torus.squash_eq_self (by simp), e, Complex.exp_mul_I]
      simp
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) meridianLift p vertical = _
      rw [mfderiv_eq_fderiv]
      refine (fderiv_meridianLift p vertical).trans ?_
      have hs : deriv Skein.Torus.squash (0 : ℝ) = 1 := by
        have : Skein.Torus.squash =ᶠ[𝓝 0] id := by
          filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
          exact Skein.Torus.squash_eq_self (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
        rw [this.deriv_eq, deriv_id]
      simp [vertical, windingFraming, hp.1.2, hs]
  ext v
  simp only [mem_iUnion, mem_range, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨!₂[Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2, 0], ?_, ?_⟩
    · have := Real.sin_sq_add_cos_sq (2 * π * t)
      refine ⟨⟨by simp; linear_combination (1 / 4 : ℝ) * this, by simp⟩, fun j => ?_⟩
      have := abs_cos_le_one (2 * π * t)
      have := abs_sin_le_one (2 * π * t)
      fin_cases j <;> simp [abs_div] <;> linarith
    · rw [hpt _ ?_ t (by simp; ring) (by simp; ring)]
      · rfl
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      refine ⟨⟨by simp; linear_combination (1 / 4 : ℝ) * this, by simp⟩, fun j => ?_⟩
      have := abs_cos_le_one (2 * π * t)
      have := abs_sin_le_one (2 * π * t)
      fin_cases j <;> simp [abs_div] <;> linarith
  · rintro ⟨p, hp, rfl⟩
    set z : ℂ := ⟨2 * p 0, 2 * p 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, hz, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith [hp.1.1]
    refine ⟨0, Complex.arg z / (2 * π), ?_⟩
    have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
    rw [hpt p hp (Complex.arg z / (2 * π))
      (by rw [e, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one])
      (by rw [e, Complex.sin_arg, hn, div_one])]
    rfl

/-- A meridian circle framed along the radius is a trivial circle. -/
theorem mk_meridian {r w : ℝ} (hr : 0 < r) (hw : w ≠ 0) :
    SkeinModule.mk orientation R A
        (coverLink (isCoverLink_meridian (η := 0) hr (.inr hw))) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk orientation R A (FramedLink.emptyLink _ _) := by
  refine (SkeinModule.mk_eq_mk_of_isIsotopic ?_).trans
    (SkeinModule.mk_trivialCircleExtension isTrivialCircleExtension_meridian)
  refine isIsotopic_coverLink
    (fun _ p => windingCurve 0 1 ((1 - p.1) * r + p.1) p.2)
    (fun _ p => windingFraming 1 p.1 (((1 - p.1) * w : ℝ) : ℂ) p.2)
    (fun i => ?_) (fun i => ?_)
    (fun u hu => isCoverLink_meridian (r := (1 - u) * r + u) (η := u) (w := (1 - u) * w) ?_ ?_)
    (fun i t => ⟨by simp, by simp⟩) fun i t => ⟨by simp, by simp⟩
  · exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).prodMk
      ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
        contDiff_const).add contDiff_fst)).mul ((contDiff_turn 1).comp contDiff_snd))
  · exact contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub contDiff_fst).mul contDiff_const)).mul
        ((contDiff_turn 1).comp contDiff_snd))
  · rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using hr
    · nlinarith [hu.2]
  · rcases eq_or_ne u 0 with rfl | hne
    · exact .inr (by simpa using hw)
    · exact .inl hne

end Canon.SolidTorus
