import Canon.Other.Proofs.Lemmas.Knot.Band.Circle
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedValue
import Canon.Other.Proofs.Lemmas.Skein.Torus.Capping
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Two straight circles in the product of the torus with the circle

A circle in the meridian direction of the torus, framed along the longitude, and a circle in the
direction of the longitude at another time, with a constant framing across it, are isotopic to a
meridian and a longitude of the torus at the times `0` and `π`, both framed along the time. So a
pair of polynomials threaded along them is the product of the polynomials at the longitude and at
the meridian in the skein algebra of the torus, carried into the product with the circle.

## Main definitions

* `Canon.SectorTrace.cover`: the covering of the torus times the circle by three-space;
* `Canon.SectorTrace.thickTime`: the embedding of the thickened torus by the times from `-π/2`
  to `3π/2`.

## Main results

* `Canon.SectorTrace.threadEach_pair_eq`
-/

noncomputable section

open Set Function Real Polynomial Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon.SectorTrace

/-- The coordinates of the covering of the torus times the circle. -/
abbrev Coords : Type := (ℝ × ℝ) × ℝ

/-- The model of the torus times the circle. -/
abbrev productModel := ((𝓡 1).prod (𝓡 1)).prod (𝓡 1)

/-- The model of the thickened torus. -/
abbrev thickModel := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)

/-- The covering of the torus times the circle by angles. -/
def cover (p : Coords) : Torus × Circle := (angleMap 1 p.1, Circle.exp p.2)

lemma contMDiff_cover : ContMDiff 𝓘(ℝ, Coords) productModel ∞ cover :=
  ((contMDiff_angleMap 1).comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

/-- The differential of the covering is that of the angles in each factor. -/
lemma differential_cover (p ξ : Coords) :
    differential 𝓘(ℝ, Coords) productModel cover p ξ =
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) p.1 ξ.1,
        differential 𝓘(ℝ) (𝓡 1) Circle.exp p.2 ξ.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, Coords) ((𝓡 1).prod (𝓡 1)) (fun q : Coords => angleMap 1 q.1) p
      ((differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) p.1).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) :=
    (((contMDiff_angleMap 1).mdifferentiable (by simp)) p.1).hasMFDerivAt.comp p
      (hasFDerivAt_fst (p := p)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Coords) (𝓡 1) (fun q : Coords => Circle.exp q.2) p
      ((differential 𝓘(ℝ) (𝓡 1) Circle.exp p.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) :=
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
      (hasFDerivAt_snd (p := p)).hasMFDerivAt
  show mfderiv 𝓘(ℝ, Coords) productModel
    (fun q : Coords => (angleMap 1 q.1, Circle.exp q.2)) p ξ = _
  rw [(h1.prodMk h2).mfderiv]
  rfl

lemma injective_differential_cover (p : Coords) :
    Injective (differential 𝓘(ℝ, Coords) productModel cover p) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
  rw [differential_cover] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [differential_angleMap_eq] at h1
  rw [TQFT.differential_circleExp] at h2
  exact Prod.ext
    ((injective_iff_map_eq_zero _).1 (differential_angleMap_bijective _).injective _ h1)
    ((injective_iff_map_eq_zero _).1 (TQFT.circleVelocity_injective _) _ h2)

lemma cover_eq_cover_iff {p q : Coords} :
    cover p = cover q ↔ (∃ m : ℤ, p.1.1 = q.1.1 + m * (2 * π)) ∧
      (∃ n : ℤ, p.1.2 = q.1.2 + n * (2 * π)) ∧ ∃ k : ℤ, p.2 = q.2 + k * (2 * π) := by
  simp [cover, angleMap_one_eq_iff, Circle.exp_eq_exp, and_assoc]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {oN : ManifoldOrientation J N} {g : Torus × Circle → N}

/-- The framed point of angles `p` and coordinates `ξ` in the image of the covering by `g`. -/
def framedPoint (J : ModelWithCorners ℝ E' H') (g : Torus × Circle → N) (p ξ : Coords) :
    TangentBundle J N :=
  tangentMap 𝓘(ℝ, Coords) J (g ∘ cover) ⟨p, ξ⟩

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] in
lemma framedPoint_eq (hg : ContMDiff productModel J ∞ g) (p ξ : Coords) :
    framedPoint J g p ξ =
      tangentMap productModel J g (tangentMap 𝓘(ℝ, Coords) productModel cover ⟨p, ξ⟩) :=
  tangentMap_comp_at _ (hg.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] in
/-- The framed points have the periods of the covering. -/
lemma framedPoint_add (hg : ContMDiff productModel J ∞ g) {w : Coords}
    (hw : ∀ q, cover (q + w) = cover q) (p ξ : Coords) :
    framedPoint J g (p + w) ξ = framedPoint J g p ξ := by
  have hd : mfderiv 𝓘(ℝ, Coords) 𝓘(ℝ, Coords) (fun q : Coords => q + w) p =
      ContinuousLinearMap.id ℝ Coords :=
    ((hasFDerivAt_id p).add_const w).hasMFDerivAt.mfderiv
  have e : tangentMap 𝓘(ℝ, Coords) 𝓘(ℝ, Coords) (fun q : Coords => q + w) ⟨p, ξ⟩ =
      (⟨p + w, ξ⟩ : TangentBundle 𝓘(ℝ, Coords) Coords) :=
    Bundle.TotalSpace.ext rfl (heq_of_eq (by rw [tangentMap, hd]; rfl))
  have h := tangentMap_comp_at (I := 𝓘(ℝ, Coords)) (I' := 𝓘(ℝ, Coords)) (I'' := J)
    (g := g ∘ cover) (f := fun q : Coords => q + w)
    (⟨p, ξ⟩ : TangentBundle 𝓘(ℝ, Coords) Coords)
    ((hg.comp contMDiff_cover).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.add mdifferentiableAt_const)
  rw [e, show (g ∘ cover) ∘ (fun q : Coords => q + w) = g ∘ cover from
    funext fun q => congrArg g (hw q)] at h
  exact h.symm

/-- The embedding of the thickened torus by the times from `-π/2` to `3π/2`. -/
def thickTime (g : Torus × Circle → N) (x : Torus × openUnitInterval) : N :=
  g (x.1, Circle.exp (2 * π * x.2 - π / 2))

/-- The direction of a straight circle of each kind. -/
def direction : Fin 2 → Coords := ![((2 * π, 0), 0), ((0, 2 * π), 0)]

lemma cover_add_direction (i : Fin 2) (q : Coords) : cover (q + direction i) = cover q :=
  cover_eq_cover_iff.2 (by
    fin_cases i
    · exact ⟨⟨1, by simp [direction]⟩, ⟨0, by simp [direction]⟩, ⟨0, by simp [direction]⟩⟩
    · exact ⟨⟨0, by simp [direction]⟩, ⟨1, by simp [direction]⟩, ⟨0, by simp [direction]⟩⟩)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] in
/-- A longitude and a meridian at different times, with framings across them, form a link. -/
lemma isFramedLinkBand_framedPoint (hg : ContMDiff productModel J ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv productModel J g x)) (p ξ : Fin 2 → Coords)
    (htime : ∀ k : ℤ, (p 0).2 ≠ (p 1).2 + k * (2 * π))
    (hξ : ∀ i, LinearIndependent ℝ ![direction i, ξ i]) :
    IsFramedLinkBand fun i t => framedPoint J g (p i + t • direction i) (ξ i) := by
  refine ⟨fun i => ?_, fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
  · have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Coords).tangent ∞ fun t : ℝ =>
        (⟨p i + t • direction i, ξ i⟩ : TangentBundle 𝓘(ℝ, Coords) Coords) :=
      BandCircle.contMDiff_pair (contDiff_const.add (contDiff_id.smul contDiff_const))
        contDiff_const
    exact ((hg.comp contMDiff_cover).contMDiff_tangentMap (by simp)).comp h
  · show framedPoint J g (p i + (t + 1) • direction i) _ = _
    rw [add_smul, one_smul, ← add_assoc]
    exact framedPoint_add hg (cover_add_direction i) _ _
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := cover_eq_cover_iff.1 (hinj h)
    fin_cases i <;> fin_cases j <;> simp [direction] at ha hb hc ⊢
    · refine ⟨-a, ?_⟩
      have : (2 * π) * (s - (t + a)) = 0 := by linarith
      push_cast
      linarith [(mul_eq_zero.1 this).resolve_left two_pi_pos.ne']
    · exact htime c hc
    · exact htime (-c) (by push_cast; linarith)
    · refine ⟨-b, ?_⟩
      have : (2 * π) * (s - (t + b)) = 0 := by linarith
      push_cast
      linarith [(mul_eq_zero.1 this).resolve_left two_pi_pos.ne']
  · have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Coords) (fun u : ℝ => p i + u • direction i) t
        (ContinuousLinearMap.toSpanSingleton ℝ (direction i)) := by
      have h : HasDerivAt (fun u : ℝ => p i + u • direction i) (direction i) t :=
        (((hasDerivAt_id t).smul_const (direction i)).const_add (p i)).congr_deriv (one_smul ℝ _)
      exact h.hasFDerivAt.hasMFDerivAt
    have hv : curveVelocity J
        (fun u => (framedPoint J g (p i + u • direction i) (ξ i)).proj) t =
        mfderiv 𝓘(ℝ, Coords) J (g ∘ cover) (p i + t • direction i) (direction i) := by
      rw [curveVelocity, show (fun u => (framedPoint J g (p i + u • direction i) (ξ i)).proj) =
        (g ∘ cover) ∘ fun u => p i + u • direction i from rfl,
        ((((hg.comp contMDiff_cover).mdifferentiableAt (by simp)).hasMFDerivAt).comp t hd).mfderiv]
      exact congrArg (mfderiv 𝓘(ℝ, Coords) J (g ∘ cover) _) (one_smul ℝ _)
    rw [hv]
    let D : Coords →L[ℝ] E' := mfderiv 𝓘(ℝ, Coords) J (g ∘ cover) (p i + t • direction i)
    have hD : Injective D := by
      show Injective (mfderiv 𝓘(ℝ, Coords) J (g ∘ cover) (p i + t • direction i))
      rw [mfderiv_comp _ (hg.mdifferentiableAt (by simp))
        (contMDiff_cover.mdifferentiableAt (by simp))]
      exact (himm _).comp (injective_differential_cover _)
    show LinearIndependent ℝ (M := E') ![D (direction i), D (ξ i)]
    rw [show (![D (direction i), D (ξ i)] : Fin 2 → E') = D ∘ ![direction i, ξ i] from
      funext fun j => by fin_cases j <;> rfl]
    exact (hξ i).map' D.toLinearMap (LinearMap.ker_eq_bot.2 hD)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] in
/-- A lifted curve pushed into a half of the heights and carried by the embedding. -/
lemma tangentMap_thickTime_half (hg : ContMDiff productModel J ∞ g) (S : Skein.Subinterval) {c : ℝ}
    (hS : ∀ h : ℝ, 2 * π * (S.lo + (S.hi - S.lo) * h) - π / 2 = π * h + c)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus) {t : ℝ} {v : ℝ × ℝ}
    (hv : γ t = angleMap 1 v) :
    tangentMap thickModel J (thickTime g ∘ S.vmap Torus) (γ.flatBand t) =
      framedPoint J g (v, π / 2 + c) ((0, 0), π) := by
  set f : openUnitInterval → Circle := fun h => Circle.exp (π * (h : ℝ) + c) with hf
  have he : thickTime g ∘ S.vmap Torus = g ∘ Prod.map id f := funext fun x => by
    show g (x.1, Circle.exp (2 * π * (S.toFun x.2 : ℝ) - π / 2)) = g (x.1, f x.2)
    rw [hf]
    exact congrArg (fun z => g (x.1, Circle.exp z)) (hS x.2)
  have haff : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun h : openUnitInterval => π * (h : ℝ) + c) middleHeight
      ((π • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ)) := by
    have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) middleHeight
        (ContinuousLinearMap.id ℝ ℝ) :=
      differential_height middleHeight ▸
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact HasMFDerivAt.comp middleHeight
      ((((hasFDerivAt_id (middleHeight : ℝ)).const_mul π).add_const c).hasMFDerivAt) hval
  have hfd : HasMFDerivAt 𝓘(ℝ) (𝓡 1) f middleHeight
      ((differential 𝓘(ℝ) (𝓡 1) Circle.exp (π * (middleHeight : ℝ) + c)).comp
        ((π • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ))) :=
    HasMFDerivAt.comp middleHeight
      ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) _).hasMFDerivAt haff
  have hdm : HasMFDerivAt thickModel productModel
      (Prod.map id f : Torus × openUnitInterval → Torus × Circle) (γ t, middleHeight)
      ((mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (id : Torus → Torus) (γ t)).prodMap
        (mfderiv 𝓘(ℝ) (𝓡 1) f middleHeight)) :=
    HasMFDerivAt.prodMap (p := (γ t, middleHeight)) mdifferentiableAt_id.hasMFDerivAt
      hfd.mdifferentiableAt.hasMFDerivAt
  rw [he, tangentMap_comp_at _ (hg.mdifferentiableAt (by simp)) hdm.mdifferentiableAt,
    framedPoint_eq hg]
  refine congrArg (tangentMap productModel J g) (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show (γ t, f middleHeight) = cover (v, π / 2 + c)
    rw [hv, hf]
    show (angleMap 1 v, Circle.exp (π * (1 / 2) + c)) = _
    rw [mul_one_div]
    rfl
  · show mfderiv _ _ (Prod.map id f) (γ t, middleHeight) ((0, 0), (1 : ℝ)) =
      differential 𝓘(ℝ, Coords) productModel cover (v, π / 2 + c) ((0, 0), π)
    rw [hdm.mfderiv, hfd.mfderiv, mfderiv_id, differential_cover]
    refine Prod.ext (map_zero _).symm ?_
    show differential 𝓘(ℝ) (𝓡 1) Circle.exp (π * (1 / 2) + c) (π • (1 : ℝ)) =
      differential 𝓘(ℝ) (𝓡 1) Circle.exp (π / 2 + c) π
    rw [smul_eq_mul, mul_one, mul_one_div]

/-- A pair of polynomials threaded along a meridian framed along the longitude and a longitude at
another time with a constant framing is the product of their values at the longitude and at the
meridian, carried by the times. -/
theorem threadEach_pair_eq {R : Type*} [CommRing R] {A : Rˣ}
    (hg : ContMDiff productModel J ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv productModel J g x))
    (hΨ : ContMDiff thickModel J ∞ (thickTime g))
    (hΨi : Injective (thickTime g))
    (hΨo : IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation) oN
      (thickTime g))
    {a u σ κ μ ν : ℝ} (hσ : σ ∈ Ioo 0 (2 * π)) (hκ : κ ≠ 0) (hμν : (μ, ν) ≠ 0)
    (C : FramedLink J N) (h : C.numComponents = 2) (b : Bool)
    (h₀ : ∀ t, C.band (Fin.cast h.symm 0) t =
      framedPoint J g (((a, 0), 0) + (if b then -t else t) • direction 1) ((κ, 0), 0))
    (h₁ : ∀ t, C.band (Fin.cast h.symm 1) t =
      framedPoint J g (((0, u), σ) + t • direction 0) ((0, μ), ν))
    (P Q : Polynomial R) :
    SkeinModule.threadEach oN A C (fun i => if (i : ℕ) = 0 then Q else P) =
      SkeinModule.map R A hΨ hΨi hΨo
        (aeval (threaded A 1 0) P * aeval (threaded A 0 1) Q : SkeinAlgebra orientation R A) := by
  let φ : ℝ → ℝ := smoothTransition
  let z₀ : ℂ := ⟨μ, ν⟩
  let z₁ : ℂ := ⟨0, π⟩
  let rot : ℝ → ℂ := fun s => Complex.exp ((1 - φ s) • Complex.log z₀ + φ s • Complex.log z₁)
  have hz₀ : z₀ ≠ 0 := fun e => hμν (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))
  have hz₁ : z₁ ≠ 0 := fun e => pi_ne_zero (congrArg Complex.im e)
  let time : ℝ → Fin 2 → Coords := fun s =>
    ![((0, u), (1 - φ s) * σ + φ s * π), ((a, 0), 0)]
  let vec : ℝ → Fin 2 → Coords := fun s =>
    ![((0, (rot s).re), (rot s).im), (((1 - φ s) * κ, 0), φ s * π)]
  let Φ : Fin 2 → ℝ × ℝ → TangentBundle J N := fun i q =>
    framedPoint J g (time q.1 i + q.2 • direction i) (vec q.1 i)
  have hφ : ContDiff ℝ ∞ φ := smoothTransition.contDiff
  have hrot : ContDiff ℝ ∞ rot :=
    Complex.contDiff_exp.comp (((contDiff_const.sub hφ).smul contDiff_const).add
      (hφ.smul contDiff_const))
  have hfam : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun i => ?_, fun s => isFramedLinkBand_framedPoint hg hinj himm (time s) (vec s)
      (fun k hk => ?_) fun i => ?_⟩
    · refine ((hg.comp contMDiff_cover).contMDiff_tangentMap (by simp)).comp ?_
      have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 := hφ.comp contDiff_fst
      have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => rot q.1 := hrot.comp contDiff_fst
      refine BandCircle.contMDiff_pair
        ((?_ : ContDiff ℝ ∞ fun q : ℝ × ℝ => time q.1 i).add
          (contDiff_snd.smul contDiff_const)) ?_
      · fin_cases i
        · exact contDiff_const.prodMk
            (((contDiff_const.sub hd).mul contDiff_const).add (hd.mul contDiff_const))
        · exact contDiff_const
      · fin_cases i
        · exact (contDiff_const.prodMk (Complex.reCLM.contDiff.comp hr)).prodMk
            (Complex.imCLM.contDiff.comp hr)
        · exact (((contDiff_const.sub hd).mul contDiff_const).prodMk contDiff_const).prodMk
            (hd.mul contDiff_const)
    · have hm : (1 - φ s) * σ + φ s * π ∈ Ioo 0 (2 * π) :=
        convex_Ioo _ _ hσ ⟨pi_pos, by linarith [pi_pos]⟩
          (sub_nonneg.2 (smoothTransition.le_one s)) (smoothTransition.nonneg s)
          (sub_add_cancel _ _)
      simp [time] at hk
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) * (2 * π) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) two_pi_pos.le
        linarith [hm.1]
      · have : (1 : ℝ) * (2 * π) ≤ k * (2 * π) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk0) two_pi_pos.le
        linarith [hm.2]
    · rw [LinearIndependent.pair_iff]
      intro x y hxy
      fin_cases i <;>
        simp [direction, vec, Prod.ext_iff, two_pi_pos.ne'] at hxy ⊢
      · obtain ⟨⟨hx, h1⟩, h2⟩ := hxy
        refine ⟨hx, by_contra fun hy => ?_⟩
        exact Complex.exp_ne_zero _ (Complex.ext (h1.resolve_left hy) (h2.resolve_left hy) :
          rot s = 0)
      · obtain ⟨⟨h1, hx⟩, h2⟩ := hxy
        refine ⟨hx, by_contra fun hy => ?_⟩
        have e : φ s = 0 := by simpa [pi_ne_zero] using h2.resolve_left hy
        rcases h1 with h | h | h
        · exact hy h
        · linarith
        · exact hκ h
  let e : Fin C.numComponents ≃ Fin (hfam.member 0).numComponents :=
    (finCongr h).trans (Equiv.swap (0 : Fin 2) 1)
  let r : Fin C.numComponents → Bool := fun i => if (i : ℕ) = 0 then b else false
  have hC : ∀ i t, (hfam.member 0).band (e i) (if r i then -t else t) = C.band i t := by
    have key : ∀ (j : Fin 2) (t : ℝ), Φ (Equiv.swap (0 : Fin 2) 1 j)
        (0, if (if (j : ℕ) = 0 then b else false) then -t else t) =
          C.band (Fin.cast h.symm j) t := by
      refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
      · rw [h₀ t]
        simp [Φ, time, vec, φ]
      · rw [h₁ t]
        simp [Φ, time, vec, φ, rot, Complex.exp_log hz₀, z₀]
    exact fun i t => key (Fin.cast h i) t
  let γ := curve (angleMap 1 (0, u)) 1 0 isCoprime_one_left
  let δ := curve (angleMap 1 (a, 0)) 0 1 isCoprime_one_right
  have hcol : (fun i : Fin C.numComponents => if (i : ℕ) = 0 then Q else P) ∘ e.symm =
      (![P, Q] : Fin 2 → Polynomial R) := funext fun j => by
    show (if ((finCongr h).symm (Equiv.swap (0 : Fin 2) 1 j) : ℕ) = 0 then Q else P) = _
    fin_cases j <;> rfl
  have hend : SkeinModule.threadEach oN A (hfam.member 1) (![P, Q] : Fin 2 → Polynomial R) =
      SkeinModule.threadEach oN A
        ((γ.flatLift.stack δ.flatLift).map hΨ hΨi hΨo.injective_mfderiv)
        (![P, Q] : Fin 2 → Polynomial R) := by
    refine (SkeinModule.threadEach_of_band_eq (o := oN) (A := A) (K := hfam.member 1)
      (K' := (γ.flatLift.stack δ.flatLift).map hΨ hΨi hΨo.injective_mfderiv) (Equiv.refl (Fin 2))
      (fun _ => false) (fun i t => ?_) (![P, Q] : Fin 2 → Polynomial R)).symm
    have hlin : ∀ (p q : ℤ) (w : ℝ × ℝ), line (angleMap 1 w) p q t =
        angleMap 1 (w + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ)) := fun p q w => by
      simp [line, angleMap, Circle.exp_add, mul_comm t]
    revert i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) fun j => ?_
    · obtain rfl := Subsingleton.elim j 0
      show tangentMap thickModel J (thickTime g) (Fin.append
        (fun i t => tangentMap thickModel thickModel Skein.raise
          ((curve (angleMap 1 (0, u)) 1 0 isCoprime_one_left).flatLift.band i t))
        (fun i t => tangentMap thickModel thickModel Skein.lower
          ((curve (angleMap 1 (a, 0)) 0 1 isCoprime_one_right).flatLift.band i t))
        (Fin.castAdd 1 (0 : Fin 1)) t) = _
      refine (congrArg (tangentMap thickModel J (thickTime g))
        (congrFun (Fin.append_left (m := 1) (n := 1) _ _ 0) t)).trans ?_
      refine ((tangentMap_comp_at (γ.flatBand t) (hΨ.mdifferentiableAt (by simp))
        (Skein.contMDiff_raise.mdifferentiableAt (by simp))).symm.trans ?_)
      rw [Skein.raise_eq_vmap]
      refine (tangentMap_thickTime_half hg Skein.upperHalf (c := π / 2)
        (fun x => by simp [Skein.upperHalf]; ring)
        (curve (angleMap 1 (0, u)) 1 0 isCoprime_one_left) (hlin 1 0 _)).trans ?_
      show _ = framedPoint J g (time 1 0 + _ • direction 0) (vec 1 0)
      simp [time, vec, φ, rot, Complex.exp_log hz₁, z₁, direction]
    · obtain rfl := Subsingleton.elim j 0
      show tangentMap thickModel J (thickTime g) (Fin.append
        (fun i t => tangentMap thickModel thickModel Skein.raise
          ((curve (angleMap 1 (0, u)) 1 0 isCoprime_one_left).flatLift.band i t))
        (fun i t => tangentMap thickModel thickModel Skein.lower
          ((curve (angleMap 1 (a, 0)) 0 1 isCoprime_one_right).flatLift.band i t))
        (Fin.natAdd 1 (0 : Fin 1)) t) = _
      refine (congrArg (tangentMap thickModel J (thickTime g))
        (congrFun (Fin.append_right (m := 1) (n := 1) _ _ 0) t)).trans ?_
      refine ((tangentMap_comp_at (δ.flatBand t) (hΨ.mdifferentiableAt (by simp))
        (Skein.contMDiff_lower.mdifferentiableAt (by simp))).symm.trans ?_)
      rw [Skein.lower_eq_vmap]
      refine (tangentMap_thickTime_half hg Skein.lowerHalf (c := -(π / 2))
        (fun x => by simp [Skein.lowerHalf]; ring)
        (curve (angleMap 1 (a, 0)) 0 1 isCoprime_one_right) (hlin 0 1 _)).trans ?_
      show _ = framedPoint J g (time 1 1 + _ • direction 1) (vec 1 1)
      simp [time, vec, φ, direction]
  refine ((SkeinModule.threadEach_of_band_eq e r hC _).symm.trans
    ((congrArg (SkeinModule.threadEach oN A (hfam.member 0)) hcol).trans
      ((hfam.threadEach_eq (![P, Q] : Fin 2 → Polynomial R) 0 1).trans hend))).trans ?_
  refine (SkeinModule.threadEach_map (o := Skein.thickeningOrientation orientation)
    (γ.flatLift.stack δ.flatLift) (![P, Q] : Fin 2 → Polynomial R) hΨ hΨi hΨo).trans ?_
  refine congrArg (SkeinModule.map R A hΨ hΨi hΨo) ((Skein.Slide.threadEach_stack_flatLift
    (o := orientation) (R := R) (A := A) γ δ P Q).trans ?_)
  rw [threaded_of_isCoprime A 1 0 isCoprime_one_left,
    threaded_of_isCoprime A 0 1 isCoprime_one_right]
  simp only [γ, δ, mk_curve_eq]
  rfl

end Canon.SectorTrace

end
