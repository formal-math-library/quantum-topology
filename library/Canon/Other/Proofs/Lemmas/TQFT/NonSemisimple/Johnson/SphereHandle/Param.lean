import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Core
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SphereCharts

/-!
# The parametrised level after surgery along a circle of it

A level of the sphere parametrised by a surface, cut along the circle of a box and capped by the
meridian discs of the surgery, is parametrised by the disjoint union of the surface and a sphere.

## Main definitions

* `Canon.SphereHandle.levelParam`

## Main results

* `Canon.SphereHandle.levelParam_split`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

open SphereCurves (southPole)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S N : Type*}

/-- The surface pushed off the unit circle of a disc in it. -/
def surfacePush (d : E2 → S) : S → S := extend d (d ∘ radialMap outerRadius) id

open scoped Classical in
/-- The part of the new level at the surface. -/
def surfaceParam (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N) (e : S → SphereThree) (d : E2 → S)
    (y : S) : N :=
  if y = d 0 then σ 0 (0, 0) else ψ (e (surfacePush d y))

open scoped Classical in
/-- The part of the new level at the sphere. -/
def sphereParam (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N) (Φ : E3 → SphereThree)
    (v : UnitSphere 2) : N :=
  if v = southPole then σ 0 (1 / 2, 0)
  else ψ (Φ (slice (radialMap innerRadius (SpherePlane.projection v))))

/-- The parametrisation of the new level. -/
def levelParam (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N) (Φ : E3 → SphereThree)
    (e : S → SphereThree) (d : E2 → S) : S ⊕ UnitSphere 2 → N :=
  Sum.elim (surfaceParam σ ψ e d) (sphereParam σ ψ Φ)

lemma mem_tubeCores_iff {Φ : E3 → SphereThree} (hinj : Injective Φ) (x : E2) :
    Φ (slice x) ∈ tubeCores (fun (_ : Fin 1) p ↦ Φ (SliceBox.tube p)) ↔ ‖x‖ = 1 := by
  have htube : ∀ t, SliceBox.tube (t, 0) =
      slice !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := fun t ↦ by
    ext i; fin_cases i <;> simp [SliceBox.tube, SliceBox.cylinder, squeeze_zero, slice_apply]
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    rw [← slice_injective ((htube t).symm.trans (hinj ht)), EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  · intro hx
    obtain ⟨r, u, -, hn, hx', -⟩ := exists_polar (x := x) (norm_pos_iff.1 (hx ▸ one_pos))
    refine mem_iUnion.2 ⟨0, u, congrArg Φ ?_⟩
    show SliceBox.tube (u, 0) = slice x
    rw [htube, hx', ← hn, hx, one_smul]

section Pointwise

variable [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {oS : ManifoldOrientation (𝓡 2) S} {d : E2 → S}

omit [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
lemma surfacePush_apply (hdi : Injective d) (x : E2) :
    surfacePush d (d x) = d (radialMap outerRadius x) := hdi.extend_apply _ _ x

omit [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
lemma surfacePush_of_notMem {y : S} (h : y ∉ range d) : surfacePush d y = y :=
  extend_apply' _ _ _ h

/-- Off the middle of the disc the push is a positive chart. -/
theorem surfacePush_chart (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdo : IsOrientationPreserving (standardOrientation 2) oS d) {y : S} (hy : y ≠ d 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (surfacePush d) y ∧
      PreservesOrientationAt oS oS (surfacePush d) y := by
  by_cases hr : y ∈ range d
  · obtain ⟨x, rfl⟩ := hr
    have hx : x ≠ 0 := fun e ↦ hy (congrArg d e)
    obtain ⟨hl, ho⟩ := radialMap_chart hx
      (one_pos.trans (one_lt_outerRadius (norm_pos_iff.2 hx)))
      (exists_deriv_outerRadius_pos _) fun s _ ↦ contDiffAt_outerRadius s
    have he : surfacePush d ∘ d = d ∘ radialMap outerRadius := funext (surfacePush_apply hdi)
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (surfacePush d ∘ d) x := by
      rw [he]; exact hl.comp (g := d) (hg := hd _)
    have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (surfacePush d) (d x) := (hd x).of_comp_right h1
    refine ⟨h2, PreservesOrientationAt.of_comp_right (hdo x) ?_ (h2.mdifferentiableAt (by simp))
      ((hd x).mdifferentiableAt (by simp))⟩
    rw [he]
    exact PreservesOrientationAt.comp (hdo _) ho ((hd _).mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
  · have he : surfacePush d =ᶠ[𝓝 y] id := by
      filter_upwards [((isCompact_closedBall (0 : E2) (9 / 5)).image
        hd.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, _, e⟩ ↦ hr ⟨x, e⟩] with z hz
      by_cases hz' : z ∈ range d
      · obtain ⟨x, rfl⟩ := hz'
        rw [surfacePush_apply hdi, radialMap_of_eq, id_eq]
        refine outerRadius_of_ge (not_lt.1 fun e ↦ hz ⟨x, ?_, rfl⟩)
        exact mem_closedBall_zero_iff.2 e.le
      · exact surfacePush_of_notMem hz'
    exact ⟨((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph y).congr_of_eventuallyEq he,
      (preservesOrientationAt_id y).congr he⟩

omit [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
lemma surfacePush_ne {Φ : E3 → SphereThree} (hinj : Injective Φ) {e : S → SphereThree}
    (hei : Injective e) (hde : ∀ x, e (d x) = Φ (slice x)) (hdi : Injective d)
    (hmem : ∀ y, e y ∈ range Φ → y ∈ range d) {y : S} (hy : y ≠ d 0) :
    e (surfacePush d y) ∉ tubeCores (fun (_ : Fin 1) p ↦ Φ (SliceBox.tube p)) ∧
      ∀ x, e (surfacePush d y) = Φ (slice x) → 1 < ‖x‖ := by
  have key : ∀ x, e (surfacePush d y) = Φ (slice x) → 1 < ‖x‖ := fun x hx ↦ by
    rw [← hde] at hx
    have hx' := hei hx
    by_cases hr : y ∈ range d
    · obtain ⟨w, rfl⟩ := hr
      have hw : w ≠ 0 := fun e ↦ hy (congrArg d e)
      rw [surfacePush_apply hdi] at hx'
      rw [← hdi hx', norm_radialMap hw
        (one_pos.trans (one_lt_outerRadius (norm_pos_iff.2 hw))).le]
      exact one_lt_outerRadius (norm_pos_iff.2 hw)
    · rw [surfacePush_of_notMem hr] at hx'
      exact absurd ⟨x, hx'.symm⟩ hr
  refine ⟨fun hc ↦ ?_, key⟩
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
  obtain ⟨x, hx⟩ := hmem _ ⟨_, ht⟩
  have he : e (surfacePush d y) = Φ (slice x) := by rw [← hde, hx]
  exact (key x he).ne' ((mem_tubeCores_iff hinj x).1 (he ▸ hc))

end Pointwise

variable [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {oN : ManifoldOrientation (𝓡 3) N} {Φ : E3 → SphereThree} {σ : Fin 1 → ℝ × ℂ → N}
  {ψ : SphereThree → N}

omit [IsManifold (𝓡 3) ∞ N] in
lemma sphere_ne_southPole {v : UnitSphere 2} (h : (v : E3) 2 ≠ -1) : v ≠ southPole := fun e ↦
  h (by rw [e]; simp [SphereCurves.southPole])

lemma sphere_eq_southPole_of_eq {v : UnitSphere 2} (h : (v : E3) 2 = -1) : v = southPole := by
  have hs := SphereCurves.sum_sq v
  rw [h] at hs
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> simp [SphereCurves.southPole, h] <;>
    nlinarith [sq_nonneg ((v : E3) 0), sq_nonneg ((v : E3) 1)]

lemma projection_injOn {v w : UnitSphere 2} (hv : v ≠ southPole) (hw : w ≠ southPole)
    (h : SpherePlane.projection v = SpherePlane.projection w) : v = w := by
  refine Subtype.ext ?_
  rw [← SpherePlane.embedding_projection (mem_sphere_zero_iff_norm.1 v.prop) fun e ↦
      hv (sphere_eq_southPole_of_eq e), h,
    SpherePlane.embedding_projection (mem_sphere_zero_iff_norm.1 w.prop) fun e ↦
      hw (sphere_eq_southPole_of_eq e)]

/-- Near the core the part at the surface is the disc of angle zero. -/
lemma surfaceParam_eq_coreMap {e : S → SphereThree} {d : E2 → S} (hdi : Injective d)
    (hde : ∀ x, e (d x) = Φ (slice x))
    (h : IsSurgeryExchange (ManifoldOrientation.sphere 3) oN
      (fun _ p ↦ Φ (SliceBox.tube p)) σ ψ) {x : E2} (hx : ‖x‖ < 8 / 5) :
    surfaceParam σ ψ e d (d x) = coreMap σ 0 1 (slice x) := by
  rw [coreMap_slice, one_mul, surfaceParam]
  rcases eq_or_ne x 0 with rfl | h0
  · simp only [if_true, PiLp.zero_apply]
    rfl
  · obtain ⟨r, u, hr, hc, ht⟩ := tube_slice_zero h0
    rw [if_neg fun e ↦ h0 (hdi e), surfacePush_apply hdi, hde,
      show (⟨x 0, x 1⟩ : ℂ) = r * unitPoint u from hc, h.exchange 0 0 u r hr]
    refine congrArg ψ (congrArg Φ ?_)
    rw [ht, radialMap_apply, radialMap_apply, outerRadius_of_le hx.le]

/-- Near the core the part at the sphere is the disc of angle one half. -/
lemma sphereParam_eq_coreMap
    (h : IsSurgeryExchange (ManifoldOrientation.sphere 3) oN
      (fun _ p ↦ Φ (SliceBox.tube p)) σ ψ) {v : UnitSphere 2} (hv : (v : E3) 2 < -1 / 2) :
    sphereParam σ ψ Φ v = coreMap σ (1 / 2) (-1) (slice ((1 / 4 : ℝ) • southChart v)) := by
  rw [coreMap_slice, sphereParam]
  split_ifs with hS
  · subst hS
    refine congrArg (σ 0) (Prod.ext rfl (Complex.ext ?_ ?_)) <;>
      simp [southChart, SpherePlane.projection, halfTurn_apply, SphereCurves.southPole]
  have h2 : (v : E3) 2 ≠ -1 := fun e ↦ hS (sphere_eq_southPole_of_eq e)
  have hs := SphereCurves.sum_sq v
  have hlo : -1 < (v : E3) 2 := lt_of_le_of_ne (by
    nlinarith [sq_nonneg ((v : E3) 0), sq_nonneg ((v : E3) 1)]) (Ne.symm h2)
  set w := SpherePlane.projection (v : E3) with hw
  have hp : 1 + (v : E3) 2 ≠ 0 := by linarith
  have hm : 1 - (v : E3) 2 ≠ 0 := by linarith
  have hm' : 1 + -(v : E3) 2 ≠ 0 := by linarith
  have hn : ‖w‖ ^ 2 = (1 - (v : E3) 2) / (1 + (v : E3) 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hw, SpherePlane.projection]
    simp
    field_simp
    linear_combination hs
  have hw0 : w ≠ 0 := fun e ↦ by
    rw [e, norm_zero] at hn
    rw [eq_comm, zero_pow two_ne_zero, div_eq_zero_iff] at hn
    rcases hn with hn | hn <;> linarith
  have hwn := norm_pos_iff.2 hw0
  set z : E2 := ((1 / 4) * (‖w‖ ^ 2)⁻¹) • w with hz
  have hz0 : z ≠ 0 := smul_ne_zero (by positivity) hw0
  have hzn : ‖z‖ = 1 / 4 / ‖w‖ := by
    rw [hz, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hc : ((⟨((1 / 4 : ℝ) • southChart v) 0, -1 * ((1 / 4 : ℝ) • southChart v) 1⟩ : ℂ)) =
      toComplex z := by
    rw [hz, hn]
    apply Complex.ext <;>
      simp [toComplex, southChart, hw, SpherePlane.projection, halfTurn_apply] <;>
      field_simp <;> ring
  obtain ⟨r, u, hr, hc', ht⟩ := tube_slice_half hz0
  rw [hc, hc', h.exchange 0 (1 / 2) u r hr]
  refine congrArg ψ (congrArg Φ ?_)
  rw [ht, radialMap_apply, radialMap_apply, hzn, innerRadius_of_ge, hz, smul_smul]
  · congr 2
    field_simp
  · have h3 : (16 / 25 : ℝ) ≤ ‖w‖ ^ 2 := by
      rw [hn, le_div_iff₀ (by linarith)]
      linarith
    nlinarith

/-- A positive chart shrunk by the factor one quarter is one. -/
private lemma quarter_chart {T : Type*} [TopologicalSpace T] [ChartedSpace E2 T]
    [IsManifold (𝓡 2) ∞ T] {oT : ManifoldOrientation (𝓡 2) T} {χ : T → E2} {y : T}
    (hχ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ χ y)
    (hχo : PreservesOrientationAt oT (standardOrientation 2) χ y) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun z ↦ (1 / 4 : ℝ) • χ z) y ∧
      PreservesOrientationAt oT (standardOrientation 2) (fun z ↦ (1 / 4 : ℝ) • χ z) y := by
  have hL : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun z : E2 ↦ (1 / 4 : ℝ) • z) (χ y) :=
    isLocalDiffeomorphAt_of_leftInverse rfl (g := fun z ↦ (4 : ℝ) • z)
      (.of_forall fun _ ↦ (contDiff_id.const_smul _).contDiffAt)
      (.of_forall fun _ ↦ (contDiff_id.const_smul _).contDiffAt)
      (.of_forall fun z ↦ by simp [smul_smul])
  refine ⟨hχ.comp (g := fun z : E2 ↦ (1 / 4 : ℝ) • z) (hg := hL),
    PreservesOrientationAt.comp ?_ hχo (hL.mdifferentiableAt (by simp))
      (hχ.mdifferentiableAt (by simp))⟩
  refine PuncturedSum.preservesOrientationAt_of_hasFDerivAt 1
    ((hasFDerivAt_id (χ y)).const_smul (1 / 4 : ℝ)) ?_
  simp [LinearMap.det_smul]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differentials of a map out of a disjoint union are those on the parts. -/
private lemma differential_sum {S T : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
    [TopologicalSpace T] [ChartedSpace E2 T] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ T]
    {A : S → N} {B : T → N} (h : ContMDiff (𝓡 2) (𝓡 3) ∞ (Sum.elim A B)) :
    (∀ y, differential (𝓡 2) (𝓡 3) (Sum.elim A B) (Sum.inl y) =
      differential (𝓡 2) (𝓡 3) A y) ∧
    ∀ y, differential (𝓡 2) (𝓡 3) (Sum.elim A B) (Sum.inr y) =
      differential (𝓡 2) (𝓡 3) B y := by
  constructor <;> intro y
  · have hc := differential_comp (g := Sum.elim A B) (h.mdifferentiableAt (by simp))
      (mdifferentiableAt_inl (I := 𝓡 2) (M' := T) y)
    rw [differential_inl] at hc
    exact (hc.trans (ContinuousLinearMap.comp_id _)).symm
  · have hc := differential_comp (g := Sum.elim A B) (h.mdifferentiableAt (by simp))
      (mdifferentiableAt_inr (I := 𝓡 2) (M := S) y)
    rw [differential_inr] at hc
    exact (hc.trans (ContinuousLinearMap.comp_id _)).symm

/-- The new level: it is smoothly parametrised by the disjoint union of the surface and the
sphere, regular, outward, and the whole zero set of the new function. -/
theorem levelParam_split {S : ClosedOrientedManifold 2} (hinj : Injective Φ) {f : SphereThree → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfd : ∀ q, f q = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) f q ≠ 0)
    (hfΦ : ∀ y, SignType.sign (f (Φ y)) = SignType.sign (y 0)) {e : S.carrier → SphereThree}
    (he : ContMDiff (𝓡 2) (𝓡 3) ∞ e) (hei : Injective e)
    (hed : ∀ y, Injective (differential (𝓡 2) (𝓡 3) e y)) (her : range e = f ⁻¹' {0})
    (heo : ∀ y, IsOutward S.orientation (ManifoldOrientation.sphere 3) f e y)
    {d : E2 → S.carrier} (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdo : IsOrientationPreserving (standardOrientation 2) S.orientation d)
    (hde : ∀ x, e (d x) = Φ (slice x))
    (h : IsSurgeryExchange (ManifoldOrientation.sphere 3) oN
      (fun _ p ↦ Φ (SliceBox.tube p)) σ ψ)
    {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {W : SphereThree → ℝ}
    (hgψ : ∀ q ∉ tubeCores (fun (_ : Fin 1) p ↦ Φ (SliceBox.tube p)),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ W q ∧ 0 < W q ∧ g (ψ q) = W q * f q)
    (hgσ : ∀ p, g (σ 0 p) = handleValue p) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (levelParam σ ψ Φ e d) ∧ Injective (levelParam σ ψ Φ e d) ∧
      (∀ y, Injective (differential (𝓡 2) (𝓡 3) (levelParam σ ψ Φ e d) y)) ∧
      range (levelParam σ ψ Φ e d) = g ⁻¹' {0} ∧
      (∀ y, differential (𝓡 3) 𝓘(ℝ, ℝ) g (levelParam σ ψ Φ e d y) ≠ 0) ∧
      ∀ y, IsOutward (S.orientation.sum (ManifoldOrientation.sphere 2)) oN g
        (levelParam σ ψ Φ e d) y := by
  set τ : Fin 1 → ℝ × ℂ → SphereThree := fun _ p ↦ Φ (SliceBox.tube p)
  have hzero : ∀ y, f (e y) = 0 := fun y ↦ her.subset (mem_range_self y)
  have hmem : ∀ y, e y ∈ range Φ → y ∈ range d := fun y ⟨z, hz⟩ ↦ by
    have h0 : z 0 = 0 := by
      have h1 := hfΦ z
      rwa [hz, hzero, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    refine ⟨!₂[z 1, z 2], hei ?_⟩
    rw [hde, ← hz]
    refine congrArg Φ (PiLp.ext fun i ↦ ?_)
    fin_cases i <;> simp [slice_apply, h0]
  have hopen := h.source_tubes.isOpen_compl_tubeCores
  have comp : ∀ (T : Type) [TopologicalSpace T] [ChartedSpace E2 T] [IsManifold (𝓡 2) ∞ T]
      (oT : ManifoldOrientation (𝓡 2) T) (a : T → S.carrier) (e' : T → N) (y : T),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ a y → PreservesOrientationAt oT S.orientation a y →
      e (a y) ∉ tubeCores τ → (e' =ᶠ[𝓝 y] fun z ↦ ψ (e (a z))) →
      ContMDiffAt (𝓡 2) (𝓡 3) ∞ e' y ∧ Injective (differential (𝓡 2) (𝓡 3) e' y) ∧
        differential (𝓡 3) 𝓘(ℝ, ℝ) g (e' y) ≠ 0 ∧ IsOutward oT oN g e' y := by
    intro T _ _ _ oT a e' y ha hao hq he'
    obtain ⟨hW, hW0, -⟩ := hgψ _ hq
    exact isOutward_comp ha hao (h.isLocalDiffeomorphAt _ hq) (h.preservesOrientationAt hq)
      (he _) (hed _) (heo _) (hf.mdifferentiableAt (by simp)) (hzero _) (hfd _ (hzero _))
      (hW.mdifferentiableAt (by simp)) hW0 (hg.mdifferentiableAt (by simp))
      ((hopen.eventually_mem hq).mono fun z hz ↦ (hgψ z hz).2.2) he'
  -- the part at the surface
  set A := surfaceParam σ ψ e d with hA
  have hS : ∀ y, ContMDiffAt (𝓡 2) (𝓡 3) ∞ A y ∧ Injective (differential (𝓡 2) (𝓡 3) A y) ∧
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (A y) ≠ 0 ∧ IsOutward S.orientation oN g A y := by
    have hoff : ∀ y ≠ d 0, ContMDiffAt (𝓡 2) (𝓡 3) ∞ A y ∧
        Injective (differential (𝓡 2) (𝓡 3) A y) ∧ differential (𝓡 3) 𝓘(ℝ, ℝ) g (A y) ≠ 0 ∧
        IsOutward S.orientation oN g A y := fun y hy ↦
      comp S.carrier S.orientation _ A y (surfacePush_chart hd hdi hdo hy).1
        (surfacePush_chart hd hdi hdo hy).2 (surfacePush_ne hinj hei hde hdi hmem hy).1
        ((isOpen_ne.eventually_mem hy).mono fun z hz ↦ if_neg hz)
    let χ : S.carrier → E2 := invFun d
    have hinv : ∀ x, χ (d x) = x := fun x ↦ leftInverse_invFun hdi x
    have hχ : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ χ (d x) ∧
        PreservesOrientationAt S.orientation (standardOrientation 2) χ (d x) := fun x ↦ by
      have hc : χ ∘ d =ᶠ[𝓝 x] id := .of_forall hinv
      have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ χ (d x) := (hd x).of_comp_right
        (((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph x).congr_of_eventuallyEq hc)
      exact ⟨hl, PreservesOrientationAt.of_comp_right (hdo x)
        ((preservesOrientationAt_id x).congr hc)
        (hl.mdifferentiableAt (by simp)) ((hd x).mdifferentiableAt (by simp))⟩
    have hnear : ∀ x : E2, ‖x‖ < 8 / 5 →
        A =ᶠ[𝓝 (d x)] fun z ↦ coreMap σ 0 1 (slice (χ z)) := fun x hx ↦ by
      filter_upwards [(hd.isOpenMap _ Metric.isOpen_ball).mem_nhds
        (mem_image_of_mem d (mem_ball_zero_iff.2 hx))] with z ⟨w, hw, e⟩
      rw [← e, hinv]
      exact surfaceParam_eq_coreMap hdi hde h (mem_ball_zero_iff.1 hw)
    have core := fun x hx ↦ isOutward_core_iff (t₀ := 0) h hg hgσ (mul_one 1) (by simp) (by simp)
      (hχ x).1 (hχ x).2 (hnear x hx)
    intro y
    by_cases hy : y = d 0
    · subst hy
      set x₁ : E2 := EuclideanSpace.single 0 1
      have hx₁ : ‖x₁‖ < 8 / 5 := by norm_num [x₁]
      obtain ⟨-, -, -, hiff₁⟩ := core x₁ hx₁
      obtain ⟨c1, c2, c3, hiff⟩ := core 0 (by norm_num)
      exact ⟨c1, c2, c3, hiff.2 ((coreMap_chart h 0 (mul_one 1)).2 _ _
        (hiff₁.1 (hoff _ fun e ↦ one_ne_zero (α := ℝ) (by
          have := congrArg (fun v : E2 ↦ v 0) (hdi e); simp [x₁] at this)).2.2.2))⟩
    · exact hoff y hy
  -- the part at the sphere
  set B := sphereParam σ ψ Φ with hB
  have hP : ∀ v, ContMDiffAt (𝓡 2) (𝓡 3) ∞ B v ∧ Injective (differential (𝓡 2) (𝓡 3) B v) ∧
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (B v) ≠ 0 ∧
      IsOutward (ManifoldOrientation.sphere 2) oN g B v := by
    have hoff : ∀ v ≠ southPole, ContMDiffAt (𝓡 2) (𝓡 3) ∞ B v ∧
        Injective (differential (𝓡 2) (𝓡 3) B v) ∧ differential (𝓡 3) 𝓘(ℝ, ℝ) g (B v) ≠ 0 ∧
        IsOutward (ManifoldOrientation.sphere 2) oN g B v := fun v hv ↦ by
      obtain ⟨hp, hpo⟩ := projection_chart hv
      set w := SpherePlane.projection (v : E3)
      have hρ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (radialMap innerRadius) w ∧
          PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
            (radialMap innerRadius) w ∧ ‖radialMap innerRadius w‖ ≠ 1 := by
        by_cases hw : w = 0
        · have he : radialMap innerRadius =ᶠ[𝓝 w] id := by
            rw [hw]
            filter_upwards [Metric.ball_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 3 / 4)] with x hx
            exact radialMap_of_eq (innerRadius_of_le (mem_ball_zero_iff.1 hx).le)
          exact ⟨((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph w).congr_of_eventuallyEq he,
            (preservesOrientationAt_id w).congr he, by simp [hw, radialMap_zero]⟩
        · have hm := innerRadius_mem (norm_pos_iff.2 hw)
          obtain ⟨hl, ho⟩ := radialMap_chart hw hm.1
            (exists_deriv_innerRadius_pos (norm_pos_iff.2 hw)) fun s hs ↦ contDiffAt_innerRadius hs
          exact ⟨hl, ho, by rw [norm_radialMap hw hm.1.le]; exact hm.2.ne⟩
      refine comp (UnitSphere 2) (ManifoldOrientation.sphere 2)
        (fun z ↦ d (radialMap innerRadius (SpherePlane.projection z))) B v
        ((hp.comp (g := radialMap innerRadius) (hg := hρ.1)).comp (g := d) (hg := hd _))
        (PreservesOrientationAt.comp (hdo _) (PreservesOrientationAt.comp hρ.2.1 hpo
          (hρ.1.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)))
          ((hd _).mdifferentiableAt (by simp))
          ((hp.comp (g := radialMap innerRadius) (hg := hρ.1)).mdifferentiableAt (by simp)))
        ?_ ?_
      · rw [hde]
        exact fun hc ↦ hρ.2.2 ((mem_tubeCores_iff hinj _).1 hc)
      · filter_upwards [isOpen_ne.mem_nhds hv] with z hz
        rw [hde]
        exact if_neg hz
    set χ := fun z : UnitSphere 2 ↦ (1 / 4 : ℝ) • southChart z
    have hnear : ∀ v : UnitSphere 2, (v : E3) 2 < -1 / 2 →
        B =ᶠ[𝓝 v] fun z ↦ coreMap σ (1 / 2) (-1) (slice (χ z)) := fun v hv ↦ by
      have ho : IsOpen {z : UnitSphere 2 | (z : E3) 2 < -1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact (ho.eventually_mem hv).mono fun z hz ↦ sphereParam_eq_coreMap h hz
    have hcos : (-1 : ℝ) * Real.cos (2 * Real.pi * (1 / 2)) = 1 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; norm_num
    have hsin : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    have core := fun v (hv : ((v : UnitSphere 2) : E3) 2 < -1 / 2) ↦
      isOutward_core_iff (t₀ := 1 / 2) h hg hgσ (by norm_num : (-1 : ℝ) * -1 = 1) hcos hsin
        (quarter_chart (southChart_chart (by linarith)).1 (southChart_chart (by linarith)).2).1
        (quarter_chart (southChart_chart (by linarith)).1 (southChart_chart (by linarith)).2).2
        (hnear v hv)
    intro v
    by_cases hv : v = southPole
    · subst hv
      set v₁ : UnitSphere 2 := ⟨!₂[4 / 5, 0, -3 / 5], SphereCurves.mem_sphere_of_sum_sq (by
        norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])⟩
      obtain ⟨-, -, -, hiff₁⟩ := core v₁ (by norm_num [v₁, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail])
      obtain ⟨c1, c2, c3, hiff⟩ := core southPole (by norm_num [SphereCurves.southPole,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])
      exact ⟨c1, c2, c3, hiff.2 ((coreMap_chart h (1 / 2) (by norm_num)).2 _ _
        (hiff₁.1 (hoff v₁ (sphere_ne_southPole (by norm_num [v₁, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail]))).2.2.2))⟩
    · exact hoff v hv
  -- the values
  have hcoreσ : ∀ {q}, q ∉ tubeCores τ → ∀ t, ψ q ≠ σ 0 (t, 0) := fun hq t e ↦
    h.notMem_tubeCores hq (e ▸ mem_iUnion.2 ⟨0, t, rfl⟩)
  have hS0 : A (d 0) = σ 0 (0, 0) := if_pos rfl
  have hP0 : B southPole = σ 0 (1 / 2, 0) := if_pos rfl
  have hSoff : ∀ y ≠ d 0, A y = ψ (e (surfacePush d y)) := fun y hy ↦ if_neg hy
  have hPoff : ∀ v ≠ southPole,
      B v = ψ (Φ (slice (radialMap innerRadius (SpherePlane.projection v)))) := fun v hv ↦
    if_neg hv
  have hin : ∀ v : UnitSphere 2, ‖radialMap innerRadius (SpherePlane.projection v)‖ < 1 := fun v ↦
    by
    rcases eq_or_ne (SpherePlane.projection (v : E3)) 0 with h0 | h0
    · rw [h0, radialMap_zero, norm_zero]; exact one_pos
    · have hm := innerRadius_mem (norm_pos_iff.2 h0)
      rw [norm_radialMap h0 hm.1.le]; exact hm.2
  have hinner : ∀ v : UnitSphere 2,
      Φ (slice (radialMap innerRadius (SpherePlane.projection v))) ∉ tubeCores τ := fun v hc ↦
    (hin v).ne ((mem_tubeCores_iff hinj _).1 hc)
  have hsum : ContMDiff (𝓡 2) (𝓡 3) ∞ (Sum.elim A B) :=
    ContMDiff.sumElim (fun y ↦ (hS y).1) (fun v ↦ (hP v).1)
  refine ⟨hsum, ?_, ?_, ?_, ?_, ?_⟩
  · refine Injective.sumElim (fun y z e' ↦ ?_) (fun v w e' ↦ ?_) (fun y v e' ↦ ?_)
    · change A y = A z at e'
      by_cases hy : y = d 0 <;> by_cases hz : z = d 0
      · rw [hy, hz]
      · rw [hy, hS0, hSoff z hz] at e'
        exact absurd e'.symm (hcoreσ (surfacePush_ne hinj hei hde hdi hmem hz).1 0)
      · rw [hz, hS0, hSoff y hy] at e'
        exact absurd e' (hcoreσ (surfacePush_ne hinj hei hde hdi hmem hy).1 0)
      · rw [hSoff y hy, hSoff z hz] at e'
        have e'' := hei (h.injOn (surfacePush_ne hinj hei hde hdi hmem hy).1
          (surfacePush_ne hinj hei hde hdi hmem hz).1 e')
        by_cases hy' : y ∈ range d <;> by_cases hz' : z ∈ range d
        · obtain ⟨x, rfl⟩ := hy'
          obtain ⟨x', rfl⟩ := hz'
          rw [surfacePush_apply hdi, surfacePush_apply hdi] at e''
          exact congrArg d (radialMap_injOn (fun s hs ↦ one_pos.trans (one_lt_outerRadius hs))
            (fun s _ ↦ exists_deriv_outerRadius_pos s) (fun e ↦ hy (congrArg d e))
            (fun e ↦ hz (congrArg d e)) (hdi e''))
        · obtain ⟨x, rfl⟩ := hy'
          rw [surfacePush_apply hdi, surfacePush_of_notMem hz'] at e''
          exact absurd ⟨_, e''⟩ hz'
        · obtain ⟨x, rfl⟩ := hz'
          rw [surfacePush_apply hdi, surfacePush_of_notMem hy'] at e''
          exact absurd ⟨_, e''.symm⟩ hy'
        · rwa [surfacePush_of_notMem hy', surfacePush_of_notMem hz'] at e''
    · change B v = B w at e'
      by_cases hv : v = southPole <;> by_cases hw : w = southPole
      · rw [hv, hw]
      · rw [hv, hP0, hPoff w hw] at e'
        exact absurd e'.symm (hcoreσ (hinner w) _)
      · rw [hw, hP0, hPoff v hv] at e'
        exact absurd e' (hcoreσ (hinner v) _)
      · rw [hPoff v hv, hPoff w hw] at e'
        have e'' := slice_injective (hinj (h.injOn (hinner v) (hinner w) e'))
        refine projection_injOn hv hw ?_
        have key : ∀ x : E2, radialMap innerRadius x = 0 → x = 0 := fun x hx ↦ by
          by_contra h0
          have hm := innerRadius_mem (norm_pos_iff.2 h0)
          have := norm_radialMap h0 hm.1.le
          rw [hx, norm_zero] at this
          linarith [hm.1]
        rcases eq_or_ne (SpherePlane.projection (v : E3)) 0 with h0 | h0
        · rw [h0, radialMap_zero] at e''
          rw [h0, key _ e''.symm]
        · have h1 : SpherePlane.projection (w : E3) ≠ 0 := fun h1 ↦ by
            rw [h1, radialMap_zero] at e''
            exact h0 (key _ e'')
          exact radialMap_injOn (fun s hs ↦ (innerRadius_mem hs).1)
            (fun s hs ↦ exists_deriv_innerRadius_pos hs) h0 h1 e''
    · change A y = B v at e'
      by_cases hy : y = d 0 <;> by_cases hv : v = southPole
      · rw [hy, hS0, hv, hP0] at e'
        obtain ⟨-, -, k, hk⟩ := h.target_tubes.eq_imp _ _ _ _ e'
        simp at hk
        have h2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_injective h2
        omega
      · rw [hy, hS0, hPoff v hv] at e'
        exact hcoreσ (hinner v) _ e'.symm
      · rw [hv, hP0, hSoff y hy] at e'
        exact hcoreσ (surfacePush_ne hinj hei hde hdi hmem hy).1 _ e'
      · rw [hSoff y hy, hPoff v hv] at e'
        have := (surfacePush_ne hinj hei hde hdi hmem hy).2 _
          (h.injOn (surfacePush_ne hinj hei hde hdi hmem hy).1 (hinner v) e')
        linarith [hin v]
  · rintro (y | v)
    · rw [show differential (𝓡 2) (𝓡 3) (levelParam σ ψ Φ e d) (Sum.inl y) =
        differential (𝓡 2) (𝓡 3) A y from (differential_sum hsum).1 y]
      exact (hS y).2.1
    · rw [show differential (𝓡 2) (𝓡 3) (levelParam σ ψ Φ e d) (Sum.inr v) =
        differential (𝓡 2) (𝓡 3) B v from (differential_sum hsum).2 v]
      exact (hP v).2.1
  · refine Subset.antisymm ?_ fun x (hx : g x = 0) ↦ ?_
    · rintro _ ⟨y | v, rfl⟩
      · by_cases hy : y = d 0
        · show g (A y) = 0
          rw [hy, hS0, hgσ]
          simp [handleValue]
        · show g (A y) = 0
          rw [hSoff y hy, (hgψ _ (surfacePush_ne hinj hei hde hdi hmem hy).1).2.2, hzero, mul_zero]
      · by_cases hv : v = southPole
        · show g (B v) = 0
          rw [hv, hP0, hgσ, handleValue, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
          simp
        · show g (B v) = 0
          rw [hPoff v hv, (hgψ _ (hinner v)).2.2, ← hde, hzero, mul_zero]
    · have : Nonempty SphereThree := ⟨Φ 0⟩
      rcases h.exists_preimage_or_core x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
      · obtain ⟨-, hW, e'⟩ := hgψ q hq
        rw [e', mul_eq_zero, or_iff_right hW.ne'] at hx
        obtain ⟨y, rfl⟩ := her.ge hx
        by_cases hy : y ∈ range d
        · obtain ⟨x, rfl⟩ := hy
          rw [hde] at hq ⊢
          have hn : ‖x‖ ≠ 1 := fun e ↦ hq ((mem_tubeCores_iff hinj x).2 e)
          rcases hn.lt_or_gt with hn | hn
          · rcases eq_or_ne x 0 with rfl | hx0
            · refine ⟨Sum.inr ⟨!₂[0, 0, 1], SphereCurves.mem_sphere_of_sum_sq (by
                norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])⟩, ?_⟩
              refine (hPoff _ (sphere_ne_southPole (by norm_num [Matrix.cons_val_two,
                Matrix.vecHead, Matrix.vecTail]))).trans ?_
              rw [show SpherePlane.projection !₂[0, 0, 1] = 0 by
                ext i; fin_cases i <;> simp [SpherePlane.projection], radialMap_zero]
            · obtain ⟨s, hs, hsx⟩ := image_innerRadius.ge
                (show ‖x‖ ∈ Ioo (0 : ℝ) 1 from ⟨norm_pos_iff.2 hx0, hn⟩)
              obtain ⟨w, -, hw⟩ := exists_radialMap_eq hs (innerRadius_mem hs).1 hsx.symm
              refine ⟨Sum.inr ⟨SpherePlane.embedding w, SpherePlane.embedding_mem w⟩, ?_⟩
              refine (hPoff _ (sphere_ne_southPole fun e ↦ one_add_embedding_ne_zero w
                (by linarith [show SpherePlane.embedding w 2 = -1 from e]))).trans ?_
              show ψ (Φ (slice (radialMap innerRadius
                (SpherePlane.projection (SpherePlane.embedding w))))) = _
              rw [SpherePlane.projection_embedding, hw]
          · obtain ⟨s, hs, hsx⟩ := image_outerRadius.ge (show ‖x‖ ∈ Ioi (1 : ℝ) from hn)
            obtain ⟨w, hwn, hw⟩ := exists_radialMap_eq hs
              (one_pos.trans (one_lt_outerRadius hs)) hsx.symm
            refine ⟨Sum.inl (d w), ?_⟩
            have hne : d w ≠ d 0 := fun e ↦ (mem_Ioi.1 hs).ne' (by rw [← hwn, hdi e, norm_zero])
            refine (hSoff _ hne).trans ?_
            rw [surfacePush_apply hdi, hw, hde]
        · refine ⟨Sum.inl y, (hSoff y fun e ↦ hy (e ▸ mem_range_self 0)).trans ?_⟩
          rw [surfacePush_of_notMem hy]
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hgσ, handleValue, mul_eq_zero, or_iff_left (smoothRoot_pos _).ne',
          Real.sin_eq_zero_iff] at hx
        obtain ⟨n, hn⟩ := hx
        have ht : t = (n : ℝ) / 2 := by
          have := Real.pi_pos
          field_simp at hn ⊢
          linarith
        have hper : Periodic (fun s ↦ σ 0 (s, 0)) 1 := fun s ↦ h.target_tubes.periodic 0 s 0
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · refine ⟨Sum.inl (d 0), hS0.trans ?_⟩
          have := hper.int_mul k 0
          simp only [mul_one, zero_add] at this
          rw [ht, ← this]
          congr 2
          push_cast
          ring
        · refine ⟨Sum.inr southPole, hP0.trans ?_⟩
          have := hper.int_mul k (1 / 2)
          simp only [mul_one] at this
          rw [ht, ← this]
          congr 2
          push_cast
          ring
  · rintro (y | v)
    · exact (hS y).2.2.1
    · exact (hP v).2.2.1
  · rintro (y | v) w hw
    · rw [show differential (𝓡 2) (𝓡 3) (levelParam σ ψ Φ e d) (Sum.inl y) =
        differential (𝓡 2) (𝓡 3) A y from (differential_sum hsum).1 y]
      exact (hS y).2.2.2 w hw
    · rw [show differential (𝓡 2) (𝓡 3) (levelParam σ ψ Φ e d) (Sum.inr v) =
        differential (𝓡 2) (𝓡 3) B v from (differential_sum hsum).2 v]
      exact (hP v).2.2.2 w hw

end Canon.SphereHandle

end
