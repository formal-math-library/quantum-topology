import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Charts
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The standard surface in the sphere, as the level of a function

The standard surface of genus `g` is turned about the vertical axis, so that the row of holes runs
along the second coordinate of a drawing and the third points to the eye, and put into the sphere.
It is the regular zero level of a function that is negative in the handlebody, and it is oriented
as the boundary of the handlebody: a positive frame followed by an outward vector is positive.

## Main definitions

* `Canon.JohnsonModel.turn`: the rotation to the coordinates of drawings.
* `Canon.JohnsonModel.level`: the function on the sphere.
* `Canon.JohnsonModel.surface`, `Canon.JohnsonModel.param`: the oriented surface and its inclusion.

## Main results

* `Canon.JohnsonModel.range_param`, `Canon.JohnsonModel.differential_level_ne_zero`,
  `Canon.JohnsonModel.outward`
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile RegularFunction SphereThree
open StandardSurface (Space)

/-- The rotation of space to the coordinates of drawings. -/
def turnLinear : Space ≃ₗ[ℝ] Space where
  toFun p := !₂[-p 1, p 0, p 2]
  invFun p := !₂[p 1, -p 0, p 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- The rotation of space to the coordinates of drawings, continuous. -/
def turn : Space ≃L[ℝ] Space := turnLinear.toContinuousLinearEquiv

lemma turn_apply (p : Space) : turn p = !₂[-p 1, p 0, p 2] := rfl

lemma turn_symm_apply (p : Space) : turn.symm p = !₂[p 1, -p 0, p 2] := rfl

variable (g : ℕ)

/-- The profile in the coordinates of drawings, negative inside. -/
def spaceLevel (p : Space) : ℝ := -rounded g (turn.symm p)

lemma contDiff_spaceLevel : ContDiff ℝ ∞ (spaceLevel g) :=
  ((contDiff_rounded g).comp turn.symm.contDiff).neg

lemma exists_bump : ∃ χ : ContDiffBump (0 : Space), ∀ p, spaceLevel g p ≤ 0 → ‖p‖ ≤ χ.rIn := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (isBounded_rounded_nonneg g)
  refine ⟨⟨max (‖(turn : Space →L[ℝ] Space)‖ * max C 0) 1,
    max (‖(turn : Space →L[ℝ] Space)‖ * max C 0) 1 + 1, lt_max_of_lt_right one_pos,
    lt_add_one _⟩, fun p hp => le_max_of_le_left ?_⟩
  have h := hC (turn.symm p) (by simpa [spaceLevel] using hp)
  calc ‖p‖ = ‖(turn : Space →L[ℝ] Space) (turn.symm p)‖ := by simp
    _ ≤ ‖(turn : Space →L[ℝ] Space)‖ * ‖turn.symm p‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (norm_nonneg _)

/-- A cut-off that is one on the handlebody. -/
def cutoff : ContDiffBump (0 : Space) := Classical.choose (exists_bump g)

lemma norm_le_of_spaceLevel_nonpos {p : Space} (hp : spaceLevel g p ≤ 0) :
    ‖p‖ ≤ (cutoff g).rIn :=
  Classical.choose_spec (exists_bump g) p hp

/-- The profile, made one far out. -/
def cutLevel (p : Space) : ℝ := cutoff g p * (spaceLevel g p - 1) + 1

lemma contDiff_cutLevel : ContDiff ℝ ∞ (cutLevel g) :=
  ((cutoff g).contDiff.mul ((contDiff_spaceLevel g).sub contDiff_const)).add contDiff_const

lemma cutLevel_of_nonpos {p : Space} (hp : spaceLevel g p ≤ 0) :
    cutLevel g p = spaceLevel g p := by
  simp [cutLevel, (cutoff g).one_of_mem_closedBall
    (show p ∈ Metric.closedBall 0 (cutoff g).rIn by simpa using norm_le_of_spaceLevel_nonpos g hp)]

lemma cutLevel_pos {p : Space} (hp : 0 < spaceLevel g p) : 0 < cutLevel g p := by
  have h0 : 0 ≤ cutoff g p := (cutoff g).nonneg
  have h1 : cutoff g p ≤ 1 := (cutoff g).le_one
  rcases h0.eq_or_lt with h | h
  · simp [cutLevel, ← h]
  · rw [cutLevel]; nlinarith [mul_pos h hp]

/-- The function on the sphere whose zero level is the standard surface. -/
def level : SphereThree → ℝ := Function.extend toSphereThree (cutLevel g) 1

lemma level_toSphereThree (p : Space) : level g (toSphereThree p) = cutLevel g p :=
  toSphereThree_injective.extend_apply _ _ _

lemma level_northPole : level g northPole = 1 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => toSphereThree_ne_northPole p hp

lemma level_toSphereThree_neg_iff {p : Space} :
    level g (toSphereThree p) < 0 ↔ spaceLevel g p < 0 := by
  rw [level_toSphereThree]
  refine ⟨fun h => ?_, fun h => (cutLevel_of_nonpos g h.le).trans_lt h⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h0 | h0
  · rw [cutLevel_of_nonpos g h0.ge] at h; linarith
  · linarith [cutLevel_pos g h0]

lemma level_toSphereThree_pos_iff {p : Space} :
    0 < level g (toSphereThree p) ↔ 0 < spaceLevel g p := by
  rw [level_toSphereThree]
  refine ⟨fun h => ?_, cutLevel_pos g⟩
  by_contra hn
  rw [cutLevel_of_nonpos g (not_lt.1 hn)] at h
  linarith

lemma level_toSphereThree_eq_zero_iff {p : Space} :
    level g (toSphereThree p) = 0 ↔ spaceLevel g p = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy (spaceLevel g p) 0 with hl | hl | hl
    · exact absurd h ((level_toSphereThree_neg_iff g).2 hl).ne
    · exact hl
    · exact absurd h ((level_toSphereThree_pos_iff g).2 hl).ne'
  · intro h
    rw [level_toSphereThree, cutLevel_of_nonpos g h.le, h]

lemma contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (level g) := by
  intro q
  by_cases hq : q = northPole
  · subst hq
    have hK : IsCompact (toSphereThree '' Metric.closedBall 0 (cutoff g).rOut) :=
      (isCompact_closedBall _ _).image continuous_toSphereThree
    have hmem : (toSphereThree '' Metric.closedBall 0 (cutoff g).rOut)ᶜ ∈ 𝓝 northPole :=
      hK.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    by_cases hy' : ∃ p, toSphereThree p = y
    · obtain ⟨p, rfl⟩ := hy'
      have : cutoff g p = 0 := (cutoff g).zero_of_le_dist
        (le_of_lt (not_le.1 fun h => hy ⟨p, h, rfl⟩))
      simp [level_toSphereThree, cutLevel, this]
    · exact Function.extend_apply' _ _ _ hy'
  · obtain ⟨p, rfl⟩ : q ∈ range toSphereThree := by rw [range_toSphereThree]; exact hq
    obtain ⟨h1, h2⟩ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ofSphereThree (toSphereThree p) ∧
        level g =ᶠ[𝓝 (toSphereThree p)] cutLevel g ∘ ofSphereThree := by
      refine ⟨(contMDiffOn_ofSphereThree _ hq).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hq), ?_⟩
      filter_upwards [isOpen_compl_singleton.mem_nhds hq] with y hy
      obtain ⟨p', rfl⟩ : y ∈ range toSphereThree := by rw [range_toSphereThree]; exact hy
      simp [level_toSphereThree, ofSphereThree_toSphereThree]
    exact ((contDiff_cutLevel g).contMDiff.contMDiffAt.comp _ h1).congr_of_eventuallyEq h2

/-- The inclusion of the standard surface in the sphere. -/
def param (a : Surface g) : SphereThree := toSphereThree (turn (incl a))

lemma contMDiff_param : ContMDiff (𝓡 2) (𝓡 3) ∞ (param g) :=
  contMDiff_toSphereThree.comp (turn.contDiff.contMDiff.comp contMDiff_incl)

lemma injective_param : Function.Injective (param g) :=
  toSphereThree_injective.comp (turn.injective.comp isEmbedding_incl.injective)

lemma differential_param (a : Surface g) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) (param g) a v =
      differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl a))
        (turn (differential (𝓡 2) (𝓡 3) incl a v)) := by
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) turn (incl a) (turn : Space →L[ℝ] Space) :=
    turn.hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun (((contMDiff_toSphereThree.mdifferentiableAt (by simp)
    (x := turn (incl a))).hasMFDerivAt.comp a (h1.comp a
      (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv) v

lemma injective_differential_param (a : Surface g) :
    Function.Injective (differential (𝓡 2) (𝓡 3) (param g) a) := fun v w h => by
  rw [differential_param, differential_param] at h
  exact injective_differential_incl a (turn.injective (mfderiv_toSphereThree_injective _ h))

lemma spaceLevel_incl (a : Surface g) : spaceLevel g (turn (incl a)) = 0 := by
  simp [spaceLevel, toFun_incl a |> (fun h : rounded g (incl a) = 0 => h)]

lemma range_param : range (param g) = level g ⁻¹' {0} := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    exact (level_toSphereThree_eq_zero_iff g).2 (spaceLevel_incl g a)
  · intro hq
    have hne : q ≠ northPole := fun h => by
      rw [mem_preimage, mem_singleton_iff, h, level_northPole] at hq
      exact one_ne_zero hq
    obtain ⟨p, rfl⟩ : q ∈ range toSphereThree := by rw [range_toSphereThree]; exact hne
    have h0 : spaceLevel g p = 0 := (level_toSphereThree_eq_zero_iff g).1 hq
    refine ⟨⟨turn.symm p, neg_eq_zero.1 h0⟩, ?_⟩
    show toSphereThree (turn (turn.symm p)) = _
    simp

/-- The derivative of the function at the surface, in space. -/
lemma differential_level_param (a : Surface g) (w : Space) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (param g a)
        (differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl a)) w) =
      -fderiv ℝ (rounded g) (incl a) (turn.symm w) := by
  have hc := (contMDiff_level g).mdifferentiableAt (x := param g a) (by simp)
  have ht := contMDiff_toSphereThree.mdifferentiableAt (x := turn (incl a))
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine (DFunLike.congr_fun (mfderiv_comp (turn (incl a)) hc ht) w).symm.trans ?_
  rw [show level g ∘ toSphereThree = cutLevel g from funext (level_toSphereThree g),
    mfderiv_eq_fderiv]
  have hp : ‖turn (incl a)‖ < (cutoff g).rIn ∨ ‖turn (incl a)‖ = (cutoff g).rIn :=
    (norm_le_of_spaceLevel_nonpos g (spaceLevel_incl g a).le).lt_or_eq
  have hfd : fderiv ℝ (cutLevel g) (turn (incl a)) = fderiv ℝ (spaceLevel g) (turn (incl a)) := by
    set p := turn (incl a)
    have hχ : cutoff g p = 1 := (cutoff g).one_of_mem_closedBall
      (show p ∈ Metric.closedBall 0 (cutoff g).rIn by
        simpa using norm_le_of_spaceLevel_nonpos g (spaceLevel_incl g a).le)
    have hmax : IsLocalMax (cutoff g) p :=
      .of_forall fun q => hχ ▸ (cutoff g).le_one
    have hs := ((contDiff_spaceLevel g).differentiable (by simp) p).hasFDerivAt
    have hb := (((cutoff g).contDiff (n := ⊤)).differentiable (by simp) p).hasFDerivAt
    rw [hmax.fderiv_eq_zero] at hb
    refine ((hb.mul (hs.sub_const 1)).add_const 1).fderiv.trans ?_
    simp [hχ]
  have h0 : HasFDerivAt (spaceLevel g) (-(fderiv ℝ (rounded g) (incl a)).comp
      (turn.symm : Space →L[ℝ] Space)) (turn (incl a)) := by
    have := ((contDiff_rounded g).differentiable (by simp) (turn.symm (turn (incl a)))).hasFDerivAt
    have h := (this.comp (turn (incl a)) turn.symm.hasFDerivAt).neg
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  rw [hfd, h0.fderiv]
  rfl

lemma differential_level_ne_zero (a : Surface g) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (param g a) ≠ 0 := fun h => by
  have := differential_level_param g a (turn (StandardCollar.gradient g (incl a)))
  rw [h, ContinuousLinearEquiv.symm_apply_apply, StandardCollar.fderiv_gradient] at this
  have hg := norm_pos_iff.2 (StandardCollar.gradient_ne_zero g a)
  simp at this
  exact hg.ne' (by simpa using this)

/-- The outward normal chart of the surface, in the coordinates of drawings. -/
def normalChart (q : Surface g × openUnitInterval) : Space :=
  turn (StandardCollar.normalMap g (q.1, -(StandardCollar.width g * (2 * (q.2 : ℝ) - 1))))

lemma normalChart_arg_mem (t : openUnitInterval) :
    -(StandardCollar.width g * (2 * (t : ℝ) - 1)) ∈
      Ioo (-(2 * StandardCollar.width g)) (2 * StandardCollar.width g) := by
  have hw := (StandardCollar.width_spec g).1
  constructor <;> nlinarith [t.2.1, t.2.2]

/-- The foot and the parameter on the normal line of a point of the chart. -/
def normalArg (q : Surface g × openUnitInterval) : Surface g × ℝ :=
  (q.1, -(StandardCollar.width g * (2 * (q.2 : ℝ) - 1)))

lemma contMDiff_normalArg :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (normalArg g) :=
  contMDiff_fst.prodMk ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).neg.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))

lemma mfderiv_normalArg (q : Surface g × openUnitInterval)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (normalArg g) q v =
      (v.1, -(2 * StandardCollar.width g) * v.2) := by
  have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) q.2
      (ContinuousLinearMap.id ℝ ℝ) := by
    have h := ((contMDiff_subtype_val (U := openUnitInterval) (I := 𝓘(ℝ)) (n :=
      ∞)).mdifferentiableAt
      (x := q.2) (by simp)).hasMFDerivAt
    rwa [mfderiv_opens_val] at h
  have h1 : HasFDerivAt (fun t : ℝ => -(StandardCollar.width g * (2 * t - 1)))
      (-(2 * StandardCollar.width g) • ContinuousLinearMap.id ℝ ℝ) (q.2 : ℝ) := by
    refine (((((hasFDerivAt_id (q.2 : ℝ)).const_mul 2).sub_const 1).const_mul
      (StandardCollar.width g)).neg).congr_fderiv ?_
    ext; simp; ring
  have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (normalArg g) q _ :=
    (hasMFDerivAt_fst q).prodMk ((h1.hasMFDerivAt.comp q.2 hval).comp q (hasMFDerivAt_snd q))
  exact DFunLike.congr_fun h2.mfderiv v

lemma differential_normalChart (q : Surface g × openUnitInterval)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalChart g) q v =
      turn (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (StandardCollar.normalMap g) (normalArg g q)
        (v.1, -(2 * StandardCollar.width g) * v.2)) := by
  have hn := (StandardCollar.contMDiff_normalMap g).mdifferentiableAt (x := normalArg g q)
    (by simp)
  have ha := (contMDiff_normalArg g).mdifferentiableAt (x := q) (by simp)
  have ht : HasMFDerivAt (𝓡 3) (𝓡 3) turn (StandardCollar.normalMap g (normalArg g q))
      (turn : Space →L[ℝ] Space) := turn.hasFDerivAt.hasMFDerivAt
  have h := DFunLike.congr_fun
    ((ht.comp q (hn.hasMFDerivAt.comp q ha.hasMFDerivAt)).mfderiv) v
  rw [← mfderiv_normalArg g q v]
  exact h

lemma bijective_differential_normalChart (q : Surface g × openUnitInterval) :
    Function.Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalChart g) q) := by
  have hw : -(2 * StandardCollar.width g) ≠ 0 := by linarith [(StandardCollar.width_spec g).1]
  rw [funext (differential_normalChart g q)]
  refine turn.bijective.comp (((StandardCollar.width_spec g).2.2.1 _
    ⟨mem_univ _, normalChart_arg_mem g q.2⟩).comp ?_)
  refine ⟨fun u v h => Prod.ext (congrArg Prod.fst h :)
    (mul_left_cancel₀ hw (congrArg Prod.snd h :)), fun u =>
      ⟨(u.1, (-(2 * StandardCollar.width g))⁻¹ * u.2), Prod.ext rfl ?_⟩⟩
  exact mul_inv_cancel_left₀ hw _

lemma contMDiff_normalChart : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (normalChart g) :=
  turn.contDiff.contMDiff.comp ((StandardCollar.contMDiff_normalMap g).comp
    (contMDiff_fst.prodMk ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).neg.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))))

lemma exists_orientation : ∃ o : ManifoldOrientation (𝓡 2) (Surface g),
    IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3)
      (normalChart g) := by
  obtain ⟨o, ho⟩ := Skein.exists_thickeningOrientation_eq
    ((standardOrientation 3).comap (normalChart g) ((contMDiff_normalChart g).of_le (by simp))
      (bijective_differential_normalChart g))
  exact ⟨o, ho ▸ ManifoldOrientation.isOrientationPreserving_comap _ _ _ _⟩

/-- The standard surface, oriented as the boundary of the handlebody in the coordinates of
drawings. -/
def surface : ClosedOrientedManifold 2 where
  carrier := Surface g
  orientation := Classical.choose (exists_orientation g)

lemma det_shear_pos (u : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) :
    0 < LinearMap.det ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight u).prod
        (c • LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
  let S : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] _) := fun w =>
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight w).prod
        (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hmul : ∀ w w', S w ∘ₗ S w' = S (w' + w) := fun w w' =>
    LinearMap.ext fun p => Prod.ext (by simp [S]; module) (by simp [S])
  have hone : S 0 = LinearMap.id := LinearMap.ext fun p => Prod.ext (by simp [S]) rfl
  have hpos : 0 < LinearMap.det (S u) := by
    have h1 : LinearMap.det (S u) = LinearMap.det (S ((2 : ℝ)⁻¹ • u)) ^ 2 := by
      rw [sq, ← LinearMap.det_comp, hmul, ← add_smul]
      norm_num
    have h2 : LinearMap.det (S u) * LinearMap.det (S (-u)) = 1 := by
      rw [← LinearMap.det_comp, hmul, neg_add_cancel, hone, LinearMap.det_id]
    exact lt_of_le_of_ne (h1 ▸ sq_nonneg _) fun h => by simp [← h] at h2
  have hD : 0 < LinearMap.det
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _).prodMap (c • LinearMap.id (M := ℝ))) := by
    rw [LinearMap.det_prodMap]
    simpa using hc
  have := mul_pos hD hpos
  rw [← LinearMap.det_comp] at this
  refine lt_of_lt_of_eq this (congrArg LinearMap.det ?_)
  exact LinearMap.ext fun p => Prod.ext (by simp [S]) (by simp [S])

/-- A positive frame of the surface followed by a vector out of the handlebody is positive. -/
theorem outward (a : Surface g) (v : Space)
    (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (param g a) v) :
    PreservesOrientation
      ((differential (𝓡 2) (𝓡 3) (param g) a).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation ((surface g).orientation.orient a) realOrientation)
      ((ManifoldOrientation.sphere 3).orient (param g a)) := by
  set t₀ : openUnitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  set w := StandardCollar.width g
  have hw : 0 < w := (StandardCollar.width_spec g).1
  have h := (Classical.choose_spec (exists_orientation g) (a, t₀))
  set D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Space :=
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalChart g) (a, t₀)
  have harg : -(w * (2 * ((t₀ : openUnitInterval) : ℝ) - 1)) = 0 := by simp [t₀]
  have hkey : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (StandardCollar.normalMap g) (a, (0 : ℝ)) p =
        differential (𝓡 2) (𝓡 3) incl a p.1 + p.2 • StandardCollar.gradient g (incl a) :=
    fun p => by
    have hl : (fun y => StandardCollar.normalMap g (y, (0 : ℝ))) = incl := by
      funext y; simp [StandardCollar.normalMap]
    have hr : (fun t => StandardCollar.normalMap g (a, t)) =
        fun t => incl a + t • StandardCollar.gradient g (incl a) := rfl
    erw [mfderiv_prod_eq_add_apply
      ((StandardCollar.contMDiff_normalMap g).mdifferentiableAt (by simp)), hl, hr,
      mfderiv_eq_fderiv, ((hasDerivAt_id (0 : ℝ)).smul_const (StandardCollar.gradient g (incl a))
        |>.const_add (incl a)).hasFDerivAt.fderiv]
    simp [differential]
    rfl
  have hD : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, D p =
      turn (differential (𝓡 2) (𝓡 3) incl a p.1 +
        (-(2 * w) * p.2) • StandardCollar.gradient g (incl a)) := fun p => by
    refine (differential_normalChart g (a, t₀) p).trans (congrArg turn ?_)
    rw [show normalArg g (a, t₀) = (a, (0 : ℝ)) from Prod.ext rfl harg]
    exact hkey _
  set T := differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl a))
  have hT : PreservesOrientation T.toLinearMap (euclideanOrientation 3)
      ((ManifoldOrientation.sphere 3).orient (param g a)) :=
    preservesOrientationAt_toSphereThree (turn (incl a))
  have h' : PreservesOrientation D.toLinearMap
      (prodOrientation ((surface g).orientation.orient a) realOrientation)
      (euclideanOrientation 3) := by
    have e : (Skein.thickeningOrientation (Classical.choose (exists_orientation g))).orient
        (a, t₀) = prodOrientation ((surface g).orientation.orient a) realOrientation := by
      show prodOrientation _ (Skein.heightOrientation.orient t₀) = _
      rw [Skein.heightOrientation_orient]
      rfl
    rw [← e]
    exact h
  obtain ⟨w₀, rfl⟩ : ∃ w₀, T w₀ = v := by
    exact ((LinearMap.injective_iff_surjective (f := T.toLinearMap)).1
      (mfderiv_toSphereThree_injective _)) v
  obtain ⟨⟨u, c⟩, huc⟩ := h'.bijective.2 w₀
  have hw₀ : w₀ = turn (differential (𝓡 2) (𝓡 3) incl a u +
      (-(2 * w) * c) • StandardCollar.gradient g (incl a)) := by
    rw [← huc]; exact hD (u, c)
  have hc : 0 < c := by
    rw [differential_level_param, hw₀, ContinuousLinearEquiv.symm_apply_apply, map_add, map_smul,
      StandardCollar.fderiv_rounded_differential_incl, StandardCollar.fderiv_gradient] at hv
    have := pow_pos (norm_pos_iff.2 (StandardCollar.gradient_ne_zero g a)) 2
    simp only [smul_eq_mul, zero_add] at hv
    nlinarith [mul_pos hw this]
  convert ((preservesOrientation_self_iff_det_pos _ _).2 (det_shear_pos u hc)).comp (h'.comp hT)
    using 1
  refine LinearMap.ext fun p => ?_
  show differential (𝓡 2) (𝓡 3) (param g) a p.1 + p.2 • T w₀ = T (D (p.1 + p.2 • u, c * p.2))
  rw [differential_param, ← map_smul, ← map_add, hD, hw₀, ← map_smul, ← map_add]
  refine congrArg T (congrArg turn ?_)
  simp only [map_add, map_smul, smul_add, smul_smul]
  rw [show p.2 * (-(2 * w) * c) = -(2 * w) * (c * p.2) by ring]
  abel

end Canon.JohnsonModel

end
