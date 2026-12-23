/-
Round circles of the sphere in rotated position, read in space.
-/
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Projection
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Round circles in rotated position

A linear isometry `A` of four-space carries the circles `{w = c}` of the sphere to round circles.
Read in space from a pole off them these form a link with round tubes about them, whose parallels
are circles of the same family.  Two such circles do not link, so the linking matrix is zero.

## Main definitions and results

* `HandleCalculus.roundPoint`, `HandleCalculus.roundTube`, `HandleCalculus.roundFramedLink`.
* `HandleCalculus.linkingMatrix_roundFramedLink`, `HandleCalculus.hasTubeFramings_roundTube`.
* `HandleCalculus.mem_sphereImage_roundFramedLink_iff`.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology unitInterval
open Canon (unitPoint toSphereThree SpatialFramedLink AreDisjointLoops gaussLinkingIntegral)
open Kirby Kirby.Straightening
open HandleCalculus.Cerf (squash unsquash)

namespace HandleCalculus

variable {n : ℕ}

/-- The second coordinate of the point that `A` carries to the pole. -/
def poleCoord (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : ℂ :=
  secondCoord (A.symm Canon.SphereThree.northPole.1)

/-- The point at the time `t` of the image of the circle over `w`, read in space. -/
def roundPoint (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (t : ℝ) (w : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  proj (A (overDisc (unitPoint t, w)))

/-- The tube about the image of the circle over `c i`: its longitudes are such circles. -/
def roundTube (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (c : Fin n → ℂ)
    (δ : ℝ) (i : Fin n) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  roundPoint A p.1 (c i + δ • squash p.2)

/-- The centres `c i` with the radius `δ` give disjoint tubes of circles off the pole. -/
structure IsCircleSystem (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : Fin n → ℂ) (δ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < δ
  /-- The discs lie in the unit disc. -/
  norm_add_lt : ∀ i, ‖c i‖ + δ < 1
  /-- The discs are disjoint. -/
  sep : ∀ i j, i ≠ j → 2 * δ < ‖c i - c j‖
  /-- The pole lies off the tubes. -/
  le_pole : ∀ i, δ ≤ ‖poleCoord A - c i‖

variable {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)} {c : Fin n → ℂ} {δ : ℝ}

/-- A point of a circle off the pole has fourth coordinate other than one. -/
theorem apply_overDisc_three_ne {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (hp : w ≠ poleCoord A) :
    A (overDisc (unitPoint t, w)) 3 ≠ 1 := fun h => by
  have hn : ‖A (overDisc (unitPoint t, w))‖ = 1 := by
    rw [A.norm_map]; exact norm_overDisc_circle _ hw
  have he : A (overDisc (unitPoint t, w)) = Canon.SphereThree.northPole.1 :=
    congrArg Subtype.val ((Canon.SphereThree.eq_northPole_iff
      ⟨_, mem_sphere_zero_iff_norm.2 hn⟩).2 h)
  exact hp (by rw [poleCoord, ← he, A.symm_apply_apply, secondCoord_overDisc])

/-- A point of a circle off the pole is recovered on the sphere. -/
theorem toSphereThree_roundPoint {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (hp : w ≠ poleCoord A) :
    (toSphereThree (roundPoint A t w) : EuclideanSpace ℝ (Fin 4)) =
      A (overDisc (unitPoint t, w)) := by
  refine toSphereThree_proj ?_ (apply_overDisc_three_ne hw hp)
  rw [A.norm_map]
  exact norm_overDisc_circle _ hw

/-- The circles depend smoothly on the time and the point of the disc. -/
theorem contDiffAt_roundPoint {t : ℝ} {w : ℂ} (hw : ‖w‖ < 1) (hp : w ≠ poleCoord A) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => roundPoint A q.1 q.2) (t, w) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (unitPoint q.1, q.2)) (t, w) :=
    ((Canon.contDiff_unitPoint.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => A (overDisc (unitPoint q.1, q.2))) (t, w) :=
    A.toContinuousLinearEquiv.contDiff.contDiffAt.comp (t, w)
      (ContDiffAt.comp (g := overDisc) (t, w) (contDiffAt_overDisc (q := (unitPoint t, w)) hw) h1)
  exact ContDiffAt.comp (g := proj) (t, w) (contDiffAt_proj (apply_overDisc_three_ne hw.le hp)) h2

/-- One circle is a smooth curve. -/
theorem contDiff_roundPoint_left {w : ℂ} (hw : ‖w‖ < 1) (hp : w ≠ poleCoord A) :
    ContDiff ℝ ∞ fun t => roundPoint A t w :=
  contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fun q : ℝ × ℂ => roundPoint A q.1 q.2) (f := fun s : ℝ => (s, w)) t
      (contDiffAt_roundPoint hw hp) (contDiffAt_id.prodMk contDiffAt_const)

/-- The velocity of a circle. -/
theorem deriv_roundPoint {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (hp : w ≠ poleCoord A) :
    deriv (fun s => roundPoint A s w) t =
      fderiv ℝ proj (A (overDisc (unitPoint t, w)))
        (A (√(1 - ‖w‖ ^ 2) • join ((2 * Real.pi) • (Complex.I * unitPoint t)) 0)) := by
  have hover : ∀ z : ℂ, overDisc (z, w) = √(1 - ‖w‖ ^ 2) • join z 0 + join 0 w := fun z => by
    ext i; fin_cases i <;> simp [overDisc, join]
  have hu : HasDerivAt unitPoint ((2 * Real.pi) • (Complex.I * unitPoint t)) t :=
    (Canon.hasDerivAt_unitPoint t).congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  let J : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => join z 0
        map_add' := fun x y => by ext i; fin_cases i <;> simp [join]
        map_smul' := fun a x => by ext i; fin_cases i <;> simp [join] }
  have h := ((contDiffAt_proj (apply_overDisc_three_ne (A := A) (t := t) hw hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t
      (f := fun s => A (overDisc (unitPoint s, w)))
      (A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
        (((J.hasFDerivAt.comp_hasDerivAt t hu).const_smul (√(1 - ‖w‖ ^ 2))).add_const
          (join 0 w)|>.congr_of_eventuallyEq (.of_forall fun s => hover _)))
  exact h.deriv

/-- Two circles are disjoint loops. -/
theorem areDisjointLoops_roundPoint {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b)
    (hap : a ≠ poleCoord A) (hbp : b ≠ poleCoord A) :
    AreDisjointLoops (fun t => roundPoint A t a) (fun t => roundPoint A t b) where
  contDiff_left := (contDiff_roundPoint_left ha hap).of_le (by simp)
  contDiff_right := (contDiff_roundPoint_left hb hbp).of_le (by simp)
  periodic_left t := by simp [roundPoint, Canon.unitPoint_add_one]
  periodic_right t := by simp [roundPoint, Canon.unitPoint_add_one]
  apply_ne s t e := hab (by
    have h := congrArg (fun x => (toSphereThree x : EuclideanSpace ℝ (Fin 4))) e
    simp only [toSphereThree_roundPoint ha.le hap, toSphereThree_roundPoint hb.le hbp] at h
    simpa [secondCoord_overDisc] using congrArg secondCoord (A.injective h))

/-- Of three segments from a point of the open disc to the circle one misses two given points. -/
private theorem exists_segment_avoiding {a p q : ℂ} (ha : ‖a‖ < 1) (hp : a ≠ p) (hq : a ≠ q) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧
      ∀ u : I, a + (u : ℝ) • (ζ₀ - a) ≠ p ∧ a + (u : ℝ) • (ζ₀ - a) ≠ q := by
  have key : ∀ (x : ℂ), a ≠ x → ∀ ζ₀ ζ' : ℂ, ‖ζ₀‖ = 1 → ‖ζ'‖ = 1 → ∀ u v : I,
      a + (u : ℝ) • (ζ₀ - a) = x → a + (v : ℝ) • (ζ' - a) = x → ζ₀ = ζ' := by
    intro x hx ζ₀ ζ' hζ₀ hζ₁ u v hu hv
    have hu0 : (u : ℝ) ≠ 0 := fun h => hx (by simpa [h] using hu)
    have hv0 : (v : ℝ) ≠ 0 := fun h => hx (by simpa [h] using hv)
    set k : ℝ := (u : ℝ) / v
    have hk0 : 0 < k := div_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu0))
      (lt_of_le_of_ne v.2.1 (Ne.symm hv0))
    have hk : ζ' - a = k • (ζ₀ - a) := by
      have h := add_left_cancel (hu.trans hv.symm)
      rw [← inv_smul_smul₀ hv0 (ζ' - a), ← h, smul_smul, ← div_eq_inv_mul]
    have hf : ∀ s : ℝ, ‖a + s • (ζ₀ - a)‖ ^ 2 =
        ‖a‖ ^ 2 + 2 * s * inner ℝ a (ζ₀ - a) + s ^ 2 * ‖ζ₀ - a‖ ^ 2 := fun s => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h1 := hf 1
    have h2 := hf k
    rw [one_smul, add_sub_cancel, hζ₀] at h1
    rw [← hk, add_sub_cancel, hζ₁] at h2
    have h3 : (k - 1) * (2 * inner ℝ a (ζ₀ - a) + (k + 1) * ‖ζ₀ - a‖ ^ 2) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [sub_eq_zero.1 h4, one_smul] at hk
      exact (sub_left_injective hk).symm
    · nlinarith [sq_nonneg ‖ζ₀ - a‖, norm_nonneg a]
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ζ₀ : ℂ, ‖ζ₀‖ = 1 → ∃ u : I, a + (u : ℝ) • (ζ₀ - a) = p ∨
      a + (u : ℝ) • (ζ₀ - a) = q := fun ζ₀ hζ₀ => by
    obtain ⟨u, hu⟩ := hcon ζ₀ hζ₀
    exact ⟨u, or_iff_not_imp_left.2 hu⟩
  obtain ⟨u₁, h₁⟩ := hbad 1 norm_one
  obtain ⟨u₂, h₂⟩ := hbad (-1) (by simp)
  obtain ⟨u₃, h₃⟩ := hbad Complex.I Complex.norm_I
  have e12 : (1 : ℂ) ≠ -1 := fun h => by norm_num [Complex.ext_iff] at h
  have e13 : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  have e23 : (-1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
  all_goals
    first
      | exact e12 (key _ ‹a ≠ _› _ _ norm_one (by simp) _ _ h₁ h₂)
      | exact e13 (key _ ‹a ≠ _› _ _ norm_one Complex.norm_I _ _ h₁ h₃)
      | exact e23 (key _ ‹a ≠ _› _ _ (by simp) Complex.norm_I _ _ h₂ h₃)

/-- Two circles do not link. -/
theorem gaussLinkingIntegral_roundPoint {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b)
    (hap : a ≠ poleCoord A) (hbp : b ≠ poleCoord A) :
    gaussLinkingIntegral (fun t => roundPoint A t a) (fun t => roundPoint A t b) = 0 := by
  obtain ⟨ζ₀, hζ₀, hav⟩ := exists_segment_avoiding ha hap hab
  set Γ : I → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => roundPoint A t (a + (u : ℝ) • (ζ₀ - a))
  have hle : ∀ u : I, ‖a + (u : ℝ) • (ζ₀ - a)‖ ≤ 1 := fun u =>
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).add_smul_sub_mem
      (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hζ₀.le) u.2)
  have hw : Continuous fun q : I × ℝ => a + (q.1 : ℝ) • (ζ₀ - a) := by fun_prop
  have hY : Continuous fun q : I × ℝ => A (overDisc (unitPoint q.2, a + (q.1 : ℝ) • (ζ₀ - a))) :=
    A.continuous.comp (continuous_overDisc.comp
      ((Canon.contDiff_unitPoint.continuous.comp continuous_snd).prodMk hw))
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 4) | x 3 ≠ 1} :=
    isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous continuous_const
  have hproj : ContDiffOn ℝ ∞ proj {x : EuclideanSpace ℝ (Fin 4) | x 3 ≠ 1} :=
    fun x hx => (contDiffAt_proj hx).contDiffWithinAt
  have hΓ : Continuous fun q : I × ℝ => Γ q.1 q.2 :=
    hproj.continuousOn.comp_continuous hY fun q => apply_overDisc_three_ne (hle q.1) (hav q.1).1
  have hΓ' : Continuous fun q : I × ℝ => deriv (Γ q.1) q.2 := by
    simp only [Γ, fun q : I × ℝ => deriv_roundPoint (t := q.2) (hle q.1) (hav q.1).1]
    refine ((hproj.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous hY
      fun q => apply_overDisc_three_ne (hle q.1) (hav q.1).1).clm_apply (A.continuous.comp ?_)
    exact ((continuous_const.sub (hw.norm.pow 2)).sqrt).smul (continuous_join.comp
      (((continuous_const.mul (Canon.contDiff_unitPoint.continuous.comp continuous_snd)).const_smul
        (2 * Real.pi)).prodMk continuous_const))
  have hcb := contDiff_roundPoint_left (A := A) hb hbp
  have hdis : ∀ u : I, AreDisjointLoops (Γ u) fun t => roundPoint A t b := fun u => by
    refine ⟨?_, hcb.of_le (by simp), fun t => by simp [Γ, roundPoint, Canon.unitPoint_add_one],
      fun t => by simp [roundPoint, Canon.unitPoint_add_one], fun s t e => (hav u).2 ?_⟩
    · rcases (hle u).lt_or_eq with h | h
      · exact (contDiff_roundPoint_left h (hav u).1).of_le (by simp)
      · have hc : Γ u = fun _ => proj (A (overDisc (0, a + (u : ℝ) • (ζ₀ - a)))) :=
          funext fun t => congrArg (fun x => proj (A x))
            (by ext i; fin_cases i <;> simp only [overDisc, h] <;> simp)
        rw [hc]
        exact contDiff_const
    · have h := congrArg (fun x => (toSphereThree x : EuclideanSpace ℝ (Fin 4))) e
      simp only [Γ, toSphereThree_roundPoint (hle u) (hav u).1,
        toSphereThree_roundPoint hb.le hbp] at h
      simpa [secondCoord_overDisc] using congrArg secondCoord (A.injective h)
  have h := Canon.gaussLinkingIntegral_eq_of_homotopy (Γ := Γ)
    (Δ := fun _ t => roundPoint A t b) hΓ hΓ' (hcb.continuous.comp continuous_snd)
    ((hcb.continuous_deriv (by simp)).comp continuous_snd) hdis 0 1
  have h0 : Γ 0 = fun t => roundPoint A t a := funext fun t => by simp [Γ]
  have h1 : Γ 1 = fun _ => proj (A (overDisc (0, ζ₀))) := funext fun t =>
    congrArg (fun x => proj (A x)) (by ext i; fin_cases i <;> simp [overDisc, hζ₀])
  rw [h0] at h
  rw [h, h1]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- A point of a disc about a centre lies in the open unit disc, off the pole. -/
theorem IsCircleSystem.mem_disc (h : IsCircleSystem A c δ) (i : Fin n) {v : ℂ} (hv : ‖v‖ < 1) :
    ‖c i + δ • v‖ < 1 ∧ c i + δ • v ≠ poleCoord A := by
  have h1 : ‖δ • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg h.pos.le]
    exact mul_lt_of_lt_one_right h.pos hv
  refine ⟨(norm_add_le _ _).trans_lt (by linarith [h.norm_add_lt i]), fun e => ?_⟩
  have := h.le_pole i
  rw [← e, add_sub_cancel_left] at this
  linarith

/-- The point of the tube on the sphere. -/
theorem IsCircleSystem.toSphereThree_roundTube (h : IsCircleSystem A c δ) (i : Fin n) (p : ℝ × ℂ) :
    (toSphereThree (roundTube A c δ i p) : EuclideanSpace ℝ (Fin 4)) =
      A (overDisc (unitPoint p.1, c i + δ • squash p.2)) :=
  have hm := h.mem_disc i (Cerf.norm_squash_lt_one p.2)
  toSphereThree_roundPoint hm.1.le hm.2

/-- The tubes are smooth. -/
theorem IsCircleSystem.contDiff_roundTube (h : IsCircleSystem A c δ) (i : Fin n) :
    ContDiff ℝ ∞ (roundTube A c δ i) := contDiff_iff_contDiffAt.2 fun p => by
  have hm := h.mem_disc i (Cerf.norm_squash_lt_one p.2)
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, c i + δ • squash p.2) :=
    contDiff_fst.prodMk (contDiff_const.add ((Cerf.contDiff_squash.comp contDiff_snd).const_smul δ))
  exact ContDiffAt.comp (g := fun q : ℝ × ℂ => roundPoint A q.1 q.2)
    (f := fun p : ℝ × ℂ => (p.1, c i + δ • squash p.2)) p (contDiffAt_roundPoint hm.1 hm.2)
    hf.contDiffAt

/-- The tubes have injective differentials. -/
theorem IsCircleSystem.fderiv_roundTube_injective (h : IsCircleSystem A c δ) (i : Fin n)
    (p : ℝ × ℂ) : Injective (fderiv ℝ (roundTube A c δ i) p) := by
  -- a left inverse, up to the exponential
  set S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun x => A.symm (toSphereThree x).1
  set Φ : EuclideanSpace ℝ (Fin 3) → ℂ × ℂ := fun x =>
    ((√(1 - ‖secondCoord (S x)‖ ^ 2))⁻¹ • firstCoord (S x),
      unsquash (δ⁻¹ • (secondCoord (S x) - c i)))
  have hS : ∀ q, S (roundTube A c δ i q) = overDisc (unitPoint q.1, c i + δ • squash q.2) :=
    fun q => by simp [S, h.toSphereThree_roundTube]
  have hΦ : Φ ∘ roundTube A c δ i = fun q => (unitPoint q.1, q.2) := funext fun q => by
    have hm := (h.mem_disc i (Cerf.norm_squash_lt_one q.2)).1
    have hs : √(1 - ‖c i + δ • squash q.2‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (c i + δ • squash q.2)])).ne'
    simp only [Φ, comp_apply, hS, secondCoord_overDisc, firstCoord_overDisc, add_sub_cancel_left,
      inv_smul_smul₀ h.pos.ne', Cerf.unsquash_squash]
    rw [← Complex.real_smul, inv_smul_smul₀ hs]
  have hΦd : DifferentiableAt ℝ Φ (roundTube A c δ i p) := by
    have hSd : ContDiff ℝ ∞ S :=
      A.symm.toContinuousLinearEquiv.contDiff.comp contDiff_toSphereThree
    have hw := contDiff_secondCoord.comp hSd
    have hm := (h.mem_disc i (Cerf.norm_squash_lt_one p.2)).1
    have hpos : 0 < 1 - ‖secondCoord (S (roundTube A c δ i p))‖ ^ 2 := by
      rw [hS, secondCoord_overDisc]
      nlinarith [norm_nonneg (c i + δ • squash p.2)]
    have hu : ‖δ⁻¹ • (secondCoord (S (roundTube A c δ i p)) - c i)‖ < 1 := by
      rw [hS, secondCoord_overDisc, add_sub_cancel_left, inv_smul_smul₀ h.pos.ne']
      exact Cerf.norm_squash_lt_one p.2
    exact ((((contDiffAt_const.sub (hw.contDiffAt.norm_sq ℝ)).sqrt hpos.ne').inv
      (Real.sqrt_pos.2 hpos).ne').smul (contDiff_firstCoord.comp hSd).contDiffAt
        |>.differentiableAt (n := ∞) (by simp)).prodMk
      (((Cerf.contDiffAt_unsquash hu).comp (f := fun x => δ⁻¹ • (secondCoord (S x) - c i)) _
        ((hw.contDiffAt.sub contDiffAt_const).const_smul δ⁻¹)).differentiableAt (by simp))
  have hd := hΦd.hasFDerivAt.comp p
    ((h.contDiff_roundTube i).differentiable (by simp) p).hasFDerivAt
  rw [hΦ] at hd
  have h' := hd.unique (((Canon.hasDerivAt_unitPoint p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ × ℂ => L v) h'
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e
  refine Prod.ext ?_ (congrArg Prod.snd e).symm
  have e1 := (congrArg Prod.fst e).symm
  simpa [unitPoint, Real.pi_ne_zero] using e1

/-- The tubes are disjoint. -/
theorem IsCircleSystem.roundTube_eq_imp (h : IsCircleSystem A c δ) (i j : Fin n) (p q : ℝ × ℂ)
    (e : roundTube A c δ i p = roundTube A c δ j q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have h0 := congrArg (fun x => (toSphereThree x : EuclideanSpace ℝ (Fin 4))) e
  simp only [h.toSphereThree_roundTube] at h0
  have h1 := overDisc_injOn (h.mem_disc i (Cerf.norm_squash_lt_one p.2)).1 (A.injective h0)
  have h2 : c i + δ • squash p.2 = c j + δ • squash q.2 := congrArg Prod.snd h1
  have hij : i = j := by
    by_contra hne
    have h3 : c i - c j = δ • (squash q.2 - squash p.2) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, h2, add_comm]
    have h4 := h.sep i j hne
    rw [h3, norm_smul, Real.norm_of_nonneg h.pos.le] at h4
    nlinarith [norm_sub_le (squash q.2) (squash p.2), Cerf.norm_squash_lt_one p.2,
      Cerf.norm_squash_lt_one q.2, h.pos]
  subst hij
  refine ⟨rfl, ?_, ?_⟩
  · have := congrArg unsquash (smul_right_injective ℂ h.pos.ne' (add_left_cancel h2))
    simpa using this
  · have h3 : Circle.exp (2 * Real.pi * p.1) = Circle.exp (2 * Real.pi * q.1) :=
      Circle.ext (congrArg Prod.fst h1)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
    refine ⟨-k, ?_⟩
    push_cast
    field_simp at hk
    linarith

/-- The circles over the centres as a link in space. -/
def roundLink (h : IsCircleSystem A c δ) : Canon.Link where
  numComponents := n
  curve i t := roundTube A c δ i (t, 0)
  smooth i := (h.contDiff_roundTube i).comp (contDiff_id.prodMk contDiff_const)
  periodic i t := by simp [roundTube, roundPoint, Canon.unitPoint_add_one]
  deriv_ne_zero i t h0 := by
    have hd := (((h.contDiff_roundTube i).differentiable (by simp) (t, 0)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).deriv
    exact one_ne_zero (congrArg Prod.fst (h.fderiv_roundTube_injective i (t, 0)
      ((hd.symm.trans h0).trans (map_zero _).symm)))
  eq_imp i j s t e :=
    ⟨(h.roundTube_eq_imp i j _ _ e).1, (h.roundTube_eq_imp i j _ _ e).2.2⟩

/-- The tubes are open tubes about the circles. -/
theorem isOpenTubeFamily_roundTube (h : IsCircleSystem A c δ) :
    (roundLink h).IsOpenTubeFamily (roundTube A c δ) where
  smooth := h.contDiff_roundTube
  periodic i t z := by simp [roundTube, roundPoint, Canon.unitPoint_add_one]
  deriv_bijective i p := ⟨h.fderiv_roundTube_injective i p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1
      (show Injective (fderiv ℝ (roundTube A c δ i) p).toLinearMap from
        h.fderiv_roundTube_injective i p)⟩
  eq_imp := h.roundTube_eq_imp
  core _ _ := rfl

/-- The circles with the framings of the round tubes. -/
def roundFramedLink (h : IsCircleSystem A c δ) : SpatialFramedLink :=
  ⟨roundLink h, Canon.Link.normalField (L := roundLink h) (roundTube A c δ) 1,
    (isOpenTubeFamily_roundTube h).isFraming_normalField⟩

/-- The tubes realise the framing zero. -/
theorem hasTubeFramings_zero (h : IsCircleSystem A c δ) :
    (roundLink h).HasTubeFramings (roundTube A c δ) 0 := by
  refine ⟨isOpenTubeFamily_roundTube h, fun i => ?_⟩
  have hv : ‖squash 1‖ < 1 := Cerf.norm_squash_lt_one 1
  have h0 := h.mem_disc i (v := 0) (by simp)
  simp only [smul_zero, add_zero] at h0
  have h1 := h.mem_disc i hv
  have hne : c i ≠ c i + δ • squash 1 := fun e => by
    have h2 : squash 1 = 0 := by simpa [h.pos.ne'] using e.symm
    have h3 := Cerf.unsquash_squash 1
    rw [h2] at h3
    simp [unsquash] at h3
  have hdis := areDisjointLoops_roundPoint h0.1 h1.1 hne h0.2 h1.2
  have e1 : (roundLink h).curve i = fun t => roundPoint A t (c i) :=
    funext fun t => by simp [roundLink, roundTube]
  show ∃ hd : AreDisjointLoops ((roundLink h).curve i) fun t => roundTube A c δ i (t, 1),
    Canon.linkingNumber hd = 0
  rw [e1]
  exact ⟨hdis, Canon.linkingNumber_eq_of_eq_intCast hdis
    (by rw [gaussLinkingIntegral_roundPoint h0.1 h1.1 hne h0.2 h1.2, Int.cast_zero])⟩

/-- The framings of the circles are zero. -/
theorem framingNumber_roundFramedLink (h : IsCircleSystem A c δ) (i : Fin n) :
    (roundFramedLink h).framingNumber i = 0 :=
  (hasTubeFramings_zero h).framingNumber_eq i

/-- The tubes realise the framings of the circles. -/
theorem hasTubeFramings_roundTube (h : IsCircleSystem A c δ) :
    (roundFramedLink h).toLink.HasTubeFramings (roundTube A c δ)
      (roundFramedLink h).framingNumber := by
  rw [show (roundFramedLink h).framingNumber = 0 from funext (framingNumber_roundFramedLink h)]
  exact hasTubeFramings_zero h

/-- The linking matrix of the circles is zero. -/
theorem linkingMatrix_roundFramedLink (h : IsCircleSystem A c δ) :
    (roundFramedLink h).linkingMatrix = 0 := by
  ext i j
  by_cases hij : i = j
  · simp only [SpatialFramedLink.linkingMatrix, dif_pos hij, Matrix.zero_apply]
    exact framingNumber_roundFramedLink h i
  · simp only [SpatialFramedLink.linkingMatrix, dif_neg hij, Matrix.zero_apply]
    refine Canon.linkingNumber_eq_of_eq_intCast _ ?_
    have hi := h.mem_disc i (v := 0) (by simp)
    have hj := h.mem_disc j (v := 0) (by simp)
    simp only [smul_zero, add_zero] at hi hj
    have hne : c i ≠ c j := fun e => by
      have := h.sep i j hij
      rw [e, sub_self, norm_zero] at this
      linarith [h.pos]
    have e : ∀ k, (roundFramedLink h).curve k = fun t => roundPoint A t (c k) :=
      fun k => funext fun t => by simp [roundFramedLink, roundLink, roundTube]
    rw [e, e, gaussLinkingIntegral_roundPoint hi.1 hj.1 hne hi.2 hj.2, Int.cast_zero]

/-- The sphere image of the circles is the set of points over the centres. -/
theorem mem_sphereImage_roundFramedLink_iff (h : IsCircleSystem A c δ) (q : Canon.SphereThree) :
    q ∈ (roundFramedLink h).toLink.sphereImage ↔ ∃ i, secondCoord (A.symm q.1) = c i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨i, ?_⟩
    change Fin n at i
    show secondCoord (A.symm (toSphereThree (roundTube A c δ i (t, 0))).1) = c i
    rw [h.toSphereThree_roundTube, A.symm_apply_apply, secondCoord_overDisc]
    simp
  · rintro ⟨i, hi⟩
    have hn : ‖A.symm q.1‖ = 1 := by rw [A.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 q.2
    obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq hn.le
    rw [hi] at hζ
    have h0 := h.mem_disc i (v := 0) (by simp)
    simp only [smul_zero, add_zero] at h0
    have hζ1 : ‖ζ‖ = 1 := (norm_overDisc_eq_one_iff (q := (ζ, c i)) h0.1).1 (hζ ▸ hn)
    have hζe : unitPoint (ζ.arg / (2 * Real.pi)) = ζ := by
      simpa [hζ1] using Canon.norm_mul_unitPoint_arg ζ
    refine ⟨_, mem_iUnion.2 ⟨i, ζ.arg / (2 * Real.pi), rfl⟩, Subtype.ext ?_⟩
    show (toSphereThree (roundTube A c δ i (_, 0))).1 = q.1
    rw [h.toSphereThree_roundTube, Cerf.squash_zero, smul_zero, add_zero, hζe, hζ,
      A.apply_symm_apply]

end HandleCalculus

end
