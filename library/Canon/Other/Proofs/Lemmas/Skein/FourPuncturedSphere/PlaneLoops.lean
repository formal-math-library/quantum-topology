import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Curves
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.HandlebodyChart
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Loops of the four-punctured plane

Loops given by smooth families in an open set of the plane have one skein. So the loops of the
twice-punctured disc in the half plane are affine images, and ellipses about the four points
become the standard circles.

## Main definitions

* `Canon.PlatModel.markedInclusion`, `Canon.PlatModel.halfPlaneHom`, `Canon.PlatModel.turnHom`

## Main results

* `Canon.PlatModel.halfPlaneHom_skein`, `Canon.PlatModel.turnHom_skein`
* `Canon.PlatModel.skein_eq_of_ovals`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon.Skein (twicePuncturedDisc)
open Canon.Skein.FourPuncturedSphere (planeCurve coe_planeCurve markedPlane mem_markedPlane puncture
  ellipsePoint contDiff_ellipsePoint periodic_ellipsePoint ellipsePoint_injective
  deriv_ellipsePoint_ne)

namespace Canon.PlatModel

/-- A smooth immersed loop in an open set of the plane, injective up to the period. -/
structure IsPlaneLoop (U : TopologicalSpace.Opens (ℝ × ℝ)) (f : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  mem : ∀ t, f t ∈ U
  periodic : Periodic f 1
  injective : ∀ s t, f s = f t → ∃ n : ℤ, t = s + n
  immersion : ∀ t, deriv f t ≠ 0

variable {U : TopologicalSpace.Opens (ℝ × ℝ)}

/-- The simple closed curve of a plane loop. -/
def IsPlaneLoop.curve {f : ℝ → ℝ × ℝ} (h : IsPlaneLoop U f) :
    SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U :=
  planeCurve f h.smooth h.mem h.periodic h.injective h.immersion

@[simp] lemma IsPlaneLoop.coe_curve {f : ℝ → ℝ × ℝ} (h : IsPlaneLoop U f) (t : ℝ) :
    (h.curve t : ℝ × ℝ) = f t := rfl

lemma deriv_coe_ne_zero (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) (t : ℝ) :
    deriv (fun u => (γ u : ℝ × ℝ)) t ≠ 0 := by
  intro h
  apply γ.immersion t
  have hd := mfderiv_comp t
    ((contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℝ × ℝ))).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp) (x := t))
    (g := (Subtype.val : U → ℝ × ℝ))
  rw [mfderiv_opens_val, mfderiv_eq_fderiv] at hd
  exact (DFunLike.congr_fun hd (1 : ℝ)).symm.trans
    ((fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (γ u : ℝ × ℝ)) (x := t)).trans h)

lemma contDiff_coe (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    ContDiff ℝ ∞ fun t => (γ t : ℝ × ℝ) :=
  (contMDiff_subtype_val.comp γ.contMDiff_toFun).contDiff

lemma isPlaneLoop_coe (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    IsPlaneLoop U fun t => (γ t : ℝ × ℝ) :=
  ⟨contDiff_coe γ, fun t => (γ t).2, fun t => congrArg Subtype.val (γ.periodic t),
    fun s t e => γ.injective_mod s t (Subtype.ext e), deriv_coe_ne_zero γ⟩

section

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) U) (R : Type*) [CommRing R] (A : Rˣ)

/-- Curves with the same points have one skein. -/
lemma skein_eq_of_image_eq {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U}
    (h : (range fun t => (γ t : ℝ × ℝ)) = range fun t => (δ t : ℝ × ℝ)) :
    γ.skein o R A = δ.skein o R A := by
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_)
  refine Subtype.val_injective.image_injective ?_
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp, ← range_comp]
  exact h

/-- The ends of a smooth family of plane loops have one skein. -/
theorem skein_eq_of_planeFamily {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U} (f : ℝ → ℝ → ℝ × ℝ)
    (hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => f x.1 x.2)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, IsPlaneLoop U (f s))
    (h0 : (range fun t => (γ t : ℝ × ℝ)) = range (f 0))
    (h1 : (range fun t => (δ t : ℝ × ℝ)) = range (f 1)) :
    γ.skein o R A = δ.skein o R A := by
  have hs : ∀ s, IsPlaneLoop U (f (smoothTransition s)) := fun s =>
    hloop _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hiso : (hs 0).curve.IsIsotopic (hs 1).curve := ⟨fun s => (hs s).curve,
    (ContMDiff.subtypeVal_comp_iff U _).1
      (show ContMDiff _ _ ∞ ((fun x : ℝ × ℝ => f (smoothTransition x.1) x.2)) from
        (show ContDiff ℝ ∞ fun x : ℝ × ℝ => f (smoothTransition x.1) x.2 from
          hf.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
              contDiff_snd)).contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd)),
    rfl, rfl⟩
  rw [skein_eq_of_image_eq o R A (δ := (hs 0).curve)
      (h0.trans (by simp [smoothTransition.zero])),
    skein_eq_of_image_eq o R A (γ := δ) (δ := (hs 1).curve)
      (h1.trans (by simp [smoothTransition.one]))]
  exact SkeinAlgebra.mk_eq_of_isIsotopic o R A hiso.flatLift

end

/-- An open map of the plane carries a curve to the curve of the image points. -/
lemma map_skein_eq {V : TopologicalSpace.Opens (ℝ × ℝ)}
    {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) U} {o' : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) V}
    (R : Type*) [CommRing R] (A : Rˣ) {m : U → V}
    (hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ m) (hmi : Injective m)
    (hmo : IsOrientationPreserving o o' m) (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U)
    (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) V)
    (h : (range fun t => (m (γ t) : ℝ × ℝ)) = range fun t => (δ t : ℝ × ℝ)) :
    SkeinAlgebra.inducedMap R A hm hmi hmo (γ.skein o R A) = δ.skein o' R A := by
  let γ' : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) V :=
    { toFun := fun t => m (γ t)
      contMDiff_toFun := hm.comp γ.contMDiff_toFun
      periodic := fun t => congrArg m (γ.periodic t)
      injective_mod := fun s t e => γ.injective_mod s t (hmi e)
      immersion := fun t e => γ.immersion t (hmo.injective_mfderiv (γ t)
        ((DFunLike.congr_fun (mfderiv_comp t (hm.mdifferentiableAt (by simp))
          (γ.contMDiff_toFun.mdifferentiableAt (by simp))) (1 : ℝ)).symm.trans
            (e.trans (map_zero _).symm))) }
  rw [SimpleClosedCurve.skein, SkeinAlgebra.map_mk_flatLift R A hm hmi hmo γ γ' fun _ => rfl]
  exact skein_eq_of_image_eq o' R A h

/-! ### The maps into the four-punctured plane -/

lemma markedPlane_le : markedPlane ≤ fourPuncturedPlane := fun p hp hmem => by
  obtain ⟨h, hne⟩ := mem_markedPlane.1 hp
  obtain ⟨e1, e2⟩ := hmem
  rcases sq_eq_one_iff.1 e1 with a | a <;> rcases sq_eq_one_iff.1 e2 with b | b
  exacts [hne 2 (Prod.ext a b), hne 1 (Prod.ext a b), by linarith, hne 0 (Prod.ext a b)]

/-- The marked half plane in the four-punctured plane. -/
def markedInclusion (p : markedPlane) : fourPuncturedPlane := ⟨p, markedPlane_le p.2⟩

lemma contMDiff_markedInclusion :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ markedInclusion :=
  (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1 contMDiff_subtype_val

lemma injective_markedInclusion : Injective markedInclusion := fun _ _ h =>
  Subtype.ext (congrArg (Subtype.val : fourPuncturedPlane → ℝ × ℝ) h)

lemma isOrientationPreserving_markedInclusion :
    IsOrientationPreserving Skein.FourPuncturedSphere.orientation planarOrientation
      markedInclusion := fun p =>
  preservesOrientationAt_plane (ManifoldOrientation.isOrientationPreserving_restrict _ _)
    isOrientationPreserving_planarOrientation_val contMDiff_markedInclusion (g := id)
    (fun _ => rfl) p differentiableAt_id (by simp [fderiv_id])

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skeins of the marked half plane in the four-punctured plane. -/
def inclusionHom : SkeinAlgebra Skein.FourPuncturedSphere.orientation R A →ₐ[R]
    SkeinAlgebra planarOrientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_markedInclusion injective_markedInclusion
    isOrientationPreserving_markedInclusion

/-- The skeins of the twice-punctured disc in the half plane `x < 0`. -/
def halfPlaneHom : SkeinAlgebra Skein.TwicePuncturedDisc.orientation R A →ₐ[R]
    SkeinAlgebra planarOrientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_halfPlaneMap injective_halfPlaneMap
    isOrientationPreserving_halfPlaneMap

/-- The skeins of the four-punctured plane after a half turn. -/
def turnHom : SkeinAlgebra planarOrientation R A →ₐ[R] SkeinAlgebra planarOrientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_planeTurn injective_planeTurn
      isOrientationPreserving_planeTurn

variable {R A}

lemma inclusionHom_skein (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane)
    (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (h : (range fun t => (γ t : ℝ × ℝ)) = range fun t => (δ t : ℝ × ℝ)) :
    inclusionHom R A (γ.skein _ R A) = δ.skein planarOrientation R A :=
  map_skein_eq R A contMDiff_markedInclusion injective_markedInclusion
    isOrientationPreserving_markedInclusion γ δ h

lemma turnHom_skein (γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (h : (range fun t => -(γ t : ℝ × ℝ)) = range fun t => (δ t : ℝ × ℝ)) :
    turnHom R A (γ.skein planarOrientation R A) = δ.skein planarOrientation R A :=
  map_skein_eq R A contMDiff_planeTurn injective_planeTurn isOrientationPreserving_planeTurn γ δ h

/-! ### Loops of the disc in the half plane -/

/-- The stretch of the disc partly replaced by halving. -/
def mixedStretch (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (1 - s) • discStretch p + (s / 2) • p

lemma mixedStretch_eq_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < 16) (hq : q.1 ^ 2 + q.2 ^ 2 < 16) :
    mixedStretch s p = mixedStretch s q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  set a := (1 - s) * (√3 / √(16 - (p.1 ^ 2 + p.2 ^ 2))) + s / 2 with ha
  set b := (1 - s) * (√3 / √(16 - (q.1 ^ 2 + q.2 ^ 2))) + s / 2 with hb
  have ha0 : 0 < a := by
    rcases hs.1.eq_or_lt with e | e
    · rw [ha, ← e]
      have := Real.sqrt_pos.2 (sub_pos.2 hp)
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
      simp only [sub_zero, one_mul, zero_div, add_zero]
      positivity
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (by positivity)) (by linarith)
  have hb0 : 0 ≤ b := add_nonneg
      (mul_nonneg (sub_nonneg.2 hs.2) (by positivity)) (by linarith [hs.1])
  have e1 : a * p.1 = b * q.1 := by
    have := congrArg Prod.fst h
    simp [mixedStretch, discStretch] at this
    linear_combination this
  have e2 : a * p.2 = b * q.2 := by
    have := congrArg Prod.snd h
    simp [mixedStretch, discStretch] at this
    linear_combination this
  have hn : a ^ 2 * (p.1 ^ 2 + p.2 ^ 2) = b ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    linear_combination (a * p.1 + b * q.1) * e1 + (a * p.2 + b * q.2) * e2
  have hab : a = b := by
    have hmono : ∀ {u v : ℝ}, u ≤ v → v < 16 → √3 / √(16 - u) ≤ √3 / √(16 - v) := fun huv hv =>
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (sub_pos.2 hv))
        (Real.sqrt_le_sqrt (by linarith))
    rcases lt_trichotomy (p.1 ^ 2 + p.2 ^ 2) (q.1 ^ 2 + q.2 ^ 2) with hlt | heq | hlt
    · exfalso
      have := mul_le_mul_of_nonneg_left (hmono hlt.le hq) (sub_nonneg.2 hs.2)
      nlinarith [pow_le_pow_left₀ ha0.le (show a ≤ b by linarith) 2,
        mul_lt_mul_of_pos_left hlt (pow_pos ha0 2), sq_nonneg q.1, sq_nonneg q.2]
    · rw [ha, hb, heq]
    · exfalso
      have := mul_le_mul_of_nonneg_left (hmono hlt.le hp) (sub_nonneg.2 hs.2)
      nlinarith [pow_le_pow_left₀ hb0 (show b ≤ a by linarith) 2,
        mul_lt_mul_of_pos_left hlt (pow_pos ha0 2), sq_nonneg q.1, sq_nonneg q.2]
  rw [← hab] at e1 e2
  exact Prod.ext (mul_left_cancel₀ ha0.ne' e1) (mul_left_cancel₀ ha0.ne' e2)

/-- The first phase: the stretch is replaced by halving. -/
def stretchPhase (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-exp (mixedStretch s p).2, (mixedStretch s p).1)

/-- The second phase: the exponential is replaced by a line. -/
def linearPhase (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-((1 - s) * exp (p.2 / 2) + s * (1 + p.2 / 8)), p.1 / 2)

/-- The affine place of a point of the disc in the half plane. -/
def affineHalfPlane (p : ℝ × ℝ) : ℝ × ℝ := (-1 - p.2 / 8, p.1 / 2)

variable (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)

lemma isPlaneLoop_stretchPhase {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop fourPuncturedPlane fun t => stretchPhase s (γ t) := by
  have hmem : ∀ t, (γ t : ℝ × ℝ).1 ^ 2 + (γ t : ℝ × ℝ).2 ^ 2 < 16 := fun t =>
    (Skein.mem_twicePuncturedDisc.1 (γ t).2).1
  have hS : ContDiff ℝ ∞ fun t => discStretch (γ t : ℝ × ℝ) :=
    contDiffOn_discStretch.comp_contDiff (contDiff_coe γ) hmem
  have hM : ContDiff ℝ ∞ fun t => mixedStretch s (γ t : ℝ × ℝ) :=
    (hS.const_smul (1 - s)).add ((contDiff_coe γ).const_smul (s / 2))
  refine ⟨hM.snd.exp.neg.prodMk hM.fst, fun t hmem' => ?_,
    fun t => congrArg (stretchPhase s) (congrArg Subtype.val (γ.periodic t)), fun u v e => ?_,
    fun t e => ?_⟩
  · obtain ⟨h1, h2⟩ := hmem'
    simp only [stretchPhase, neg_sq] at h1 h2
    have h0 : (mixedStretch s (γ t : ℝ × ℝ)).2 = 0 := (exp_eq_one_iff _).1
      ((pow_eq_one_iff_of_nonneg (exp_pos _).le two_ne_zero).1 h1)
    have key : ∀ a : ℝ, a ^ 2 = 4 → mixedStretch s (a, 0) = (a / 2, 0) := fun a ha => by
      have : √(16 - (4 : ℝ)) = 2 * √3 := by
        rw [show (16 : ℝ) - 4 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have h3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
      simp [mixedStretch, discStretch, ha, this]
      field_simp
      ring
    obtain ⟨-, e, e'⟩ := Skein.mem_twicePuncturedDisc.1 (γ t).2
    rcases sq_eq_one_iff.1 h2 with h | h
    · refine e ((mixedStretch_eq_iff hs (hmem t) (by norm_num)).1 ?_)
      rw [key 2 (by norm_num)]
      exact Prod.ext (by norm_num [h]) h0
    · refine e' ((mixedStretch_eq_iff hs (hmem t) (by norm_num)).1 ?_)
      rw [key (-2) (by norm_num)]
      exact Prod.ext (by norm_num [h]) h0
  · simp only [stretchPhase, Prod.mk.injEq, neg_inj, exp_eq_exp] at e
    exact γ.injective_mod u v (Subtype.ext ((mixedStretch_eq_iff hs (hmem u) (hmem v)).1
      (Prod.ext e.2 e.1)))
  · set v := deriv (fun u => (γ u : ℝ × ℝ)) t with hv
    set p := (γ t : ℝ × ℝ) with hp
    have hd : HasDerivAt (fun u => (γ u : ℝ × ℝ)) v t :=
      ((contDiff_coe γ).differentiable (by simp) t).hasDerivAt
    have hw : 0 < 16 - (p.1 ^ 2 + p.2 ^ 2) := sub_pos.2 (hmem t)
    have hF : DifferentiableAt ℝ discStretch p :=
      (contDiffOn_discStretch.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (hmem t))).differentiableAt (by simp)
    have hMd : HasDerivAt (fun u => mixedStretch s (γ u : ℝ × ℝ))
        ((1 - s) • fderiv ℝ discStretch p v + (s / 2) • v) t :=
      ((hF.hasFDerivAt.comp_hasDerivAt t hd).const_smul (1 - s)).add (hd.const_smul (s / 2))
    set w := (1 - s) • fderiv ℝ discStretch p v + (s / 2) • v with hwdef
    have hfull : HasDerivAt (fun u => stretchPhase s (γ u))
        (-(exp (mixedStretch s p).2 * w.2), w.1) t :=
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hMd).exp.neg).prodMk
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hMd)
    rw [hfull.deriv, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, or_iff_right (exp_pos _).ne'] at e
    obtain ⟨e2, e1⟩ := e
    rw [hwdef, fderiv_discStretch_apply (hmem t)] at e1 e2
    simp at e1 e2
    set g := √3 / √(16 - (p.1 ^ 2 + p.2 ^ 2))
    have hg : 0 < g := div_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hw)
    set k := (p.1 * v.1 + p.2 * v.2) / (16 - (p.1 ^ 2 + p.2 ^ 2))
    have hk : k * (16 - (p.1 ^ 2 + p.2 ^ 2)) = p.1 * v.1 + p.2 * v.2 := div_mul_cancel₀ _ hw.ne'
    have hm : 0 < (1 - s) * g + s / 2 := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; simpa using hg
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hg.le) (by linarith)
    have hk0 : k = 0 := by
      have : k * (((1 - s) * g + s / 2) * (16 - (p.1 ^ 2 + p.2 ^ 2)) +
          (1 - s) * g * (p.1 ^ 2 + p.2 ^ 2)) = 0 := by
        linear_combination p.1 * e1 + p.2 * e2 + ((1 - s) * g + s / 2) * hk
      refine (mul_eq_zero.1 this).resolve_right (ne_of_gt ?_)
      exact add_pos_of_pos_of_nonneg (mul_pos hm hw)
        (mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hg.le) (by positivity))
    rw [hk0] at e1 e2
    refine deriv_coe_ne_zero γ t (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.1 (show ((1 - s) * g + s / 2) * v.1 = 0 by linear_combination e1)
        ).resolve_left hm.ne'
    · exact (mul_eq_zero.1 (show ((1 - s) * g + s / 2) * v.2 = 0 by linear_combination e2)
        ).resolve_left hm.ne'

lemma isPlaneLoop_linearPhase {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop fourPuncturedPlane fun t => linearPhase s (γ t) := by
  have hneg : ∀ b : ℝ, -4 < b → 0 < (1 - s) * exp (b / 2) + s * (1 + b / 8) := fun b hb => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simpa using exp_pos (b / 2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (exp_pos _).le)
        (mul_pos h (by linarith))
  have hmono : StrictMono fun b : ℝ => (1 - s) * exp (b / 2) + s * (1 + b / 8) := fun a b hab => by
    have he := exp_lt_exp.2 (show a / 2 < b / 2 by linarith)
    rcases hs.1.eq_or_lt with h | h
    · subst h; simpa using he
    · nlinarith [mul_le_mul_of_nonneg_left he.le (sub_nonneg.2 hs.2),
        mul_lt_mul_of_pos_left hab h]
  have hc := contDiff_coe γ
  refine ⟨by unfold linearPhase; fun_prop, fun t h => ?_,
    fun t => congrArg (linearPhase s) (congrArg Subtype.val (γ.periodic t)), fun u v e => ?_,
    fun t e => ?_⟩
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨hlt, e, e'⟩ := Skein.mem_twicePuncturedDisc.1 (γ t).2
    simp only [linearPhase, neg_sq] at h1 h2
    have hb := hneg (γ t : ℝ × ℝ).2 (by nlinarith [sq_nonneg (γ t : ℝ × ℝ).1])
    have h0 : (γ t : ℝ × ℝ).2 = 0 :=
      hmono.injective (((pow_eq_one_iff_of_nonneg hb.le two_ne_zero).1 h1).trans (by norm_num))
    rcases sq_eq_one_iff.1 h2 with a | a
    · exact e (Prod.ext (show _ = (2 : ℝ) by linarith) h0)
    · exact e' (Prod.ext (show _ = (-2 : ℝ) by linarith) h0)
  · simp only [linearPhase, Prod.mk.injEq, neg_inj] at e
    exact γ.injective_mod u v (Subtype.ext (Prod.ext (by linarith [e.2]) (hmono.injective e.1)))
  · set v := deriv (fun u => (γ u : ℝ × ℝ)) t with hv
    have hd : HasDerivAt (fun u => (γ u : ℝ × ℝ)) v t :=
      ((contDiff_coe γ).differentiable (by simp) t).hasDerivAt
    have hd₁ : HasDerivAt (fun u => (γ u : ℝ × ℝ).1) v.1 t :=
      HasFDerivAt.comp_hasDerivAt (f := fun u => (γ u : ℝ × ℝ)) (l := fun q : ℝ × ℝ => q.1) t
        hasFDerivAt_fst hd
    have hd₂ : HasDerivAt (fun u => (γ u : ℝ × ℝ).2) v.2 t :=
      HasFDerivAt.comp_hasDerivAt (f := fun u => (γ u : ℝ × ℝ)) (l := fun q : ℝ × ℝ => q.2) t
        hasFDerivAt_snd hd
    have hfull : HasDerivAt (fun u => linearPhase s (γ u))
        (-((1 - s) * (exp ((γ t : ℝ × ℝ).2 / 2) * (v.2 / 2)) + s * (v.2 / 8)), v.1 / 2) t :=
      ((((hd₂.div_const 2).exp.const_mul (1 - s)).add
        (((hd₂.div_const 8).const_add 1).const_mul s)).neg).prodMk (hd₁.div_const 2)
    rw [hfull.deriv, Prod.mk_eq_zero, neg_eq_zero] at e
    refine deriv_coe_ne_zero γ t (Prod.ext (show v.1 = 0 by linarith [e.2]) ?_)
    have : v.2 * ((1 - s) * exp ((γ t : ℝ × ℝ).2 / 2) / 2 + s / 8) = 0 := by
      linear_combination e.1
    refine (mul_eq_zero.1 this).resolve_right (ne_of_gt ?_)
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simpa using exp_pos ((γ t : ℝ × ℝ).2 / 2)
    · have := mul_nonneg (sub_nonneg.2 hs.2) (exp_pos ((γ t : ℝ × ℝ).2 / 2)).le
      linarith

/-- A loop of the disc goes in the half plane to the skein of its affine image. -/
theorem halfPlaneHom_skein (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (h : (range fun t => affineHalfPlane (γ t)) = range fun t => (δ t : ℝ × ℝ)) :
    halfPlaneHom R A (γ.skein _ R A) = δ.skein planarOrientation R A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [show halfPlaneHom R A (γ.skein _ R A) =
      (isPlaneLoop_stretchPhase γ h0).curve.skein planarOrientation R A from
    map_skein_eq R A contMDiff_halfPlaneMap injective_halfPlaneMap
      isOrientationPreserving_halfPlaneMap γ _ (congrArg range (funext fun t => by
        simp [coe_halfPlaneMap, halfPlaneCoordinates, stretchPhase, mixedStretch]))]
  refine (skein_eq_of_planeFamily _ R A (δ := (isPlaneLoop_linearPhase γ h0).curve)
    (fun s t => stretchPhase s (γ t)) ?_ (fun s hs => isPlaneLoop_stretchPhase γ hs) rfl ?_).trans
    (skein_eq_of_planeFamily _ R A (fun s t => linearPhase s (γ t)) ?_
      (fun s hs => isPlaneLoop_linearPhase γ hs) rfl ?_)
  · have hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => discStretch (γ x.2 : ℝ × ℝ) :=
      contDiffOn_discStretch.comp_contDiff ((contDiff_coe γ).comp contDiff_snd)
        fun x => (Skein.mem_twicePuncturedDisc.1 (γ x.2).2).1
    have hc := (contDiff_coe γ).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    have hM : ContDiff ℝ ∞ fun x : ℝ × ℝ => mixedStretch x.1 (γ x.2 : ℝ × ℝ) :=
      ((contDiff_const.sub contDiff_fst).smul hS).add ((contDiff_fst.div_const 2).smul hc)
    exact hM.snd.exp.neg.prodMk hM.fst
  · refine congrArg range (funext fun t => ?_)
    simp [linearPhase, stretchPhase, mixedStretch]
    constructor <;> ring_nf
  · have hc := (contDiff_coe γ).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    unfold linearPhase
    fun_prop
  · rw [← h]
    refine congrArg range (funext fun t => ?_)
    simp [linearPhase, affineHalfPlane]
    ring

/-! ### Ovals -/

/-- The ellipse with centre `O` and semi-axes `P` along the coordinates. -/
def ovalPoint (O P : ℝ × ℝ) : ℝ → ℝ × ℝ := ellipsePoint O (P.1, 0) (0, P.2)

lemma ovalPoint_sq {P : ℝ × ℝ} (hP : 0 < P.1 ∧ 0 < P.2) (O : ℝ × ℝ) (t : ℝ) :
    (((ovalPoint O P t).1 - O.1) / P.1) ^ 2 + (((ovalPoint O P t).2 - O.2) / P.2) ^ 2 = 1 := by
  simp [ovalPoint, ellipsePoint, hP.1.ne', hP.2.ne']

lemma isPlaneLoop_oval {O P : ℝ × ℝ} (hP : 0 < P.1 ∧ 0 < P.2)
    (h : ∀ e ∈ endPoints, ((e.1 - O.1) / P.1) ^ 2 + ((e.2 - O.2) / P.2) ^ 2 ≠ 1) :
    IsPlaneLoop fourPuncturedPlane (ovalPoint O P) :=
  ⟨contDiff_ellipsePoint _ _ _, fun t ht => h _ ht (ovalPoint_sq hP O t),
    periodic_ellipsePoint _ _ _, ellipsePoint_injective (by simp [hP.1.ne', hP.2.ne']),
    deriv_ellipsePoint_ne (by simp [hP.1.ne', hP.2.ne'])⟩

/-- Concentric ovals with none of the four points between them have one skein. -/
theorem skein_eq_of_ovals {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane}
    {O P O' P' : ℝ × ℝ} (hγ : (range fun t => (γ t : ℝ × ℝ)) = range (ovalPoint O P))
    (hδ : (range fun t => (δ t : ℝ × ℝ)) = range (ovalPoint O' P'))
    (hP : 0 < P.1 ∧ 0 < P.2) (hP' : 0 < P'.1 ∧ 0 < P'.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ endPoints,
      ((e.1 - ((1 - s) * O.1 + s * O'.1)) / ((1 - s) * P.1 + s * P'.1)) ^ 2 +
        ((e.2 - ((1 - s) * O.2 + s * O'.2)) / ((1 - s) * P.2 + s * P'.2)) ^ 2 ≠ 1) :
    γ.skein planarOrientation R A = δ.skein planarOrientation R A := by
  refine skein_eq_of_planeFamily _ R A
    (fun s => ovalPoint ((1 - s) * O.1 + s * O'.1, (1 - s) * O.2 + s * O'.2)
      ((1 - s) * P.1 + s * P'.1, (1 - s) * P.2 + s * P'.2))
    (by unfold ovalPoint ellipsePoint; fun_prop)
    (fun s hs => isPlaneLoop_oval ⟨?_, ?_⟩ fun e he => h s hs e he) ?_ ?_
  · exact (convex_Ioi (0 : ℝ)) hP.1 hP'.1 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  · exact (convex_Ioi (0 : ℝ)) hP.2 hP'.2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  · simpa using hγ
  · simpa using hδ

lemma range_neg_ovalPoint (O P : ℝ × ℝ) :
    (range fun t => -ovalPoint O P t) = range (ovalPoint (-O) P) := by
  have e : ∀ t, -ovalPoint O P t = ovalPoint (-O) P (t + 1 / 2) := fun t => by
    simp only [ovalPoint, ellipsePoint, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring,
      cos_add_pi, sin_add_pi]
    ext <;> simp <;> ring
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩
  · exact ⟨t + 1 / 2, (e t).symm⟩
  · exact ⟨t - 1 / 2, (e _).trans (by rw [sub_add_cancel])⟩

/-- A loop about `(c, 0)` of the disc in affine coordinates is an oval. -/
lemma range_affineHalfPlane_circle {c r : ℝ} :
    (range fun t => affineHalfPlane (Skein.TwicePuncturedDisc.circlePoint c r t)) =
      range (ovalPoint (-1, c / 2) (r / 8, r / 2)) := by
  have e : ∀ t, affineHalfPlane (Skein.TwicePuncturedDisc.circlePoint c r t) =
      ovalPoint (-1, c / 2) (r / 8, r / 2) (t + 1 / 4) := fun t => by
    simp only [affineHalfPlane, Skein.TwicePuncturedDisc.circlePoint, ovalPoint, ellipsePoint,
      show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, cos_add_pi_div_two, sin_add_pi_div_two]
    ext <;> simp <;> ring
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩
  · exact ⟨_, (e t).symm⟩
  · exact ⟨t - 1 / 4, (e _).trans (by rw [sub_add_cancel])⟩

end Canon.PlatModel

end
