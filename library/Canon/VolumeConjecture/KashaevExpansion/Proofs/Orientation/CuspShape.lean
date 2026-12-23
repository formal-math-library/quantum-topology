/-
The orientation of the cusp of a positive structure at a tube.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.EndLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.ParallelTube
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.PeriodSign
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.SmoothLift

/-!
# The orientation of the cusp at a smooth tube

Let a smooth positive structure of finite volume live on the complement of the core of a tube
with a smooth parametrisation of positive Jacobian.  The meridian and the parallel are the
translations by `1` and `t` in one frame, and `Im t < 0`: in the coordinates (parallel angle,
meridian angle, minus logarithm of the radius) the lifted end preserves orientation and climbs the
horoball, so the negatives of `t` and `1` are positively oriented.

## Main results

* `VolumeConjecture.Expansion.Orientation.exists_translations_im_neg`
-/

noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped ContDiff Manifold MatrixGroups

namespace VolumeConjecture.Expansion.Orientation

open Canon Canon.UpperHalfSpace3
open Hyperbolic (CompleteStructure)

/-- A tube less its core, in polar coordinates, is a closed end of the complement of the core with
a relatively compact rest. -/
theorem exists_radialEnd {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ e : C(Torus × Ioc (0 : ℝ) 1, ↥(tubeCore τ)ᶜ), IsClosedEmbedding e ∧
      IsCompact (e '' {x | (x.2 : ℝ) < 1})ᶜ ∧
      ∀ x, ∃ w : ClosedDisc, (w : ℂ) = ((x.2 : ℝ) : ℂ) * x.1.2 ∧
        (e x : SphereThree) = τ (x.1.1, w) := by
  have hcore : ∀ p : SolidTorus, τ p ∈ tubeCore τ ↔ (p.2 : ℂ) = 0 := fun p => by
    refine ⟨?_, fun h => ⟨p.1, congrArg τ (Prod.ext rfl (Subtype.ext h.symm))⟩⟩
    rintro ⟨z, hz⟩
    rw [← hτ.isEmbedding.injective hz]
    rfl
  have hn : ∀ x : Torus × Ioc (0 : ℝ) 1, ‖((x.2 : ℝ) : ℂ) * x.1.2‖ = x.2 := fun x => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_eq_abs, abs_of_pos x.2.2.1]
  let j : C(Torus × Ioc (0 : ℝ) 1, SolidTorus) :=
    ⟨fun x => (x.1.1, ⟨_, mem_closedBall_zero_iff.2 ((hn x).trans_le x.2.2.2)⟩), by fun_prop⟩
  have hne : ∀ x, ((j x).2 : ℂ) ≠ 0 := fun x => mul_ne_zero
    (Complex.ofReal_ne_zero.2 x.2.2.1.ne') (Circle.coe_ne_zero _)
  have hsur : ∀ p : SolidTorus, (p.2 : ℂ) ≠ 0 → p ∈ range j := fun p hp => by
    refine ⟨((p.1, ⟨(p.2 : ℂ) / ‖(p.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 ?_⟩),
      ⟨‖(p.2 : ℂ)‖, norm_pos_iff.2 hp, mem_closedBall_zero_iff.1 p.2.2⟩),
      Prod.ext rfl (Subtype.ext ?_)⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp)]
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp))
  let j' : Torus × Ioc (0 : ℝ) 1 → ↥((τ : SolidTorus → SphereThree) ⁻¹' (tubeCore τ)ᶜ) :=
    fun x => ⟨j x, fun h => hne x ((hcore _).1 h)⟩
  have hinj : Function.Injective j := fun x y h => by
    have h2 : ((x.2 : ℝ) : ℂ) * x.1.2 = ((y.2 : ℝ) : ℂ) * y.1.2 :=
      congrArg (fun p : SolidTorus => (p.2 : ℂ)) h
    have hr : x.2 = y.2 := Subtype.ext ((hn x).symm.trans ((congrArg norm h2).trans (hn y)))
    rw [hr] at h2
    exact Prod.ext (Prod.ext (congrArg Prod.fst h :)
      (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 y.2.2.1.ne') h2))) hr
  have hj' : IsClosedEmbedding j' := by
    refine .of_continuous_injective_isClosedMap (j.continuous.subtype_mk _)
      (fun x y h => hinj (congrArg Subtype.val h)) ?_
    -- the inverse is continuous
    let g : ↥((τ : SolidTorus → SphereThree) ⁻¹' (tubeCore τ)ᶜ) → Torus × Ioc (0 : ℝ) 1 := fun p =>
      ((p.1.1, ⟨(p.1.2 : ℂ) / ‖(p.1.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 fun h => p.2 ((hcore _).2 h))])⟩),
        ⟨‖(p.1.2 : ℂ)‖, norm_pos_iff.2 fun h => p.2 ((hcore _).2 h),
          mem_closedBall_zero_iff.1 p.1.2.2⟩)
    have hg : Continuous g := by
      refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
        (Continuous.subtype_mk (by fun_prop) _)
      exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => p.2 ((hcore _).2 h))
    have hgj : ∀ p, j' (g p) = p := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 fun h => p.2 ((hcore _).2 h))))))
    intro s hs
    convert hs.preimage hg using 1
    ext p
    refine ⟨?_, fun hp => ⟨g p, hp, hgj p⟩⟩
    rintro ⟨x, hx, rfl⟩
    show g (j' x) ∈ s
    rwa [show g (j' x) = x from hinj (congrArg Subtype.val (hgj (j' x)))]
  have hcl := hτ.isEmbedding.continuous.isClosedEmbedding hτ.isEmbedding.injective
  let e : C(Torus × Ioc (0 : ℝ) 1, ↥(tubeCore τ)ᶜ) :=
    ⟨fun x => ⟨τ (j x), fun h => hne x ((hcore _).1 h)⟩,
      (hτ.isEmbedding.continuous.comp j.continuous).subtype_mk _⟩
  refine ⟨e, (hcl.restrictPreimage _).comp hj', ?_, fun x => ⟨_, rfl, rfl⟩⟩
  have := hτ.compactSpace_knotExterior
  have h : e '' {x | (x.2 : ℝ) < 1} = Subtype.val ⁻¹' (knotExterior τ)ᶜ := by
    ext y
    simp only [tubeExterior, iUnion_const, compl_compl, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, show ‖((j x).2 : ℂ)‖ < 1 from (hn x).trans_lt hx, rfl⟩
    · rintro ⟨p, hp, hpy⟩
      obtain ⟨x, rfl⟩ := hsur p fun h => y.2 (hpy ▸ (hcore p).2 h)
      exact ⟨x, show (x.2 : ℝ) < 1 from (hn x) ▸ hp, Subtype.ext hpy⟩
  rw [h, ← preimage_compl, compl_compl]
  convert isCompact_range (knotExteriorToCompl τ).continuous using 1
  ext y
  exact ⟨fun hy => ⟨⟨y.1, hy⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩

/-- A horizontal translation in a frame, in the two models. -/
theorem isometryGroupEquiv_conj_translation (a : SL(2, ℂ)) (w : ℂ) :
    Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius a *
      Hyperbolic.translation w * (Hyperbolic.moebius a)⁻¹) =
      frameTranslation a w := by
  have h : Hyperbolic.moebius (translationMatrix w) = Hyperbolic.translation w :=
    Hyperbolic.moebius_translation w
  rw [← h, ← map_inv, ← map_mul, ← map_mul, Hyperbolic.isometryGroupEquiv_moebius]
  rfl

/-- The Jacobian of a tube map in the coordinates (parallel angle, meridian angle, minus logarithm
of the radius), in full turns. -/
theorem det_polar_pos {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    (hJ : ∀ a, 0 < tubeJacobian G a) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      G (y 0, Complex.exp ((-(y 2) : ℝ) + (2 * π * y 1 : ℝ) * Complex.I))) x).det := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  set w := Complex.exp ((-(x 2) : ℝ) + (2 * π * x 1 : ℝ) * Complex.I)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp ((-(y 2) : ℝ) + (2 * π * y 1 : ℝ) * Complex.I))
      (w • (Complex.ofRealCLM.comp (-p 2) +
        Complex.I • Complex.ofRealCLM.comp ((2 * π) • p 1))) x := by
    refine HasFDerivAt.cexp ((Complex.ofRealCLM.hasFDerivAt.comp x (p 2).hasFDerivAt.neg).add ?_)
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x ((p 1).hasFDerivAt.const_mul (2 * π))).mul_const
      Complex.I
    exact h
  have h2 := ((hG.differentiable (by simp)) (x 0, w)).hasFDerivAt.comp x
    ((p 0).hasFDerivAt.prodMk h1)
  set A := fderiv ℝ G (x 0, w) with hA'
  obtain ⟨a₀, ha₀⟩ : ∃ v, A (1, 0) = v := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ v, A (0, 1) = v := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ v, A (0, Complex.I) = v := ⟨_, rfl⟩
  have hA : ∀ (s : ℝ) (z : ℂ), A (s, z) = s • a₀ + (z.re • a₁ + z.im • a₂) := fun s z => by
    rw [← ha₀, ← ha₁, ← ha₂, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => G (y 0, Complex.exp
      ((-(y 2) : ℝ) + (2 * π * y 1 : ℝ) * Complex.I))) _ x := h2
  rw [h3.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have hw : 0 < w.re ^ 2 + w.im ^ 2 := by
    have := Complex.normSq_pos.2 (Complex.exp_ne_zero ((-(x 2) : ℝ) +
      (2 * π * x 1 : ℝ) * Complex.I))
    rw [Complex.normSq_apply] at this
    nlinarith
  have key := mul_pos (mul_pos two_pi_pos hw) (hJ (x 0, w))
  refine lt_of_lt_of_eq key ?_
  simp only [tubeJacobian, Matrix.det_fin_three, Matrix.of_apply, ← hA']
  simp [LinearMap.toMatrix_apply, p, hA]
  ring

/-- A translation of the upper half-space in the coordinates of the logarithmic chart. -/
theorem logChart_symm_translationMatrix_smul (v : ℂ) (x : UpperHalfSpace3) :
    Hyperbolic.CoordinateModels.logChartHomeomorph.symm
        (Hyperbolic.UpperHalfSpace.toOther.symm (translationMatrix v • x)) =
      Hyperbolic.CoordinateModels.logChartHomeomorph.symm
          (Hyperbolic.UpperHalfSpace.toOther.symm x) + WithLp.toLp 2 ![v.re, v.im, 0] := by
  have h : ∀ p : UpperHalfSpace3, Hyperbolic.CoordinateModels.logChartHomeomorph.symm
      (Hyperbolic.UpperHalfSpace.toOther.symm p) =
        WithLp.toLp 2 ![p.base.re, p.base.im, Real.log p.height] := fun _ => rfl
  rw [h, h, translationMatrix_smul_base, translationMatrix_smul_height, ← WithLp.toLp_add]
  congr 1
  ext k
  fin_cases k <;> simp

/-- A continuous function of three variables with horizontal periods one is bounded above on a
horizontal plane. -/
theorem exists_forall_le_of_periodic {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    (h0 : ∀ z, f (z + EuclideanSpace.single 0 1) = f z)
    (h1 : ∀ z, f (z + EuclideanSpace.single 1 1) = f z) (c : ℝ) :
    ∃ M, ∀ y : EuclideanSpace ℝ (Fin 3), y 2 = c → f y ≤ M := by
  have hplane : Continuous fun z : ℝ × ℝ => (!₂[z.1, z.2, c] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image (hf.comp hplane).continuousOn
  refine ⟨M, fun y hy => ?_⟩
  have hp0 : ∀ b, Function.Periodic (fun a => f !₂[a, b, c]) 1 := fun b a => by
    refine Eq.trans (congrArg f ?_) (h0 !₂[a, b, c])
    ext k
    fin_cases k <;> simp
  have hp1 : ∀ a, Function.Periodic (fun b => f !₂[a, b, c]) 1 := fun a b => by
    refine Eq.trans (congrArg f ?_) (h1 !₂[a, b, c])
    ext k
    fin_cases k <;> simp
  have hy' : y = !₂[y 0, y 1, c] := by
    ext k
    fin_cases k <;> simp [hy]
  rw [hy']
  refine le_of_eq_of_le (((hp0 (y 1)).sub_int_mul_eq ⌊y 0⌋).symm.trans
    ((hp1 _).sub_int_mul_eq ⌊y 1⌋).symm)
    (hM ⟨(y 0 - ⌊y 0⌋ * 1, y 1 - ⌊y 1⌋ * 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩)
  all_goals linarith [Int.floor_le (y 0), Int.lt_floor_add_one (y 0), Int.floor_le (y 1),
    Int.lt_floor_add_one (y 1)]

/-- A map of a half-space that preserves orientation, moves by `-t` and by `-1` with the two
horizontal periods and climbs from one plane to another has `Im t < 0`. -/
theorem im_neg_of_periods {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ y, 0 < y 2 → ContDiffAt ℝ ∞ F y ∧ 0 < (fderiv ℝ F y).det) {t : ℂ}
    (h0 : ∀ y, F (y + EuclideanSpace.single 0 1) =
      F y + WithLp.toLp 2 ![(-t).re, (-t).im, 0])
    (h1 : ∀ y, F (y + EuclideanSpace.single 1 1) = F y + WithLp.toLp 2 ![-1, 0, 0])
    {c₀ c₁ h : ℝ} (hc : 0 < c₀) (hle : c₀ ≤ c₁) (hlow : ∀ y, y 2 = c₀ → F y 2 ≤ h)
    (hhigh : ∀ y, y 2 = c₁ → h + 1 ≤ F y 2) : t.im < 0 := by
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  have hsingle : ∀ i : Fin 3, E.symm (Pi.single i 1) = EuclideanSpace.single i 1 := fun i => by
    ext k
    simp [E, EuclideanSpace.equiv]
  have hsign := det_periods_pos (F := E ∘ F ∘ E.symm) (α := 0) (β := c₁ + 1)
    (fun x hx => ((E.contDiff.contDiffAt.comp x ((hF (E.symm x) hx.1).1.comp x
      E.symm.contDiff.contDiffAt)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt)
    (fun x hx => by
      obtain ⟨hd1, hd2⟩ := hF (E.symm x) hx.1
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hd2
      refine lt_of_lt_of_eq hd2 (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      have hd : HasFDerivAt (E ∘ F ∘ E.symm)
          ((E : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).comp
            ((fderiv ℝ F (E.symm x)).comp (E.symm : (Fin 3 → ℝ) →L[ℝ] _))) x :=
        E.hasFDerivAt.comp x
          ((hd1.differentiableAt (by simp)).hasFDerivAt.comp x E.symm.hasFDerivAt)
      simp [LinearMap.toMatrix_apply, partialDeriv, hd.fderiv, hsingle]
      rfl)
    (v := ![(-t).re, (-t).im, 0]) (w := ![-1, 0, 0]) rfl rfl
    (fun x _ => by
      simp only [Function.comp_apply, map_add, hsingle, h0]
      rfl)
    (fun x _ => by
      simp only [Function.comp_apply, map_add, hsingle, h1]
      rfl)
    (c₀ := c₀) (c₁ := c₁) (h := h) ⟨hc, by linarith⟩ ⟨hc.trans_le hle, by linarith⟩ hle
    (fun x hx => hlow _ hx) (fun x hx => hhigh _ hx)
  simp at hsign
  linarith

section EndLift

variable {τ : SolidTorus → SphereThree} {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {q : UpperHalfSpace3 → ↥(tubeCore τ)ᶜ} {e : C(Torus × Ioc (0 : ℝ) 1, ↥(tubeCore τ)ᶜ)}
  {L : C(EndCover, UpperHalfSpace3)} {δ : Multiplicative (ℤ × ℤ) →* Γ}

/-- The class of a curve on the boundary torus of a tube moves the lifted end by the deck
translation of its two winding numbers. -/
theorem monodromy_torusCurve (hτ : IsTube τ) (hq : IsQuotientCoveringMap q Γ)
    (heval : ∀ x, ∃ w : ClosedDisc, (w : ℂ) = ((x.2 : ℝ) : ℂ) * x.1.2 ∧
      (e x : SphereThree) = τ (x.1.1, w))
    (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w) (n : ℤ × ℤ)
    (c : C(Circle, ↥(tubeCore τ)ᶜ)) (hc : ∀ z, c z = hτ.torusToCompl (z ^ n.1, z ^ n.2))
    (e₀ : q ⁻¹' {c 1}) (he₀ : L ((0, 0), ⟨1, by norm_num⟩) = e₀.1) :
    hq.fundamentalGroupToMulOpposite e₀ (curveClass c) =
      MulOpposite.op (δ (Multiplicative.ofAdd n)) := by
  refine fundamentalGroupToMulOpposite_curveClass hq c e₀
    ⟨fun s => L ((n.1 * (2 * π * s), n.2 * (2 * π * s)), ⟨1, by norm_num⟩),
      L.continuous.comp (by fun_prop)⟩ (by simpa using he₀) ?_ fun s => ?_
  · show L _ = δ (Multiplicative.ofAdd n) • e₀.1
    rw [← he₀, ← hδ]
    simp [endShift, mul_comm]
  · refine (hL _).trans (Subtype.ext ?_)
    rw [hc]
    obtain ⟨w, hw, hew⟩ := heval (endExp
      ((n.1 * (2 * π * s), n.2 * (2 * π * s)), ⟨1, by norm_num⟩))
    refine hew.trans (congrArg τ (Prod.ext ?_ (Subtype.ext (hw.trans ?_))))
    · exact Circle.exp_intCast_mul _ _
    · show ((1 : ℝ) : ℂ) * (Circle.exp _ : Circle) = _
      rw [Complex.ofReal_one, one_mul, Circle.exp_intCast_mul]
      rfl

/-- Cusp data of a smooth positive structure, seen in the lifted end of a smooth tube of positive
Jacobian, have a translation of negative imaginary part along the parallel. -/
theorem im_neg_of_endLift (hG : ContDiff ℝ ∞ G) (hJ : ∀ a, 0 < tubeJacobian G a)
    (hτG : ∀ (s : ℝ) (w : ClosedDisc),
      τ (Circle.exp (2 * π * s), w) = toSphereThree (G (s, w)))
    {U : TopologicalSpace.Opens SphereThree} {oU : Manifold.Orientation (𝓡 3) U}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    {S : CompleteStructure U} (hpos : S.IsPositive oU)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (hqS : ∀ p, (q p : SphereThree) =
      (S.proj (Hyperbolic.UpperHalfSpace.toOther.symm p) : U))
    (hq : IsQuotientCoveringMap q Γ) (he : IsClosedEmbedding e)
    (heval : ∀ x, ∃ w : ClosedDisc, (w : ℂ) = ((x.2 : ℝ) : ℂ) * x.1.2 ∧
      (e x : SphereThree) = τ (x.1.1, w))
    (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {g : SL(2, ℂ)} {h : ℝ} {t : ℂ}
    (hdata : IsCuspData Γ (fun _ : Unit => g) (fun _ => h)
      (fun _ => (δ (Multiplicative.ofAdd (0, 1)))⁻¹) (fun _ => (δ (Multiplicative.ofAdd (1, 0)))⁻¹)
      (fun _ => t)) :
    t.im < 0 := by
  set B := Hyperbolic.moebius g⁻¹
  have hP : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun y => (S.moved B).proj (Hyperbolic.CoordinateModels.logChart y) :=
    contMDiff_proj_moved hsm B
  have hPpos := isPositive_moved hpos g⁻¹
  let coord : UpperHalfSpace3 → EuclideanSpace ℝ (Fin 3) := fun x =>
    Hyperbolic.CoordinateModels.logChartHomeomorph.symm (Hyperbolic.UpperHalfSpace.toOther.symm x)
  let r : EuclideanSpace ℝ (Fin 3) → Ioc (0 : ℝ) 1 := fun y =>
    ⟨Real.exp (-max (y 2) 0), Real.exp_pos _, Real.exp_le_one_iff.2 (by simp)⟩
  let W : EuclideanSpace ℝ (Fin 3) → EndCover := fun y => ((2 * π * y 0, 2 * π * y 1), r y)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => coord (g⁻¹ • L (W y))
  have hWc : Continuous W := by fun_prop
  have hFc : Continuous F :=
    (Hyperbolic.CoordinateModels.logChartHomeomorph.symm.continuous.comp
      Hyperbolic.UpperHalfSpace.toOther.symm.continuous).comp
        ((continuous_const_smul g⁻¹).comp (L.continuous.comp hWc))
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    G (y 0, Complex.exp ((-(y 2) : ℝ) + (2 * π * y 1 : ℝ) * Complex.I))
  have hproj : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < y 2 →
      ((S.moved B).proj (Hyperbolic.CoordinateModels.logChart (F y)) : SphereThree) =
        toSphereThree (Ψ y) := by
    intro y hy
    have h1 : Hyperbolic.CoordinateModels.logChart (F y) =
        Hyperbolic.UpperHalfSpace.toOther.symm (g⁻¹ • L (W y)) :=
      Hyperbolic.CoordinateModels.logChartHomeomorph.apply_symm_apply _
    have h2 : B⁻¹ (Hyperbolic.UpperHalfSpace.toOther.symm (g⁻¹ • L (W y))) =
        Hyperbolic.UpperHalfSpace.toOther.symm (L (W y)) := by
      refine Hyperbolic.UpperHalfSpace.toOther.injective ?_
      rw [← map_inv, inv_inv, IsometryEquiv.apply_symm_apply]
      show Hyperbolic.UpperHalfSpace.toOther (g • _) = _
      rw [Hyperbolic.UpperHalfSpace.toOther_smul, IsometryEquiv.apply_symm_apply, smul_inv_smul]
    rw [h1, moved_proj, h2, ← hqS, hL]
    obtain ⟨w, hw, hew⟩ := heval (endExp (W y))
    rw [hew]
    refine (hτG (y 0) w).trans ?_
    congr 2
    refine Prod.ext rfl (hw.trans ?_)
    show ((Real.exp (-max (y 2) 0) : ℝ) : ℂ) * (Circle.exp (2 * π * y 1) : Circle) = _
    rw [max_eq_left hy.le, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
  have hsmooth : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < y 2 →
      ContDiffAt ℝ ∞ F y ∧ 0 < (fderiv ℝ F y).det := by
    intro y hy
    have hne : ((S.moved B).proj (Hyperbolic.CoordinateModels.logChart (F y)) : SphereThree) ≠
        SphereThree.northPole := (hproj y hy).symm ▸ toSphereThree_ne_northPole _
    obtain ⟨hP1, hP2⟩ := contDiffAt_det_pos_chart hU hP hPpos hne
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hΨ : ContDiff ℝ ∞ Ψ := hG.comp ((hp 0).prodMk
      (((Complex.ofRealCLM.contDiff.comp (hp 2).neg).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hp 1))).mul contDiff_const)).cexp))
    refine contDiffAt_det_pos_of_comp hFc.continuousAt hP1 hP2 hΨ.contDiffAt (det_polar_pos hG hJ y)
      ?_
    filter_upwards [(isOpen_Ioi.preimage (hp 2).continuous).mem_nhds hy] with z hz
    simp only [Function.comp_apply, hproj z hz, ofSphereThree_toSphereThree]
  -- periods
  have hshift : ∀ (a b : ℤ) (n : ℤ × ℤ) (v : ℂ),
      δ (Multiplicative.ofAdd n) = ((δ (Multiplicative.ofAdd (0, 1)))⁻¹) ^ a *
        ((δ (Multiplicative.ofAdd (1, 0)))⁻¹) ^ b → (b : ℂ) * t + (a : ℂ) * 1 = v →
      ∀ y y', W y' = endShift n (W y) → F y' = F y + WithLp.toLp 2 ![v.re, v.im, 0] := by
    intro a b n v hn hv y y' hW
    show coord (g⁻¹ • L (W y')) = _
    rw [hW, hδ, hn, hdata.lattice_smul () a b, hv]
    exact logChart_symm_translationMatrix_smul v _
  have hW0 : ∀ y, W (y + EuclideanSpace.single 0 1) = endShift (1, 0) (W y) := fun y => by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;> simp [W, r, endShift]
    ring
  have hW1 : ∀ y, W (y + EuclideanSpace.single 1 1) = endShift (0, 1) (W y) := fun y => by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;> simp [W, r, endShift]
    ring
  have hF0 : ∀ y, F (y + EuclideanSpace.single 0 1) =
      F y + WithLp.toLp 2 ![(-t).re, (-t).im, 0] := fun y =>
    hshift 0 (-1) (1, 0) (-t) (by simp) (by simp) y _ (hW0 y)
  have hF1 : ∀ y, F (y + EuclideanSpace.single 1 1) = F y + WithLp.toLp 2 ![-1, 0, 0] := fun y =>
    (hshift (-1) 0 (0, 1) (-1) (by simp) (by simp) y _ (hW1 y)).trans (by simp)
  -- a plane below and a plane above
  obtain ⟨h₀, hlow⟩ := exists_forall_le_of_periodic (f := fun y => F y 2)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hFc)
    (fun z => by simp [hF0 z]) (fun z => by simp [hF1 z]) 1
  obtain ⟨r₁, hr₁, hhigh⟩ := exists_forall_height_gt hdata hlift hq he hL hδ (inv_inv _).symm
    (Real.exp (h₀ + 1))
  refine im_neg_of_periods hsmooth hF0 hF1 (c₁ := max 1 (1 - Real.log r₁)) zero_lt_one
    (le_max_left _ _) hlow fun y hy => ?_
  have h1 := hhigh (W y) (by
    show Real.exp (-max (y 2) 0) < r₁
    rw [← Real.lt_log_iff_exp_lt hr₁.1, hy, max_eq_left (zero_le_one.trans (le_max_left _ _))]
    linarith [le_max_right 1 (1 - Real.log r₁)])
  exact ((Real.lt_log_iff_exp_lt (UpperHalfSpace3.height_pos _)).2 h1).le

end EndLift

variable {τ : SolidTorus → SphereThree} {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- **The orientation of the cusp.** -/
theorem exists_translations_im_neg (hτ : IsTube τ) (hG : ContDiff ℝ ∞ G)
    (hJ : ∀ a, 0 < tubeJacobian G a)
    (hτG : ∀ (s : ℝ) (w : ClosedDisc),
      τ (Circle.exp (2 * π * s), w) = toSphereThree (G (s, w)))
    {U : TopologicalSpace.Opens SphereThree} (hUτ : (U : Set SphereThree) = (tubeCore τ)ᶜ)
    (oU : Manifold.Orientation (𝓡 3) U)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (S : CompleteStructure U) (hpos : S.IsPositive oU)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (hvol : S.volume ≠ ⊤) :
    ∃ (Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* S.Γ) (a : SL(2, ℂ))
      (t : ℂ),
      (Φ hτ.meridianClass).1 = Hyperbolic.moebius a * Hyperbolic.translation 1 *
        (Hyperbolic.moebius a)⁻¹ ∧
      (Φ hτ.longitudeClass).1 = Hyperbolic.moebius a * Hyperbolic.translation t *
        (Hyperbolic.moebius a)⁻¹ ∧
      t.im < 0 := by
  have hΓ : IsUniformizingGroup (Hyperbolic.otherGroup S.Γ) ↥(tubeCore τ)ᶜ :=
    S.isUniformizingGroup.congr (Homeomorph.setCongr hUτ)
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul (Hyperbolic.otherGroup S.Γ) UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hlift := hτ.exists_toIsometryEquiv_eq hΓ
  obtain ⟨D, -, hD, hDf⟩ := S.exists_isFundamentalDomain_ne_top (lt_top_iff_ne_top.2 hvol)
  obtain ⟨κ, -, ⟨C⟩⟩ := hΓ.exists_cuspCover_of_measure_ne_top hlift hD hDf
  set φ := (Homeomorph.setCongr hUτ.symm).trans S.otherHomeomorph
  set q := ⇑φ.symm ∘ Quotient.mk (MulAction.orbitRel (Hyperbolic.otherGroup S.Γ) UpperHalfSpace3)
  have hq : IsQuotientCoveringMap q (Hyperbolic.otherGroup S.Γ) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Hyperbolic.otherGroup S.Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  have hqval : ∀ p, (q p : SphereThree) =
      (S.proj (Hyperbolic.UpperHalfSpace.toOther.symm p) : U) := fun p => by
    obtain ⟨x, rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective p
    rw [IsometryEquiv.symm_apply_apply]
    show ((φ.symm (Quotient.mk _ _) : ↥(tubeCore τ)ᶜ) : SphereThree) = _
    rw [← Hyperbolic.CompleteStructure.otherHomeomorph_proj]
    exact congrArg (fun u : ↥(tubeCore τ)ᶜ => (u : SphereThree))
      (φ.symm_apply_eq.2 (congrArg S.otherHomeomorph (Subtype.ext rfl)) :
        φ.symm (S.otherHomeomorph (S.proj x)) = ⟨(S.proj x : U).1, hUτ ▸ (S.proj x).2⟩)
  obtain ⟨e, he, hrest, heval⟩ := exists_radialEnd hτ
  let w₀ : EndCover := ((0, 0), ⟨1, by norm_num⟩)
  have hbase : e (endExp w₀) = hτ.torusToCompl (1, 1) := Subtype.ext <| by
    obtain ⟨w, hw, hew⟩ := heval (endExp w₀)
    rw [hew]
    show τ _ = τ _
    refine congrArg τ (Prod.ext Circle.exp_zero (Subtype.ext (hw.trans ?_)))
    show ((1 : ℝ) : ℂ) * (Circle.exp 0 : Circle) = ((1 : Circle) : ℂ)
    rw [Circle.exp_zero, Complex.ofReal_one, one_mul]
  obtain ⟨p, hp⟩ := hq.surjective (hτ.torusToCompl (1, 1))
  obtain ⟨L, δ, hL0, hL, hδ⟩ := exists_endLift hq e (hp.trans hbase.symm)
  obtain ⟨g, h, t, hdata⟩ := C.exists_isCuspData_of_endLift hΓ hlift hq he hrest hL hδ
    (m := (δ (Multiplicative.ofAdd (0, 1)))⁻¹) (l := (δ (Multiplicative.ofAdd (1, 0)))⁻¹)
    fun x => by
      have key : ∀ a b : ℤ, ((δ (Multiplicative.ofAdd (0, 1)))⁻¹) ^ a *
          ((δ (Multiplicative.ofAdd (1, 0)))⁻¹) ^ b = δ (Multiplicative.ofAdd (-b, -a)) :=
        fun a b => by
        simp only [inv_zpow', ← map_zpow, ← map_mul, ← ofAdd_zsmul, ← ofAdd_add]
        congr 2
        ext <;> simp
      simp only [key]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨-n.toAdd.2, -n.toAdd.1, by simp⟩
      · rintro ⟨a, b, rfl⟩
        exact ⟨_, rfl⟩
  let e₀ : q ⁻¹' {hτ.torusToCompl (1, 1)} := ⟨p, hp⟩
  let Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* S.Γ :=
    ((hq.fundamentalGroupEquiv e₀).trans (MulEquiv.inv' _).symm).trans
      (Hyperbolic.otherGroupEquiv S.Γ).symm
  have htrans : ∀ (n : ℤ × ℤ) (c : C(Circle, ↥(tubeCore τ)ᶜ))
      (hc1 : c 1 = hτ.torusToCompl (1, 1)), (∀ z, c z = hτ.torusToCompl (z ^ n.1, z ^ n.2)) →
      ∀ v : ℂ, (∀ x : UpperHalfSpace3,
        (δ (Multiplicative.ofAdd n))⁻¹ • g • x = g • translationMatrix v • x) →
      ∀ x : S.Γ, Hyperbolic.otherGroupEquiv S.Γ x = ((MulEquiv.inv' _).symm
        (hq.fundamentalGroupToMulOpposite ⟨p, hp.trans hc1.symm⟩ (curveClass c))) →
      x.1 = Hyperbolic.moebius g * Hyperbolic.translation v * (Hyperbolic.moebius g)⁻¹ := by
    intro n c hc1 hc v hv x hx
    rw [monodromy_torusCurve hτ hq heval hL hδ n c hc ⟨p, hp.trans hc1.symm⟩ hL0] at hx
    refine Hyperbolic.isometryGroupEquiv.injective ?_
    rw [isometryGroupEquiv_conj_translation]
    refine (congrArg Subtype.val hx).trans (IsometryEquiv.ext fun y => ?_)
    obtain ⟨z, rfl⟩ : ∃ z, y = g • z := ⟨g⁻¹ • y, (smul_inv_smul g y).symm⟩
    rw [frameTranslation_smul, ← hv]
    rfl
  exact ⟨Φ, g, t,
    htrans (0, 1) hτ.meridianLoop rfl (fun z => by simp [IsTube.meridianLoop]) 1
      (fun x => hdata.meridian_smul () x) _ (MulEquiv.apply_symm_apply _ _),
    htrans (1, 0) hτ.longitudeLoop rfl (fun z => by simp [IsTube.longitudeLoop]) t
      (fun x => hdata.longitude_smul () x) _ (MulEquiv.apply_symm_apply _ _),
    im_neg_of_endLift hG hJ hτG hU hpos hsm hqval hq he heval hL hδ hlift hdata⟩

end VolumeConjecture.Expansion.Orientation

end
