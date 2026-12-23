import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Uniqueness
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Threading along disjoint curves with vertical framing

The parallel copies of disjoint curves lifted flat are vertically framed copies of the curves at
different heights, and any such link whose heights decrease along a list of curves is their product
in the skein algebra. So threading `P` along the flat lift of a diagram gives the product of the
values of `P` at its components.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The framed point over a point of a curve at a height, with a vertical vector. -/
def SimpleClosedCurve.verticalBand (γ : SimpleClosedCurve I F) (h : openUnitInterval) (w t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm (⟨γ t, 0⟩, ⟨h, w⟩)

/-- A moving height with a moving length is a smooth family of tangent vectors of the interval. -/
theorem contMDiff_height_tangent {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H' W : P → ℝ} (hH : ContDiff ℝ ∞ H') (hW : ContDiff ℝ ∞ W)
    (h : ∀ a, H' a ∈ Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, P) (𝓘(ℝ)).tangent ∞
      fun a => (⟨⟨H' a, h a⟩, W a⟩ : TangentBundle 𝓘(ℝ) openUnitInterval) := by
  intro a
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(contMDiff_iff_val.2 hH.contMDiff) a, ?_⟩
  refine (hW.contMDiff a).congr_of_eventuallyEq (.of_forall fun b => ?_)
  simp [TangentBundle.trivializationAt_apply]
  have he : ((chartAt ℝ (⟨H' a, h a⟩ : openUnitInterval)) ∘
      (chartAt ℝ (⟨H' b, h b⟩ : openUnitInterval)).symm) =ᶠ[𝓝 (H' b)] id := by
    filter_upwards [openUnitInterval.isOpen.mem_nhds (h b)] with y hy
    exact congrArg Subtype.val ((chartAt ℝ (⟨H' b, h b⟩ : openUnitInterval)).left_inv
      (x := ⟨y, hy⟩) (by simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]))
  show W b * deriv _ (H' b) = W b
  rw [he.deriv_eq, deriv_id, mul_one]

variable [IsManifold I ∞ F]

/-- Vertically framed curves form a framed link if two of them are at different heights or
disjoint. -/
theorem isFramedLinkBand_verticalBand {N : ℕ} (c : Fin N → SimpleClosedCurve I F)
    (h : Fin N → openUnitInterval) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j)
    (hd : ∀ i j, i < j → Disjoint (c i).range (c j).range ∨ h j < h i) :
    IsFramedLinkBand fun j => (c j).verticalBand (h j) (w j) := by
  refine ⟨fun j => contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (c j).contMDiff_toFun).prodMk contMDiff_const),
    fun j t => congrArg (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
      (⟨x, 0⟩, ⟨h j, w j⟩)) ((c j).periodic t),
    fun i j s t hst => ?_, fun j t => ?_⟩
  · have h₁ : c i s = c j t := congrArg Prod.fst hst
    have h₂ : h i = h j := congrArg Prod.snd hst
    obtain rfl : i = j := by
      by_contra hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (hd i j hlt).elim (fun hd => Set.disjoint_left.1 hd ⟨s, rfl⟩ ⟨t, h₁.symm⟩)
          fun hh => hh.ne h₂.symm
      · exact (hd j i hlt).elim (fun hd => Set.disjoint_left.1 hd ⟨t, rfl⟩ ⟨s, h₁⟩)
          fun hh => hh.ne h₂
    exact ⟨rfl, (c i).injective_mod s t h₁⟩
  · have hv : curveVelocity (I.prod 𝓘(ℝ)) (fun u => ((c j).verticalBand (h j) (w j) u).proj) t
        = ((mfderiv 𝓘(ℝ, ℝ) I (c j).toFun t (1 : ℝ), (0 : ℝ)) : E × ℝ) := by
      show mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u => (c j u, h j)) t (1 : ℝ) = _
      rw [mfderiv_prodMk
          ((c j).contMDiff_toFun.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mfderiv_const]
      rfl
    rw [hv]
    show LinearIndependent ℝ (M := E × ℝ)
      ![((mfderiv 𝓘(ℝ, ℝ) I (c j).toFun t (1 : ℝ), (0 : ℝ)) : E × ℝ), ((0 : E), w j)]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, Prod.snd_zero] at h2
    exact ⟨(smul_eq_zero.1 h1).resolve_right ((c j).immersion t),
      (mul_eq_zero.1 h2).resolve_right (hw j).ne'⟩

namespace FramedLink

/-- The heights of vertically framed curves may move as long as crossing curves keep their
order. -/
theorem isIsotopic_verticalBand {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (σ : Fin L.numComponents ≃ Fin L'.numComponents)
    {c : Fin L.numComponents → SimpleClosedCurve I F}
    {h h' : Fin L.numComponents → openUnitInterval} {w w' : Fin L.numComponents → ℝ}
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (hd : ∀ i j, i < j → Disjoint (c i).range (c j).range ∨ (h j < h i ∧ h' j < h' i))
    (hL : ∀ j, L.band j = (c j).verticalBand (h j) (w j))
    (hL' : ∀ j, L'.band (σ j) = (c j).verticalBand (h' j) (w' j)) : L.IsIsotopic L' := by
  set τ := Real.smoothTransition
  have hmix : ∀ {x y : ℝ} (a : ℝ), 0 < x → 0 < y → 0 < (1 - τ a) * x + τ a * y := fun a hx hy => by
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one a) with h1 | h1
    · simp only [τ] at *; rw [h1]; simpa
    · have := Real.smoothTransition.nonneg a
      simp only [τ] at *
      nlinarith [mul_pos (sub_pos.2 h1) hx, mul_nonneg this hy.le]
  have hmem : ∀ j a, (1 - τ a) * (h j : ℝ) + τ a * (h' j : ℝ) ∈ Ioo (0 : ℝ) 1 := fun j a => by
    refine ⟨hmix a (h j).2.1 (h' j).2.1, ?_⟩
    have := hmix a (sub_pos.2 (h j).2.2) (sub_pos.2 (h' j).2.2)
    linarith
  have hsm : ∀ x y : ℝ, ContDiff ℝ ∞ fun a => (1 - τ a) * x + τ a * y := fun x y =>
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  refine .rel _ _ ⟨σ, fun _ => false, fun j p => (c j).verticalBand ⟨_, hmem j p.1⟩
      ((1 - τ p.1) * w j + τ p.1 * w' j) p.2, fun j => ?_,
    fun a => isFramedLinkBand_verticalBand c (fun j => ⟨_, hmem j a⟩) _
        (fun j => hmix a (hw j) (hw' j)) fun i j hij => ?_,
    fun j t => ?_, fun j t => ?_⟩
  · exact contMDiff_equivTangentBundleProd_symm.comp
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (c j).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
        ((contMDiff_height_tangent (hsm _ _) (hsm _ _) (hmem j)).comp contDiff_fst.contMDiff))
  · refine (hd i j hij).imp_right fun hh => ?_
    show ((_ : ℝ) < _)
    have := hmix a (sub_pos.2 (show (h j : ℝ) < h i from hh.1))
      (sub_pos.2 (show (h' j : ℝ) < h' i from hh.2))
    linarith
  · simp [hL, τ]
  · simp [hL', τ]

end FramedLink

omit [IsManifold I ∞ F] in
/-- An affine push of the thickening scales a vertical vector. -/
theorem tangentMap_vmap_vertical (J : Subinterval) (x : F) (h : openUnitInterval) (w : ℝ) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F)
        ((equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm (⟨x, 0⟩, ⟨h, w⟩)) =
      (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
        (⟨x, 0⟩, ⟨J.toFun h, (J.hi - J.lo) * w⟩) := by
  have hJ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) J.toFun h :=
    (Subinterval.isLocalDiffeomorph_toFun J).contMDiff.mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) J.toFun h w = (J.hi - J.lo) * w := by
    have hc := mfderiv_comp h (contMDiff_subtype_val.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hJ (g := (Subtype.val : openUnitInterval → ℝ))
    have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) ((Subtype.val : openUnitInterval → ℝ) ∘ J.toFun) h
        (((J.hi - J.lo) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ)) := by
      have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => J.lo + (J.hi - J.lo) * x) h.1
          ((J.hi - J.lo) • ContinuousLinearMap.id ℝ ℝ) :=
        (((hasFDerivAt_id (h : ℝ)).const_mul (J.hi - J.lo)).const_add J.lo).hasMFDerivAt
      have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h
          (ContinuousLinearMap.id ℝ ℝ) := by
        have := (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
            (I := 𝓘(ℝ)) : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ)
              h).hasMFDerivAt
        rwa [mfderiv_opens_val] at this
      exact hlin.comp h hval
    rw [hv.mfderiv, mfderiv_opens_val] at hc
    exact (DFunLike.congr_fun hc w).symm.trans rfl
  have hh := HasMFDerivAt.prodMap (p := (x, h)) (mdifferentiableAt_id (I := I)
      (x := x)).hasMFDerivAt hJ.hasMFDerivAt
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (x, h) ((0, w) : E × ℝ) =
    (((0 : E), (J.hi - J.lo) * w) : E × ℝ)
  rw [show J.vmap F = Prod.map id J.toFun from rfl, hh.mfderiv]
  exact Prod.ext ((mfderiv I I (id : F → F) x).map_zero) hd

omit [IsManifold I ∞ F] in
/-- An affine push of the thickening scales the vertical band of a curve. -/
theorem tangentMap_vmap_verticalBand (J : Subinterval) (γ : SimpleClosedCurve I F)
    (h : openUnitInterval) (w t : ℝ) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (γ.verticalBand h w t) =
      γ.verticalBand (J.toFun h) ((J.hi - J.lo) * w) t :=
  tangentMap_vmap_vertical J (γ t) h w

variable [FiniteDimensional ℝ E] (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- A product of simple closed curves is the link of their vertical copies at descending
heights. -/
theorem exists_verticalBand_prod : ∀ l : List (SimpleClosedCurve I F),
    ∃ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (σ : Fin L.numComponents ≃ Fin l.length)
      (h : Fin l.length → openUnitInterval) (w : Fin l.length → ℝ),
      StrictAnti h ∧ (∀ j, 0 < w j) ∧
        (∀ i, L.band i = (l.get (σ i)).verticalBand (h (σ i)) (w (σ i))) ∧
        (l.map fun γ => SkeinAlgebra.mk o R A γ.flatLift).prod = SkeinAlgebra.mk o R A L
  | [] => ⟨FramedLink.emptyLink _ _, Equiv.refl _, fun j => j.elim0, fun j => j.elim0, fun i =>
      i.elim0,
      fun i => i.elim0, fun i => i.elim0, (SkeinAlgebra.one_eq_mk o R A).symm ▸ rfl⟩
  | γ :: l => by
    obtain ⟨L, σ, h, w, hh, hw, hL, hprod⟩ := exists_verticalBand_prod l
    let e : Fin (1 + L.numComponents) ≃ Fin (l.length + 1) :=
      ((finSumFinEquiv.symm.trans ((Equiv.refl (Fin 1)).sumCongr σ)).trans finSumFinEquiv).trans
        (finCongr (Nat.add_comm 1 l.length))
    have he₀ : e (Fin.castAdd L.numComponents 0) = 0 := Fin.ext (by simp [e])
    have he₁ : ∀ i, e (Fin.natAdd 1 i) = (σ i).succ := fun i => Fin.ext (by simp [e, Nat.add_comm])
    refine ⟨γ.flatLift.stack L, e,
      Fin.cons (upperHalf.toFun middleHeight) fun j => lowerHalf.toFun (h j),
      Fin.cons ((upperHalf.hi - upperHalf.lo) * 1) fun j => (lowerHalf.hi - lowerHalf.lo) * w j,
      ?_, ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          show lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h b : ℝ) <
            upperHalf.lo + (upperHalf.hi - upperHalf.lo) * (middleHeight : ℝ)
          have := (h b).2.2
          simp only [lowerHalf, upperHalf, middleHeight]
          linarith
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b =>
          simp only [Fin.cons_succ]
          show lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h b : ℝ) <
            lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (h a : ℝ)
          have : (h b : ℝ) < h a := hh (Fin.succ_lt_succ_iff.1 hab)
          simp only [lowerHalf]
          linarith
    · refine Fin.cases ?_ fun j => ?_
      · simp [upperHalf]; norm_num
      · simp only [Fin.cons_succ]
        exact mul_pos (by simp [lowerHalf]) (hw j)
    · refine Fin.addCases (m := 1) (n := L.numComponents) (fun i => ?_) fun i => ?_
      · obtain rfl := Subsingleton.elim i 0
        funext t
        refine (congrFun (FramedLink.stack_band_left γ.flatLift L ⟨0, Nat.one_pos⟩) t).trans ?_
        rw [raise_eq_vmap]
        refine (tangentMap_vmap_verticalBand upperHalf γ middleHeight 1 t).trans ?_
        show _ = ((γ :: l).get (e (Fin.castAdd L.numComponents 0))).verticalBand _ _ t
        erw [he₀]
        rfl
      · funext t
        refine (congrFun (FramedLink.stack_band_right γ.flatLift L i) t).trans ?_
        rw [lower_eq_vmap, hL i]
        refine (tangentMap_vmap_verticalBand lowerHalf _ _ _ t).trans ?_
        show _ = ((γ :: l).get (e (Fin.natAdd 1 i))).verticalBand _ _ t
        erw [he₁]
        rfl
    · rw [List.map_cons, List.prod_cons, hprod, SkeinAlgebra.mk_mul_mk]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The band over a curve that rises vertically through the middle height with unit speed. -/
theorem SimpleClosedCurve.exists_verticalSmoothBand :
    ∃ η : ℝ → openUnitInterval, ∀ γ : SimpleClosedCurve I F,
      IsSmoothBand (I.prod 𝓘(ℝ)) (fun p => (γ p.1, η p.2)) (1 / 4) ∧
        ∀ s t, bandLongitude (I.prod 𝓘(ℝ)) (fun p : ℝ × ℝ => (γ p.1, η p.2)) s t =
          γ.verticalBand (η s) (Real.cos (4 * s)) t ∧
        (∀ r, |r| ≤ 1 / 4 → |s| ≤ 1 / 4 → r < s → η r < η s) ∧ η 0 = middleHeight := by
  have hmem : ∀ s : ℝ, 1 / 2 + Real.sin (4 * s) / 4 ∈ Ioo (0 : ℝ) 1 := fun s => by
    have := Real.sin_le_one (4 * s); have := Real.neg_one_le_sin (4 * s)
    constructor <;> linarith
  let η : ℝ → openUnitInterval := fun s => ⟨_, hmem s⟩
  have hη : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ η := contMDiff_iff_val.2
    (show ContDiff ℝ ∞ fun s => 1 / 2 + Real.sin (4 * s) / 4 by fun_prop).contMDiff
  have hπ := Real.pi_gt_three
  have hlt : ∀ r s, |r| ≤ 1 / 4 → |s| ≤ 1 / 4 → r < s → η r < η s := fun r s hr hs hrs => by
    obtain ⟨a₁, a₂⟩ := abs_le.1 hr
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    show (1 / 2 + Real.sin (4 * r) / 4 : ℝ) < 1 / 2 + Real.sin (4 * s) / 4
    have := Real.strictMonoOn_sin (a := 4 * r) ⟨by linarith, by linarith⟩ (b := 4 * s)
      ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hd : ∀ s, HasDerivAt (fun s : ℝ => 1 / 2 + Real.sin (4 * s) / 4) (Real.cos (4 * s)) s :=
    fun s => ((((hasDerivAt_id s).const_mul 4).sin.div_const 4).const_add (1 / 2)).congr_deriv
      (by simp)
  have hv : ∀ s b : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) η s b = b * Real.cos (4 * s) := fun s b => by
    have hc := mfderiv_comp s (contMDiff_subtype_val.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (hη.mdifferentiableAt (by simp))
      (g := (Subtype.val : openUnitInterval → ℝ))
    rw [mfderiv_eq_fderiv, mfderiv_opens_val] at hc
    have := DFunLike.congr_fun hc b
    rw [show ((Subtype.val : openUnitInterval → ℝ) ∘ η) =
      fun s => 1 / 2 + Real.sin (4 * s) / 4 from rfl, (hd s).hasFDerivAt.fderiv] at this
    exact this.symm.trans (by simp; rfl)
  refine ⟨η, fun γ => ⟨?_, fun s t => ⟨?_, fun r hr hs => hlt r s hr hs,
    Subtype.ext (show (1 / 2 + Real.sin (4 * 0) / 4 : ℝ) = 1 / 2 by simp)⟩⟩⟩
  all_goals
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ fun p : ℝ × ℝ => (γ p.1, η p.2) :=
      (γ.contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk (hη.comp contDiff_snd.contMDiff)
    have hD : ∀ t s a b, mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun p : ℝ × ℝ => (γ p.1, η p.2))
        (t, s) ((a, b) : ℝ × ℝ) =
          ((a • mfderiv 𝓘(ℝ) I γ.toFun t (1 : ℝ), b * Real.cos (4 * s)) : E × ℝ) := by
      intro t s a b
      have h := ((γ.contMDiff_toFun.mdifferentiableAt (by simp) (x := t)).hasMFDerivAt.comp (t, s)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, s))).hasMFDerivAt).prodMk
        ((hη.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt.comp (t, s)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, s))).hasMFDerivAt)
      rw [show (fun p : ℝ × ℝ => (γ p.1, η p.2)) =
        fun p => ((γ.toFun ∘ Prod.fst) p, (η ∘ Prod.snd) p) from rfl, h.mfderiv]
      refine Prod.ext ?_ (hv s b)
      show mfderiv 𝓘(ℝ) I γ.toFun t a = a • mfderiv 𝓘(ℝ) I γ.toFun t (1 : ℝ)
      conv_lhs => rw [show a = a • (1 : ℝ) by simp]
      exact (mfderiv 𝓘(ℝ) I γ.toFun t).map_smul a (1 : ℝ)
  · refine ⟨by norm_num, hsm, fun s t => Prod.ext (γ.periodic t) rfl,
      fun t t' s s' hs hs' h => ⟨?_, γ.injective_mod t t' (congrArg Prod.fst h)⟩,
      fun t s hs => ?_⟩
    · have h2 : η s = η s' := congrArg Prod.snd h
      rcases lt_trichotomy s s' with hss | hss | hss
      · exact absurd h2 (hlt s s' hs hs' hss).ne
      · exact hss
      · exact absurd h2 (hlt s' s hs' hs hss).ne'
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have e := ((hD t s a b).symm.trans h).trans (hD t s a' b')
      have e1 := congrArg (Prod.fst : E × ℝ → E) e
      have e2 := congrArg (Prod.snd : E × ℝ → ℝ) e
      obtain ⟨b₁, b₂⟩ := abs_le.1 hs
      have hcos : 0 < Real.cos (4 * s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hne : mfderiv 𝓘(ℝ) I γ.toFun t (1 : ℝ) ≠ 0 := γ.immersion t
      exact Prod.ext (smul_left_injective ℝ hne e1) (mul_right_cancel₀ hcos.ne' e2)
  · refine congrArg (Bundle.TotalSpace.mk _) ((hD t s 0 1).trans ?_)
    simp
    rfl

/-- A list with prescribed numbers of entries carries copies of those numbers. -/
theorem exists_sigma_equiv {n : ℕ} (l : List (Fin n)) {i : Fin n → ℕ}
    (hl : ∀ c, l.count c = i c) :
    ∃ f : Fin l.length ≃ (c : Fin n) × Fin (i c), ∀ j, (f j).1 = l.get j := by
  have hc : ∀ (l : List (Fin n)) c, Fintype.card {j : Fin l.length // l.get j = c} = l.count c := by
    intro l c
    rw [Fintype.card_subtype]
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.count_cons, ← ih]
      refine (Fin.card_filter_univ_succ' (p := fun j => (a :: l).get j = c)).trans ?_
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, beq_iff_eq]
      exact Nat.add_comm _ _
  exact ⟨(Equiv.sigmaFiberEquiv l.get).symm.trans (Equiv.sigmaCongrRight fun c =>
    Fintype.equivFinOfCardEq ((hc l c).trans (hl c))), fun j => rfl⟩

/-- Copies of the components of a flat diagram have as their class the product of the powers of
the components. -/
theorem exists_isParallelCopies_mk_eq_prod {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    (hγ : Pairwise fun a b => Disjoint (γ a).range (γ b).range) (i : Fin n → ℕ) :
    ∃ L, (⟨n, fun c => (γ c).flatBand, isFramedLinkBand_flatBand γ hγ⟩ :
        FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).IsParallelCopies i L ∧
      SkeinAlgebra.mk o R A L =
        (List.ofFn fun c => SkeinAlgebra.mk o R A (γ c).flatLift ^ i c).prod := by
  obtain ⟨η, hη⟩ := SimpleClosedCurve.exists_verticalSmoothBand (I := I) (F := F)
  let l := (List.finRange n).flatMap fun c => List.replicate (i c) c
  have hl : ∀ c, l.count c = i c := fun c => by
    simp [l, List.count_flatMap, comp_def, List.count_replicate, ← Fin.sum_univ_def]
  have hprod : ((l.map γ).map fun γ => SkeinAlgebra.mk o R A γ.flatLift).prod =
      (List.ofFn fun c => SkeinAlgebra.mk o R A (γ c).flatLift ^ i c).prod := by
    simp only [l, List.map_map, List.map_replicate, List.flatMap_def,
      List.map_flatten, List.prod_flatten, comp_def, List.prod_replicate, List.ofFn_eq_map]
  obtain ⟨L₀, σ₀, h, w, hh, hw, hL₀, hmk⟩ := exists_verticalBand_prod o R A (l.map γ)
  obtain ⟨f, hf⟩ := exists_sigma_equiv l hl
  set x : Fin l.length → ℝ := fun j => -((j : ℝ) / (l.length + 1)) * (1 / 4) with hx
  have hlt : ∀ j, |x j| < 1 / 4 := fun j => by
    have hj : (j : ℝ) < l.length + 1 := by exact_mod_cast Nat.lt_succ_of_lt j.2
    rw [hx]
    simp only [neg_mul, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_left (by norm_num) ((div_lt_one (by positivity)).2 hj)
  have hmono : StrictAnti x := fun a b hab => by
    simp only [hx]
    have : (a : ℝ) < b := by exact_mod_cast hab
    have := (div_lt_div_iff_of_pos_right (show (0 : ℝ) < l.length + 1 by positivity)).2 this
    linarith
  have hbands : ∀ c c' t t' s s', |s| ≤ 1 / 4 → |s'| ≤ 1 / 4 →
      (γ c t, η s) = (γ c' t', η s') → c = c' := fun c c' t t' s s' _ _ e => by
    by_contra hcc
    exact Set.disjoint_left.1 (hγ hcc) ⟨t, rfl⟩ ⟨t', (congrArg Prod.fst e).symm⟩
  let L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨l.length, fun j t => bandLongitude (I.prod 𝓘(ℝ)) (fun p : ℝ × ℝ => (γ (l.get j) p.1, η p.2))
      (x j) t, isFramedLinkBand_bandLongitude (fun c => (hη (γ c)).1) hbands (κ := l.get)
        (fun a b _ hab => hmono.injective hab) hlt⟩
  refine ⟨L, ⟨fun c p => (γ c p.1, η p.2), 1 / 4, fun c => (hη (γ c)).1, hbands, fun c t => ?_,
    f, x, fun a b _ hab => hmono.injective hab, hlt, fun j t =>
      congrArg (fun c => bandLongitude (I.prod 𝓘(ℝ)) (fun p : ℝ × ℝ => (γ c p.1, η p.2)) (x j) t)
        (hf j).symm⟩, ?_⟩
  · rw [((hη (γ c)).2 0 t).1, ((hη (γ c)).2 0 t).2.2]
    show (γ c).flatBand t = _
    simp [SimpleClosedCurve.flatBand, SimpleClosedCurve.verticalBand]
  rw [← hprod, hmk]
  have hlen : l.length = (l.map γ).length := by simp
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A (FramedLink.isIsotopic_verticalBand
    ((finCongr hlen).trans σ₀.symm) (c := fun j => γ (l.get j)) (h := fun j => η (x j))
    (w := fun j => Real.cos (4 * x j)) (h' := fun j => h (finCongr hlen j))
    (w' := fun j => w (finCongr hlen j)) (fun j => ?_) (fun j => hw _)
    (fun a b hab => Or.inr ⟨?_, hh (by simpa using hab)⟩) (fun j => ?_) fun j => ?_)
  · obtain ⟨a₁, a₂⟩ := abs_lt.1 (hlt j)
    have := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · exact ((hη (γ (l.get a))).2 (x a) 0).2.1 _ (hlt b).le (hlt a).le (hmono hab)
  · exact funext fun t => ((hη _).2 (x j) t).1
  · rw [Equiv.trans_apply, hL₀, Equiv.apply_symm_apply]
    simp

/-- A product of sums is the sum over the choices of one term in each. -/
theorem prod_ofFn_sum {S : Type*} [Ring S] [Algebra R S] (s : Finset ℕ) (a : ℕ → R) :
    ∀ (n : ℕ) (u : Fin n → ℕ → S),
      (List.ofFn fun c => ∑ k ∈ s, a k • u c k).prod =
        ∑ i ∈ Fintype.piFinset fun _ : Fin n => s,
          (∏ c, a (i c)) • (List.ofFn fun c => u c (i c)).prod
  | 0, u => by simp
  | n + 1, u => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum s a n, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun i => (i 0, Fin.tail i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      exact Fin.cases (by simpa using hp.1) (fun c => by simpa using hp.2 c)
    · intro i hi
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hi ⊢
      exact ⟨hi 0, fun c => hi _⟩
    · exact fun p _ => by simp
    · exact fun i _ => Fin.cons_self_tail i
    · intro p _
      simp [Fin.prod_univ_succ, List.ofFn_succ, smul_smul, mul_comm]

/-- In a Hausdorff manifold threading a polynomial along disjoint simple closed curves lifted flat
gives exactly the product of the values of the polynomial at the curves. -/
theorem isThreading_flatBand_iff [T2Space F] {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    (hγ : Pairwise fun a b => Disjoint (γ a).range (γ b).range) (P : Polynomial R)
    (x : SkeinAlgebra o R A) :
    SkeinModule.IsThreading (thickeningOrientation o) A P
        ⟨n, fun c => (γ c).flatBand, isFramedLinkBand_flatBand γ hγ⟩ x ↔
      x = (List.ofFn fun c =>
        Polynomial.aeval (SkeinAlgebra.mk o R A (γ c).flatLift) P).prod := by
  choose L hL hmk using exists_isParallelCopies_mk_eq_prod o R A γ hγ
  have key : SkeinModule.IsThreading (thickeningOrientation o) A P
      ⟨n, fun c => (γ c).flatBand, isFramedLinkBand_flatBand γ hγ⟩
      ((List.ofFn fun c => Polynomial.aeval (SkeinAlgebra.mk o R A (γ c).flatLift) P
        ).prod : SkeinAlgebra o R A) := by
    refine ⟨L, hL, ?_⟩
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      ← Algebra.smul_def]
    rw [prod_ofFn_sum R P.support P.coeff]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hmk i).symm
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

end Canon

end
