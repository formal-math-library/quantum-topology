/-
The variation of the Chern–Simons density in a family of maps to `SL(2, ℂ)`.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FormBridge

/-!
# The variation of the Chern–Simons density

For a family `G s` of maps `H³ → SL(2, ℂ)` with the forms `A = (G s)⁻¹ d (G s)` the derivative of
the density in `s` is the differential of the 2-form `-1/2 tr (A ∧ ∂A/∂s)`.  This 2-form is
invariant under a group for which each `G s` is equivariant by constant matrices on the left,
whatever the matrices are.

## Main definitions

* `VolumeConjecture.Expansion.familyEntries G`: the entries as a function of `(s, y)`.
* `VolumeConjecture.Expansion.variationForm G s`: the 2-form `-1/2 tr (A ∧ ∂A/∂s)`.

## Main results

* `VolumeConjecture.Expansion.hasDerivAt_chernSimonsDensity_family`
* `VolumeConjecture.Expansion.isInvariantForm_variationForm`
-/

noncomputable section

open Filter Topology Matrix ContinuousAlternatingMap
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (tangentBasis contDiffAt_coordinateMap coordinateMap_pos)

/-- The entries of a family of maps, as a function of the parameter and the point. -/
def familyEntries (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (x : ℝ × ℂ × ℝ) : Fin 2 → Fin 2 → ℂ :=
  gaugeEntries (G x.1) x.2

/-- Multiplication of entries is multiplication of matrices. -/
theorem mulEntries_apply (a b : Fin 2 → Fin 2 → ℂ) :
    mulEntries a b = of.symm (of a * of b) := rfl

/-- The adjugate on entries is the adjugate of matrices. -/
theorem adjugateEntries_apply (a : Fin 2 → Fin 2 → ℂ) :
    adjugateEntries a = of.symm (of a).adjugate := rfl

/-- The bilinear map on entries is the trace of the product. -/
theorem traceMulEntries_apply (a b : Fin 2 → Fin 2 → ℂ) :
    traceMulEntries a b = (of a * of b).trace := rfl

/-- The form `(G s)⁻¹ d (G s)` at `(s, y)`, as a linear map of the tangent vector at `y`. -/
def familyForm (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (x : ℝ × ℂ × ℝ) :
    ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ :=
  (mulEntries (adjugateEntries (familyEntries G x))).comp
    ((fderiv ℝ (familyEntries G) x).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℝ)))

/-- The derivative of the form in the parameter. -/
def familyFormDeriv (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (x : ℝ × ℂ × ℝ) :
    ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ :=
  fderiv ℝ (familyForm G) x (1, 0)

/-- The bilinear form `-1/2 tr (A u · ∂A/∂s v)`. -/
def variationBilin (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (x : ℝ × ℂ × ℝ) :
    ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ :=
  (-(1 / 2) : ℝ) •
    (((ContinuousLinearMap.compL ℝ (ℂ × ℝ) (Fin 2 → Fin 2 → ℂ) ℂ).flip (familyFormDeriv G x)).comp
      (traceMulEntries.comp (familyForm G x)))

/-- The bilinear form as the trace of a product of matrices. -/
theorem variationBilin_apply (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (x : ℝ × ℂ × ℝ) (u v : ℂ × ℝ) :
    variationBilin G x u v =
      -(1 / 2) * (of (familyForm G x u) * of (familyFormDeriv G x v)).trace := by
  simp [variationBilin, traceMulEntries_apply, Complex.real_smul]

/-- The 2-form `-1/2 tr (A ∧ ∂A/∂s)` of a family at a parameter. -/
def variationForm (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (s : ℝ) (y : ℂ × ℝ) :
    (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  pairForm (variationBilin G (s, y))

variable {G : ℝ → UpperHalfSpace → SL(2, ℂ)} {U : Set (ℝ × ℂ × ℝ)}

/-- The form of a family is one class less smooth than the family. -/
theorem contDiffOn_familyForm {n : ℕ∞} (hU : IsOpen U)
    (hG : ContDiffOn ℝ (n + 1 : ℕ∞) (familyEntries G) U) : ContDiffOn ℝ n (familyForm G) U := by
  refine ContDiffOn.clm_comp ?_ (ContDiffOn.clm_comp (hG.fderiv_of_isOpen hU (by norm_num))
    contDiffOn_const)
  exact mulEntries.contDiff.comp_contDiffOn
    (adjugateEntries.contDiff.comp_contDiffOn (hG.of_le (by exact_mod_cast le_self_add)))

/-- The derivative of the form is two classes less smooth than the family. -/
theorem contDiffOn_familyFormDeriv {n : ℕ∞} (hU : IsOpen U)
    (hG : ContDiffOn ℝ (n + 1 + 1 : ℕ∞) (familyEntries G) U) :
    ContDiffOn ℝ n (familyFormDeriv G) U :=
  ((contDiffOn_familyForm hU hG).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- The bilinear form is two classes less smooth than the family. -/
theorem contDiffOn_variationBilin {n : ℕ∞} (hU : IsOpen U)
    (hG : ContDiffOn ℝ (n + 1 + 1 : ℕ∞) (familyEntries G) U) :
    ContDiffOn ℝ n (variationBilin G) U := by
  have h1 := contDiffOn_familyForm hU (n := n) (hG.of_le (by exact_mod_cast le_self_add))
  have h2 := contDiffOn_familyFormDeriv hU hG
  exact ((contDiffOn_const.clm_apply h2).clm_comp (contDiffOn_const.clm_comp h1)).const_smul
    (-(1 / 2) : ℝ)

/-- Along the points of a fixed parameter the form is `g⁻¹ dg`. -/
theorem of_familyForm {s : ℝ} {y : ℂ × ℝ}
    (hG : DifferentiableAt ℝ (familyEntries G) (s, y)) (v : ℂ × ℝ) :
    of (familyForm G (s, y) v) = leftForm (G s) y v := by
  have h : HasFDerivAt (gaugeEntries (G s))
      ((fderiv ℝ (familyEntries G) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℝ))) y :=
    hG.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  simp only [familyForm, leftForm, h.fderiv, ContinuousLinearMap.comp_apply, mulEntries_apply,
    adjugateEntries_apply, Equiv.apply_symm_apply]
  rfl

/-- The derivative of the form in the parameter, at a fixed point and vector. -/
theorem hasDerivAt_familyForm {s : ℝ} {y : ℂ × ℝ}
    (h : DifferentiableAt ℝ (familyForm G) (s, y)) (v : ℂ × ℝ) :
    HasDerivAt (fun r => familyForm G (r, y) v) (familyFormDeriv G (s, y) v) s := by
  have hl : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℂ × ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hc : HasDerivAt (fun r => familyForm G (r, y)) (familyFormDeriv G (s, y)) s :=
    h.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, y)) s hl
  exact (ContinuousLinearMap.apply ℝ (Fin 2 → Fin 2 → ℂ) v).hasFDerivAt.comp_hasDerivAt s hc

/-- The Maurer–Cartan equation of the forms. -/
theorem fderiv_familyForm_sub (hU : IsOpen U) (hpos : ∀ x ∈ U, 0 < x.2.2)
    (hG : ContDiffOn ℝ 2 (familyEntries G) U) {x : ℝ × ℂ × ℝ} (hx : x ∈ U) (u v : ℂ × ℝ) :
    fderiv ℝ (familyForm G) x (0, u) v - fderiv ℝ (familyForm G) x (0, v) u =
      mulEntries (familyForm G x v) (familyForm G x u) -
        mulEntries (familyForm G x u) (familyForm G x v) := by
  set F := familyEntries G with hF
  have hx' := hU.mem_nhds hx
  have hFd : DifferentiableAt ℝ F x := (hG.contDiffAt hx').differentiableAt (by norm_num)
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hG.contDiffAt hx').fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ F x := (hG.contDiffAt hx').isSymmSndFDerivAt (by simp)
  have hadj : ∀ z ∈ U, mulEntries (adjugateEntries (F z)) (F z) = of.symm 1 := fun z hz => by
    simp only [mulEntries_apply, adjugateEntries_apply, Equiv.apply_symm_apply, hF, familyEntries,
      (adjugate_gaugeEntries_mul (G z.1) (hpos z hz)).1]
  have hd : HasFDerivAt (fun z => mulEntries (adjugateEntries (F z)) (F z))
      (0 : ℝ × ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ) x :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hx' fun z hz => hadj z hz)
  have hd' : HasFDerivAt (fun z => mulEntries (adjugateEntries (F z)))
      ((mulEntries.comp adjugateEntries).comp (fderiv ℝ F x)) x :=
    (mulEntries.comp adjugateEntries).hasFDerivAt.comp x hFd.hasFDerivAt
  have hzero := fun w => DFunLike.congr_fun ((hd'.clm_apply hFd.hasFDerivAt).unique hd) w
  have hform : ∀ w a, fderiv ℝ (familyForm G) x w a =
      mulEntries (adjugateEntries (fderiv ℝ F x w)) (fderiv ℝ F x (0, a)) +
        mulEntries (adjugateEntries (F x)) (fderiv ℝ (fderiv ℝ F) x w (0, a)) := by
    intro w a
    have h : HasFDerivAt (fun z => mulEntries (adjugateEntries (F z)) (fderiv ℝ F z (0, a))) _ x :=
      hd'.clm_apply (hDF.hasFDerivAt.clm_apply (hasFDerivAt_const (((0 : ℝ), a)) x))
    have hfam : DifferentiableAt ℝ (familyForm G) x :=
      ((contDiffOn_familyForm (n := 1) hU hG).contDiffAt hx').differentiableAt (by norm_num)
    have h' := hfam.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
    have e := DFunLike.congr_fun (h'.unique h) w
    simpa [add_comm] using e
  rw [hform, hform, hsymm.eq (0, u) (0, v)]
  simp only [add_sub_add_right_eq_sub]
  have hu := hzero (0, u)
  have hv := hzero (0, v)
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    _root_.zero_apply] at hu hv
  have hmul : of (F x) * (of (F x)).adjugate = 1 :=
    (adjugate_gaugeEntries_mul (G x.1) (hpos x hx)).2.1
  have key : ∀ w, mulEntries (adjugateEntries (F x)) (fderiv ℝ F x w) +
      mulEntries (adjugateEntries (fderiv ℝ F x w)) (F x) = 0 →
      (of (fderiv ℝ F x w)).adjugate =
        -((of (F x)).adjugate * of (fderiv ℝ F x w) * (of (F x)).adjugate) := by
    intro w hw
    have e := congrArg of hw
    simp only [mulEntries_apply, adjugateEntries_apply, Equiv.apply_symm_apply] at e
    rw [eq_neg_iff_add_eq_zero, ← Matrix.mul_one (of (fderiv ℝ F x w)).adjugate, ← hmul,
      ← Matrix.mul_assoc, ← Matrix.add_mul, add_comm, ← Matrix.zero_mul (of (F x)).adjugate]
    exact congrArg (· * _) e
  simp only [familyForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    mulEntries_apply, adjugateEntries_apply, Equiv.apply_symm_apply, ← hF, key _ hu, key _ hv,
    Matrix.neg_mul, Matrix.mul_assoc]
  ext i j
  simp [of_symm_apply]
  ring

/-- **The variation of the density** is the differential of the 2-form. -/
theorem hasDerivAt_chernSimonsDensity_family {s : ℝ} {y : ℂ × ℝ} (hU : IsOpen U)
    (hpos : ∀ x ∈ U, 0 < x.2.2) (hG : ContDiffOn ℝ 3 (familyEntries G) U) (hx : (s, y) ∈ U) :
    HasDerivAt (fun r => chernSimonsDensity (G r) y)
      (extDeriv (variationForm G s) y tangentBasis) s := by
  have hx' := hU.mem_nhds hx
  have hA : ContDiffOn ℝ 2 (familyForm G) U := contDiffOn_familyForm (n := 2) hU hG
  have hAx := hA.contDiffAt hx'
  have hline : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℂ × ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hnb : ∀ᶠ r in 𝓝 s, (r, y) ∈ U := hline.continuousAt.eventually_mem hx'
  have hden : (fun r => chernSimonsDensity (G r) y) =ᶠ[𝓝 s] fun r => -(1 / 2) *
      traceMulEntries (familyForm G (r, y) (1, 0))
        (mulEntries (familyForm G (r, y) (Complex.I, 0)) (familyForm G (r, y) (0, 1)) -
          mulEntries (familyForm G (r, y) (0, 1)) (familyForm G (r, y) (Complex.I, 0))) := by
    filter_upwards [hnb] with r hr
    have hd := (hG.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
    rw [chernSimonsDensity_eq_tripleTrace _ (hpos _ hr), ← of_familyForm hd, ← of_familyForm hd,
      ← of_familyForm hd]
    rfl
  have hform : ∀ a, HasDerivAt (fun r => familyForm G (r, y) a)
      (familyFormDeriv G (s, y) a) s :=
    hasDerivAt_familyForm (hAx.differentiableAt (by norm_num))
  have hmul : ∀ a b, HasDerivAt
      (fun r => mulEntries (familyForm G (r, y) a) (familyForm G (r, y) b)) _ s := fun a b =>
    (mulEntries.hasFDerivAt.comp_hasDerivAt s (hform a)).clm_apply (hform b)
  have htr := ((traceMulEntries.hasFDerivAt.comp_hasDerivAt s (hform (1, 0))).clm_apply
    ((hmul (Complex.I, 0) (0, 1)).sub (hmul (0, 1) (Complex.I, 0)))).const_mul (-(1 / 2) : ℂ)
  refine ((htr.congr_of_eventuallyEq hden).congr_deriv ?_)
  -- the differential of the 2-form
  have hD : ∀ a w, fderiv ℝ (familyFormDeriv G) (s, y) (0, w) a =
      fderiv ℝ (fderiv ℝ (familyForm G)) (s, y) (1, 0) (0, w) a := fun a w => by
    have h := (((hAx.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (((1 : ℝ), (0 : ℂ × ℝ))) (s, y))).fderiv
    rw [show familyFormDeriv G = fun z => fderiv ℝ (familyForm G) z (1, 0) from rfl, h]
    simp [(hAx.isSymmSndFDerivAt (by simp)).eq (0, w) (1, 0)]
  have hMC : ∀ u v, fderiv ℝ (familyFormDeriv G) (s, y) (0, u) v -
      fderiv ℝ (familyFormDeriv G) (s, y) (0, v) u =
        mulEntries (familyFormDeriv G (s, y) v) (familyForm G (s, y) u) +
          mulEntries (familyForm G (s, y) v) (familyFormDeriv G (s, y) u) -
        (mulEntries (familyFormDeriv G (s, y) u) (familyForm G (s, y) v) +
          mulEntries (familyForm G (s, y) u) (familyFormDeriv G (s, y) v)) := by
    intro u v
    have d2 := ((hAx.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hl : HasFDerivAt (fun z => fderiv ℝ (familyForm G) z (0, u) v -
        fderiv ℝ (familyForm G) z (0, v) u) _ (s, y) :=
      ((d2.clm_apply (hasFDerivAt_const ((0 : ℝ), u) _)).clm_apply (hasFDerivAt_const v _)).sub
        ((d2.clm_apply (hasFDerivAt_const ((0 : ℝ), v) _)).clm_apply (hasFDerivAt_const u _))
    have hAa := fun a => (hAx.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hasFDerivAt_const a ((s, y) : ℝ × ℂ × ℝ))
    have hr : HasFDerivAt (fun z => mulEntries (familyForm G z v) (familyForm G z u) -
        mulEntries (familyForm G z u) (familyForm G z v)) _ (s, y) :=
      ((mulEntries.hasFDerivAt.comp _ (hAa v)).clm_apply (hAa u)).sub
        ((mulEntries.hasFDerivAt.comp _ (hAa u)).clm_apply (hAa v))
    have e := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hx' fun z hz =>
        fderiv_familyForm_sub hU hpos (hG.of_le (by norm_num)) hz u v))) (1, 0)
    rw [hD, hD]
    simpa [familyFormDeriv, add_comm] using e
  have hη : DifferentiableAt ℝ (variationForm G s) y :=
    (pairForm.differentiableAt (x := variationBilin G (s, y))).comp y
      (((((contDiffOn_variationBilin (n := 1) hU hG).contDiffAt hx').differentiableAt
        (by norm_num)).comp y (hasFDerivAt_prodMk_right s y).differentiableAt))
  have hB : ∀ u v w, fderiv ℝ (fun z => variationBilin G (s, z) u v) y w =
      -(1 / 2) * ((of (fderiv ℝ (familyForm G) (s, y) (0, w) u) *
          of (familyFormDeriv G (s, y) v)).trace +
        (of (familyForm G (s, y) u) *
          of (fderiv ℝ (familyFormDeriv G) (s, y) (0, w) v)).trace) := by
    intro u v w
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) s y
    have hAdot : DifferentiableAt ℝ (familyFormDeriv G) (s, y) :=
      ((contDiffOn_familyFormDeriv (n := 1) hU hG).contDiffAt hx').differentiableAt (by norm_num)
    have h := (((traceMulEntries.hasFDerivAt.comp y
      (((hAx.differentiableAt (by norm_num)).hasFDerivAt.comp y hi).clm_apply
        (hasFDerivAt_const u y))).clm_apply
      ((hAdot.hasFDerivAt.comp y hi).clm_apply (hasFDerivAt_const v y)))).const_mul (-(1 / 2) : ℂ)
    have hfun : (fun z => variationBilin G (s, z) u v) = fun z => -(1 / 2) *
        (of (familyForm G (s, z) u) * of (familyFormDeriv G (s, z) v)).trace :=
      funext fun z => variationBilin_apply G _ u v
    rw [hfun]
    simp only [← traceMulEntries_apply]
    erw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, _root_.zero_apply, ContinuousLinearMap.inr_apply,
      Function.comp_apply, _root_.map_zero, zero_add, smul_eq_mul]
    simp only [traceMulEntries_apply]
    ring
  have hsub : ∀ u v w, fderiv ℝ (fun z => variationForm G s z ![u, v]) y w =
      fderiv ℝ (fun z => variationBilin G (s, z) u v) y w -
        fderiv ℝ (fun z => variationBilin G (s, z) v u) y w := fun u v w => by
    have hb : ∀ a b, DifferentiableAt ℝ (fun z => variationBilin G (s, z) a b) y := fun a b =>
      (((((contDiffOn_variationBilin (n := 1) hU hG).contDiffAt hx').differentiableAt
        (by norm_num)).comp y (hasFDerivAt_prodMk_right s y).differentiableAt).clm_apply
          (differentiableAt_const a)).clm_apply (differentiableAt_const b)
    simp only [variationForm, pairForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fun_sub (hb u v) (hb v u)]
    rfl
  rw [extDeriv_apply hη]
  have hrem : ∀ i : Fin 3, i.removeNth tangentBasis =
      ![![((Complex.I, 0) : ℂ × ℝ), (0, 1)], ![((1 : ℂ), 0), (0, 1)],
        ![((1 : ℂ), 0), (Complex.I, 0)]] i := fun i => by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  erw [Fin.sum_univ_three]
  simp only [hrem]
  simp only [Matrix.cons_val, hsub, hB, tangentBasis]
  simp only [Pi.sub_apply, Function.comp_apply, traceMulEntries_apply]
  have a1 := fderiv_familyForm_sub hU hpos (hG.of_le (by norm_num)) hx (1, 0) (Complex.I, 0)
  have a2 := fderiv_familyForm_sub hU hpos (hG.of_le (by norm_num)) hx (1, 0) (0, 1)
  have a3 := fderiv_familyForm_sub hU hpos (hG.of_le (by norm_num)) hx (Complex.I, 0) (0, 1)
  have b1 := hMC (1, 0) (Complex.I, 0)
  have b2 := hMC (1, 0) (0, 1)
  have b3 := hMC (Complex.I, 0) (0, 1)
  rw [sub_eq_iff_eq_add] at a1 a2 a3 b1 b2 b3
  rw [a1, a2, a3, b1, b2, b3]
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, mulEntries_apply,
    Pi.add_apply, Pi.sub_apply, of_symm_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_smul, neg_one_sq, neg_one_zsmul]
  ring

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {J : Set ℝ}

/-- The 2-form of a family equivariant by constant matrices on the left is invariant. -/
theorem isInvariantForm_variationForm (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 2 (familyEntries G) (J ×ˢ {y | 0 < y.2}))
    (hequi : ∀ r ∈ J, ∀ γ : Γ, ∃ c : SL(2, ℂ), ∀ p, G r (γ • p) = c * G r p)
    {s : ℝ} (hs : s ∈ J) : IsInvariantForm Γ (variationForm G s) := by
  intro γ p
  set f := coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) with hf
  set D := fderiv ℝ f (coords p) with hD
  have hU : IsOpen (J ×ˢ {y : ℂ × ℝ | 0 < y.2}) := hJ.prod isOpen_upperHalf
  have hco : coords (γ • p) = f (coords p) := (coordinateMap_coords _ p).symm
  have hA : ∀ r ∈ J, ∀ v,
      familyForm G (r, f (coords p)) (D v) = familyForm G (r, coords p) v := by
    intro r hr v
    obtain ⟨c, hc⟩ := hequi r hr γ
    have hq : (r, f (coords p)) ∈ J ×ˢ {y : ℂ × ℝ | 0 < y.2} :=
      ⟨hr, coordinateMap_pos _ p.t_pos⟩
    have hp : (r, coords p) ∈ J ×ˢ {y : ℂ × ℝ | 0 < y.2} := ⟨hr, p.t_pos⟩
    have dq := (hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
    have dp := (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    apply of.injective
    rw [of_familyForm dq, of_familyForm dp]
    have hco' : f (coords p) = coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) := hco.symm
    have hg : DifferentiableAt ℝ (gaugeEntries (G r)) (f (coords p)) :=
      dq.comp _ (hasFDerivAt_prodMk_right r _).differentiableAt
    rw [hco'] at hg ⊢
    exact (leftForm_comp (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) c⁻¹ hg
      (Eventually.of_forall fun q => eq_inv_mul_of_mul_eq (hc q).symm) v).symm
  have hd : ∀ v, familyFormDeriv G (s, f (coords p)) (D v) =
      familyFormDeriv G (s, coords p) v := by
    intro v
    have hfm : ∀ (z : ℂ × ℝ) (w : ℂ × ℝ), 0 < z.2 →
        HasDerivAt (fun r => familyForm G (r, z) w) (familyFormDeriv G (s, z) w) s :=
      fun z w hz => hasDerivAt_familyForm (((contDiffOn_familyForm (n := 1) hU hG).contDiffAt
        (hU.mem_nhds (show (s, z) ∈ _ from ⟨hs, hz⟩))).differentiableAt (by norm_num)) w
    refine (hfm _ _ (coordinateMap_pos _ p.t_pos)).unique ?_
    refine (hfm _ _ p.t_pos).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hs] with r hr using hA r hr v
  ext v
  simp only [compContinuousLinearMap_apply, variationForm, pairForm_apply, Function.comp_apply,
    variationBilin_apply, hco, hA s hs, hd]

end VolumeConjecture.Expansion

end
