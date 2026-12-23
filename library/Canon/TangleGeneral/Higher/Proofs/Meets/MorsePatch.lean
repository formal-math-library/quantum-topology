import Canon.TangleGeneral.Higher.Proofs.Meets.Cone
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezedPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.MemberPatch

/-!
# Morse patches of births over squeezed planes

Below the top axis, in coordinates of a squeezed plane whose first ones are its rows and whose
first axes lie on those of the rows of the flat plane, the height of a birth is negative along the
first coordinates and positive along the others where the profile is that of a concave function;
at the top axis it is negative along all.  So there the member has an aligned Morse patch of the
index after the axis.

## Main results

* `TangleGeneral.Higher.Member.IsSqueezedBirth.exists_rowEquiv`: the coordinates of the plane.
* `TangleGeneral.Higher.Member.IsSqueezedBirth.hasMorsePatchOn_of_concave`: **the patches.**
-/

open Set Function Canon.Bordism HigherBord HigherTangle
open CobordismGeneral.Generation (morseForms)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 2)}

/-- The second derivative of a birth over a plane at a parameter, in linear coordinates. -/
theorem fderiv_fderiv_flatHeight_comp {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (σ : Fin (l + 1) → ℝ)
    (η v v' : Fin (n + 2) → ℝ) :
    fderiv ℝ (fderiv ℝ fun x ↦ flatHeight p (fun z ↦ ν z.1) (D x, σ)) η v v' =
      deriv (deriv ν) (D η (Fin.last (k + n))) *
          (D v (Fin.last (k + n)) * D v' (Fin.last (k + n))) +
        2 * ∑ r, flatWeight p r * (D v r * D v' r) := by
  let P : Fin (k + (n + 1)) → (Fin (n + 2) → ℝ) →L[ℝ] ℝ := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).comp D
  let B : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
    ∑ r, (2 * flatWeight p r) • (P r).smulRight (P r)
  have h₁ : fderiv ℝ (fun x ↦ flatHeight p (fun z ↦ ν z.1) (D x, σ)) =
      fun x ↦ deriv ν (P (Fin.last (k + n)) x) • P (Fin.last (k + n)) + B x := funext fun x ↦ by
    have h : HasFDerivAt (fun x ↦ flatHeight p (fun z ↦ ν z.1) (D x, σ))
        (deriv ν (P (Fin.last (k + n)) x) • P (Fin.last (k + n)) +
          ∑ r, flatWeight (k := k) p r • (2 • P r x ^ (2 - 1)) • P r) x :=
      (((hν.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x
          (P (Fin.last (k + n))).hasFDerivAt).add
        (HasFDerivAt.fun_sum fun r _ ↦ ((P r).hasFDerivAt.pow 2).const_mul (flatWeight p r))
    rw [h.fderiv]
    refine congrArg _ (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [B]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hd : HasDerivAt (deriv ν) (deriv (deriv ν) (P (Fin.last (k + n)) η))
      (P (Fin.last (k + n)) η) :=
    ((contDiff_infty_iff_deriv.1 hν).2.differentiable (by simp) _).hasDerivAt
  have h₂ : HasFDerivAt (fun x ↦ deriv ν (P (Fin.last (k + n)) x) • P (Fin.last (k + n)) + B x)
      ((deriv (deriv ν) (P (Fin.last (k + n)) η) • P (Fin.last (k + n))).smulRight
        (P (Fin.last (k + n))) + B) η :=
    ((hd.comp_hasFDerivAt η (P (Fin.last (k + n))).hasFDerivAt).smul_const _).add B.hasFDerivAt
  rw [h₁, h₂.fderiv]
  simp [B, P, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun r _ ↦ by ring

namespace Member.IsSqueezedBirth

variable {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {M : Member k (n + 1) l} (h : M.IsSqueezedBirth p μ D) (hp : (p : ℕ) ≤ n) (s : ExtSimplex l)
  (hD : Injective (D s))

include h hp

/-- **Coordinates of the plane**: the first are the rows, along the first the flat plane has only
rows and along the others none. -/
theorem exists_rowEquiv :
    ∃ L : (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ),
      (∀ η (a : Fin (rowCount p)),
        M.dir s.1 (L η) (slopeRow p a) = η (a.castLE ((min_le_left _ _).trans p.isLt))) ∧
      (∀ η, (∀ i : Fin (n + 2), (p : ℕ) + 1 ≤ i → η i = 0) →
        ∀ r, ¬ IsRow p r → D s (L η) r = 0) ∧
      ∀ η, (∀ i : Fin (n + 2), (i : ℕ) < (p : ℕ) + 1 → η i = 0) →
        ∀ r, IsRow p r → D s (L η) r = 0 := by
  classical
  have hcount := rowCount_of_le hp
  let R : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (rowCount p) → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (slopeRow p)) ∘ₗ (M.dir s.1).toLinearMap
  choose e he using fun a : Fin (rowCount p) ↦
    h.hasRowAxes s (slopeRow p a) (isRow_slopeRow a)
  have hinj : Injective (slopeRow (k := k) p) := fun a b e' ↦ by
    have := congrArg Fin.val e'
    simp [slopeRow] at this
    exact Fin.ext (by omega)
  let V : (Fin (rowCount p) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    ∑ a, (LinearMap.proj a).smulRight (e a)
  have hV : ∀ x r, D s (V x) r =
      ∑ a, x a * (Pi.single (slopeRow p a) 1 : Fin (k + (n + 1)) → ℝ) r := fun x r ↦ by
    simp [V, LinearMap.sum_apply, map_sum, he]
  have hVoff : ∀ x r, ¬ IsRow p r → D s (V x) r = 0 := fun x r hr ↦ by
    rw [hV]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Pi.single_eq_of_ne fun e' : r = slopeRow p a ↦ hr (e' ▸ isRow_slopeRow a), mul_zero]
  have hVrow : ∀ x a, D s (V x) (slopeRow p a) = x a := fun x a ↦ by
    rw [hV, Finset.sum_eq_single a (fun b _ hb ↦ by
      rw [Pi.single_eq_of_ne fun e' ↦ hb (hinj e').symm, mul_zero]) (by simp)]
    simp
  have hrow : ∀ r, IsRow (k := k) p r → ∃ a, slopeRow p a = r := fun r hr ↦
    exists_slopeRow_eq hr
  -- where the flat plane has no rows the squeezed one has none
  have hker : ∀ τ, (∀ r, IsRow p r → D s τ r = 0) → R τ = 0 := fun τ hτ ↦
    funext fun a ↦ h.offRows s τ hτ _ (isRow_slopeRow a)
  have hsurj : Surjective R := fun x ↦ by
    choose a ha using hrow
    obtain ⟨v, hv⟩ := h.onto s fun r ↦ if hr : IsRow p r then x (a r hr) else 0
    refine ⟨v, funext fun b ↦ (hv _ (isRow_slopeRow b)).trans ?_⟩
    rw [dif_pos (isRow_slopeRow b)]
    exact congrArg x (hinj (ha _ _))
  have hRV : Surjective (R ∘ₗ V) := fun x ↦ by
    obtain ⟨τ, rfl⟩ := hsurj x
    refine ⟨fun a ↦ D s τ (slopeRow p a), ?_⟩
    show R (V _) = R τ
    refine (sub_eq_zero.1 ?_).symm
    rw [← map_sub]
    refine hker _ fun r hr ↦ ?_
    obtain ⟨a, rfl⟩ := hrow r hr
    simp [hVrow]
  have hRVi : Injective (R ∘ₗ V) := LinearMap.injective_iff_surjective.2 hRV
  let Φ := LinearEquiv.ofBijective (R ∘ₗ V) ⟨hRVi, hRV⟩
  have hjn : rowCount p ≤ n + 2 := by omega
  obtain ⟨L, hR, hE⟩ := exists_linearEquiv_extend hjn R (V ∘ₗ Φ.symm.toLinearMap)
    fun x ↦ Φ.apply_symm_apply x
  refine ⟨L, fun η a ↦ congrFun (hR η) a, fun η hη r hr ↦ ?_, fun η hη r hr ↦ ?_⟩
  · rw [hE η fun i hi ↦ hη i (hcount ▸ hi)]
    exact hVoff _ r hr
  · obtain ⟨a, rfl⟩ := hrow r hr
    suffices (fun a ↦ D s (L η) (slopeRow p a)) = 0 from congrFun this a
    refine hRVi ((?_ : R (V _) = R (L η)).trans ((hR η).trans ?_) |>.trans (map_zero _).symm)
    · refine (sub_eq_zero.1 ?_).symm
      rw [← map_sub]
      refine hker _ fun r hr ↦ ?_
      obtain ⟨b, rfl⟩ := hrow r hr
      simp [hVrow]
    · exact funext fun b ↦ hη _ (b.isLt.trans_eq hcount)

omit hp in
include hD in
/-- **Where the profile is that of a concave function a birth over squeezed planes has a Morse
patch**, at every axis. -/
theorem hasMorsePatchOn_of_concave {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (hI : M.sheet.IsPlaced I) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hneg : ∀ X, deriv (deriv ν) X < 0)
    (heq : ∀ X, (I (Fin.last (k + n)).castSucc).a 0 s < X →
      X < (I (Fin.last (k + n)).castSucc).b (Fin.last _) s → μ (X, s.1) = ν X)
    (B : Set (Fin (k + (n + 1 + 1)) → ℝ)) :
    HasMorsePatchOn ((p : ℕ) + 1) (timesSlice (M.sheet.tangle hI).M s) B := by
  obtain ⟨L₀, hL⟩ : ∃ L₀ : (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ), (p : ℕ) ≤ n →
      (∀ η (a : Fin (rowCount p)),
        M.dir s.1 (L₀ η) (slopeRow p a) = η (a.castLE ((min_le_left _ _).trans p.isLt))) ∧
      (∀ η, (∀ i : Fin (n + 2), (p : ℕ) + 1 ≤ i → η i = 0) →
        ∀ r, ¬ IsRow p r → D s (L₀ η) r = 0) ∧
      ∀ η, (∀ i : Fin (n + 2), (i : ℕ) < (p : ℕ) + 1 → η i = 0) →
        ∀ r, IsRow p r → D s (L₀ η) r = 0 :=
    if hp : (p : ℕ) ≤ n then (h.exists_rowEquiv hp s).imp fun _ e _ ↦ e
    else ⟨.refl ℝ _, fun hp' ↦ absurd hp' hp⟩
  let L : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) := L₀.toContinuousLinearEquiv
  let D' : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    (D s).comp (L : (Fin (n + 2) → ℝ) →L[ℝ] _)
  let g : (Fin (n + 2) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ := fun η ↦ M.point (L η, s.1)
  let F : (Fin (n + 2) → ℝ) → ℝ := fun η ↦ flatHeight p (fun z ↦ ν z.1) (D' η, s.1)
  have hg : ContDiff ℝ ∞ g := M.smooth_point.comp (L.contDiff.prodMk contDiff_const)
  have hd : Injective (M.dir s.1) :=
    injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))
  have hgh : ∀ η, horizontal k (n + 1) (g η) = M.dir s.1 (L η) := fun η ↦ M.horizontal_point _
  obtain ⟨Wb, hWb, hWbox⟩ := exists_isOpen_ambient_box 0 I
  refine ⟨univ, {q | (g q.1, s) ∈ boxFamily I}, fun q ↦ g q.1, fun q ↦ F q.1, isOpen_univ,
    subset_univ _, ?_⟩
  exact
    { isOpen_params := isOpen_univ
      isOpen := by
        have hc : Continuous fun q : (Fin (n + 2) → ℝ) × Unit =>
            (((0 : Fin 0 → ℝ), g q.1, s.1) : HigherBord.Ambient 0 (k + (n + 1 + 1)) l) :=
          continuous_const.prodMk ((hg.continuous.comp continuous_fst).prodMk continuous_const)
        convert hWb.preimage hc using 1
        exact Set.ext fun q => (hWbox ((0 : Fin 0 → ℝ), g q.1, s)).symm
      snd_mem := fun _ _ ↦ trivial
      smooth := IsSmoothAlongFibres.of_contDiff hg
      injective_fibreDeriv := fun q _ ↦ by
        have e := ((horizontal k (n + 1)).hasFDerivAt.comp q.1
          (hg.differentiable (by simp) q.1).hasFDerivAt).unique
            (((M.dir s.1).comp
              (L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))).hasFDerivAt.congr_of_eventuallyEq
                (.of_forall hgh))
        intro v v' hv
        refine L.injective (hd ?_)
        change ((M.dir s.1).comp (L : (Fin (n + 2) → ℝ) →L[ℝ] _)) v =
          ((M.dir s.1).comp (L : (Fin (n + 2) → ℝ) →L[ℝ] _)) v'
        rw [← e]
        exact congrArg (horizontal k (n + 1)) hv
      injOn := fun q _ q' _ he ↦ by
        refine Prod.ext (L.injective (hd ?_)) (Subsingleton.elim _ _)
        rw [← hgh, ← hgh]
        exact congrArg (fun z ↦ horizontal k (n + 1) z.1) he
      mem_iff := fun y _ _ ↦ by
        refine ⟨fun hy ↦ ?_, fun ⟨η, hη, he⟩ ↦ ?_⟩
        · obtain ⟨hbox, τ, hτ⟩ := M.sheet.mem_carrier_iff.1 hy.1
          obtain rfl : y = M.sheet.path (τ, s.1) := hτ
          refine ⟨L.symm τ, ?_, ?_⟩
          · show (M.point (L (L.symm τ), s.1), s) ∈ boxFamily I
            rw [L.apply_symm_apply]
            exact hbox
          · show M.point (L (L.symm τ), s.1) = _
            rw [L.apply_symm_apply]
            rfl
        · subst he
          exact ⟨M.sheet.mem_carrier_iff.2 ⟨hη, L η, rfl⟩, trivial⟩
      smooth_height := IsSmoothAlongFibres.of_contDiff
        ((contDiff_flatHeight (hν.comp contDiff_fst)).comp (D'.contDiff.prodMk contDiff_const))
      mem_morseForms := fun q ↦ by
        have hH : ∀ v, fderiv ℝ (fderiv ℝ F) q.1 v v =
            deriv (deriv ν) (D' q.1 (Fin.last (k + n))) *
                (D' v (Fin.last (k + n)) * D' v (Fin.last (k + n))) +
              2 * ∑ r, flatWeight p r * (D' v r * D' v r) := fun v ↦
          fderiv_fderiv_flatHeight_comp hν D' s.1 q.1 v v
        have hne : ∀ v, v ≠ 0 → ∃ r, D' v r ≠ 0 := fun v hv ↦
          Function.ne_iff.1 fun e : D' v = 0 ↦ hv (L.injective (hD
            (e.trans (by simp [map_zero] : (0 : Fin (k + (n + 1)) → ℝ) = D s (L 0)))))
        refine ⟨fun v hv hz ↦ (hH v).trans_lt ?_, fun v hv hz ↦ lt_of_lt_of_eq ?_ (hH v).symm⟩
        all_goals obtain ⟨r₀, hr₀⟩ := hne v hv
        · have hw : ∀ r, r ≠ Fin.last (k + n) → D' v r ≠ 0 → flatWeight p r < 0 := fun r hr hx ↦ by
            have hc : (0 : ℝ) < 3 * ((n : ℝ) + 2) := by positivity
            by_cases hrow : IsRow p r
            · rw [flatWeight, if_pos hrow, if_neg hr]
              norm_num
            · have htop : p = Fin.last (n + 1) := by_contra fun e ↦
                hx ((hL (Nat.le_of_lt_succ (Fin.val_lt_last e))).2.1 v hz r hrow)
              rw [flatWeight, if_neg hrow, restSign, if_pos htop]
              linarith
          have hsum : ∀ r, flatWeight p r * (D' v r * D' v r) ≤ 0 := fun r ↦ by
            by_cases hx : D' v r = 0
            · simp [hx]
            by_cases hr : r = Fin.last (k + n)
            · rw [hr, flatWeight, if_pos (isRow_last p), if_pos rfl, zero_mul]
            · exact mul_nonpos_of_nonpos_of_nonneg (hw r hr hx).le (mul_self_nonneg _)
          by_cases hl : D' v (Fin.last (k + n)) = 0
          · have hlt : ∑ r, flatWeight p r * (D' v r * D' v r) < 0 :=
              Finset.sum_neg' (fun r _ ↦ hsum r) ⟨r₀, Finset.mem_univ _, mul_neg_of_neg_of_pos
                (hw r₀ (fun e ↦ hr₀ (e ▸ hl)) hr₀) (mul_self_pos.2 hr₀)⟩
            simp [hl]
            linarith
          · nlinarith [mul_self_pos.2 hl, hneg (D' q.1 (Fin.last (k + n))),
              Finset.sum_nonpos fun r (_ : r ∈ Finset.univ) ↦ hsum r]
        · have hp : (p : ℕ) ≤ n := by_contra fun hp ↦ hv (funext fun i ↦ hz i (by omega))
          have hz' : ∀ r, IsRow p r → D' v r = 0 := (hL hp).2.2 v hz
          have hs : restSign p = 1 := if_neg fun e ↦ by simp [e] at hp
          have hc : (0 : ℝ) < 3 * ((n : ℝ) + 2) := by positivity
          have hsum : ∀ r, 0 ≤ flatWeight p r * (D' v r * D' v r) := fun r ↦ by
            by_cases hr : IsRow p r
            · simp [hz' r hr]
            · rw [flatWeight, if_neg hr, hs, one_mul]
              exact mul_nonneg hc.le (mul_self_nonneg _)
          have hlt : 0 < ∑ r, flatWeight p r * (D' v r * D' v r) := by
            refine Finset.sum_pos' (fun r _ ↦ hsum r) ⟨r₀, Finset.mem_univ _, ?_⟩
            rw [flatWeight, if_neg fun hr ↦ hr₀ (hz' r₀ hr), hs, one_mul]
            nlinarith [mul_self_pos.2 hr₀]
          rw [hz' _ (isRow_last p)]
          linarith
      last_eq := fun q hq ↦ by
        have e := hq (Fin.last (k + n)).castSucc
        have e' : M.dir s.1 (L q.1) (Fin.last (k + n)) ∈
            Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
              ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) :=
          M.sheet_path_castSucc (L q.1, s.1) (Fin.last (k + n)) ▸ e
        rw [h.axis] at e'
        refine (M.sheet_path_last (L q.1, s.1)).trans ((h.height_eq (L q.1) s).trans ?_)
        simp only [F, flatHeight, D', ContinuousLinearMap.comp_apply]
        exact congrArg (· + _) (heq _ e'.1 e'.2)
      row_eq := fun q _ hj i ↦ by
        have hp : (p : ℕ) ≤ n := by omega
        have hcount := rowCount_of_le hp
        refine Eq.trans ?_ ((hL hp).1 q.1 (i.cast hcount.symm))
        refine (congrArg (g q.1) (Fin.ext ?_)).trans
          (M.sheet_path_castSucc (L q.1, s.1) (slopeRow p (i.cast hcount.symm)))
        simp [slopeRow]
        omega }

end Member.IsSqueezedBirth

end TangleGeneral.Higher
