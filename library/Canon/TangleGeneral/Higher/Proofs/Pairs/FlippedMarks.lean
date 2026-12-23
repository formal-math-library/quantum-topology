import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# Flat births with the covector at the axis negated

Reading the axis backwards is a change of basis which turns the profile around and keeps the
squares.  So with the covector at the axis
negated a flat birth member has the data of its profile read backwards: its inflections are
births where the profile falls through them.

## Main definitions

* `TangleGeneral.Higher.flipAxis p v`: the mark with the covector at the axis negated.

## Main results

* `TangleGeneral.Higher.Member.IsFlatBirth.tangle_constMark_flipAxis_mem_filtration`: the steps.
-/

open CategoryTheory Opposite Set Function Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The mark with the covector at the axis negated.** -/
def flipAxis (p : Fin (n + 1)) (v : Mark k n) : Mark k n :=
  (Function.update v.1 p (-v.1 p), v.2)

/-- The signs which read the axis backwards. -/
def axisFlip (p : Fin (n + 2)) : Fin (n + 2) → ℝ :=
  fun i ↦ if i = p then -1 else 1

/-- They have product nonzero. -/
theorem det_axisFlip_ne_zero (p : Fin (n + 2)) : (Matrix.diagonal (axisFlip p)).det ≠ 0 := by
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ by simp only [axisFlip]; split_ifs <;> norm_num

/-- Reading twice backwards changes nothing. -/
theorem axisFlip_mul_self (p : Fin (n + 2)) (τ : Fin (n + 2) → ℝ) :
    axisFlip p * (axisFlip p * τ) = τ := funext fun i ↦ by
  simp only [axisFlip, Pi.mul_apply]
  split_ifs <;> ring

variable {l : ℕ}

/-- Read backwards at the axis, the height of a birth is that of the profile read backwards. -/
theorem birthHeight_axisFlip (p : Fin (n + 2)) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (τ : Fin (n + 2) → ℝ) (σ : Fin (l + 1) → ℝ) :
    birthHeight p μ (axisFlip p * τ, σ) = birthHeight p (fun q ↦ μ (-q.1, q.2)) (τ, σ) := by
  simp only [birthHeight, Pi.mul_apply]
  refine congr (congrArg _ (by simp [axisFlip])) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [axisFlip]
  split_ifs <;> ring

/-- The second derivative of a profile read backwards. -/
theorem deriv_deriv_backwards (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) (σ : Fin (l + 1) → ℝ) (X : ℝ) :
    deriv (deriv fun t ↦ μ (-t, σ)) X = deriv (deriv fun t ↦ μ (t, σ)) (-X) := by
  have e : deriv (fun t ↦ μ (-t, σ)) = fun t ↦ -deriv (fun u ↦ μ (u, σ)) (-t) :=
    funext fun t ↦ deriv_comp_neg (f := fun u ↦ μ (u, σ)) t
  rw [e, deriv.fun_neg, deriv_comp_neg (f := deriv fun u ↦ μ (u, σ)), neg_neg]

/-- The third derivative of a profile read backwards. -/
theorem iteratedDeriv_three_backwards (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) (σ : Fin (l + 1) → ℝ)
    (X : ℝ) :
    iteratedDeriv 3 (fun t ↦ μ (-t, σ)) X = -iteratedDeriv 3 (fun t ↦ μ (t, σ)) (-X) := by
  rw [iteratedDeriv_comp_neg 3 (fun u ↦ μ (u, σ))]
  norm_num

namespace Member.IsFlatBirth

variable {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k (n + 1) L.unop.len} {p : Fin (n + 2)} {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}

/-- **The steps at a flat birth member with the covector at the axis negated**: falling
inflections are births. -/
theorem tangle_constMark_flipAxis_mem_filtration (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (hP : IsPairPlaced (j := k + n) I μ) (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
    (hv : ReadsRows p v) (hI : M.sheet.IsPlaced I) {i : ℕ}
    (hi : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      Generation.GraphInBox (m := k + n) I s X (μ (X, s.1)) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 ∧ (p : ℕ) + 2 ≤ i) ∨
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 1 ≤ i) ∨
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 ∧
          iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X < 0 ∧ (p : ℕ) + 2 ≤ i)) :
    (markedSub (filtrationCondition k (n + 1) i) (baseMap 0 k (n + 2))).Mem
      (((constMark k (n + 2) (flipAxis p v)).app d).app L (M.sheet.tangle hI)) := by
  refine tangle_constMark_mem_of_bases hI _ fun s ↦ ?_
  have hinj : Injective (M.dir s.1) :=
    injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))
  obtain ⟨A, hrow, hsum⟩ := exists_basis_of_hasRowAxes hinj (h.hasRowAxes s)
  obtain ⟨halign, hflat, hheight⟩ := aligned_flat_of_basis (l := L.unop.len) hrow hsum
  obtain ⟨M', halign', hflat', hh, hdir, hpath⟩ := h.exists_aligned_of_basis hμ s A hrow hsum
  let μ' : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ := fun q ↦ μ (-q.1, q.2)
  have hμ' : ContDiff ℝ ∞ μ' := hμ.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hF : ∀ τ, (Matrix.diagonal (axisFlip p)).mulVec τ = axisFlip p * τ := fun τ ↦
    funext fun j ↦ by simp [Matrix.mulVec_diagonal]
  obtain ⟨M'', hh'', hdir'', hpath''⟩ := M.exists_basis_of_det_ne_zero s
    (LinearMap.toMatrix' (A : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) *
      Matrix.diagonal (axisFlip p))
    (by rw [Matrix.det_mul, LinearMap.det_toMatrix']
        exact mul_ne_zero A.toLinearEquiv.isUnit_det'.ne_zero (det_axisFlip_ne_zero p))
    (birthHeight p μ') (contDiff_birthHeight hμ') fun τ ↦ by
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_apply,
        hF, h.height_eq, ← birthHeight_axisFlip]
      exact hheight μ _ s.1
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
    Matrix.toLin'_apply, hF, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv] at hdir'' hpath''
  have hsame : ∀ τ (s' : ExtSimplex L.unop.len),
      M'.sheet.path (axisFlip p * τ, s'.1) = M''.sheet.path (τ, s'.1) := fun τ s' ↦ by
    funext j
    induction j using Fin.lastCases with
    | last =>
      refine (M'.sheet_path_last _).trans (Eq.trans ?_ (M''.sheet_path_last _).symm)
      rw [hh, hh'', birthHeight_axisFlip]
    | cast j =>
      refine (M'.sheet_path_castSucc _ _).trans (Eq.trans ?_ (M''.sheet_path_castSucc _ _).symm)
      rw [hdir, hdir'']
  have hI'' : M''.sheet.IsPlaced I := isPlaced_sheet_of_bases fun s' ↦
    ⟨M', (Matrix.diagonal (axisFlip p)).toLin'.toContinuousLinearMap,
      fun τ ↦ ⟨axisFlip p * τ, by simp [hF, axisFlip_mul_self]⟩, fun τ ↦ by
        show M''.sheet.path ((Matrix.diagonal (axisFlip p)).toLin' τ, s'.1) = _
        rw [Matrix.toLin'_apply, hF, ← hsame, axisFlip_mul_self],
      (hP.isBirthPlaced halign' hflat' hh).isPlaced_sheet hμ halign' hh⟩
  refine ⟨M'', (A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).comp
    (Matrix.diagonal (axisFlip p)).toLin'.toContinuousLinearMap, hI'',
    A.surjective.comp (fun τ ↦ ⟨axisFlip p * τ, by simp [hF, axisFlip_mul_self]⟩),
    fun τ ↦ (by simpa [hF] using hpath'' τ),
    Member.tangle_constMark_mem_filtration hI'' hμ' hh'' (fun s' a ha τ ↦ ?_)
      fun s' X hd hbox ↦ ?_⟩
  · have hap := Fin.le_def.1 ha
    let r : Fin (k + (n + 1)) := ⟨k + (n + 1) + a - (p + 1), by omega⟩
    have hr : (r : ℕ) + p + 1 = k + (n + 1) + a := by simp [r]; omega
    have e : M''.dir s'.1 τ r = (axisFlip p * τ) a := by
      rw [hdir'']
      exact halign _ a ha r (by simp [r]; omega) hr
    rcases eq_or_ne a p with rfl | hap'
    · simp only [flipAxis, Function.update_self, neg_dotProduct]
      rw [hv a le_rfl r hr, e]
      simp [axisFlip]
    · simp only [flipAxis, Function.update_of_ne hap']
      rw [hv a ha r hr, e]
      simp [axisFlip, hap']
  · have e : (fun t ↦ μ' (t, s'.1)) = fun t ↦ (fun u ↦ μ (u, s'.1)) (-t) := rfl
    have hd₁ : deriv (fun t ↦ μ (t, s'.1)) (-X) = 0 := by
      rw [e, deriv_comp_neg (f := fun u ↦ μ (u, s'.1))] at hd
      exact neg_eq_zero.1 hd
    have hbox' : (M'.sheet.path (Pi.single p (-X), s'.1), s') ∈ boxFamily I := by
      have : axisFlip p * Pi.single p X = Pi.single p (-X) := funext fun j ↦ by
        rcases eq_or_ne j p with rfl | hj
        · simp [axisFlip]
        · simp [hj]
      rwa [← this, hsame]
    have hs := (M'.slope_eq_zero_iff_axis hμ hh (Pi.single p (-X)) s'.1).2
      ⟨by simp, by simpa using hd₁⟩
    obtain ⟨-, -, hgraph⟩ := M'.graphInBox_of_slope_eq_zero (I := I) hμ halign' hflat' hh hbox' hs
    rw [Pi.single_eq_same] at hgraph
    rw [show deriv (deriv fun t ↦ μ' (t, s'.1)) X = _ from deriv_deriv_backwards μ s'.1 X,
      show iteratedDeriv 3 (fun t ↦ μ' (t, s'.1)) X = _ from iteratedDeriv_three_backwards μ s'.1 X]
    exact (hi s' (-X) hd₁ hgraph).imp_right (Or.imp_right fun ⟨h₀, h₄, h₅⟩ ↦
      ⟨h₀, neg_pos.2 h₄, h₅⟩)

end Member.IsFlatBirth

end TangleGeneral.Higher

end
