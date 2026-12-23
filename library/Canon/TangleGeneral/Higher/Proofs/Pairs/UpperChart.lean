import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCell
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthData
import Canon.TangleGeneral.Higher.Proofs.Morse.Chart
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthCells

/-!
# Morse patches of flat births where the profile is concave

Where the profile agrees with a function which is concave everywhere, a flat birth member has an
aligned Morse chart of the index after its axis, in any aligned basis.  So a configuration of
births has such charts on its upper left box.

## Main results

* `TangleGeneral.Higher.Member.IsFlatBirth.hasMorsePatchOn_of_concave`: the patches.
* `TangleGeneral.Higher.hasMorsePatch_upperLeft`: **the upper left box of a configuration.**
-/

open CategoryTheory MonoidalCategory Opposite Set Function Canon.Bordism HigherBord HigherTangle
open CobordismLow.Sites (cellProfile)
open CobordismLow.Local (upperLeftVertices)
open CobordismGeneral.Generation (morseForms cubeIndex cubeRegion cubeBox cubeCell_le
  prefixGrid_cubeBox_last)
open TangleGeneral.Continuous (constMark markedTangles)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape shapeMap)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **The signed squares with a concave axis have the Morse form** of the index after it. -/
theorem fderiv_fderiv_birthHeight_mem_morseForms {p : Fin (n + 1)}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) {τ : Fin (n + 1) → ℝ}
    {σ : Fin (l + 1) → ℝ} (hneg : deriv (deriv fun X ↦ μ (X, σ)) (τ p) < 0) :
    fderiv ℝ (fderiv ℝ fun η ↦ birthHeight p μ (η, σ)) τ ∈ morseForms ((p : ℕ) + 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ fun η ↦ birthHeight p μ (η, σ)) :=
    ((contDiff_birthHeight hμ).comp (contDiff_id.prodMk contDiff_const)).fderiv_right
      (WithTop.coe_le_coe.2 le_top)
  have hH : ∀ v, fderiv ℝ (fderiv ℝ fun η ↦ birthHeight p μ (η, σ)) τ v v =
      v p * v p * deriv (deriv fun X ↦ μ (X, σ)) (τ p) +
        ∑ i, 2 * axisSign p i * v i * v i := fun v ↦ by
    rw [← fderiv_fderiv_birthHeight hμ τ v v σ,
      fderiv_clm_apply (hd.differentiable (by simp) τ) (differentiableAt_const _)]
    simp
  refine ⟨fun v hv hz ↦ ?_, fun v hv hz ↦ ?_⟩
  · have e : upToAxis p (fun b ↦ v (b.castLE p.isLt)) = v := funext fun b ↦ by
      rcases le_or_gt b p with hb | hb
      · simp [upToAxis, hb]
      · rw [upToAxis_eq_zero _ hb, hz b (Nat.succ_le_of_lt hb)]
    have h := (axisHessian_upToAxis (p := p) hneg.le fun b ↦ v (b.castLE p.isLt)).2 hneg
      fun h0 ↦ hv (by rw [← e, h0, map_zero])
    rw [e] at h
    exact (hH v).trans_lt h
  · rw [hH, hz p (Nat.lt_succ_self _), zero_mul, zero_mul, zero_add]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
    change v b ≠ 0 at hb
    have hterm : ∀ i, 0 ≤ 2 * axisSign p i * v i * v i := fun i ↦ by
      rcases le_or_gt i p with hi | hi
      · simp [hz i (Nat.lt_succ_of_le (Fin.le_def.1 hi))]
      · simp only [axisSign, if_neg hi.ne', if_neg hi.not_gt]
        nlinarith [mul_self_nonneg (v i)]
    refine Finset.sum_pos' (fun i _ ↦ hterm i) ⟨b, Finset.mem_univ b, ?_⟩
    have hpb : p < b := not_le.1 fun h ↦ hb (hz b (Nat.lt_succ_of_le (Fin.le_def.1 h)))
    simp only [axisSign, if_neg hpb.ne', if_neg hpb.not_gt]
    nlinarith [mul_self_pos.2 hb]

namespace Member.IsFlatBirth

variable {M : Member k (n + 1) l} {p : Fin (n + 2)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **Where the profile is that of a concave function a flat birth member has a Morse patch.** -/
theorem hasMorsePatchOn_of_concave (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (hI : M.sheet.IsPlaced I) {s : ExtSimplex l} {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hneg : ∀ X, deriv (deriv ν) X < 0)
    (heq : ∀ X, (I (Fin.last (k + n)).castSucc).a 0 s < X →
      X < (I (Fin.last (k + n)).castSucc).b (Fin.last _) s → μ (X, s.1) = ν X)
    (B : Set (Fin (k + (n + 1 + 1)) → ℝ)) :
    HasMorsePatchOn ((p : ℕ) + 1) (timesSlice (M.sheet.tangle hI).M s) B := by
  obtain ⟨M', A, hA, hp, -, hh, hpath⟩ := h.exists_aligned hμ s
  let g : (Fin (n + 2) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ := fun τ ↦ M'.point (τ, s.1)
  have hg : ContDiff ℝ ∞ g := M'.smooth_point.comp (contDiff_id.prodMk contDiff_const)
  have hd : Injective (M'.dir s.1) :=
    injective_of_horizontalIncl (M'.turn_zero s ▸ M'.injective_turn (s, 0))
  have hgh : ∀ τ, horizontal k (n + 1) (g τ) = M'.dir s.1 τ := fun τ ↦ M'.horizontal_point _
  obtain ⟨Wb, hWb, hWbox⟩ := exists_isOpen_ambient_box 0 I
  refine ⟨univ, {q | (g q.1, s) ∈ boxFamily I}, fun q ↦ g q.1,
    fun q ↦ birthHeight p (fun z ↦ ν z.1) (q.1, s.1), isOpen_univ, subset_univ _, ?_⟩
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
            ((M'.dir s.1).hasFDerivAt.congr_of_eventuallyEq (.of_forall hgh))
        intro v v' hv
        refine hd ?_
        rw [← e]
        exact congrArg (horizontal k (n + 1)) hv
      injOn := fun q _ q' _ he ↦ by
        refine Prod.ext (hd ?_) (Subsingleton.elim _ _)
        rw [← hgh, ← hgh]
        exact congrArg (fun z ↦ horizontal k (n + 1) z.1) he
      mem_iff := fun y _ _ ↦ by
        refine ⟨fun hy ↦ ?_, fun ⟨τ, hτ, he⟩ ↦ ?_⟩
        · obtain ⟨hbox, τ, hτ⟩ :=
            M'.sheet.mem_carrier_iff.1 ((mem_carrier_iff_basis (s := s) hA hpath rfl).1 hy.1)
          obtain rfl : y = g τ := hτ
          exact ⟨τ, hbox, rfl⟩
        · subst he
          exact ⟨(mem_carrier_iff_basis (s := s) hA hpath rfl).2
            (M'.sheet.mem_carrier_iff.2 ⟨hτ, τ, rfl⟩), trivial⟩
      smooth_height := IsSmoothAlongFibres.of_contDiff
        ((contDiff_birthHeight (hν.comp contDiff_fst)).comp (contDiff_id.prodMk contDiff_const))
      mem_morseForms := fun q ↦
        fderiv_fderiv_birthHeight_mem_morseForms (hν.comp contDiff_fst) (hneg _)
      last_eq := fun q hq ↦ by
        have e := hq (Fin.last (k + n)).castSucc
        have e' : M'.dir s.1 q.1 (Fin.last (k + n)) ∈
            Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
              ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) :=
          M'.sheet_path_castSucc (q.1, s.1) (Fin.last (k + n)) ▸ e
        rw [hp.dir_axis] at e'
        refine (M'.sheet_path_last (q.1, s.1)).trans ?_
        rw [hh]
        simp only [birthHeight, heq _ e'.1 e'.2]
      row_eq := fun q _ hj i ↦ by
        refine (M'.sheet_path_castSucc (q.1, s.1)
          ⟨k + (n + 1) - ((p : ℕ) + 1) + i, by omega⟩).trans ?_
        exact hp s q.1 ⟨i, by omega⟩ (Fin.le_def.2 (by simp only; omega)) _ (by simp only; omega)
          (by simp only; omega) }

end Member.IsFlatBirth

variable {m : ℕ} {S : SSet.{0}} (E : MemberFamily k (m + 1) S) {p : Fin (m + 2)}
  (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
    (E.member z).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))

include hE

/-- **On the upper left box a configuration of flat births has Morse patches** of the index after
the axis. -/
theorem hasMorsePatch_upperLeft {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len)
    (B : Set (Fin (k + (m + 1 + 1)) → ℝ)) :
    let z := ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
      (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
    HasMorsePatchOn ((p : ℕ) + 1) (timesSlice
      ((E.member u).sheet.tangle (isPlacedOver_pairIntervals le_rfl E hE z u)).M s) B := by
  intro z
  refine (hE u).hasMorsePatchOn_of_concave (contDiff_pairAxisProfile true contDiff_const)
    (isPlacedOver_pairIntervals le_rfl E hE z u)
    CobordismLow.Sites.contDiff_cellProfile
    (fun X ↦ by
      have e := CobordismLow.Sites.isConcave_cellProfile X
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at e)
    (fun X _ hX ↦ ?_) B
  have h₀ := (prefixGrid_cubeBox_last (CobordismLow.Sites.pairGrid PUnit.{1}) upperLeftVertices
    (k + m) (Fin.last (k + m)).castSucc 0 rfl 1).2
  have hX' : X ≤ -1 / 64 := (hX.trans_eq ((DFunLike.congr_fun h₀ PUnit.unit).trans rfl)).le
  simpa [pairAxisProfile, Generation.chirality] using
    (CobordismLow.Sites.eqOn_cellProfile hX').symm

end TangleGeneral.Higher
