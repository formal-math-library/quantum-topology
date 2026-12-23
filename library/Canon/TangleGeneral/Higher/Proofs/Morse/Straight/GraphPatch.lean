import Canon.TangleGeneral.Higher.Proofs.Box.Framed
import Canon.TangleGeneral.Higher.Proofs.Morse.MemberPatch
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphFamily

/-!
# Graphs of small saddles have aligned Morse patches

In linear coordinates of the plane whose first coordinates are those of the rows, lifted along the
complement of the vectors with vanishing rows for the Hessian at the centre, and shifted by the
centre, the height of a saddle has its Hessians negative on the first coordinates and positive on
the others.  So each member of the family of graphs has an aligned Morse patch on every set.

## Main results

* `TangleGeneral.Higher.SaddleGraph.exists_patchCoordinates`: the coordinates of the plane.
* `TangleGeneral.Higher.SaddleGraph.hasMorsePatchOn_toGraph`: the patches.
-/

open Set Function Canon.Bordism HigherBord ContinuousLinearMap
open CobordismGeneral.Generation (morseForms)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l : ℕ} (Γ : SaddleGraph k n j l)

/-- **Coordinates of the plane adapted to the rows**: the first coordinates span the complement
of the vectors with vanishing rows for the Hessian at the centre, the others these vectors. -/
theorem exists_patchCoordinates (hj : j ≤ n + 1) (s : ExtSimplex l) :
    ∃ L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
      (∀ p, ∀ (_ : j ≤ n) (a : Fin j),
        Γ.frame s (L p) (⟨k + n - j + a, by omega⟩ : Fin (k + n)).castSucc = p ⟨a, by omega⟩) ∧
      (∀ p, (∀ i : Fin (n + 1), j ≤ (i : ℕ) → p i = 0) → L p ∈ Γ.negatives s) ∧
      ∀ p, (∀ i : Fin (n + 1), (i : ℕ) < j → p i = 0) → L p ∈ Γ.others s := by
  by_cases hn : j ≤ n
  · let R : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
      (LinearMap.funLeft ℝ ℝ fun a : Fin j ↦
        Fin.castSucc (⟨k + n - j + a, by omega⟩ : Fin (k + n))) ∘ₗ (Γ.frame s).toLinearMap
    have hker : ∀ z, R z = 0 → z ∈ Γ.others s := fun z hz r hr ↦ by
      have hr' : k + n ≤ (r : ℕ) + j := by_contra fun h ↦ by
        rw [morseWeight_other hn h] at hr
        linarith [show (0 : ℝ) < 40 * ((n : ℝ) + 1) by positivity]
      have hlt := r.isLt
      have h := congrFun hz ⟨(r : ℕ) + j - (k + n), by omega⟩
      have e : (⟨k + n - j + ((r : ℕ) + j - (k + n)), by omega⟩ : Fin (k + n)) = r :=
        Fin.ext (by simp; omega)
      simpa only [R, LinearMap.comp_apply, LinearMap.funLeft_apply, e, Pi.zero_apply,
        ContinuousLinearMap.coe_coe] using h
    have hR : ∀ z ∈ Γ.others s, R z = 0 := fun z hz ↦ funext fun a ↦
      hz _ (by rw [morseWeight_row hn (by simp; omega)]; norm_num)
    have hsurj : Surjective (R.domRestrict (Γ.negatives s)) := fun x ↦ by
      choose v hv using fun a : Fin j ↦
        Γ.exists_row_axis s hn ⟨k + n - j + a, by omega⟩ (by simp; omega)
      obtain ⟨o, ho, u, hu, he⟩ := Submodule.mem_sup.1
        ((Γ.isCompl_others_negatives s).sup_eq_top ▸
          Submodule.mem_top (x := ∑ a, x a • v a))
      refine ⟨⟨u, hu⟩, funext fun b ↦ ?_⟩
      have hb := congrFun (congrArg R he) b
      rw [map_add, hR o ho, zero_add] at hb
      refine hb.trans ?_
      simp [R, LinearMap.funLeft_apply, hv, Pi.single_apply, Fin.val_inj]
    obtain ⟨e, he⟩ := LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.2 hsurj)
    obtain ⟨L, hL, hE⟩ := exists_linearEquiv_extend hj R ((Γ.negatives s).subtype ∘ₗ e)
      fun x ↦ LinearMap.congr_fun he x
    refine ⟨L, fun p _ a ↦ congrFun (hL p) a, fun p hp ↦ ?_, fun p hp ↦ hker _ ?_⟩
    · rw [hE p hp]
      exact (e _).2
    · rw [hL p]
      exact funext fun a ↦ hp _ a.isLt
  · have hneg : Γ.others s = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz ↦ by
      refine Γ.injective_frame s (funext fun r ↦ ?_)
      induction r using Fin.lastCases with
      | last => simp [Γ.frame_last]
      | cast r => simpa using hz r (by rw [morseWeight_top hn]; norm_num)
    refine ⟨LinearEquiv.refl ℝ _, fun _ h ↦ absurd h hn, fun p _ y hy ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hneg, Submodule.mem_bot] at hy
      simp [hy]
    · rw [show p = 0 from funext fun i ↦ hp i (by omega), map_zero]
      exact zero_mem _

/-- The second derivative of the height in affine coordinates of the plane. -/
theorem fderiv_fderiv_height_affine (s : ExtSimplex l)
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (c : Fin (n + 1) → ℝ) (h₀ : ℝ)
    (p a : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ fun p ↦ h₀ + Γ.height s (L (p - c))) p a a =
      Γ.hessian s (L (p - c)) (L a) (L a) := by
  have hv : ∀ p, HasFDerivAt (fun p ↦ L (p - c)) (L : (Fin (n + 1) → ℝ) →L[ℝ] _) p := fun p ↦
    (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c)).congr_fderiv (by ext; rfl)
  have h1 : (fderiv ℝ fun p ↦ h₀ + Γ.height s (L (p - c))) = fun p ↦
      (fderiv ℝ (Γ.height s) (L (p - c))).comp (L : (Fin (n + 1) → ℝ) →L[ℝ] _) := funext fun p ↦
    (((((Γ.contDiff_height s).differentiable (by simp) (L (p - c))).hasFDerivAt).comp p
      (hv p)).const_add _).fderiv
  have h2 := ((((Γ.contDiff_height s).fderiv_right (m := 1)
    (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero (L (p - c))).hasFDerivAt.comp
      p (hv p)).clm_comp (hasFDerivAt_const (L : (Fin (n + 1) → ℝ) →L[ℝ] _) p)
  rw [h1]
  erw [h2.fderiv]
  simp [hessian]

variable {K : Fin (k + (n + 1)) → ℕ}

/-- **Each member of the family of graphs has an aligned Morse patch on every set.** -/
theorem hasMorsePatchOn_toGraph (hj : j ≤ n + 1) (I : ∀ i, IntSimplex (K i) l)
    (s : ExtSimplex l) (B : Set (Fin (k + (n + 1)) → ℝ)) :
    HasMorsePatchOn j (timesSlice (Γ.toGraph.carrierIn I) s) B := by
  obtain ⟨L₀, hrow, hneg, hoth⟩ := Γ.exists_patchCoordinates hj s
  let L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) := L₀.toContinuousLinearEquiv
  let c : Fin (n + 1) → ℝ := fun i ↦
    if h : j ≤ n ∧ (i : ℕ) < j then
      Γ.centre s (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc
    else 0
  let v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun p ↦ L (p - c)
  let g : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun p ↦ Γ.point (v p) s
  let F : (Fin (n + 1) → ℝ) → ℝ := fun p ↦
    Γ.centre s (Fin.last (k + n)) + Γ.height s (v p)
  have hv : ∀ p, HasFDerivAt v (L : (Fin (n + 1) → ℝ) →L[ℝ] _) p := fun p ↦
    (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c)).congr_fderiv (by ext; rfl)
  have hpt : ContDiff ℝ ∞ fun w ↦ Γ.point w s := by
    have h := Γ.contDiff_point.comp (contDiff_prodMk_left (𝕜 := ℝ) s.1)
    simpa only [Function.comp_def, toSimplex_val] using h
  have hvd : ContDiff ℝ ∞ v := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := hpt.comp hvd
  obtain ⟨Wb, hWb, hWbox⟩ := exists_isOpen_ambient_box 0 I
  refine ⟨univ, {q | (g q.1, s) ∈ boxFamily I}, fun q ↦ g q.1, fun q ↦ F q.1, isOpen_univ,
    subset_univ _, ?_⟩
  exact
    { isOpen_params := isOpen_univ
      isOpen := by
        have hc : Continuous fun q : (Fin (n + 1) → ℝ) × Unit ↦
            (((0 : Fin 0 → ℝ), g q.1, s.1) : HigherBord.Ambient 0 (k + (n + 1)) l) :=
          continuous_const.prodMk ((hg.continuous.comp continuous_fst).prodMk continuous_const)
        convert hWb.preimage hc using 1
        exact Set.ext fun q ↦ (hWbox ((0 : Fin 0 → ℝ), g q.1, s)).symm
      snd_mem := fun _ _ ↦ trivial
      smooth := IsSmoothAlongFibres.of_contDiff hg
      injective_fibreDeriv := fun q _ ↦ by
        have h := (((leftInverse (Γ.frame s)).hasFDerivAt.comp q.1
          (hg.differentiable (by simp) q.1).hasFDerivAt)).unique
            (((hv q.1).add_const (leftInverse (Γ.frame s) (Γ.centre s))).congr_of_eventuallyEq
              (.of_forall fun p ↦ by
                have hp := Γ.coord_point (v p) s
                rw [coord, map_sub] at hp
                exact sub_eq_iff_eq_add.1 hp))
        intro a b hab
        refine L.injective ?_
        have ha := DFunLike.congr_fun h a
        have hb := DFunLike.congr_fun h b
        rw [ContinuousLinearMap.comp_apply] at ha hb
        exact ha.symm.trans ((congrArg (leftInverse (Γ.frame s)) hab).trans hb)
      injOn := fun q _ q' _ he ↦ by
        refine Prod.ext (sub_left_injective (b := c) (L.injective ?_)) (Subsingleton.elim _ _)
        show v q.1 = v q'.1
        rw [← Γ.coord_point (v q.1) s, ← Γ.coord_point (v q'.1) s]
        exact congrArg (fun z ↦ Γ.coord z s) (congrArg Prod.fst he)
      mem_iff := fun y u _ ↦ by
        refine ⟨fun ⟨⟨hbox, hy⟩, _⟩ ↦ ?_, fun ⟨p, hp, he⟩ ↦ ?_⟩
        · have hy' := (Γ.mem_carrier_iff y s).1 hy
          have hg' : g (L.symm (Γ.coord y s) + c) = y := by
            simp only [g, v, add_sub_cancel_right, L.apply_symm_apply]
            exact hy'.symm
          exact ⟨L.symm (Γ.coord y s) + c, by rw [mem_ofPred_eq, hg']; exact hbox, hg'⟩
        · subst he
          refine ⟨⟨hp, (Γ.mem_carrier_iff _ s).2 ?_⟩, trivial⟩
          show Γ.point (v p) s = _
          rw [Γ.coord_point]
      smooth_height := IsSmoothAlongFibres.of_contDiff
        (contDiff_const.add ((Γ.contDiff_height s).comp hvd))
      mem_morseForms := fun q ↦ by
        have hH : ∀ a, fibreDeriv (fibreDeriv fun q : (Fin (n + 1) → ℝ) × Unit ↦ F q.1) q a a =
            Γ.hessian s (v q.1) (L a) (L a) := fun a ↦
          Γ.fderiv_fderiv_height_affine s L c _ q.1 a
        refine ⟨fun a ha hz ↦ ?_, fun a ha hz ↦ ?_⟩
        · rw [hH]
          exact Γ.hessian_neg s _ _ (by simpa using ha) fun y hy ↦ hneg a hz y hy
        · rw [hH]
          exact Γ.hessian_pos s _ _ (by simpa using ha) (hoth a hz)
      last_eq := fun q _ ↦ Γ.point_last (v q.1) s
      row_eq := fun q _ hn i ↦ by
        have hc : c ⟨i, by omega⟩ =
            Γ.centre s (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc := dif_pos ⟨hn, i.isLt⟩
        show Γ.point (v q.1) s (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc = _
        rw [point, Pi.add_apply, Pi.add_apply, Γ.rest_eq_zero_of_neg _ _ hn (by simp; omega)]
        show _ + Γ.frame s (L₀ (q.1 - c)) _ + 0 = _
        rw [hrow _ hn i, Pi.sub_apply, hc, add_zero, add_sub_cancel] }

end TangleGeneral.Higher.SaddleGraph

end
