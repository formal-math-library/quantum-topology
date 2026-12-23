import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift

/-!
# Planes through the axes of the rows

A horizontal plane on which the rows of a Morse point of index `j` take all values has a
companion plane through the axes of the rows: these axes and the vectors of the plane with
vanishing rows.  The orthogonal projection onto the companion is a smooth expression in the
orthogonal projection onto the plane, and carries the plane isomorphically onto the companion.

## Main definitions

* `TangleGeneral.Higher.rowProj k n j`: the projection onto the axes of the rows.
* `TangleGeneral.Higher.IsRowPlane`: the projections onto such planes.
* `TangleGeneral.Higher.rowPlaneProj`: the projection onto the companion.

## Main results

* `TangleGeneral.Higher.IsRowPlane.contDiffAt_rowPlaneProj`: it moves smoothly.
* `TangleGeneral.Higher.IsRowPlane.exists_axis`: the companion holds the axes.
* `TangleGeneral.Higher.IsRowPlane.eq_zero_of_leftInverse_eq_zero`: a frame of the companion
  gives coordinates on the plane.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- A coordinate is a row: one of the last `j` horizontal ones, below the top index. -/
def IsRowCoord (k n j : ℕ) (i : Fin (k + (n + 1))) : Prop :=
  j ≤ n ∧ k + n ≤ (i : ℕ) + j ∧ (i : ℕ) < k + n

instance (i : Fin (k + (n + 1))) : Decidable (IsRowCoord k n j i) := by
  unfold IsRowCoord
  infer_instance

/-- **The projection onto the axes of the rows.** -/
def rowProj (k n j : ℕ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if IsRowCoord k n j i then ContinuousLinearMap.proj i else 0

/-- Its values. -/
theorem rowProj_apply (w : Fin (k + (n + 1)) → ℝ) (i : Fin (k + (n + 1))) :
    rowProj k n j w i = if IsRowCoord k n j i then w i else 0 := by
  simp only [rowProj, ContinuousLinearMap.coe_pi']
  split_ifs <;> rfl

/-- It is a projection. -/
theorem rowProj_rowProj (w : Fin (k + (n + 1)) → ℝ) :
    rowProj k n j (rowProj k n j w) = rowProj k n j w := by
  ext i
  simp only [rowProj_apply]
  split_ifs <;> rfl

/-- It is symmetrical. -/
theorem sum_rowProj_mul (u w : Fin (k + (n + 1)) → ℝ) :
    ∑ i, rowProj k n j u i * w i = ∑ i, u i * rowProj k n j w i :=
  Finset.sum_congr rfl fun i _ ↦ by simp [rowProj_apply]

/-- Its values are horizontal. -/
theorem rowProj_last (w : Fin (k + (n + 1)) → ℝ) :
    rowProj k n j w (Fin.last (k + n)) = 0 := by
  rw [rowProj_apply, if_neg]
  exact fun h ↦ absurd h.2.2 (by simp)

/-- It fixes the axes of the rows. -/
theorem rowProj_single {i : Fin (k + (n + 1))} (hi : IsRowCoord k n j i) :
    rowProj k n j (Pi.single i 1) = Pi.single i 1 := by
  ext a
  rw [rowProj_apply]
  split_ifs with ha
  · rfl
  · rw [Pi.single_eq_of_ne fun e ↦ ha (by rwa [e])]

/-- **A plane on which the rows take all values**, by its orthogonal projection. -/
structure IsRowPlane (j : ℕ) (P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Prop where
  /-- It is a projection. -/
  idempotent : ∀ w, P (P w) = P w
  /-- It is orthogonal. -/
  symmetric : ∀ u w, ∑ i, P u i * w i = ∑ i, u i * P w i
  /-- The plane is horizontal. -/
  last : ∀ w, P w (Fin.last (k + n)) = 0
  /-- The rows take all values on it. -/
  exists_row : ∀ w, ∃ u, P u = u ∧ rowProj k n j u = rowProj k n j w

/-- The Gram operator of the rows on the plane, completed by the other coordinates. -/
def rowGram (j : ℕ) (P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (rowProj k n j).comp (P.comp (rowProj k n j)) + (1 - rowProj k n j)

/-- The projection onto the vectors of the plane with vanishing rows. -/
def zeroRowProj (j : ℕ) (P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  P - P.comp ((rowProj k n j).comp ((Ring.inverse (rowGram j P)).comp ((rowProj k n j).comp P)))

/-- **The projection onto the companion through the axes of the rows.** -/
def rowPlaneProj (j : ℕ) (P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  rowProj k n j + zeroRowProj j P

namespace IsRowPlane

variable {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (h : IsRowPlane j P)
include h

/-- The completed Gram operator is invertible. -/
theorem isUnit_rowGram : IsUnit (rowGram j P) := by
  have hinj : Injective (rowGram j P) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    set R := rowProj k n j
    have hv' : R (P (R v)) + (v - R v) = 0 := hv
    have hR : R (P (R v)) = 0 := by
      have := congrArg R hv'
      simpa [R, map_add, map_sub, rowProj_rowProj] using this
    have hv0 : R v = v := by
      rw [hR, zero_add, sub_eq_zero] at hv'
      exact hv'.symm
    rw [hv0] at hR
    have hsq : ∑ i, P v i * P v i = 0 := by
      rw [h.symmetric, h.idempotent]
      calc ∑ i, v i * P v i = ∑ i, R v i * P v i := by rw [hv0]
        _ = ∑ i, v i * R (P v) i := sum_rowProj_mul _ _
        _ = 0 := by simp [hR]
    have hPv : P v = 0 := funext fun i ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 hsq i (Finset.mem_univ i))
    obtain ⟨u, hu, huv⟩ := h.exists_row v
    have hsq' : ∑ i, v i * v i = 0 := by
      calc ∑ i, v i * v i = ∑ i, R u i * v i := by rw [huv, hv0]
        _ = ∑ i, u i * v i := by rw [sum_rowProj_mul, hv0]
        _ = ∑ i, P u i * v i := by rw [hu]
        _ = 0 := by rw [h.symmetric, hPv]; simp
    exact funext fun i ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 hsq' i
        (Finset.mem_univ i))
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj,
    LinearMap.surjective_of_injective (f := (rowGram j P).toLinearMap) hinj⟩

/-- The vectors it projects to have vanishing rows. -/
theorem rowProj_zeroRowProj (w : Fin (k + (n + 1)) → ℝ) :
    rowProj k n j (zeroRowProj j P w) = 0 := by
  set R := rowProj k n j
  set a := Ring.inverse (rowGram j P) (R (P w))
  have hM : R (P (R a)) + (a - R a) = R (P w) :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h.isUnit_rowGram) (R (P w))
  have hR : R (P (R a)) = R (P w) := by
    have := congrArg R hM
    simpa [R, map_add, map_sub, rowProj_rowProj] using this
  show R (P w - P (R a)) = 0
  rw [map_sub, hR, sub_self]

/-- They are vectors of the plane. -/
theorem apply_zeroRowProj (w : Fin (k + (n + 1)) → ℝ) :
    P (zeroRowProj j P w) = zeroRowProj j P w := by
  simp [zeroRowProj, h.idempotent]

omit h in
/-- The vectors of the plane with vanishing rows are kept. -/
theorem rowPlaneProj_of_mem {u : Fin (k + (n + 1)) → ℝ} (hu : P u = u) (hR : rowProj k n j u = 0) :
    rowPlaneProj j P u = u := by
  simp [rowPlaneProj, zeroRowProj, hu, hR]

/-- The companion is horizontal. -/
theorem rowPlaneProj_last (w : Fin (k + (n + 1)) → ℝ) :
    rowPlaneProj j P w (Fin.last (k + n)) = 0 := by
  simp [rowPlaneProj, zeroRowProj, rowProj_last, h.last]

/-- The rows of a projected vector are its rows. -/
theorem rowProj_rowPlaneProj (w : Fin (k + (n + 1)) → ℝ) :
    rowProj k n j (rowPlaneProj j P w) = rowProj k n j w := by
  simp [rowPlaneProj, rowProj_rowProj, h.rowProj_zeroRowProj]

/-- On the plane the projection is injective. -/
theorem eq_zero_of_rowPlaneProj_eq_zero {u : Fin (k + (n + 1)) → ℝ} (hu : P u = u)
    (h0 : rowPlaneProj j P u = 0) : u = 0 := by
  have hR : rowProj k n j u = 0 := by rw [← h.rowProj_rowPlaneProj, h0, map_zero]
  rwa [rowPlaneProj_of_mem hu hR] at h0

/-- Every value is one on the plane. -/
theorem exists_rowPlaneProj_eq (w : Fin (k + (n + 1)) → ℝ) :
    ∃ u, P u = u ∧ rowPlaneProj j P u = rowPlaneProj j P w := by
  obtain ⟨u, hu, hR⟩ := h.exists_row w
  refine ⟨u - zeroRowProj j P u + zeroRowProj j P w, ?_, ?_⟩
  · simp [hu, h.apply_zeroRowProj]
  · have hz := fun v ↦ rowPlaneProj_of_mem (h.apply_zeroRowProj v) (h.rowProj_zeroRowProj v)
    rw [map_add, map_sub, hz, hz]
    simp [rowPlaneProj, hR]

/-- **The companion holds the axes of the rows**, from the plane. -/
theorem exists_axis {i : Fin (k + (n + 1))} (hi : IsRowCoord k n j i) :
    ∃ u, P u = u ∧ rowPlaneProj j P u = Pi.single i 1 := by
  obtain ⟨u, hu, hR⟩ := h.exists_row (Pi.single i 1)
  refine ⟨u - zeroRowProj j P u, by simp [hu, h.apply_zeroRowProj], ?_⟩
  rw [map_sub, rowPlaneProj_of_mem (h.apply_zeroRowProj u) (h.rowProj_zeroRowProj u)]
  simp [rowPlaneProj, hR, rowProj_single hi]

/-- **The projection moves smoothly** with that onto the plane. -/
theorem contDiffAt_rowPlaneProj : ContDiffAt ℝ ∞ (rowPlaneProj (k := k) (n := n) j) P := by
  obtain ⟨u, hu⟩ := h.isUnit_rowGram
  have hg : ContDiffAt ℝ ∞ (rowGram (k := k) (n := n) j) P :=
    ((contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)).add contDiff_const).contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun Q ↦ Ring.inverse (rowGram (k := k) (n := n) j Q)) P :=
    ContDiffAt.comp (g := Ring.inverse) P (hu ▸ contDiffAt_ringInverse ℝ u) hg
  exact contDiffAt_const.add (contDiffAt_id.sub (contDiffAt_id.clm_comp
    (contDiffAt_const.clm_comp (hi.clm_comp (contDiffAt_const.clm_comp contDiffAt_id)))))

variable {F G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hF : Injective F)
  (hPF : ∀ v, P (F v) = F v)

include hF hPF in
/-- A frame of the plane projects to a frame of the companion. -/
theorem injective_rowPlaneProj_comp : Injective ((rowPlaneProj j P).comp F) :=
  (injective_iff_map_eq_zero _).2 fun v hv ↦
    hF ((h.eq_zero_of_rowPlaneProj_eq_zero (hPF v) hv).trans (map_zero F).symm)

include hF hPF in
/-- **Maps with injective projections are frames of the companion.** -/
theorem exists_comp_eq (hG : Injective ((rowPlaneProj j P).comp G))
    (hP : ∀ u, P u = u → ∃ v, F v = u) (w : Fin (k + (n + 1)) → ℝ) :
    ∃ v, rowPlaneProj j P (G v) = rowPlaneProj j P w := by
  let e := (rowPlaneProj j P).comp F
  have hr : (((rowPlaneProj j P).comp G).toLinearMap).range = e.toLinearMap.range := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu, hu'⟩ := h.exists_rowPlaneProj_eq (G v)
      obtain ⟨v', rfl⟩ := hP u hu
      exact ⟨v', hu'⟩
    · rw [LinearMap.finrank_range_of_inj hG,
        LinearMap.finrank_range_of_inj (h.injective_rowPlaneProj_comp hF hPF)]
  obtain ⟨u, hu, hu'⟩ := h.exists_rowPlaneProj_eq w
  obtain ⟨v', rfl⟩ := hP u hu
  obtain ⟨v, hv⟩ : e v' ∈ ((rowPlaneProj j P).comp G).toLinearMap.range := hr ▸ ⟨v', rfl⟩
  exact ⟨v, hv.trans hu'⟩

/-- **Coordinates in a frame of the companion are injective on the plane.** -/
theorem eq_zero_of_leftInverse_eq_zero (hG : Injective ((rowPlaneProj j P).comp G))
    (hr : ∀ w, ∃ v, rowPlaneProj j P (G v) = rowPlaneProj j P w) {u : Fin (k + (n + 1)) → ℝ}
    (hu : P u = u) (h0 : leftInverse ((rowPlaneProj j P).comp G) u = 0) : u = 0 := by
  set e := (rowPlaneProj j P).comp G
  have hp : pairing e u = 0 := by
    have := pairing_sub_leftInverse hG u
    rwa [h0, map_zero, sub_zero] at this
  have horth : ∀ v, ∑ i, e v i * u i = 0 := fun v ↦ by
    have hv : ∀ i, e v i = ∑ a, v a * e (Pi.single a 1) i := fun i ↦ by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp
    have hd := congrArg (fun p ↦ ∑ a, v a * p a) hp
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, pairing, ContinuousLinearMap.coe_pi',
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum] at hd
    simp only [hv, Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa only [mul_assoc] using hd
  have hR : rowProj k n j u = 0 := funext fun i ↦ by
    rw [rowProj_apply]
    split_ifs with hi
    · obtain ⟨u', -, hu'⟩ := h.exists_axis hi
      obtain ⟨v, hv⟩ := hr u'
      have hsingle := horth v
      rw [show e v = Pi.single i 1 from hv.trans hu'] at hsingle
      simpa [Pi.single_apply] using hsingle
    · rfl
  obtain ⟨v, hv⟩ := hr u
  have hsq : ∑ i, u i * u i = 0 := by
    have := horth v
    rwa [show e v = u from hv.trans (rowPlaneProj_of_mem hu hR)] at this
  exact funext fun i ↦ mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 hsq i (Finset.mem_univ i))

end IsRowPlane

end TangleGeneral.Higher
