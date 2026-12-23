import Canon.Lemmas.CobordismGeneral.Values.IndependentPaths
import Canon.TangleGeneral.Higher.Proofs.Pairs.Shear

/-!
# Components of the planes onto the rows

Shearing and a change of basis of positive determinant bring an injective frame onto the rows to
one which reads the rows as its coordinates and has an independent tuple in the other
directions.  When there are at least two more directions than the plane has, these tuples form
one component, so the frames do too.  With one more direction the frames are the invertible maps,
in two components by the sign of the determinant.

## Main definitions

* `TangleGeneral.Higher.rowStarts p`: the injective frames onto the rows.
* `TangleGeneral.Higher.tupleFrame p B`: the frame of the rows and a tuple in the other
  directions.

## Main results

* `TangleGeneral.Higher.joinedIn_rowStarts`: **one component** when `2 ≤ k`.
* `TangleGeneral.Higher.joinedIn_rowStarts_or`: **two components** when `k = 1`.
-/

open Function Module CobordismGeneral.Values
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {D D₀ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

variable (k) in
/-- The injective frames onto the rows. -/
def rowStarts (p : Fin (n + 2)) :
    Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
  {D | Injective D ∧ IsOntoRows p D}

/-- Changes of basis keep the injective frames onto the rows. -/
theorem comp_mem_rowStarts (hD : D ∈ rowStarts k p)
    {A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} (hA : Injective A) :
    D.comp A ∈ rowStarts k p :=
  ⟨hD.1.comp hA, (isOntoRows_comp_iff hA).2 hD.2⟩

/-- **A change of basis of positive determinant stays in the component.** -/
theorem joinedIn_comp_of_det_pos (hD : D ∈ rowStarts k p)
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hM : 0 < M.det) :
    JoinedIn (rowStarts k p) D (D.comp (Matrix.toLin' M).toContinuousLinearMap) := by
  let f : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ →
      (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    fun A ↦ D.comp (Matrix.toLin' A).toContinuousLinearMap
  let ℓ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ →ₗ[ℝ]
      ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
  have hf : Continuous f :=
    continuous_const.clm_comp (LinearMap.continuous_of_finiteDimensional ℓ)
  have h := (Matrix.joinedIn_detPos_one (show M ∈ Matrix.DetPos (Fin (n + 2)) from hM)).map hf
  have h1 : f 1 = D := by ext v; simp [f]
  rw [h1] at h
  refine (h.mono ?_).symm
  rintro _ ⟨A, hA, rfl⟩
  refine comp_mem_rowStarts hD ?_
  exact (Matrix.mulVec_injective_iff_isUnit.2
    ((A.isUnit_iff_isUnit_det).2 (isUnit_iff_ne_zero.2 (ne_of_gt hA))) :)

/-- The sheared frame is in the component, and contains the axes of the rows. -/
theorem joinedIn_add_shearOf (hD : D ∈ rowStarts k p) :
    JoinedIn (rowStarts k p) D (D + shearOf p D) := by
  refine JoinedIn.ofLine (f := fun u : ℝ ↦ D + u • shearOf p D)
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (by simp) (by simp) ?_
  rintro _ ⟨u, -, rfl⟩
  refine ⟨injective_add_smul_shearOf hD.1 u, fun w ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := hD.2 w
  exact ⟨τ, fun a ha ↦ by rw [readRows_add_smul_shearOf]; exact hτ a ha⟩

/-- The row of a coordinate which has one reads it. -/
theorem isRow_coordRow {a : Fin (n + 2)} (ha : HasRow p a) :
    IsRow p (coordRow (k := k) p a ha.1) ∧ rowCoord p (coordRow (k := k) p a ha.1) = a := by
  have := Fin.le_def.1 ha.1
  have := ha.2
  exact ⟨⟨by simp; omega, by simp; omega⟩, Fin.ext (by simp; omega)⟩

variable (p) in
/-- **The frame of the rows and a tuple in the other directions.** -/
def tupleFrame (B : {a // ¬ HasRow p a} → {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ if hr : IsRow p r then ContinuousLinearMap.proj (rowCoord p r)
    else ∑ a : {a // ¬ HasRow p a}, B a ⟨r, hr⟩ • ContinuousLinearMap.proj a.1

/-- It reads the rows. -/
theorem tupleFrame_of_isRow
    (B : {a // ¬ HasRow p a} → {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ) (v : Fin (n + 2) → ℝ)
    {r : Fin (k + (n + 1))} (hr : IsRow p r) :
    tupleFrame p B v r = v (rowCoord p r) := by
  simp [tupleFrame, dif_pos hr]

/-- It combines the tuple in the other directions. -/
theorem tupleFrame_of_not_isRow
    (B : {a // ¬ HasRow p a} → {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ) (v : Fin (n + 2) → ℝ)
    {r : Fin (k + (n + 1))} (hr : ¬ IsRow p r) :
    tupleFrame p B v r = ∑ a, B a ⟨r, hr⟩ * v a.1 := by
  simp [tupleFrame, dif_neg hr]

/-- It depends continuously on the tuple. -/
theorem continuous_tupleFrame :
    Continuous (tupleFrame (k := k) p) :=
  continuous_clm_apply.2 fun v ↦ continuous_pi fun r ↦ by
    by_cases hr : IsRow p r
    · simp only [tupleFrame_of_isRow _ v hr]
      exact continuous_const
    · simp only [tupleFrame_of_not_isRow _ v hr]
      exact continuous_finsetSum _ fun a _ ↦
        Continuous.mul (f := fun B : {a // ¬ HasRow p a} →
            {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ ↦ B a ⟨r, hr⟩)
          ((continuous_apply (⟨r, hr⟩ : {r : Fin (k + (n + 1)) // ¬ IsRow p r})).comp
            (continuous_apply a)) continuous_const

/-- With an independent tuple it is injective and onto the rows. -/
theorem tupleFrame_mem_rowStarts
    {B : {a // ¬ HasRow p a} → {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ}
    (hB : LinearIndependent ℝ B) : tupleFrame p B ∈ rowStarts k p := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun a ↦ ?_, fun w ↦ ⟨w, fun a ha ↦ ?_⟩⟩
  · by_cases ha : HasRow p a
    · obtain ⟨hr, e⟩ := isRow_coordRow (k := k) ha
      have := congrFun hv (coordRow (k := k) p a ha.1)
      rwa [tupleFrame_of_isRow _ _ hr, e] at this
    · have h := Fintype.linearIndependent_iff.1 hB (fun a ↦ v a.1) (funext fun r ↦ by
        have := congrFun hv r.1
        rw [tupleFrame_of_not_isRow _ _ r.2] at this
        simpa [Finset.sum_apply, mul_comm] using this)
      exact h ⟨a, ha⟩
  · obtain ⟨hr, e⟩ := isRow_coordRow (k := k) ha
    have := Fin.le_def.1 ha.1
    have := ha.2
    rw [readRows_apply ha _ (coordRow (k := k) p a ha.1) (by simp; omega),
      tupleFrame_of_isRow _ _ hr, e]

/-- A frame which reads the rows, with row axes in no other direction, is of this form with an
independent tuple. -/
theorem exists_eq_tupleFrame (hD : Injective D)
    (hrow : ∀ τ r, IsRow p r → D τ r = τ (rowCoord p r))
    (hzero : ∀ a, HasRow p a → ∀ r, ¬ IsRow p r → D (Pi.single a 1) r = 0) :
    ∃ B, LinearIndependent ℝ B ∧ tupleFrame p B = D := by
  refine ⟨fun a r ↦ D (Pi.single a.1 1) r.1, ?_, ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg a ↦ ?_
    let v : Fin (n + 2) → ℝ := ∑ a : {a // ¬ HasRow p a}, Pi.single a.1 (g a)
    have hv : ∀ a : {a // ¬ HasRow p a}, v a.1 = g a := fun a ↦ by
      simp only [v, Finset.sum_apply]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Pi.single_eq_of_ne
        (fun e ↦ hb (Subtype.ext e.symm)) _) (by simp), Pi.single_eq_same]
    have h0 : D v = 0 := funext fun r ↦ by
      by_cases hr : IsRow p r
      · have hc : HasRow p (rowCoord p r) :=
          ⟨Fin.le_def.2 (by simp; omega), by simp; have := hr.1; omega⟩
        rw [hrow v r hr]
        simp only [v, Finset.sum_apply, Pi.zero_apply]
        exact Finset.sum_eq_zero fun b _ ↦
          Pi.single_eq_of_ne (fun e : rowCoord p r = b.1 ↦ b.2 (e ▸ hc)) _
      · have h := congrFun hg ⟨r, hr⟩
        have e : ∀ a : {a // ¬ HasRow p a}, Pi.single a.1 (g a) = g a • Pi.single a.1 (1 : ℝ) :=
          fun a ↦ by rw [← Pi.single_smul', smul_eq_mul, mul_one]
        simpa [v, e, Finset.sum_apply] using h
    simpa [← hv a] using congrFun (hD (h0.trans (map_zero D).symm)) a.1
  · by_cases hr : IsRow p r
    · rw [tupleFrame_of_isRow _ _ hr, hrow v r hr]
    · rw [tupleFrame_of_not_isRow _ _ hr]
      conv_rhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_of_ne (p := fun a ↦ ¬ HasRow p a) fun a _ hne ha ↦
          hne (by rw [hzero a ha r hr, mul_zero]),
        Finset.sum_subtype (Finset.univ.filter fun a ↦ ¬ HasRow p a) (p := fun a ↦ ¬ HasRow p a)
          (by simp)]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Every frame onto the rows is joined to one of this form. -/
theorem exists_joinedIn_tupleFrame (hD : D ∈ rowStarts k p) :
    ∃ B, LinearIndependent ℝ B ∧ JoinedIn (rowStarts k p) D (tupleFrame p B) := by
  classical
  have h₁ := joinedIn_add_shearOf hD
  have hE : D + shearOf p D ∈ rowStarts k p := h₁.target_mem
  obtain ⟨A, hrow, hsum⟩ := exists_basis_of_hasRowAxes hE.1 (hasRowAxes_add_shearOf hD.2)
  obtain ⟨a₀, ha₀⟩ : ∃ a, ¬ HasRow p a := by
    by_cases hp : p = Fin.last (n + 1)
    · exact ⟨0, fun h ↦ by have := h.2; simp [hp] at this⟩
    · exact ⟨Fin.last (n + 1), fun h ↦ hp (le_antisymm (Fin.le_last p) h.1)⟩
  set M₀ := LinearMap.toMatrix' (A : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) with hM₀
  let ε : ℝ := if 0 < M₀.det then 1 else -1
  have hε : ε * ε = 1 := by simp only [ε]; split_ifs <;> norm_num
  let d : Fin (n + 2) → ℝ := update 1 a₀ ε
  let M := M₀ * Matrix.diagonal d
  have hM : 0 < M.det := by
    have hne : M₀.det ≠ 0 := by
      rw [hM₀, LinearMap.det_toMatrix']
      exact A.toLinearEquiv.isUnit_det'.ne_zero
    simp only [M, d, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ a₀), Pi.one_apply, Finset.prod_const_one, mul_one]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [ε, not_lt.2 h.le, h]
    · simp [ε, h]
  let E : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    (D + shearOf p D).comp (Matrix.toLin' M).toContinuousLinearMap
  have hEA : ∀ τ, E τ = (D + shearOf p D) (A (d * τ)) := fun τ ↦ by
    simp [E, M, M₀, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_apply,
      show (Matrix.diagonal d).mulVec τ = d * τ from
        funext fun i ↦ by simp [Matrix.mulVec_diagonal]]
  have hd : ∀ a, HasRow p a → d a = 1 := fun a ha ↦
    update_of_ne (fun e : a = a₀ ↦ ha₀ (e ▸ ha)) _ _
  have hEr : ∀ τ r, IsRow p r → E τ r = τ (rowCoord p r) := fun τ r hr ↦ by
    have hc : HasRow p (rowCoord p r) :=
      ⟨Fin.le_def.2 (by simp; omega), by simp; have := hr.1; omega⟩
    rw [hEA, hrow _ r hr, Pi.mul_apply, hd _ hc, one_mul]
  have hEz : ∀ a, HasRow p a → ∀ r, ¬ IsRow p r → E (Pi.single a 1) r = 0 := by
    intro a ha r hr
    have e : d * Pi.single a 1 = Pi.single a 1 := funext fun i ↦ by
      by_cases hi : i = a
      · simp [hi, hd a ha]
      · simp [hi]
    have h := hsum (Pi.single a 1)
    rw [Finset.sum_eq_zero (f := fun i ↦ if HasRow p i then 0 else
      (Pi.single a 1 : Fin (n + 2) → ℝ) i ^ 2) fun i _ ↦ by
        split_ifs with hi
        · rfl
        · simp [show i ≠ a from fun e ↦ hi (e ▸ ha)]] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).1 h r (Finset.mem_univ r)
    · rw [if_neg hr, mul_eq_zero] at this
      rw [hEA, e]
      exact sq_eq_zero_iff.1 (this.resolve_left (by positivity))
    · split_ifs <;> positivity
  have hE' := joinedIn_comp_of_det_pos hE hM
  obtain ⟨B, hB, e⟩ := exists_eq_tupleFrame hE'.target_mem.1 hEr hEz
  exact ⟨B, hB, h₁.trans (e.symm ▸ hE')⟩

/-- The directions without rows are more than the coordinates without rows, in codimension at
least two. -/
theorem card_not_hasRow_lt (hk : 2 ≤ k) :
    Fintype.card {a // ¬ HasRow p a} <
      Fintype.card {r : Fin (k + (n + 1)) // ¬ IsRow p r} := by
  have h := sum_isRow (k := k) (p := p) fun _ ↦ (1 : ℝ)
  simp only [Finset.sum_boole, Nat.cast_inj] at h
  have h' : Fintype.card {r : Fin (k + (n + 1)) // IsRow p r} =
      Fintype.card {a // HasRow p a} := by simpa [Fintype.card_subtype] using h
  have h₁ := Fintype.card_subtype_le fun r : Fin (k + (n + 1)) ↦ IsRow p r
  have h₂ := Fintype.card_subtype_le (HasRow p)
  rw [Fintype.card_fin] at h₁ h₂
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **The injective frames onto the rows form one component** in codimension at least two. -/
theorem joinedIn_rowStarts (hk : 2 ≤ k) (hD : D ∈ rowStarts k p) (hD₀ : D₀ ∈ rowStarts k p) :
    JoinedIn (rowStarts k p) D D₀ := by
  classical
  obtain ⟨B, hB, hj⟩ := exists_joinedIn_tupleFrame hD
  obtain ⟨B', hB', hj'⟩ := exists_joinedIn_tupleFrame hD₀
  refine hj.trans (JoinedIn.trans ?_ hj'.symm)
  let ea := Fintype.equivFin {a // ¬ HasRow p a}
  let er := Fintype.equivFin {r : Fin (k + (n + 1)) // ¬ IsRow p r}
  have hlt := card_not_hasRow_lt (p := p) hk
  let e := LinearEquiv.funCongrLeft ℝ ℝ er
  have hto : ∀ C : {a // ¬ HasRow p a} → {r : Fin (k + (n + 1)) // ¬ IsRow p r} → ℝ,
      LinearIndependent ℝ C → (fun i ↦ e.symm (C (ea.symm i))) ∈
        independentTuples (Fintype.card {a // ¬ HasRow p a})
          (Fintype.card {r : Fin (k + (n + 1)) // ¬ IsRow p r}) :=
    fun C hC ↦ ((hC.comp _ ea.symm.injective).map' e.symm.toLinearMap (LinearEquiv.ker _) :)
  have hj₀ := (joinedIn_coordinateTuple hlt (hto B hB)).trans
    (joinedIn_coordinateTuple hlt (hto B' hB')).symm
  let g : (Fin (Fintype.card {a // ¬ HasRow p a}) →
      Fin (Fintype.card {r : Fin (k + (n + 1)) // ¬ IsRow p r}) → ℝ) →
      (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    fun C ↦ tupleFrame p fun a r ↦ C (ea a) (er r)
  have hg : Continuous g := continuous_tupleFrame.comp <| continuous_pi fun a ↦
    continuous_pi fun r ↦ (continuous_apply (er r)).comp (continuous_apply (ea a))
  have hback : ∀ C, g (fun i ↦ e.symm (C (ea.symm i))) = tupleFrame p C := fun C ↦
    congrArg (tupleFrame p) (funext fun a ↦ funext fun r ↦ by simp [e, LinearEquiv.funCongrLeft])
  have h := hj₀.map hg
  rw [hback B, hback B'] at h
  refine h.mono ?_
  rintro _ ⟨C, hC, rfl⟩
  refine tupleFrame_mem_rowStarts ?_
  exact (((show LinearIndependent ℝ C from hC).comp _ ea.injective).map' e.toLinearMap
    (LinearEquiv.ker _) :)

/-- **In codimension one there are at most two components**: a frame is joined to a given one or
to it after a change of basis of negative determinant. -/
theorem joinedIn_rowStarts_or (hk : k = 1) (hD : D ∈ rowStarts k p) (hD₀ : D₀ ∈ rowStarts k p)
    {R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hR : R.det < 0) :
    JoinedIn (rowStarts k p) D D₀ ∨
      JoinedIn (rowStarts k p) D (D₀.comp (Matrix.toLin' R).toContinuousLinearMap) := by
  have hbij : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [hk]; omega)).1 hD.1
  let eD := (LinearEquiv.ofBijective D.toLinearMap ⟨hD.1, hbij⟩)
  let C := LinearMap.toMatrix' (eD.symm.toLinearMap.comp D₀.toLinearMap)
  have hC : D.comp (Matrix.toLin' C).toContinuousLinearMap = D₀ := by
    ext v : 1
    show D (Matrix.toLin' C v) = D₀ v
    rw [Matrix.toLin'_toMatrix']
    exact eD.apply_symm_apply (D₀ v)
  have hne : C.det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2
      ⟨eD.symm.injective.comp hD₀.1, LinearMap.injective_iff_surjective.1
        (eD.symm.injective.comp hD₀.1)⟩)).ne_zero
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have := joinedIn_comp_of_det_pos hD (M := C * R)
      (by rw [Matrix.det_mul]; exact mul_pos_of_neg_of_neg h hR)
    convert this using 1
    ext v : 1
    rw [← hC]
    simp [Matrix.toLin'_mul]
  · exact .inl (hC ▸ joinedIn_comp_of_det_pos hD h)

end TangleGeneral.Higher

end
