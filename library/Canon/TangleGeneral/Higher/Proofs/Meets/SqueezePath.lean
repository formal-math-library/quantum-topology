import Canon.TangleGeneral.Higher.Proofs.Meets.ImageMember
import Canon.TangleGeneral.Higher.Proofs.Meets.Squeeze

/-!
# The path from the identity to a squeezed map

The path first squeezes the identity, which is a diagonal map, and then follows the squeezes of the
straight path to the map.  Over parameters these paths are smooth, natural and invertible, and at
every stage the moved flat births are squeezed.

## Main definitions

* `TangleGeneral.Higher.segmentStage A t`: the map which is squeezed at a time.
* `TangleGeneral.Higher.squeezePath p A t`: the path from the identity to the squeezed map.
* `TangleGeneral.Higher.startValue F x`: values of functions of frames over parameters.

## Main results

* `TangleGeneral.Higher.contDiff_squeezePath`: the paths are smooth.
* `TangleGeneral.Higher.Member.IsFlatBirth.isSqueezedBirth_linearImage`: **moved flat births are
  squeezed** at every stage.
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Generation (smoothPart)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-! ### The paths over parameters -/

/-- The map which is squeezed at a time: the identity over the first half, then along the straight
path to the map. -/
def segmentStage (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (t : ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (1 - Real.smoothTransition (2 * t - 1)) • ContinuousLinearMap.id ℝ _ +
    Real.smoothTransition (2 * t - 1) • A

/-- **The path from the identity to the squeezed map**: to the squeezed identity, then along the
squeezes of the stages. -/
def squeezePath (p : Fin (n + 2)) (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (t : ℝ) : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (1 - Real.smoothTransition (2 * t)) • ContinuousLinearMap.id ℝ _ +
    Real.smoothTransition (2 * t) • squeezeLinear p (segmentStage A t)

/-- It begins at the identity. -/
theorem squeezePath_zero (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    squeezePath p A 0 = 1 := by
  simp [squeezePath, ContinuousLinearMap.one_def]

/-- It ends at the squeezed map. -/
theorem squeezePath_one (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    squeezePath p A 1 = squeezeLinear p A := by
  simp only [squeezePath, segmentStage, mul_one, Real.smoothTransition.one_of_one_le
    (show (1 : ℝ) ≤ 2 by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one,
    sub_self, zero_smul, zero_add, one_smul]

/-- The stages are maps to squeeze. -/
theorem IsRowPositive.segmentStage {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {δ : ℝ} (h : IsRowPositive p A δ) (t : ℝ) :
    IsRowPositive p (segmentStage A t)
      ((1 - Real.smoothTransition (2 * t - 1)) + Real.smoothTransition (2 * t - 1) * δ) := by
  have h₀ := Real.smoothTransition.nonneg (2 * t - 1)
  have h₁ := Real.smoothTransition.le_one (2 * t - 1)
  refine ⟨(convex_Ioi (0 : ℝ)) (mem_Ioi.2 one_pos) h.factor_pos (sub_nonneg.2 h₁) h₀
    (sub_add_cancel _ _) |>.trans_eq (by simp), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simp [Higher.segmentStage, h.apply_of_rows y hy, add_smul, smul_smul]
  · have hsq : 0 < slopeCoords p y ⬝ᵥ slopeCoords p y :=
      (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _).lt_of_ne
        fun e ↦ hy (dotProduct_self_eq_zero.1 e.symm)
    have e : slopeCoords p (Higher.segmentStage A t y) ⬝ᵥ slopeCoords p y =
        (1 - Real.smoothTransition (2 * t - 1)) * (slopeCoords p y ⬝ᵥ slopeCoords p y) +
          Real.smoothTransition (2 * t - 1) * (slopeCoords p (A y) ⬝ᵥ slopeCoords p y) := by
      simp [Higher.segmentStage, add_dotProduct, smul_dotProduct]
    rw [e]
    exact (convex_Ioi (0 : ℝ)) hsq (h.pairing_pos y hy) (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _)

/-- It is invertible. -/
theorem isUnit_squeezePath {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {δ : ℝ}
    (h : IsRowPositive p A δ) (t : ℝ) : IsUnit (squeezePath p A t) := by
  have hinj : Function.Injective (squeezePath p A t) :=
    injective_segment_squeezeLinear (h.segmentStage t)
      ⟨Real.smoothTransition.nonneg (2 * t), Real.smoothTransition.le_one (2 * t)⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective (f := (squeezePath p A t).toLinearMap).1 hinj⟩

/-- The coordinates with rows are at most as many as the times after the first ones. -/
theorem card_filter_isRow (p : Fin (n + 2)) :
    (Finset.univ.filter fun r : Fin (k + (n + 1)) ↦ IsRow p r).card ≤ n + 1 :=
  le_trans (Finset.card_le_card_of_injOn (t := Finset.range (n + 1))
    (fun r : Fin (k + (n + 1)) ↦ (r : ℕ) - k) (fun r hr ↦ by
      have h₁ := (Finset.mem_filter.1 hr).2.1
      have h₂ := r.isLt
      exact Finset.mem_coe.2 (Finset.mem_range.2 (show (r : ℕ) - k < n + 1 by omega)))
    fun r hr r' hr' e ↦ Fin.ext (by
      have h₁ := (Finset.mem_filter.1 hr).2.1
      have h₂ := (Finset.mem_filter.1 hr').2.1
      simp only at e
      omega)) (by simp)

/-- **A diagonal map with factors at most one, one on the axis and none larger off the rows than on
them, squeezes flat births.** -/
theorem Member.isSqueezedBirth_of_factors {l : ℕ} {M : Member k (n + 1) l}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} (hD : ∀ s, HasRowAxes p (D s))
    (hheight : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = flatHeight p μ (D s τ, s.1))
    (hc : ∀ s r, 0 < c s r ∧ c s r ≤ 1) (hlast : ∀ s, c s (Fin.last (k + n)) = 1)
    (hoff : ∀ s i r, IsRow p i → ¬ IsRow p r → c s r ≤ c s i)
    (hdir : ∀ (s : ExtSimplex l) τ r, M.dir s.1 τ r = c s r * D s τ r) :
    M.IsSqueezedBirth p μ D where
  hasRowAxes := hD
  height_eq := hheight
  onto s w := by
    choose e he using fun r : {r // IsRow (k := k) p r} ↦ hD s r.1 r.2
    refine ⟨∑ r : {r // IsRow (k := k) p r}, (w r.1 / c s r.1) • e r, fun i hi ↦ ?_⟩
    rw [hdir]
    simp only [map_sum, map_smul, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun b _ hb ↦ if_neg fun (e' : i = b.1) ↦ hb (Subtype.ext e'.symm)) (by simp)]
    simp [mul_div_cancel₀ _ (hc s i).1.ne']
  axis s τ := by rw [hdir, hlast, one_mul]
  offRows s τ hτ r hr := by rw [hdir, hτ r hr, mul_zero]
  small_rows s τ _ _ hs r hr hne := by
    rw [hdir, abs_mul, abs_of_pos (hc s r).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc s r).2).trans_lt (hs r hr hne)
  small_off s τ _ hrows hsum r hr := by
    set q := c s r
    have hq := hc s r
    have h₁ : (∑ i, if IsRow p i then (if i = Fin.last (k + n) then 0 else (q * D s τ i) ^ 2)
        else 0) ≤ 81 * ((n : ℝ) + 1) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_card_nsmul _ _ 81 fun i hi ↦ ?_).trans ?_
      · have hi' := (Finset.mem_filter.1 hi).2
        split_ifs
        · norm_num
        · have e := hrows i hi'
          rw [hdir, abs_mul, abs_of_pos (hc s i).1] at e
          have hle : |q * D s τ i| ≤ 9 := by
            rw [abs_mul, abs_of_pos hq.1]
            exact (mul_le_mul_of_nonneg_right (hoff s i r hi' hr) (abs_nonneg _)).trans e
          calc (q * D s τ i) ^ 2 = |q * D s τ i| ^ 2 := (sq_abs _).symm
            _ ≤ 9 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = 81 := by norm_num
      · rw [nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_isRow p) (by norm_num)
    have h₂ := Finset.single_le_sum
      (f := fun i ↦ if IsRow p i then 0 else 3 * ((n : ℝ) + 2) * D s τ i ^ 2)
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r)
    simp only [if_neg hr] at h₂
    have h₃ : 3 * ((n : ℝ) + 2) * (q * D s τ r) ^ 2 ≤ 64 + 81 * ((n : ℝ) + 1) := by
      have e : (∑ i, if IsRow p i then (if i = Fin.last (k + n) then 0 else (q * D s τ i) ^ 2)
          else 0) =
          q ^ 2 * ∑ i, if IsRow p i then (if i = Fin.last (k + n) then 0 else D s τ i ^ 2)
            else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [e] at h₁
      calc 3 * ((n : ℝ) + 2) * (q * D s τ r) ^ 2
          = q ^ 2 * (3 * ((n : ℝ) + 2) * D s τ r ^ 2) := by ring
        _ ≤ q ^ 2 * (64 + ∑ i, if IsRow p i then
              (if i = Fin.last (k + n) then 0 else D s τ i ^ 2) else 0) :=
            mul_le_mul_of_nonneg_left (h₂.trans hsum) (sq_nonneg q)
        _ ≤ _ := by
            nlinarith [mul_le_mul hq.2 hq.2 hq.1.le zero_le_one]
    rw [hdir]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [sq_abs]
    nlinarith

/-- The squeezed identity is diagonal. -/
theorem squeezeLinear_id_apply (y : Fin (k + (n + 1)) → ℝ) (r : Fin (k + (n + 1))) :
    squeezeLinear p (ContinuousLinearMap.id ℝ _) y r =
      squeezeScale p (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ)) r * y r := by
  simp [squeezeLinear_apply, axisShift, axisEntry]

/-- Unchanged coordinates are squeezed. -/
theorem isRowPositive_id :
    IsRowPositive p (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ)) 1 where
  factor_pos := one_pos
  apply_of_rows y _ := by simp
  pairing_pos y hy := (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _).lt_of_ne
    fun e ↦ hy (dotProduct_self_eq_zero.1 e.symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))} {L L' : SimplexCategoryᵒᵖ}

/-- The value of a function of the starting frames at the projected parameters of a family. -/
def startValue (F : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → E)
    (x : (smoothPart (startDirOn (k := k) V) : SSet.{0}).obj L) (y : Fin (L.unop.len + 1) → ℝ) :
    E :=
  F (startDir (smoothPoint x (toSimplex y)).1)

/-- Smooth functions have smooth values. -/
theorem contDiff_startValue (hV : IsOpen V)
    {F : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → E} (hF : ContDiffOn ℝ ∞ F V)
    (x : (smoothPart (startDirOn (k := k) V) : SSet.{0}).obj L) :
    ContDiff ℝ ∞ (startValue F x) := by
  obtain ⟨G, hG, hG'⟩ := x.2
  have hc : ContDiff ℝ ∞ fun y : Fin (L.unop.len + 1) → ℝ ↦ (toSimplex y).1 := by
    show ContDiff ℝ ∞ fun y : Fin (L.unop.len + 1) → ℝ ↦ y + Pi.single 0 (1 - ∑ i, y i)
    exact contDiff_id.add
      ((ContinuousLinearMap.single ℝ (fun _ : Fin (L.unop.len + 1) ↦ ℝ) 0).contDiff.comp
        (contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i)))
  have he : (fun y ↦ G (toSimplex y).1) = fun y ↦ startDir (smoothPoint x (toSimplex y)).1 :=
    funext fun y ↦ hG' (toSimplex y)
  exact contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.comp (g := F)
    (f := fun y ↦ startDir (smoothPoint x (toSimplex y)).1) y
    (hF.contDiffAt (hV.mem_nhds (smoothPoint x (toSimplex y)).2))
    (by rw [← he]; exact (hG.comp hc).contDiffAt)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The values are natural on the simplex. -/
theorem startValue_map (F : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → E) (φ : L ⟶ L')
    (x : (smoothPart (startDirOn (k := k) V) : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) :
    startValue F ((smoothPart (startDirOn (k := k) V) : SSet.{0}).map φ x) s.1 =
      startValue F x (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  simp only [startValue, toSimplex_val, smoothPoint_map]

/-- **The paths are smooth** in parameter and time. -/
theorem contDiff_squeezePath {l : ℕ}
    {A : (Fin (l + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hA : ContDiff ℝ ∞ A) (hpos : ∀ y, ∃ δ, IsRowPositive p (A y) δ) :
    ContDiff ℝ ∞ fun q : (Fin (l + 1) → ℝ) × ℝ ↦ squeezePath p (A q.1) q.2 := by
  have hσ : ContDiff ℝ ∞ fun q : (Fin (l + 1) → ℝ) × ℝ ↦ Real.smoothTransition (2 * q.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hσ' : ContDiff ℝ ∞ fun q : (Fin (l + 1) → ℝ) × ℝ ↦
      Real.smoothTransition (2 * q.2 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hB : ContDiff ℝ ∞ fun q : (Fin (l + 1) → ℝ) × ℝ ↦ segmentStage (A q.1) q.2 :=
    ((contDiff_const.sub hσ').smul contDiff_const).add (hσ'.smul (hA.comp contDiff_fst))
  refine ((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul ?_)
  exact contDiff_iff_contDiffAt.2 fun q ↦ ContDiffAt.comp (g := squeezeLinear p)
    (f := fun q : (Fin (l + 1) → ℝ) × ℝ ↦ segmentStage (A q.1) q.2) q
    (contDiffAt_squeezeLinear ((hpos q.1).choose_spec.segmentStage q.2)) hB.contDiffAt

/-- **The factors of the squeezed identity** are positive and at most one, one on the axis and
none larger off the rows than on them. -/
theorem squeezeScale_id_bounds (i r : Fin (k + (n + 1))) :
    (0 < squeezeScale p (ContinuousLinearMap.id ℝ _) r ∧
      squeezeScale p (ContinuousLinearMap.id ℝ _) r ≤ 1) ∧
    squeezeScale p (ContinuousLinearMap.id ℝ _) (Fin.last (k + n)) = 1 ∧
    (IsRow p i → ¬ IsRow p r → squeezeScale p (ContinuousLinearMap.id ℝ _) r ≤
      squeezeScale p (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ)) i) := by
  have hid := isRowPositive_id (k := k) (p := p)
  set A := ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ) with hA
  have hb := shiftBound_nonneg (A := A)
  have hx : axisEntry A = 1 := by simp [axisEntry, hA]
  have he1 : squeezeScale p A (Fin.last (k + n)) = 1 := by
    rw [squeezeScale, if_pos (isRow_last p), if_pos rfl, hx, inv_one]
  have hP : 1 ≤ preimageBound p A := by
    have hl := linearBound_nonneg (Ring.inverse (rowMap p A))
    have h8 : (8 : ℝ) ≤ preimageBound p A := by
      unfold preimageBound
      rw [hx]
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have hbP := le_mul_of_one_le_right hb hP
  have hoff : ∀ i r, IsRow p i → ¬ IsRow p r → squeezeScale p A r ≤ squeezeScale p A i :=
    fun i r hi hr ↦ by
      by_cases hl : i = Fin.last (k + n)
      · rw [hl, he1, squeezeScale, if_neg hr]
        exact inv_le_one_of_one_le₀ (by linarith)
      · rw [squeezeScale, squeezeScale, if_neg hr, if_pos hi, if_neg hl]
        exact inv_anti₀ (by positivity) (by linarith)
  refine ⟨⟨hid.squeezeScale_pos r, ?_⟩, he1, hoff i r⟩
  by_cases hr : IsRow p r
  · by_cases hl : r = Fin.last (k + n)
    · rw [hl, he1]
    · rw [squeezeScale, if_pos hr, if_neg hl]
      exact inv_le_one_of_one_le₀ (by linarith)
  · exact (hoff _ r (isRow_last p) hr).trans he1.le

/-- **A member moved by one map of the path is squeezed.** -/
theorem Member.isSqueezedBirth_of_squeezePath {l : ℕ} {M : Member k (n + 1) l}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {δ : ℝ}
    (hA : IsRowPositive p A δ) (t : ℝ) (hD : ∀ s, HasRowAxes p (D s))
    (hheight : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = flatHeight p μ (D s τ, s.1))
    (hdir : ∀ (s : ExtSimplex l) τ, M.dir s.1 τ = squeezePath p A t (D s τ)) :
    M.IsSqueezedBirth p μ D := by
  by_cases h : 1 ≤ 2 * t
  · exact Member.isSqueezedBirth_of_squeezeLinear (B := fun _ ↦ Higher.segmentStage A t) hD
      hheight (fun _ ↦ hA.segmentStage t) fun s τ ↦ by
        simp [hdir, squeezePath, Real.smoothTransition.one_of_one_le h]
  · set θ := Real.smoothTransition (2 * t) with hθ'
    have hθ : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    let e := squeezeScale p (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ))
    refine Member.isSqueezedBirth_of_factors (c := fun _ r ↦ (1 - θ) + θ * e r) hD hheight
      (fun _ r ↦ ?_) (fun _ ↦ by
        simp only [e, (squeezeScale_id_bounds (p := p) (Fin.last (k + n))
          (Fin.last (k + n) : Fin (k + (n + 1)))).2.1]
        ring)
      (fun _ i r hi hr ↦ by
        nlinarith [(squeezeScale_id_bounds i r).2.2 hi hr, hθ.1]) fun s τ r ↦ ?_
    · obtain ⟨⟨he₀, he₁⟩, -⟩ := squeezeScale_id_bounds (p := p) r r
      refine ⟨?_, by nlinarith [hθ.1]⟩
      rcases hθ.1.lt_or_eq with hθ0 | hθ0
      · nlinarith [mul_pos hθ0 he₀, hθ.2]
      · rw [← hθ0]
        norm_num
    · rw [hdir, squeezePath, Higher.segmentStage,
        Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith), ← hθ']
      simp [squeezeLinear_id_apply, e]
      ring

/-- **Moved flat births are squeezed** at every stage. -/
theorem Member.IsFlatBirth.isSqueezedBirth_linearImage {l : ℕ} {M : Member k (n + 1) l}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hM : M.IsFlatBirth p μ)
    {A : (Fin (l + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {P : (Fin (l + 1) → ℝ) × ℝ → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hP : ∀ q, P q = squeezePath p (A q.1) q.2) (hpos : ∀ y, ∃ δ, IsRowPositive p (A y) δ)
    {u : (Fin (l + 1) → ℝ) → ℝ} (hI : ∀ y, u y ∈ Icc (0 : ℝ) 1) (hPc : ContDiff ℝ ∞ P)
    (hu : ∀ w, IsUnit (P w)) (h₀ : ∀ y, P (y, 0) = 1) (hc : ContDiff ℝ ∞ u) :
    (M.linearImage P hI hPc hu h₀ hc).IsSqueezedBirth p μ fun s ↦ M.dir s.1 := by
  -- each parameter has a member moved by one map of the path with the same plane there
  have key : ∀ s₀ : ExtSimplex l, ∃ M' : Member k (n + 1) l,
      M'.IsSqueezedBirth p μ (fun s ↦ M.dir s.1) ∧
        M'.dir s₀.1 = (M.linearImage P hI hPc hu h₀ hc).dir s₀.1 := fun s₀ ↦ by
    obtain ⟨δ, hδ⟩ := hpos s₀.1
    have hQ := contDiff_squeezePath (A := fun _ : Fin (l + 1) → ℝ ↦ A s₀.1) (p := p)
      contDiff_const fun _ ↦ ⟨δ, hδ⟩
    refine ⟨M.linearImage (fun q ↦ squeezePath p (A s₀.1) q.2) (u := fun _ ↦ u s₀.1)
      (fun _ ↦ hI s₀.1) hQ
      (fun _ ↦ isUnit_squeezePath hδ _) (fun _ ↦ squeezePath_zero _) contDiff_const, ?_, ?_⟩
    · refine Member.isSqueezedBirth_of_squeezePath hδ (u s₀.1) hM.hasRowAxes
        (fun τ s ↦ ?_) fun s τ ↦ ?_
      · simp only [Member.linearImage]
        exact hM.height_eq τ s
      · simp only [Member.linearImage, ContinuousLinearMap.comp_apply]
    · simp only [Member.linearImage, hP]
  refine ⟨hM.hasRowAxes, hM.height_eq, fun s w ↦ ?_, fun s τ ↦ ?_, fun s τ ↦ ?_, fun s τ ↦ ?_,
    fun s τ ↦ ?_⟩
  all_goals obtain ⟨M', h', e'⟩ := key s
  all_goals rw [← e']
  exacts [h'.onto s w, h'.axis s τ, h'.offRows s τ, h'.small_rows s τ, h'.small_off s τ]

end TangleGeneral.Higher
