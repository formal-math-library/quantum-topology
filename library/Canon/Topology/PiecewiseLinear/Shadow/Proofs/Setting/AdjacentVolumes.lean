/-
Signed volumes of adjacent simplices of a finer complex.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.SignedVolume

/-!
# The orientation induced on a finer complex

Let two top simplices of a complex `T` lie in simplices of the oriented complex `K`.  If they have
a common facet and are listed with it in the same way, their signed volumes have opposite signs:
so the signed volume orients a complex finer than `K`.

## Main results

* `HandleCalculus.hasSignedVolume_comp_perm`: reordering the points.
* `HandleCalculus.opposite_sides`, `HandleCalculus.signedVolume_mul_neg`: adjacent simplices.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Matrix

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {n : ℕ}

/-- Reordering points multiplies their signed volume by the sign of the permutation. -/
theorem hasSignedVolume_comp_perm {K : SimplicialComplex ℝ E} {ω : K.Orientation n}
    {p : Fin (n + 1) → E} {c : ℝ} (h : ω.HasSignedVolume p c)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ω.HasSignedVolume (p ∘ σ) ((Equiv.Perm.sign σ : ℤ) * c) := by
  obtain ⟨u, M, hu, h0, h1, hp, rfl⟩ := h
  exact ⟨u, M.submatrix σ id, hu, fun i j ↦ h0 (σ i) j, fun i ↦ h1 (σ i), fun i ↦ hp (σ i), by
    rw [det_permute]; ring⟩

/-- A matrix with nothing below the first entry of the first column. -/
theorem det_cons_zero (v : Fin (n + 1) → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (Fin.cons v fun i ↦ Fin.cons 0 (P i) :
      Fin (n + 1) → Fin (n + 1) → ℝ)).det = v 0 * P.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [of_apply, Fin.cons_succ, Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.val_zero, pow_zero, one_mul]
  congr 2

variable {K T : SimplicialComplex ℝ E} {ω : K.Orientation (n + 1)}
  {a b : E} {h : Fin (n + 1) → E}

/-- Of two adjacent simplices `a, h` and `b, h` of a complex the point `b` is not on the side of
`a`: in barycentric coordinates on `a, h` its weight at `a` is not positive. -/
theorem opposite_sides (hfa : T.IsOrderedFace (Fin.cons a h : Fin (n + 2) → E))
    (hfb : T.IsOrderedFace (Fin.cons b h : Fin (n + 2) → E)) (hab : a ≠ b)
    {α : Fin (n + 2) → ℝ} (hα1 : α 0 + ∑ k : Fin (n + 1), α k.succ = 1)
    (hαb : b = α 0 • a + ∑ k : Fin (n + 1), α k.succ • h k) : α 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hia := affineIndependent_of_isOrderedFace' hfa
  set B := ∑ k : Fin (n + 1), |α k.succ| with hB
  set m : ℝ := (n : ℝ) + 1 with hm
  set t : ℝ := (1 + m * B)⁻¹ with ht
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm0 : 0 < m := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hnn : ∀ k : Fin (n + 1), 0 ≤ t * α k.succ + (1 - t) / m := fun k ↦ by
    have hk : -α k.succ ≤ B := (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ |α k.succ|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k))
    rw [show t * α k.succ + (1 - t) / m = (t * (m * α k.succ) + (1 - t)) / m by field_simp]
    refine div_nonneg ?_ hm0.le
    have : t * (1 + m * B) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg ht0.le hm0.le)]
  set x : E := t • b + ∑ k : Fin (n + 1), ((1 - t) / m) • h k with hx
  have hxa : x = (t * α 0) • a + ∑ k : Fin (n + 1), (t * α k.succ + (1 - t) / m) • h k := by
    rw [hx, hαb]
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    abel
  have hsum : ∑ _k : Fin (n + 1), (1 - t) / m = 1 - t := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm]
    push_cast
    field_simp
  have hmem : ∀ (c : E) (w : Fin (n + 2) → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i • (Fin.cons c h : Fin (n + 2) → E) i = x → x ∈ convexHull ℝ
        ((Finset.univ.image (Fin.cons c h : Fin (n + 2) → E) : Finset E) : Set E) :=
    fun c w h0 h1 he ↦ he ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ h0 i) h1
      fun i _ ↦ subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hxA := hmem a (Fin.cons (t * α 0) fun k ↦ t * α k.succ + (1 - t) / m)
    (Fin.cases (by simpa using (mul_pos ht0 hpos).le) (by simpa using hnn))
    (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum]
      rw [← add_assoc, ← mul_add, hα1]; ring)
    (by rw [Fin.sum_univ_succ, hxa]; simp)
  have hxB := hmem b (Fin.cons t fun _ ↦ (1 - t) / m)
    (Fin.cases (by simpa using ht0.le) fun k ↦ by
      simpa using div_nonneg (sub_nonneg.2 ht1) hm0.le)
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hsum]; ring)
    (by rw [Fin.sum_univ_succ, hx]; simp)
  have hxh := T.inter_subset_convexHull hfa.2 hfb.2 ⟨hxA, hxB⟩
  have himg : Finset.univ.image (Fin.cons a h : Fin (n + 2) → E) ∩
      Finset.univ.image (Fin.cons b h : Fin (n + 2) → E) = Finset.univ.image h := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨⟨k.succ, by simpa using hk⟩, ⟨k.succ, by simpa using hk⟩⟩⟩
    rintro ⟨⟨i, hi⟩, j, hj⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp only [Fin.cons_zero] at hi hj; exact absurd (hi.trans hj.symm) hab
      | succ l => exact ⟨l, by simpa using hj⟩
    | succ l => exact ⟨l, by simpa using hi⟩
  rw [← Finset.coe_inter, himg] at hxh
  obtain ⟨w, -, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxh
  have hhinj : Function.Injective h := fun i j e ↦
    Fin.succ_injective _ (hfa.1 (by simpa using e))
  rw [Finset.sum_image hhinj.injOn] at hw1 hwx
  have := congrFun (weights_eq hia (w := Fin.cons (t * α 0) fun k ↦ t * α k.succ + (1 - t) / m)
    (v := Fin.cons 0 fun k ↦ w (h k))
    (by
      rw [Fin.sum_cons, Fin.sum_cons]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hw1]
      rw [← add_assoc, ← mul_add, hα1]; ring)
    (by rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1)]; simp [← hxa, hwx])) 0
  simp only [Fin.cons_zero] at this
  exact (mul_pos ht0 hpos).ne' this

/-- Adjacent simplices of `T` in one simplex of `K` lie on opposite sides of their facet. -/
private theorem mul_det_neg_same {u : Fin (n + 2) → E} (hu : AffineIndependent ℝ u)
    {M N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hM1 : ∀ i, ∑ j, M i j = 1)
    (hN1 : ∀ i, ∑ j, N i j = 1)
    (ha : ∀ i, (Fin.cons a h : Fin (n + 2) → E) i = ∑ j, M i j • u j)
    (hb : ∀ i, (Fin.cons b h : Fin (n + 2) → E) i = ∑ j, N i j • u j) (hab : a ≠ b)
    (hfa : T.IsOrderedFace (Fin.cons a h : Fin (n + 2) → E))
    (hfb : T.IsOrderedFace (Fin.cons b h : Fin (n + 2) → E)) :
    M.det * N.det < 0 := by
  have hia := affineIndependent_of_isOrderedFace' hfa
  have hM := det_ne_zero hM1 ha hia
  have hN := det_ne_zero hN1 hb (affineIndependent_of_isOrderedFace' hfb)
  obtain ⟨α, hα⟩ : ∃ α : Fin (n + 2) → ℝ, α ᵥ* M = N 0 :=
    ⟨N 0 ᵥ* M⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), vecMul_one]⟩
  have hrows : N = M.updateRow 0 (∑ k, α k • M k) := by
    have htail : ∀ k : Fin (n + 1), N k.succ = M k.succ := fun k ↦
      weights_eq hu (by rw [hN1, hM1]) (by
        have := hb k.succ
        rw [Fin.cons_succ] at this
        rw [← this, ← ha k.succ, Fin.cons_succ])
    refine funext fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i
    · rw [updateRow_self]
      refine funext fun j ↦ ?_
      rw [← hα]
      simp [vecMul, dotProduct, Finset.sum_apply]
    · rw [updateRow_ne (Fin.succ_ne_zero k), htail]
  have hdet : N.det = α 0 * M.det := by rw [hrows, det_updateRow_sum]; rfl
  suffices hle : α 0 ≤ 0 by
    have h0 : α 0 ≠ 0 := fun e ↦ hN (by rw [hdet, e, zero_mul])
    rw [hdet]
    nlinarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne hle h0) (mul_self_pos.2 hM)]
  have hαb : b = α 0 • a + ∑ k : Fin (n + 1), α k.succ • h k := by
    have := hb 0
    rw [Fin.cons_zero, ← hα] at this
    rw [this]
    simp only [vecMul, dotProduct, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← ha]
    rw [Fin.sum_univ_succ]
    simp
  have hα1 : α 0 + ∑ k : Fin (n + 1), α k.succ = 1 := by
    rw [← Fin.sum_univ_succ, ← hN1 0, ← hα]
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hM1]
  exact opposite_sides hfa hfb hab hα1 hαb

/-- **Adjacent simplices have signed volumes of opposite signs.** -/
theorem signedVolume_mul_neg
    (hfa : T.IsOrderedFace (Fin.cons a h : Fin (n + 2) → E))
    (hfb : T.IsOrderedFace (Fin.cons b h : Fin (n + 2) → E)) (hab : a ≠ b) {c d : ℝ}
    (hc : ω.HasSignedVolume (Fin.cons a h : Fin (n + 2) → E) c)
    (hd : ω.HasSignedVolume (Fin.cons b h : Fin (n + 2) → E) d) : c * d < 0 := by
  have hc0 := (hc).ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hfa)
  have hd0 := (hd).ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hfb)
  obtain ⟨u, M, hu, hM0, hM1, ha, rfl⟩ := hc
  obtain ⟨v, N, hv, hN0, hN1, hb, rfl⟩ := hd
  by_cases hi : Finset.univ.image u = Finset.univ.image v
  · obtain ⟨N', g0, g1, hb'⟩ := exists_coords u (p := (Fin.cons b h : Fin (n + 2) → E))
      fun i ↦ by
      rw [hi, hb i]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hN0 i k) (hN1 i)
        fun k _ ↦ subset_convexHull ℝ _ (by simp)
    have hd' : ω.HasSignedVolume (Fin.cons b h : Fin (n + 2) → E) (ω.toFun u * N'.det) :=
      ⟨u, N', hu, g0, g1, hb', rfl⟩
    rw [Orientation.HasSignedVolume.unique ⟨v, N, hv, hN0, hN1, hb, rfl⟩ hd']
    have hneg := mul_det_neg_same (affineIndependent_of_isOrderedFace' hu) hM1 g1 ha hb' hab hfa hfb
    rcases ω.toFun_eq_one_or u hu with e | e <;> simp only [e, Int.cast_one, Int.cast_neg] <;>
      linarith
  · -- the common facet of the two simplices of `K`
    set k₀ := Finset.univ.image u ∩ Finset.univ.image v
    have hhull : ∀ i, h i ∈ convexHull ℝ (k₀ : Set E) := fun i ↦ by
      rw [Finset.coe_inter]
      refine K.inter_subset_convexHull hu.2 hv.2 ⟨?_, ?_⟩
      · rw [← Fin.cons_succ (α := fun _ : Fin (n + 2) ↦ E) a h i, ha i.succ]
        exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hM0 _ k) (hM1 _)
          fun k _ ↦ subset_convexHull ℝ _ (by simp)
      · rw [← Fin.cons_succ (α := fun _ : Fin (n + 2) ↦ E) b h i, hb i.succ]
        exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hN0 _ k) (hN1 _)
          fun k _ ↦ subset_convexHull ℝ _ (by simp)
    have hhinj : Function.Injective h := fun i j e ↦
      Fin.succ_injective _ (hfa.1 (by simpa using e))
    have hTh : Finset.univ.image h ∈ T.faces := T.down_closed hfa.2 (fun z hz ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, by simp⟩)
      (Finset.univ_nonempty.image h)
    have hge : n + 1 ≤ k₀.card := by
      have := (T.indep hTh).card_le_card_of_subset_affineSpan (t := k₀) fun z hz ↦ by
        simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hz
        obtain ⟨i, rfl⟩ := hz
        exact convexHull_subset_affineSpan _ (hhull i)
      simpa [Finset.card_image_of_injective _ hhinj] using this
    have hle : k₀.card < n + 2 := by
      by_contra hk
      push Not at hk
      have hcu : (Finset.univ.image u).card = n + 2 := by
        simp [Finset.card_image_of_injective _ hu.1]
      have hcv : (Finset.univ.image v).card = n + 2 := by
        simp [Finset.card_image_of_injective _ hv.1]
      exact hi ((Finset.eq_of_subset_of_card_le (s := k₀) Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le (s := k₀) Finset.inter_subset_right (by omega)))
    let e := k₀.equivFinOfCardEq (show k₀.card = n + 1 by omega)
    let k : Fin (n + 1) → E := fun i ↦ (e.symm i : E)
    have hk : Function.Injective k := Subtype.val_injective.comp e.symm.injective
    have hkimg : Finset.univ.image k = k₀ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i _ ↦ (e.symm i).2)
      (by rw [Finset.card_image_of_injective _ hk, Finset.card_fin]; omega)
    obtain ⟨P, hP0, hP1, hP⟩ := exists_coords k (p := h) (hkimg.symm ▸ hhull)
    -- the listing of a simplex of `K` that starts outside the common facet
    have key : ∀ (w : Fin (n + 2) → E) (z : E), K.IsOrderedFace w → k₀ ⊆ Finset.univ.image w →
        z ∈ convexHull ℝ ((Finset.univ.image w : Finset E) : Set E) →
        ∃ (z₀ : E) (α : ℝ), 0 ≤ α ∧ K.IsOrderedFace (Fin.cons z₀ k : Fin (n + 2) → E) ∧
          Finset.univ.image (Fin.cons z₀ k : Fin (n + 2) → E) = Finset.univ.image w ∧
          ω.HasSignedVolume (Fin.cons z h : Fin (n + 2) → E)
            (ω.toFun (Fin.cons z₀ k : Fin (n + 2) → E) * (α * P.det)) := by
      intro w z hw hsub hz
      obtain ⟨z₀, hz₀, hz₀'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show k₀.card < (Finset.univ.image w).card by
          rw [Finset.card_image_of_injective _ hw.1, Finset.card_fin]; omega)
      have hinj : Function.Injective (Fin.cons z₀ k : Fin (n + 2) → E) :=
        Fin.cons_injective_iff.2 ⟨by
          rintro ⟨i, rfl⟩
          exact hz₀' (hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ i)), hk⟩
      have himg : Finset.univ.image (Fin.cons z₀ k : Fin (n + 2) → E) = Finset.univ.image w :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦
          Fin.cases (by simpa using hz₀) (fun j ↦ by
            rw [Fin.cons_succ]
            exact hsub (hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ j))) i)
          (by rw [Finset.card_image_of_injective _ hw.1, Finset.card_image_of_injective _ hinj])
      have hface : K.IsOrderedFace (Fin.cons z₀ k : Fin (n + 2) → E) := ⟨hinj, himg ▸ hw.2⟩
      obtain ⟨M₀, g0, g1, hg⟩ := exists_coords (Fin.cons z₀ k : Fin (n + 2) → E) (p := fun _ ↦ z) fun _ ↦ himg.symm ▸ hz
      refine ⟨z₀, M₀ 0 0, g0 0 0, hface, himg,
        Fin.cons z₀ k, Matrix.of (Fin.cons (M₀ 0) fun i ↦ Fin.cons 0 (P i)), hface,
        fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, by rw [det_cons_zero]⟩
      · exact Fin.cases (by simpa using g0 0 j) (fun i ↦ by
          simp only [of_apply, Fin.cons_succ]
          exact Fin.cases (by simp) (fun l ↦ by simpa using hP0 i l) j) i
      · exact Fin.cases (by simpa using g1 0) (fun i ↦ by simp [Fin.sum_univ_succ, hP1]) i
      · exact Fin.cases (by simpa using hg 0) (fun i ↦ by simp [Fin.sum_univ_succ, hP]) i
    obtain ⟨a₀, α, hα, hua, hai, hva⟩ := key u a hu Finset.inter_subset_left (by
      rw [← Fin.cons_zero a h (α := fun _ ↦ E), ha 0]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hM0 _ k) (hM1 _)
        fun k _ ↦ subset_convexHull ℝ _ (by simp))
    obtain ⟨b₀, β, hβ, hvb, hbi, hvb'⟩ := key v b hv Finset.inter_subset_right (by
      rw [← Fin.cons_zero b h (α := fun _ ↦ E), hb 0]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hN0 _ k) (hN1 _)
        fun k _ ↦ subset_convexHull ℝ _ (by simp))
    rw [Orientation.HasSignedVolume.unique ⟨u, M, hu, hM0, hM1, ha, rfl⟩ hva] at hc0 ⊢
    rw [Orientation.HasSignedVolume.unique ⟨v, N, hv, hN0, hN1, hb, rfl⟩ hvb'] at hd0 ⊢
    rw [ω.opposite a₀ b₀ k (fun e ↦ hi (by rw [← hai, ← hbi, e]))
      (hkimg.symm ▸ K.down_closed hu.2 Finset.inter_subset_left (Finset.card_pos.1 (by omega)))
      hua hvb] at hc0 ⊢
    push_cast at hc0 ⊢
    have hsq : ((ω.toFun (Fin.cons b₀ k : Fin (n + 2) → E) : ℝ)) ^ 2 = 1 := by
      rcases ω.toFun_eq_one_or _ hvb with e | e <;> simp [e]
    have hα0 : 0 < α := hα.lt_of_ne fun e ↦ hc0 (by rw [← e]; ring)
    have hβ0 : 0 < β := hβ.lt_of_ne fun e ↦ hd0 (by rw [← e]; ring)
    have hP2 : 0 < P.det ^ 2 := sq_pos_of_ne_zero fun e ↦ hc0 (by rw [e]; ring)
    nlinarith [mul_pos (mul_pos hα0 hβ0) hP2]

end HandleCalculus
