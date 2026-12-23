/-
Twice Mondello's bracket inverts the Weil–Petersson form where the horocycle lengths are constant.
-/
import Canon.Lemmas.Checks.Teichmuller.DiagonalExchange
import Canon.Lemmas.Checks.Teichmuller.LambdaTwoFormKernel

/-!
# Mondello's bracket and the Weil–Petersson form

In lambda lengths the Weil–Petersson form `∑ dℓᵢ ∧ dτᵢ` is `-2` times the exchange two-form of an
ideal triangulation.  It is degenerate: it does not see the horocycles.  In the directions that
keep their lengths twice the bracket of Mondello is its inverse.

## Main results

* `Teichmuller.BracketForm.fderiv_cornerLength`: the differential of a horocyclic segment.
* `Teichmuller.BracketForm.lambdaTwoForm_endSum`: the exchange two-form of the brackets with one
  lambda length.
* `Teichmuller.BracketForm.mondelloBracket_horocycle`: the lengths of horocycles commute with all
  functions.
-/

open Function Finset Checks.DiagonalExchange Checks.LambdaTwoForm

noncomputable section

namespace Teichmuller.BracketForm

variable {S F E : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S F E}

/-- The speed of a horocyclic segment: the logarithm of the opposite side enters with `+`, those
of the two sides at the corner with `-`. -/
theorem fderiv_cornerLength [Fintype E] {y : E → ℝ} (hy : ∀ e, 0 < y e) (p : F × Fin 3)
    (w : E → ℝ) : DifferentiableAt ℝ (fun z => cornerLength T z p) y ∧
      fderiv ℝ (fun z => cornerLength T z p) y w = cornerLength T y p *
        (w (T.side p.1 (p.2 + 1)) / y (T.side p.1 (p.2 + 1)) -
          w (T.side p.1 p.2) / y (T.side p.1 p.2) -
            w (T.side p.1 (p.2 + 2)) / y (T.side p.1 (p.2 + 2))) := by
  set a := T.side p.1 p.2 with ha'
  set b := T.side p.1 (p.2 + 2) with hb'
  set c := T.side p.1 (p.2 + 1) with hc'
  have hk := fun k : E => hasFDerivAt_apply (𝕜 := ℝ) k y
  have h := (hk c).mul ((hasDerivAt_inv (mul_pos (hy a) (hy b)).ne').comp_hasFDerivAt y
    ((hk a).mul (hk b)))
  have h' : HasFDerivAt (fun z => cornerLength T z p) _ y := h
  refine ⟨h'.differentiableAt, ?_⟩
  rw [h'.fderiv, show cornerLength T y p = y c / (y a * y b) from rfl]
  have ha := (hy a).ne'
  have hb := (hy b).ne'
  have hc := (hy c).ne'
  simp
  field_simp
  ring

variable [Fintype F]

/-- A sum over the corners is a sum over the corners next to them. -/
theorem sum_add_right (k : Fin 3) (u : F × Fin 3 → ℝ) :
    ∑ p : F × Fin 3, u (p.1, p.2 + k) = ∑ p, u p :=
  Equiv.sum_comp ((Equiv.refl F).prodCongr (Equiv.addRight k)) u

open Classical in
/-- In a direction in which the length of every horocycle, the sum of the segments in the corners
at its vertex, is constant, so are the combinations of the segments that weigh the corners at one
vertex alike. -/
theorem sum_mul_fderiv_eq_zero [Fintype E] (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) {w : E → ℝ} (hw : ∀ v : T.Vertex,
      fderiv ℝ (fun z => ∑ p : F × Fin 3 with T.vertex p.1 p.2 = v, cornerLength T z p) y w = 0)
    {m : F × Fin 3 → ℝ} (hm : ∀ p, m (cornerSucc T p) = m p) :
    ∑ p, m p * fderiv ℝ (fun z => cornerLength T z p) y w = 0 := by
  have : Finite T.Vertex := inferInstanceAs (Finite (Quot (Surface.CornerGlued T.side)))
  have := Fintype.ofFinite T.Vertex
  let m' : T.Vertex → ℝ := Quot.lift m fun p q h => by rw [← hm q, cornerSucc_eq_of_glued hT h]
  rw [← sum_fiberwise univ fun p : F × Fin 3 => T.vertex p.1 p.2]
  refine sum_eq_zero fun v _ => ?_
  have h := hw v
  rw [fderiv_fun_sum fun p _ => (fderiv_cornerLength hy p w).1, _root_.sum_apply] at h
  rw [sum_congr rfl fun p hp => show _ = m' v * fderiv ℝ (fun z => cornerLength T z p) y w by
    rw [← (mem_filter.1 hp).2]; rfl, ← mul_sum, h, mul_zero]

variable [DecidableEq E]

/-- The corners before the ends of an edge are the ones at the ends of its sides. -/
theorem sum_ite_side_cornerSucc [DecidableEq F] (hT : ∀ e, ¬ T.IsBoundaryEdge e) (k : E)
    (X : F × Fin 3 → ℝ) : (∑ q : F × Fin 3, if T.side q.1 q.2 = k then
      ∑ p, (if cornerSucc T p = q then X p else 0) else 0) =
      ∑ p : F × Fin 3, if T.side p.1 p.2 = k then X (p.1, p.2 + 1) else 0 := by
  have hσs : ∀ p, T.side (cornerSucc T p).1 (cornerSucc T p).2 = T.side p.1 (p.2 + 2) := fun p =>
    (cornerGlued_cornerSucc hT p).2
  have a1 := sum_add_right 2 fun p : F × Fin 3 =>
    if T.side p.1 p.2 = k then X (p.1, p.2 + 1) else 0
  simp only [show ∀ k : Fin 3, k + 2 + 1 = k by decide] at a1
  rw [← a1]
  simp only [← sum_filter, sum_comm' (s := univ.filter fun q : F × Fin 3 => T.side q.1 q.2 = k)
    (t := fun q => univ.filter fun p => cornerSucc T p = q) (s' := fun p => {cornerSucc T p})
    (t' := univ.filter fun p : F × Fin 3 => T.side p.1 (p.2 + 2) = k) (h := fun q p => by
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨rfl, by rw [← hσs, h1]⟩
      · rintro ⟨rfl, h1⟩
        exact ⟨by rw [hσs, h1], rfl⟩), sum_singleton]

/-- **The exchange two-form of the brackets with one lambda length** in a direction `w` in which
the lengths of the horocycles are constant. -/
theorem lambdaTwoForm_endSum [Fintype E] (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) (k : E) {w : E → ℝ}
    (hw : ∀ m : F × Fin 3 → ℝ, (∀ p, m (cornerSucc T p) = m p) →
      ∑ p, m p * fderiv ℝ (fun z => cornerLength T z p) y w = 0) :
    lambdaTwoForm T y (fun e => y e * y k / 16 * endSum T y e k) w = -(1 / 4) * w k := by
  classical
  have hσ := cornerSucc_injective hT
  have hσw : ∀ p, 0 < cornerLength T y p := fun p => div_pos (hy _) (mul_pos (hy _) (hy _))
  set σ := cornerSucc T
  set h := cornerLength T y
  set L := ratio σ h
  let W : F × Fin 3 → ℝ := fun p => w (T.side p.1 p.2) / y (T.side p.1 p.2)
  -- the other side of an edge
  let π : F × Fin 3 → F × Fin 3 := fun p => σ (p.1, p.2 + 1)
  have e3 : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 ∧ k + 2 + 2 = k + 1 := by
    decide
  have hπs : ∀ p, T.side (π p).1 (π p).2 = T.side p.1 p.2 := fun p => by
    have := (cornerGlued_cornerSucc hT (p.1, p.2 + 1)).2
    simpa only [e3] using this
  have hπi : Injective π := fun p q hpq => by
    have := hσ hpq
    simpa [Prod.ext_iff] using this
  have hWπ : ∀ p, W (π p) = W p := fun p => by simp only [W, hπs]
  have hπ0 : ∀ u : F × Fin 3 → ℝ, ∑ p, W p * u (π p) = ∑ p, W p * u p := fun u => by
    have := (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi)).sum_comp
      fun p => W p * u p
    simpa only [Equiv.ofBijective_apply, hWπ] using this
  let X : F × Fin 3 → ℝ := fun p => W p + W (p.1, p.2 + 2) - W (p.1, p.2 + 1)
  -- the sums over the ends of `k`, one end at a time
  have key : ∀ q, ∑ p, W p * (L (p.1, p.2 + 2) q + L (σ p) q - L (p.1, p.2 + 1) q -
      L (σ (p.1, p.2 + 2)) q) = -X q - ∑ p, if σ p = q then X p else 0 := fun q => by
    obtain ⟨m, hm, -, -, hL⟩ := exists_ratio_succ hσ hσw q
    let Δ : F × Fin 3 → ℝ := fun p => L (σ p) q - L p q
    have h1 : ∑ p, W p * (L (p.1, p.2 + 2) q + L (σ p) q - L (p.1, p.2 + 1) q -
        L (σ (p.1, p.2 + 2)) q) = ∑ p, Δ p * X p := by
      have a1 := sum_add_right 2 fun p => W (p.1, p.2 + 1) * Δ p
      have a2 := sum_add_right 1 fun p => W (p.1, p.2 + 2) * Δ p
      have a3 := hπ0 fun p => L p q
      simp only [e3] at a1 a2
      have a4 : ∑ p, W p * (L (p.1, p.2 + 2) q + L (σ p) q - L (p.1, p.2 + 1) q -
          L (σ (p.1, p.2 + 2)) q) = ∑ p, W p * Δ p + ∑ p : F × Fin 3, W p * Δ (p.1, p.2 + 1) -
            ∑ p : F × Fin 3, W p * Δ (p.1, p.2 + 2) +
              (∑ p, W p * L p q - ∑ p, W p * L (π p) q) := by
        simp only [← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        simp only [Δ, π]
        ring
      rw [a4, a3, sub_self, add_zero, a1, a2, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [X]; ring
    have h2 : ∀ p, Δ p = m p * h p - (if p = q then 1 else 0) - if σ p = q then 1 else 0 :=
      fun p => by simp only [Δ, L, hL p]; ring
    have h3 : ∑ p, m p * h p * X p = 0 := by
      rw [← neg_eq_zero, ← hw m hm, ← sum_neg_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [(fderiv_cornerLength hy p w).2]
      simp only [X, W, h]
      ring
    rw [h1]
    simp only [h2, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, h3]
    simp
  obtain ⟨f, l, rfl⟩ := T.side_surjective k
  set k := T.side f l
  have hend : ∀ p : F × Fin 3, endSum T y (T.side p.1 p.2) k =
      ∑ q : F × Fin 3, if T.side q.1 q.2 = k then L p q + L (π p) q else 0 := fun p =>
    sum_ite_side_and hT p k _
  have hv : ∀ e, y e * y k / 16 * endSum T y e k / y e = y k / 16 * endSum T y e k := fun e => by
    have := (hy e).ne'
    field_simp
  have h1 : ∀ p, w (T.side p.1 p.2) / y (T.side p.1 p.2) *
      (y (T.side p.1 (p.2 + 2)) * y k / 16 * endSum T y (T.side p.1 (p.2 + 2)) k /
        y (T.side p.1 (p.2 + 2)) - y (T.side p.1 (p.2 + 1)) * y k / 16 *
          endSum T y (T.side p.1 (p.2 + 1)) k / y (T.side p.1 (p.2 + 1))) =
      y k / 16 * ∑ q : F × Fin 3, if T.side q.1 q.2 = k then W p * (L (p.1, p.2 + 2) q +
        L (σ p) q - L (p.1, p.2 + 1) q - L (σ (p.1, p.2 + 2)) q) else 0 := fun p => by
    rw [hv, hv, hend (p.1, p.2 + 2), hend (p.1, p.2 + 1), ← mul_sub, ← sum_sub_distrib,
      mul_left_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    simp only [π, e3]
    split_ifs
    · simp only [W]; ring
    · simp
  have h2 := sum_ite_side_cornerSucc hT k X
  have h3 : ∑ p : F × Fin 3, (if T.side p.1 p.2 = k then 2 * W p else 0) = 4 * (w k / y k) := by
    have := sum_ite_side hT (f, l) fun p => 2 * W p
    rw [this]
    have e := hWπ (f, l)
    simp only [π] at e
    rw [e]
    simp only [W, k]
    ring
  rw [lambdaTwoForm_eq_sum_sides, sum_congr rfl fun p _ => h1 p, ← mul_sum, sum_comm]
  have h4 : ∀ q : F × Fin 3, (∑ p : F × Fin 3, if T.side q.1 q.2 = k then W p *
      (L (p.1, p.2 + 2) q + L (σ p) q - L (p.1, p.2 + 1) q - L (σ (p.1, p.2 + 2)) q) else 0) =
      -(if T.side q.1 q.2 = k then X q else 0) -
        if T.side q.1 q.2 = k then ∑ p, (if σ p = q then X p else 0) else 0 := fun q => by
    split_ifs
    · exact key q
    · simp
  rw [sum_congr rfl fun q _ => h4 q, sum_sub_distrib, sum_neg_distrib, h2, ← neg_add',
    ← sum_add_distrib]
  have h5 : ∀ p : F × Fin 3, ((if T.side p.1 p.2 = k then X p else 0) +
      if T.side p.1 p.2 = k then X (p.1, p.2 + 1) else 0) =
      if T.side p.1 p.2 = k then 2 * W p else 0 := fun p => by
    split_ifs
    · simp only [X, e3]; ring
    · simp
  rw [sum_congr rfl fun p _ => h5 p, h3]
  have := (hy k).ne'
  field_simp
  ring

/-- **The brackets with one lambda length keep the horocycle lengths.**  The weights `n` are
constant at every vertex. -/
theorem sum_mul_fderiv_endSum [Fintype E] (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) (k : E) {n : F × Fin 3 → ℝ} (hn : ∀ p, n (cornerSucc T p) = n p) :
    ∑ p, n p * fderiv ℝ (fun z => cornerLength T z p) y
      (fun e => y e * y k / 16 * endSum T y e k) = 0 := by
  classical
  have hσ := cornerSucc_injective hT
  have hσw : ∀ p, 0 < cornerLength T y p := fun p => div_pos (hy _) (mul_pos (hy _) (hy _))
  set σ := cornerSucc T
  set h := cornerLength T y
  set L := ratio σ h
  have e3 : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 ∧ k + 2 + 2 = k + 1 := by
    decide
  have hσ0 : ∀ u : F × Fin 3 → ℝ, ∑ p, u (σ p) = ∑ p, u p := fun u =>
    (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)).sum_comp u
  let N : F × Fin 3 → ℝ := fun p => n p * h p
  -- the segments in the corners of a face
  have hh : ∀ p, h p * h (p.1, p.2 + 2) = 1 / y (T.side p.1 (p.2 + 2)) ^ 2 ∧
      h p * h (p.1, p.2 + 1) = 1 / y (T.side p.1 p.2) ^ 2 := fun p => by
    have h1 := (hy (T.side p.1 p.2)).ne'
    have h2 := (hy (T.side p.1 (p.2 + 1))).ne'
    have h3 := (hy (T.side p.1 (p.2 + 2))).ne'
    constructor <;> · simp only [h, cornerLength, e3]; field_simp
  have hfar : ∀ p, σ ((σ p).1, (σ p).2 + 1) = (p.1, p.2 + 2) := fun p => by
    obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT p
    refine cornerSucc_eq_of_glued hT ⟨fun e => h1 ?_, ?_⟩
    · simpa only [e3] using e.symm
    · simpa only [e3] using h2.symm
  -- the sums over the ends of `k`, one end at a time
  have key : ∀ q, ∑ p, N p * (L (σ (p.1, p.2 + 2)) q - L (p.1, p.2 + 2) q -
      (L (σ (p.1, p.2 + 1)) q - L (p.1, p.2 + 1) q) - (L p q + L (σ p) q)) =
      (N (q.1, q.2 + 2) - N (q.1, q.2 + 1) - N q) +
        ∑ p, if σ p = q then N p - N (p.1, p.2 + 1) + N (p.1, p.2 + 2) else 0 := fun q => by
    obtain ⟨m, hm, hmq, h0, hL⟩ := exists_ratio_succ hσ hσw q
    have hLq : L q q = 0 := ratio_self q
    let δ : F × Fin 3 → ℝ := fun p => if p = q then 1 else 0
    have hδ : ∀ u : F × Fin 3 → ℝ, ∑ p, δ p * u p = u q := fun u => by simp [δ]
    have hL' : ∀ p, L (σ p) q = L p q + m p * h p - δ p - δ (σ p) := hL
    -- the smooth part telescopes around the vertices
    have hA : ∑ p, N p * (m (p.1, p.2 + 2) * h (p.1, p.2 + 2) -
        m (p.1, p.2 + 1) * h (p.1, p.2 + 1)) = 0 := by
      have := hσ0 fun p => n p * m (p.1, p.2 + 1) / y (T.side p.1 p.2) ^ 2
      rw [← sub_eq_zero, ← sum_sub_distrib] at this
      rw [← this]
      refine sum_congr rfl fun p _ => ?_
      have h1 := hm ((σ p).1, (σ p).2 + 1)
      rw [hfar] at h1
      rw [hn, ← h1, (cornerGlued_cornerSucc hT p).2]
      simp only [N]
      linear_combination (n p * m (p.1, p.2 + 2)) * (hh p).1 -
        (n p * m (p.1, p.2 + 1)) * (hh p).2
    have hB : ∑ p, N p * (L p q + L (σ p) q) = N q - ∑ p, δ (σ p) * N p := by
      let c : F × Fin 3 → ℝ := fun p => n p / m p
      have hc : ∀ p, c (σ p) = c p := fun p => by simp only [c, hn, hm]
      have hcN : ∀ p, m p ≠ 0 → N p = c p * (m p * h p) := fun p hp => by
        simp only [N, c]; field_simp
      have h1 : ∀ p, N p * (L p q + L (σ p) q) = (c (σ p) * L (σ p) q ^ 2 - c p * L p q ^ 2) +
          δ p * (c p * (L p q + L (σ p) q)) + (δ (σ p) * c (σ p) +
            δ p * (δ (σ p) * c p) - δ (σ p) * N p) := fun p => by
        by_cases hp : m p = 0
        · have h4 : σ p ≠ q := fun e => hmq (by rw [← e, hm, hp])
          have h2 : L p q = 0 := h0 p hp
          have h3 : L (σ p) q = 0 := h0 (σ p) (by rw [hm, hp])
          simp [h2, h3, δ, h4]
        · have h2 : δ (σ p) * (c p * (L p q + L (σ p) q)) = δ (σ p) * c (σ p) +
              δ p * (δ (σ p) * c p) - δ (σ p) * N p := by
            by_cases h4 : σ p = q
            · have h5 := hL' p
              have h6 : δ (σ p) = 1 := by simp [δ, h4]
              rw [h6] at h5 ⊢
              rw [h4, hLq] at h5 ⊢
              have h7 : c q = c p := by rw [← h4, hc]
              rw [hcN p hp, h7]
              linear_combination (-c p) * h5
            · simp [δ, h4]
          rw [← h2, hc, hcN p hp]
          linear_combination (-c p * (L p q + L (σ p) q)) * hL' p
      have h2 := hσ0 fun p => c p * L p q ^ 2
      have h3 := hσ0 fun p => δ p * c p
      rw [sum_congr rfl fun p _ => h1 p]
      simp only [sum_add_distrib, sum_sub_distrib, hδ, h2, h3]
      have h4 := hL' q
      have h5 : δ q = 1 := by simp [δ]
      rw [hLq, h5] at h4
      rw [hLq, h4, hcN q hmq]
      ring
    have b1 := sum_add_right 2 fun p => δ p * N (p.1, p.2 + 1)
    have b2 := sum_add_right 1 fun p => δ p * N (p.1, p.2 + 2)
    have b3 := sum_add_right 2 fun p => δ (σ p) * N (p.1, p.2 + 1)
    have b4 := sum_add_right 1 fun p => δ (σ p) * N (p.1, p.2 + 2)
    simp only [e3, hδ] at b1 b2 b3 b4
    have h1 : ∀ p, N p * (L (σ (p.1, p.2 + 2)) q - L (p.1, p.2 + 2) q -
        (L (σ (p.1, p.2 + 1)) q - L (p.1, p.2 + 1) q) - (L p q + L (σ p) q)) =
        N p * (m (p.1, p.2 + 2) * h (p.1, p.2 + 2) - m (p.1, p.2 + 1) * h (p.1, p.2 + 1)) -
          N p * (L p q + L (σ p) q) - δ (p.1, p.2 + 2) * N p - δ (σ (p.1, p.2 + 2)) * N p +
          δ (p.1, p.2 + 1) * N p + δ (σ (p.1, p.2 + 1)) * N p := fun p => by
      rw [hL' (p.1, p.2 + 2), hL' (p.1, p.2 + 1)]
      ring
    rw [sum_congr rfl fun p _ => h1 p]
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [hA, hB, b1, b2, b3, b4]
    have h2 : ∀ p, (if σ p = q then N p - N (p.1, p.2 + 1) + N (p.1, p.2 + 2) else 0) =
        δ (σ p) * N p - δ (σ p) * N (p.1, p.2 + 1) + δ (σ p) * N (p.1, p.2 + 2) := fun p => by
      by_cases h4 : σ p = q <;> simp [δ, h4]
    rw [sum_congr rfl fun p _ => h2 p]
    simp only [sum_add_distrib, sum_sub_distrib]
    ring
  have hend : ∀ p : F × Fin 3, endSum T y (T.side p.1 p.2) k = ∑ q : F × Fin 3,
      if T.side q.1 q.2 = k then L p q + L (σ (p.1, p.2 + 1)) q else 0 := fun p =>
    sum_ite_side_and hT p k _
  have hv : ∀ e, y e * y k / 16 * endSum T y e k / y e = y k / 16 * endSum T y e k := fun e => by
    have := (hy e).ne'
    field_simp
  have h1 : ∀ p, n p * fderiv ℝ (fun z => cornerLength T z p) y
      (fun e => y e * y k / 16 * endSum T y e k) = y k / 16 * ∑ q : F × Fin 3,
        if T.side q.1 q.2 = k then N p * (L (σ (p.1, p.2 + 2)) q - L (p.1, p.2 + 2) q -
          (L (σ (p.1, p.2 + 1)) q - L (p.1, p.2 + 1) q) - (L p q + L (σ p) q)) else 0 := fun p => by
    rw [(fderiv_cornerLength hy p _).2, hv, hv, hv, hend p, hend (p.1, p.2 + 2),
      hend (p.1, p.2 + 1)]
    simp only [e3]
    rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib, mul_left_comm (h p),
      mul_left_comm (n p), ← mul_assoc (n p), mul_sum]
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    split_ifs
    · simp only [N]; ring
    · simp
  rw [sum_congr rfl fun p _ => h1 p, ← mul_sum, sum_comm]
  have h2 : ∀ q : F × Fin 3, (∑ p : F × Fin 3, if T.side q.1 q.2 = k then N p *
      (L (σ (p.1, p.2 + 2)) q - L (p.1, p.2 + 2) q - (L (σ (p.1, p.2 + 1)) q -
        L (p.1, p.2 + 1) q) - (L p q + L (σ p) q)) else 0) =
      (if T.side q.1 q.2 = k then N (q.1, q.2 + 2) - N (q.1, q.2 + 1) - N q else 0) +
        if T.side q.1 q.2 = k then
          ∑ p, (if σ p = q then N p - N (p.1, p.2 + 1) + N (p.1, p.2 + 2) else 0) else 0 :=
    fun q => by
      split_ifs
      · exact key q
      · simp
  rw [sum_congr rfl fun q _ => h2 q, sum_add_distrib,
    sum_ite_side_cornerSucc hT k fun p => N p - N (p.1, p.2 + 1) + N (p.1, p.2 + 2),
    ← sum_add_distrib, sum_eq_zero fun p _ => ?_, mul_zero]
  split_ifs
  · simp only [e3]; ring
  · simp

open Classical in
/-- **The length of a horocycle has bracket zero with every function.** -/
theorem mondelloBracket_horocycle [Fintype E] (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) (v : T.Vertex) (g : (E → ℝ) → ℂ) :
    mondelloBracket T y (fun z =>
      ((∑ p : F × Fin 3 with T.vertex p.1 p.2 = v, cornerLength T z p : ℝ) : ℂ)) g = 0 := by
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T y
  -- the differential of a function in terms of those of the lambda lengths
  have hd : ∀ φ : (E → ℝ) →L[ℝ] ℂ,
      φ = ∑ k, φ (Pi.single k 1) • fderiv ℝ (fun z : E → ℝ => (z k : ℂ)) y := fun φ => by
    ext u
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    have h1 : ∀ k : E, fderiv ℝ (fun z : E → ℝ => (z k : ℂ)) y =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj k) := fun k =>
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) k)).fderiv
    simp [h1, mul_comm]
  set r : (E → ℝ) → ℝ := fun z => ∑ p : F × Fin 3 with T.vertex p.1 p.2 = v, cornerLength T z p
  have hr : DifferentiableAt ℝ r y :=
    DifferentiableAt.fun_sum fun p _ => (fderiv_cornerLength hy p 0).1
  have hr' : fderiv ℝ (fun z => (r z : ℂ)) y = Complex.ofRealCLM.comp (fderiv ℝ r y) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y hr.hasFDerivAt).fderiv
  have h0 : ∀ k, ∑ e, fderiv ℝ r y (Pi.single e 1) * (y e * y k / 16 * endSum T y e k) = 0 :=
    fun k => by
      have h1 := sum_mul_fderiv_endSum hT hy k
        (n := fun p => if T.vertex p.1 p.2 = v then 1 else 0) fun p => by
          rw [show T.vertex (cornerSucc T p).1 (cornerSucc T p).2 = T.vertex p.1 p.2 from
            Quot.sound (cornerGlued_cornerSucc hT p)]
      have h2 : fderiv ℝ r y (fun e => y e * y k / 16 * endSum T y e k) = 0 := by
        rw [fderiv_fun_sum fun p _ => (fderiv_cornerLength hy p 0).1, _root_.sum_apply, ← h1,
          sum_filter]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [← h2]
      conv_rhs => rw [pi_eq_sum_univ' fun e => y e * y k / 16 * endSum T y e k, map_sum]
      exact sum_congr rfl fun e _ => by simp [mul_comm]
  rw [hβ, hr', hd (Complex.ofRealCLM.comp (fderiv ℝ r y)), hd (fderiv ℝ g y)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hβ,
    mondelloBracket_endSum]
  refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  have := congrArg (fun t : ℝ => (t : ℂ)) (h0 k)
  simpa using this

end Teichmuller.BracketForm
