import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Exchange

/-!
# Signed squares and a saddle of the plane

A function of the plane of the last two coordinates plus signed squares of the earlier ones is
critical where these vanish and the function is critical.  Over a saddle such a point is a Morse
point whose index is one more than the number of negative signs, framed by their axes and by a
covector of the plane which is not zero on the negative direction.  For the sheared functions of
the exchange the covector `(2, -1)` serves for all parameters in `[-1, 1]`.  Over a positive form
the index is the number of negative signs.

## Main definitions

* `TangleGeneral.Values.squaresHeight ε g`: the function.
* `TangleGeneral.Values.exchangeRow ε`: the covectors.

## Main results

* `TangleGeneral.Values.isMorse_squaresHeight`: the index over a saddle.
* `TangleGeneral.Values.isMorse_squaresMinimum`: the index over a positive form.
* `TangleGeneral.Values.isMorse_exchange`: that of the sheared functions.
-/

open Set CobordismGeneral CobordismGeneral.Generation Matrix
open CobordismGeneral.Sites.ExchangePlane (sheared)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {p : ℕ} {ε : Fin p → ℝ} {g : (Fin 2 → ℝ) → ℝ}

/-- The coordinates of the plane of the last two. -/
def planeProj (p : ℕ) : (Fin (p + 2) → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.proj (Fin.natAdd p r)

/-- A coordinate of the plane. -/
@[simp]
theorem planeProj_apply (x : Fin (p + 2) → ℝ) (r : Fin 2) :
    planeProj p x r = x (Fin.natAdd p r) :=
  rfl

/-- A function of the plane with signed squares of the other coordinates. -/
def squaresHeight (ε : Fin p → ℝ) (g : (Fin 2 → ℝ) → ℝ) (x : Fin (p + 2) → ℝ) : ℝ :=
  g (planeProj p x) + ∑ a, ε a * x (Fin.castAdd 2 a) ^ 2

/-- It is smooth with the function. -/
theorem contDiff_squaresHeight (ε : Fin p → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (squaresHeight ε g) :=
  (hg.comp (planeProj p).contDiff).add
    (ContDiff.sum fun a _ ↦ contDiff_const.mul ((contDiff_apply ℝ ℝ (Fin.castAdd 2 a)).pow 2))

/-- Its derivative. -/
theorem fderiv_squaresHeight (hg : ContDiff ℝ ∞ g) (x v : Fin (p + 2) → ℝ) :
    fderiv ℝ (squaresHeight ε g) x v = fderiv ℝ g (planeProj p x) (planeProj p v) +
      ∑ a, ε a * (2 * x (Fin.castAdd 2 a) * v (Fin.castAdd 2 a)) := by
  let c : Fin p → (Fin (p + 2) → ℝ) →L[ℝ] ℝ := fun a ↦
    ContinuousLinearMap.proj (Fin.castAdd 2 a)
  have h : HasFDerivAt (squaresHeight ε g) _ x :=
    ((hg.differentiable (by simp) _).hasFDerivAt.comp x (planeProj p).hasFDerivAt).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        ((c a).hasFDerivAt.pow 2).const_mul (ε a))
  rw [h.fderiv]
  simp [c]

/-- Where it is critical the squares vanish and the function is critical. -/
theorem eq_zero_of_fderiv_squaresHeight (hg : ContDiff ℝ ∞ g) (hε : ∀ a, ε a ≠ 0)
    {x : Fin (p + 2) → ℝ} (hd : fderiv ℝ (squaresHeight ε g) x = 0) :
    (∀ a, x (Fin.castAdd 2 a) = 0) ∧ fderiv ℝ g (planeProj p x) = 0 := by
  have h : ∀ (z : Fin p → ℝ) (w : Fin 2 → ℝ), fderiv ℝ g (planeProj p x) w +
      ∑ a, ε a * (2 * x (Fin.castAdd 2 a) * z a) = 0 := fun z w ↦ by
    have := fderiv_squaresHeight (ε := ε) hg x (Fin.append z w)
    rw [hd, show planeProj p (Fin.append z w) = w from funext (Fin.append_right z w)] at this
    simpa using this.symm
  refine ⟨fun a ↦ ?_, ContinuousLinearMap.ext fun w ↦ by simpa using h 0 w⟩
  have := h (Pi.single a 1) 0
  simpa [Pi.single_apply, hε a] using this

/-- Its second derivative. -/
theorem fderiv_fderiv_squaresHeight (hg : ContDiff ℝ ∞ g) (x u v : Fin (p + 2) → ℝ) :
    fderiv ℝ (fderiv ℝ (squaresHeight ε g)) x u v =
      fderiv ℝ (fderiv ℝ g) (planeProj p x) (planeProj p u) (planeProj p v) +
        2 * ∑ a, ε a * (u (Fin.castAdd 2 a) * v (Fin.castAdd 2 a)) := by
  have h1 : fderiv ℝ (fderiv ℝ (squaresHeight ε g)) x u v =
      fderiv ℝ (fun y ↦ fderiv ℝ (squaresHeight ε g) y v) x u := by
    rw [fderiv_clm_apply
      (((contDiff_squaresHeight ε hg).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
        ).differentiable (by simp) x) (differentiableAt_const v)]
    simp
  rw [h1, funext fun y ↦ fderiv_squaresHeight (ε := ε) hg y v]
  have hg' : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp)
  let c : Fin p → (Fin (p + 2) → ℝ) →L[ℝ] ℝ := fun a ↦
    ContinuousLinearMap.proj (Fin.castAdd 2 a)
  have h : HasFDerivAt (fun y : Fin (p + 2) → ℝ ↦ fderiv ℝ g (planeProj p y) (planeProj p v) +
      ∑ a, ε a * (2 * y (Fin.castAdd 2 a) * v (Fin.castAdd 2 a))) _ x :=
    (((ContinuousLinearMap.apply ℝ ℝ (planeProj p v)).hasFDerivAt).comp x
      ((hg' _).hasFDerivAt.comp x (planeProj p).hasFDerivAt)).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        (((c a).hasFDerivAt.const_mul 2).mul_const (v (Fin.castAdd 2 a))).const_mul (ε a))
  rw [h.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.apply_apply, c,
    ContinuousLinearMap.proj_apply, Finset.mul_sum]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ ↦ by ring)

/-- The number of negative signs. -/
def negativeCount (ε : Fin p → ℝ) : ℕ :=
  Fintype.card {a // ε a < 0}

/-- The negative signs in increasing order. -/
def negativeAxis (ε : Fin p → ℝ) : Fin (negativeCount ε) ≃ {a // ε a < 0} :=
  (monoEquivOfFin _ rfl).toEquiv

/-- Negative signs which are all those from `b` on are counted from `b`. -/
theorem negativeCount_eq {ε : Fin p → ℝ} {b : ℕ} (h : ∀ a, ε a < 0 ↔ b ≤ (a : ℕ)) :
    negativeCount ε = p - b := by
  rw [negativeCount, ← Fintype.card_fin (p - b)]
  exact Fintype.card_congr
    { toFun := fun a ↦ ⟨(a.1 : ℕ) - b, by have := (h a.1).1 a.2; omega⟩
      invFun := fun a ↦ ⟨⟨b + a, by omega⟩, (h _).2 (Nat.le_add_right b a)⟩
      left_inv := fun a ↦ Subtype.ext (Fin.ext (show b + ((a.1 : ℕ) - b) = a.1 by
        have := (h a.1).1 a.2; omega))
      right_inv := fun a ↦ Fin.ext (Nat.add_sub_cancel_left b a) }

/-- Negative signs which are all those from `b` on are enumerated from `b`. -/
theorem negativeAxis_val {ε : Fin p → ℝ} {b : ℕ} (h : ∀ a, ε a < 0 ↔ b ≤ (a : ℕ))
    (i : Fin (negativeCount ε)) : ((negativeAxis ε i).1 : ℕ) = b + i := by
  have hc := negativeCount_eq h
  let g : Fin (negativeCount ε) ≃o {a // ε a < 0} :=
    { toFun := fun i ↦ ⟨⟨b + i, by omega⟩, (h _).2 (Nat.le_add_right b i)⟩
      invFun := fun a ↦ ⟨(a.1 : ℕ) - b, by have := (h a.1).1 a.2; omega⟩
      left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel_left b i)
      right_inv := fun a ↦ Subtype.ext (Fin.ext (show b + ((a.1 : ℕ) - b) = a.1 by
        have := (h a.1).1 a.2; omega))
      map_rel_iff' := fun {i j} ↦ show b + (i : ℕ) ≤ b + j ↔ i ≤ j by
        rw [Fin.le_def]; omega }
  have e : monoEquivOfFin _ rfl = g := Subsingleton.elim _ _
  exact congrArg (fun e ↦ ((e i).1 : ℕ)) e

/-- There are at most as many as signs. -/
theorem negativeCount_le (ε : Fin p → ℝ) : negativeCount ε ≤ p := by
  simpa [negativeCount] using Fintype.card_subtype_le fun a : Fin p ↦ ε a < 0

/-- **The covectors:** the axes of the negative squares, then one of the plane. -/
def exchangeRow (ε : Fin p → ℝ) (a : Fin (p + 2)) : Fin (p + 2) → ℝ :=
  if h : (a : ℕ) < negativeCount ε then
    Fin.append (Pi.single (negativeAxis ε ⟨a, h⟩).1 1) 0
  else if (a : ℕ) = negativeCount ε then Fin.append 0 ![2, -1] else 0

/-- The first covectors are the axes of the negative squares. -/
theorem exchangeRow_of_lt (ε : Fin p → ℝ) {a : Fin (p + 2)} (h : (a : ℕ) < negativeCount ε) :
    exchangeRow ε a = Fin.append (Pi.single (negativeAxis ε ⟨a, h⟩).1 1) 0 :=
  dif_pos h

/-- The next is that of the plane. -/
theorem exchangeRow_of_eq (ε : Fin p → ℝ) {a : Fin (p + 2)} (h : (a : ℕ) = negativeCount ε) :
    exchangeRow ε a = Fin.append 0 ![2, -1] :=
  (dif_neg h.not_lt).trans (if_pos h)

/-- The projection to the negative squares and a direction of the plane. -/
def negativeProjection (ε : Fin p → ℝ) (e : Fin 2 → ℝ) :
    (Fin (p + 2) → ℝ) →ₗ[ℝ] (Fin (p + 2) → ℝ) where
  toFun u := Fin.append (fun a ↦ if ε a < 0 then u (Fin.castAdd 2 a) else 0)
    ((e ⬝ᵥ planeProj p u) • e)
  map_add' u v := funext fun i ↦ by
    induction i using Fin.addCases <;> simp [ite_add_ite, add_mul, dotProduct_add]
  map_smul' c u := funext fun i ↦ by
    induction i using Fin.addCases <;> simp [dotProduct_smul, mul_assoc]

/-- The index of signed squares over a saddle, framed by the covectors. -/
theorem isMorse_squaresHeight (hε : ∀ a, |ε a| = 1) {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hG : ∀ x y, G x y = G y x)
    (hdet : G (Pi.single 0 1) (Pi.single 0 1) * G (Pi.single 1 1) (Pi.single 1 1) <
      G (Pi.single 0 1) (Pi.single 1 1) ^ 2)
    (hv : 0 < G ![1, 2] ![1, 2] ∨ G ![1, 2] ![2, -1] ≠ 0) {J : CriticalData (p + 2)}
    (hH : ∀ u v, J.hessian u v = G (planeProj p u) (planeProj p v) +
      2 * ∑ a, ε a * (u (Fin.castAdd 2 a) * v (Fin.castAdd 2 a)))
    (hlabel : J.label = exchangeRow ε) : J.IsMorse (negativeCount ε + 1) := by
  obtain ⟨e, lam, he, hlam, heig, hpos⟩ := exists_negative_eigenvector hG hdet
  have hc := negativeCount_le ε
  have hk : negativeCount ε + 1 ≤ p + 2 := by omega
  set P := negativeProjection ε e
  have hPl : ∀ u a, P u (Fin.castAdd 2 a) = if ε a < 0 then u (Fin.castAdd 2 a) else 0 :=
    fun u a ↦ by simp [P, negativeProjection]
  have hPr : ∀ u, planeProj p (P u) = (e ⬝ᵥ planeProj p u) • e := fun u ↦
    funext fun r ↦ by simp [P, negativeProjection, planeProj]
  have hew : e 0 * 2 + e 1 * (-1) ≠ 0 := fun h ↦ by
    have h1 : e = e 0 • ![1, 2] := funext (Fin.forall_fin_two.2 ⟨by simp, by simp; linarith⟩)
    have hG' : ∀ y, G e y = e 0 * G ![1, 2] y := fun y ↦ by
      conv_lhs => rw [h1]
      simp [-Matrix.smul_cons]
    rcases hv with hv | hv
    · have h2 : lam = e 0 * (e 0 * G ![1, 2] ![1, 2]) := by
        have h3 := heig e
        rw [he, mul_one, hG'] at h3
        rw [← h3]
        conv_lhs => rw [h1]
        simp [-Matrix.smul_cons]
      nlinarith [mul_nonneg (mul_self_nonneg (e 0)) hv.le]
    · have h3 := heig ![2, -1]
      rw [hG', show e ⬝ᵥ ![2, -1] = 0 by simpa [dotProduct, Fin.sum_univ_two] using h,
        mul_zero] at h3
      rw [h1, (mul_eq_zero.1 h3).resolve_right hv, zero_smul, zero_dotProduct] at he
      exact zero_ne_one he
  have hneg : ∀ i : Fin (negativeCount ε + 1), ¬(i : ℕ) < negativeCount ε →
      ((i.castLE hk : Fin (p + 2)) : ℕ) = negativeCount ε := fun i h ↦ by simp; omega
  have hL : ∀ i : Fin (negativeCount ε + 1), ∀ (b : Fin p),
      P (J.label (i.castLE hk)) (Fin.castAdd 2 b) =
        if h : (i : ℕ) < negativeCount ε then
          (if b = (negativeAxis ε ⟨i, h⟩).1 then 1 else 0) else 0 := fun i b ↦ by
    rw [hPl, hlabel]
    by_cases h : (i : ℕ) < negativeCount ε
    · rw [dif_pos h, exchangeRow_of_lt ε (a := i.castLE hk) (by simpa using h)]
      by_cases hb : b = (negativeAxis ε ⟨i, h⟩).1
      · subst hb
        simp [(negativeAxis ε ⟨i, h⟩).2]
      · simp [hb]
    · rw [dif_neg h, exchangeRow_of_eq ε (hneg i h)]
      simp
  have hR : ∀ i : Fin (negativeCount ε + 1), planeProj p (P (J.label (i.castLE hk))) =
      if (i : ℕ) < negativeCount ε then 0 else (e 0 * 2 + e 1 * (-1)) • e := fun i ↦ by
    rw [hPr, hlabel]
    split_ifs with h1
    · rw [exchangeRow_of_lt ε (a := i.castLE hk) (by simpa using h1)]
      simp [dotProduct]
    · rw [exchangeRow_of_eq ε (hneg i h1)]
      simp [dotProduct, Fin.sum_univ_two]
  have hi : LinearIndependent ℝ fun i : Fin (negativeCount ε + 1) ↦ P (J.label (i.castLE hk)) := by
    refine Fintype.linearIndependent_iff.2 fun d hd ↦ ?_
    have hlast : d (Fin.last _) = 0 := by
      have h := congrArg (planeProj p) hd
      simp only [map_sum, map_smul, map_zero, hR] at h
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, smul_zero, Finset.sum_const_zero,
        Fin.val_last, lt_irrefl, zero_add, smul_smul] at h
      refine (mul_eq_zero.1 ((smul_eq_zero.1 h).resolve_right fun e0 ↦ ?_)).resolve_right hew
      simp [e0] at he
    intro i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i =>
      have h := congrFun hd (Fin.castAdd 2 (negativeAxis ε i).1)
      simp only [Finset.sum_apply, Pi.smul_apply, hL, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl,
        mul_zero, add_zero, Subtype.val_inj, (negativeAxis ε).injective.eq_iff] at h
      simpa using h
  have hrange : LinearMap.range P =
      Submodule.span ℝ (range fun i : Fin (negativeCount ε + 1) ↦ P (J.label (i.castLE hk))) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ⟨_, rfl⟩))
    rintro _ ⟨u, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨Fin.snoc (fun i ↦ u (Fin.castAdd 2 (negativeAxis ε i).1))
        ((e ⬝ᵥ planeProj p u) / (e 0 * 2 + e 1 * (-1))), funext fun x ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]
    induction x using Fin.addCases with
    | left b =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last,
        hL, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, smul_eq_mul,
        mul_zero, add_zero, mul_ite, mul_one, hPl]
      by_cases hb : ε b < 0
      · rw [if_pos hb, Finset.sum_eq_single ((negativeAxis ε).symm ⟨b, hb⟩) (fun i _ hi ↦ ?_)
          (by simp)]
        · simp
        · exact if_neg fun h ↦ hi (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h.symm)
      · rw [if_neg hb, Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ hb ?_]
        rw [h]
        exact (negativeAxis ε i).2
    | right r =>
      show planeProj p (_ + _) r = planeProj p (P u) r
      refine congrFun ?_ r
      simp only [map_add, map_sum, map_smul, hR, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl, smul_zero,
        Finset.sum_const_zero, zero_add, hPr, smul_smul, div_mul_cancel₀ _ hew]
  refine ⟨hk, P, ⟨fun u ↦ ?_, fun u w ↦ ?_, ?_, fun u w ↦ ?_, fun u hu ↦ ?_⟩, fun u hu hu0 ↦ ?_,
    hi⟩
  · funext i
    induction i using Fin.addCases with
    | left a => simp only [hPl]; split_ifs <;> rfl
    | right r =>
      show planeProj p (P (P u)) r = planeProj p (P u) r
      rw [hPr (P u), hPr, dotProduct_smul, he, smul_eq_mul, mul_one]
  · simp only [dotProduct, Fin.sum_univ_add, hPl]
    refine congrArg₂ _ (Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp) ?_
    simp only [← planeProj_apply, hPr, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two]
    ring
  · rw [hrange, finrank_span_eq_card hi, Fintype.card_fin]
  · have h2 : ∀ a, P u (Fin.castAdd 2 a) * (w - P w) (Fin.castAdd 2 a) = 0 := fun a ↦ by
      simp only [Pi.sub_apply, hPl]
      split_ifs <;> simp
    have hGe : G ((e ⬝ᵥ planeProj p u) • e) (planeProj p (w - P w)) = 0 := by
      rw [map_smul, _root_.smul_apply, heig, map_sub, hPr, dotProduct_sub, dotProduct_smul, he,
        smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero, mul_zero]
    constructor <;> rw [hH, hPr]
    · rw [hGe, zero_add, Finset.sum_eq_zero fun a _ ↦ by rw [h2 a, mul_zero], mul_zero]
    · rw [hG, hGe, zero_add, Finset.sum_eq_zero fun a _ ↦ by
        rw [mul_comm _ (P u _), h2 a, mul_zero],
        mul_zero]
  · rw [hH, hPr, map_smul, map_smul, _root_.smul_apply, heig, he]
    simp only [smul_eq_mul, mul_one, hPl]
    have hterm : ∀ a, ε a * ((if ε a < 0 then u (Fin.castAdd 2 a) else 0) *
        if ε a < 0 then u (Fin.castAdd 2 a) else 0) ≤ 0 := fun a ↦ by
      split_ifs with h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _)
      · simp
    by_cases h : e ⬝ᵥ planeProj p u = 0
    · obtain ⟨a, ha, hua⟩ : ∃ a, ε a < 0 ∧ u (Fin.castAdd 2 a) ≠ 0 := by
        by_contra! hne
        refine hu (funext fun i ↦ ?_)
        induction i using Fin.addCases with
        | left a => simpa [hPl] using hne a
        | right r => exact (congrFun (hPr u) r).trans (by simp [h])
      rw [h]
      simp only [zero_mul, zero_add]
      refine mul_neg_of_pos_of_neg two_pos (Finset.sum_neg' (fun a _ ↦ hterm a)
        ⟨a, Finset.mem_univ a, ?_⟩)
      simp [ha, mul_neg_of_neg_of_pos ha (mul_self_pos.2 hua)]
    · nlinarith [Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) ↦ hterm a,
        mul_neg_of_neg_of_pos hlam (mul_self_pos.2 h)]
  · have hu1 : e ⬝ᵥ planeProj p u = 0 := by
      have h := congrArg (planeProj p) hu
      rw [hPr, map_zero] at h
      exact (smul_eq_zero.1 h).resolve_right fun e0 ↦ by simp [e0] at he
    have hu2 : ∀ a, ε a < 0 → u (Fin.castAdd 2 a) = 0 := fun a ha ↦ by
      simpa [hPl, ha] using congrFun hu (Fin.castAdd 2 a)
    have hterm : ∀ a, ε a * (u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a)) =
        u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a) := fun a ↦ by
      rcases lt_or_ge (ε a) 0 with h | h
      · simp [hu2 a h]
      · rw [show ε a = 1 by rw [← hε a, abs_of_nonneg h], one_mul]
    rw [hH, Finset.sum_congr rfl fun a _ ↦ hterm a]
    by_cases hy : planeProj p u = 0
    · rw [hy, map_zero, zero_add]
      refine mul_pos two_pos (Finset.sum_pos' (fun a _ ↦ mul_self_nonneg _) ?_)
      by_contra! hne
      refine hu0 (funext fun i ↦ ?_)
      induction i using Fin.addCases with
      | left a =>
        exact mul_self_eq_zero.1
          (le_antisymm (hne a (Finset.mem_univ a)) (mul_self_nonneg _))
      | right r => exact congrFun hy r
    · have := hpos _ hu1 hy
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
        mul_self_nonneg (u (Fin.castAdd 2 a))
      linarith

/-- The index of signed squares over a positive form, framed by the axes of the negative
squares. -/
theorem isMorse_squaresMinimum (hε : ∀ a, |ε a| = 1) {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hpos : ∀ y, y ≠ 0 → 0 < G y y) {J : CriticalData (p + 2)}
    (hH : ∀ u v, J.hessian u v = G (planeProj p u) (planeProj p v) +
      2 * ∑ a, ε a * (u (Fin.castAdd 2 a) * v (Fin.castAdd 2 a)))
    (hlabel : J.label = exchangeRow ε) : J.IsMorse (negativeCount ε) := by
  have hk : negativeCount ε ≤ p + 2 := by have := negativeCount_le ε; omega
  set P := negativeProjection ε (0 : Fin 2 → ℝ)
  have hPl : ∀ u a, P u (Fin.castAdd 2 a) = if ε a < 0 then u (Fin.castAdd 2 a) else 0 :=
    fun u a ↦ by simp [P, negativeProjection]
  have hPr : ∀ u, planeProj p (P u) = 0 := fun u ↦
    funext fun r ↦ by simp [P, negativeProjection, planeProj]
  have hL : ∀ i : Fin (negativeCount ε), P (J.label (i.castLE hk)) =
      Pi.single (Fin.castAdd 2 (negativeAxis ε i).1) 1 := fun i ↦ funext fun x ↦ by
    rw [hlabel, exchangeRow_of_lt ε (a := i.castLE hk) i.2]
    induction x using Fin.addCases with
    | left b =>
      rw [hPl, Fin.append_left]
      by_cases hb : b = (negativeAxis ε i).1
      · subst hb
        simp [(negativeAxis ε i).2, Fin.castLE]
      · simp [hb, Fin.castLE]
    | right r =>
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      exact congrFun (hPr _) r
  have hi : LinearIndependent ℝ fun i : Fin (negativeCount ε) ↦ P (J.label (i.castLE hk)) := by
    simp only [hL]
    exact (Pi.linearIndependent_single_one (Fin (p + 2)) ℝ).comp _
      ((Fin.castAdd_injective p 2).comp (Subtype.val_injective.comp (negativeAxis ε).injective))
  have hrange : LinearMap.range P =
      Submodule.span ℝ (range fun i : Fin (negativeCount ε) ↦ P (J.label (i.castLE hk))) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ⟨_, rfl⟩))
    rintro _ ⟨u, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨fun i ↦ u (Fin.castAdd 2 (negativeAxis ε i).1), funext fun x ↦ ?_⟩
    simp only [hL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    induction x using Fin.addCases with
    | left b =>
      rw [hPl]
      simp only [(Fin.castAdd_injective p 2).eq_iff]
      by_cases hb : ε b < 0
      · rw [if_pos hb, Finset.sum_eq_single ((negativeAxis ε).symm ⟨b, hb⟩) (fun i _ hi ↦ ?_)
          (by simp)]
        · simp
        · exact if_neg fun h ↦ hi (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h.symm)
      · rw [if_neg hb, Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ hb ?_]
        rw [h]
        exact (negativeAxis ε i).2
    | right r =>
      rw [show P u (Fin.natAdd p r) = 0 from congrFun (hPr u) r]
      exact Finset.sum_eq_zero fun i _ ↦ if_neg (Fin.ne_of_val_ne (by simp; omega))
  refine ⟨hk, P, ⟨fun u ↦ ?_, fun u w ↦ ?_, ?_, fun u w ↦ ?_, fun u hu ↦ ?_⟩, fun u hu hu0 ↦ ?_,
    hi⟩
  · funext i
    induction i using Fin.addCases with
    | left a => simp only [hPl]; split_ifs <;> rfl
    | right r => exact (congrFun (hPr _) r).trans (congrFun (hPr _) r).symm
  · simp only [dotProduct, Fin.sum_univ_add, hPl]
    simp only [← planeProj_apply, hPr, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  · rw [hrange, finrank_span_eq_card hi, Fintype.card_fin]
  · constructor <;> rw [hH, hPr] <;> simp [hPl] <;>
      exact Finset.sum_eq_zero fun a _ ↦ by split_ifs <;> simp
  · rw [hH, hPr, map_zero, zero_add]
    simp only [hPl]
    obtain ⟨a, ha, hua⟩ : ∃ a, ε a < 0 ∧ u (Fin.castAdd 2 a) ≠ 0 := by
      by_contra! hne
      refine hu (funext fun i ↦ ?_)
      induction i using Fin.addCases with
      | left a => simpa [hPl] using hne a
      | right r => exact congrFun (hPr u) r
    refine mul_neg_of_pos_of_neg two_pos (Finset.sum_neg' (fun b _ ↦ ?_)
      ⟨a, Finset.mem_univ a, ?_⟩)
    · split_ifs with h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _)
      · simp
    · simp [ha, mul_neg_of_neg_of_pos ha (mul_self_pos.2 hua)]
  · have hu2 : ∀ a, ε a < 0 → u (Fin.castAdd 2 a) = 0 := fun a ha ↦ by
      simpa [hPl, ha] using congrFun hu (Fin.castAdd 2 a)
    have hterm : ∀ a, ε a * (u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a)) =
        u (Fin.castAdd 2 a) * u (Fin.castAdd 2 a) := fun a ↦ by
      rcases lt_or_ge (ε a) 0 with h | h
      · simp [hu2 a h]
      · rw [show ε a = 1 by rw [← hε a, abs_of_nonneg h], one_mul]
    rw [hH, Finset.sum_congr rfl fun a _ ↦ hterm a]
    have hsq := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
      mul_self_nonneg (u (Fin.castAdd 2 a))
    by_cases hy : planeProj p u = 0
    · rw [hy, map_zero, zero_add]
      refine mul_pos two_pos (Finset.sum_pos' (fun a _ ↦ mul_self_nonneg _) ?_)
      by_contra! hne
      refine hu0 (funext fun i ↦ ?_)
      induction i using Fin.addCases with
      | left a =>
        exact mul_self_eq_zero.1
          (le_antisymm (hne a (Finset.mem_univ a)) (mul_self_nonneg _))
      | right r => exact congrFun hy r
    · linarith [hpos _ hy]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The index of the sheared functions with squares** at their critical points. -/
theorem isMorse_exchange (hε : ∀ a, |ε a| = 1) {s : ℝ} (hs : |s| ≤ 1) {x : Fin (p + 2) → ℝ}
    (hd : fderiv ℝ (squaresHeight ε fun z ↦ sheared s (z 0) (z 1)) x = 0)
    {J : CriticalData (p + 2)}
    (hH : ∀ u v, J.hessian u v =
      fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ sheared s (z 0) (z 1))) x u v)
    (hlabel : J.label = exchangeRow ε) : J.IsMorse (negativeCount ε + 1) := by
  have hg : ContDiff ℝ ∞ fun z : Fin 2 → ℝ ↦ sheared s (z 0) (z 1) := by
    unfold CobordismGeneral.Sites.ExchangePlane.sheared CobordismGeneral.Sites.ExchangePlane.time
    fun_prop
  let σ : C(Unit, ℝ) := ContinuousMap.const _ s
  obtain ⟨-, hdg⟩ := eq_zero_of_fderiv_squaresHeight hg (fun a h ↦ by simpa [h] using hε a) hd
  have hz : planeProj p x = 0 := exchangeProfile_eq_zero_of_critical (σ := σ) (p := ()) hdg
  have hform := planeForm_exchangeProfile σ ()
  change ∀ x y : Coord 2,
    fderiv ℝ (fderiv ℝ fun z : Fin 2 → ℝ ↦ sheared s (z 0) (z 1)) 0 x y = _ at hform
  simp only [σ, ContinuousMap.const_apply] at hform
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  refine isMorse_squaresHeight hε (G := fderiv ℝ (fderiv ℝ fun z ↦ sheared s (z 0) (z 1)) 0)
    (fun u v ↦ by rw [hform, hform]; ring) ?_ (Or.inl ?_)
    (fun u v ↦ by rw [hH, fderiv_fderiv_squaresHeight hg, hz]) hlabel
  · simp only [hform]
    simp
    nlinarith [mul_nonneg (mul_self_nonneg s) (sub_nonneg.2 hs2), mul_self_nonneg s]
  · simp only [hform]
    simp
    nlinarith [mul_self_nonneg s, mul_nonneg (sub_nonneg.2 hs2) (neg_le_iff_add_nonneg.1 hs1),
      mul_nonneg (mul_self_nonneg s) (neg_le_iff_add_nonneg.1 hs1)]

end TangleGeneral.Values
