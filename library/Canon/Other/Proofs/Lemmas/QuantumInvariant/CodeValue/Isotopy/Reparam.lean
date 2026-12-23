import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Parameters and numbering of the curves do not matter

Transverse families have one value whatever the parameters of their curves, in either
direction, and whatever the order of the curves.

## Main results

* `CodeValue.IsCurveValue.congr_range`: curves with the same points;
* `CodeValue.IsCurveValue.comp_equiv`: curves numbered in another order.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

/-- Multiples of two vectors spanning a plane form a positive frame exactly if the product of the
factors has the sign of the frame. -/
theorem isPositiveFrame_pair_smul_iff
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : Submodule.span ℝ {v, w} = ⊤) {α β : ℝ} (hα : α ≠ 0)
    (hβ : β ≠ 0) :
    IsPositiveFrame o (![α • v, β • w] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      (0 < α * β ↔ IsPositiveFrame o (![v, w] ∘ Fin.cast finrank_euclideanSpace_fin)) := by
  induction o using Module.Ray.ind with | h f hf =>
  have c : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin (𝕜 := ℝ)
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_rayOfNeZero]
  set x := ![v, w] ∘ Fin.cast c
  have hx : f x ≠ 0 := by
    have hs : ⊤ ≤ Submodule.span ℝ (range x) := by
      rw [show range x = range ![v, w] from (finCongr c).surjective.range_comp _,
        Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        ← insert_eq, h]
    have hb := (f.map_basis_ne_zero_iff
      (basisOfTopLeSpanOfCardEqFinrank x hs (Fintype.card_fin _))).2 hf
    rwa [coe_basisOfTopLeSpanOfCardEqFinrank] at hb
  have e : ![α • v, β • w] ∘ Fin.cast c =
      fun i => (![α, β] ∘ Fin.cast c) i • x i := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp [x]
  have hprod : ∏ i, (![α, β] ∘ Fin.cast c) i = ∏ i, ![α, β] i :=
    Fintype.prod_equiv (finCongr c) _ _ fun i => rfl
  rw [e, f.map_smul_univ, smul_eq_mul, hprod, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases lt_or_gt_of_ne (mul_ne_zero hα hβ) with hn | hp
  · simp [hn.not_gt, mul_pos_iff, hn, hx.le_iff_lt, not_lt]
  · simp [hp]

namespace CodeValue

universe u

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
  {a a' : Fin m → SimpleClosedCurve (𝓡 2) F} {b b' : Fin m' → SimpleClosedCurve (𝓡 2) F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity after a change of parameter. -/
theorem velocity_of_comp {c c' : SimpleClosedCurve (𝓡 2) F} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (h : ∀ t, c (u t) = c' t) (t : ℝ) :
    c'.velocity t = deriv u t • c.velocity (u t) := by
  have hc := curveVelocity_comp (I := 𝓡 2) (γ := c.toFun)
    (c.contMDiff_toFun.mdifferentiableAt (by simp) (x := u t)) (hu t)
  rw [show c.toFun ∘ u = c'.toFun from funext h] at hc
  exact hc

/-- A curve running inside another is a change of its parameter, of degree one or minus one. -/
theorem exists_reparam [T2Space F] {c c' : SimpleClosedCurve (𝓡 2) F}
    (h : c'.range ⊆ c.range) :
    ∃ (u : ℝ → ℝ) (R : Bool), (∀ t, c (u t) = c' t) ∧ Differentiable ℝ u ∧ Bijective u ∧
      (∀ t, deriv u t ≠ 0 ∧ (R = true ↔ deriv u t < 0)) ∧
      (∀ s t, u s < u t ↔ if R then t < s else s < t) ∧
      (∀ s t, |u s - u t| < 1 → |s - t| < 1) ∧
      ∀ t, u (t + 1) = u t + if R then -1 else 1 := by
  obtain ⟨u, d, hu, hus, hd, hshift⟩ := exists_reparam_of_range_subset (I := 𝓡 2)
    c'.contMDiff_toFun c.contMDiff_toFun c'.periodic c.periodic c'.immersion c.immersion
    c'.injective_mod c.injective_mod h
  have hdiff : Differentiable ℝ u := hus.differentiable (by simp)
  have hsurj : d = 1 ∨ d = -1 → Surjective u := fun hd1 y => by
    have hint : ∀ z : ℤ, u z = u 0 + z * d := fun z => by
      induction z with
      | zero => simp
      | succ k ih => push_cast at ih ⊢; rw [hshift, ih]; ring
      | pred k ih =>
        push_cast at ih ⊢
        have := hshift (-(k : ℝ) - 1)
        rw [sub_add_cancel] at this
        linarith [ih]
    set N : ℤ := ⌊y - u 0⌋
    have h₁ := Int.floor_le (y - u 0)
    have h₂ := Int.lt_floor_add_one (y - u 0)
    rcases hd1 with rfl | rfl
    · exact mem_range.1 (intermediate_value_univ (N : ℝ) ((N + 1 : ℤ) : ℝ) hus.continuous
        ⟨by rw [hint]; linarith, by rw [hint]; push_cast; linarith⟩)
    · exact mem_range.1 (intermediate_value_univ ((-N : ℤ) : ℝ) ((-(N + 1) : ℤ) : ℝ) hus.continuous
        ⟨by rw [hint]; push_cast; linarith, by rw [hint]; push_cast; linarith⟩)
  rcases hd with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
  · have hm := strictMono_of_deriv_pos hpos
    refine ⟨u, false, hu, hdiff, ⟨hm.injective, hsurj (.inl rfl)⟩,
      fun t => ⟨(hpos t).ne', by simp [(hpos t).le]⟩, fun s t => by simp [hm.lt_iff_lt],
      fun s t hst => ?_, fun t => by simpa using hshift t⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hst
    refine abs_sub_lt_iff.2 ⟨not_le.1 fun hh => ?_, not_le.1 fun hh => ?_⟩
    · have := hm.monotone (show t + 1 ≤ s by linarith)
      rw [hshift] at this
      linarith
    · have := hm.monotone (show s + 1 ≤ t by linarith)
      rw [hshift] at this
      linarith
  · have hm := strictAnti_of_deriv_neg hneg
    refine ⟨u, true, hu, hdiff, ⟨hm.injective, hsurj (.inr rfl)⟩,
      fun t => ⟨(hneg t).ne, by simp [hneg t]⟩, fun s t => by simp [hm.lt_iff_gt],
      fun s t hst => ?_, fun t => by simpa using hshift t⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hst
    refine abs_sub_lt_iff.2 ⟨not_le.1 fun hh => ?_, not_le.1 fun hh => ?_⟩
    · have := hm.antitone (show t + 1 ≤ s by linarith)
      rw [hshift] at this
      linarith
    · have := hm.antitone (show s + 1 ≤ t by linarith)
      rw [hshift] at this
      linarith

variable {k : Type u} [Field k] {E : CodeValue k}

/-- Curves with the same points, in any parameters, have a layout with the same value. -/
theorem IsCurveLayout.exists_reparametrised [T2Space F] {L : Layout m' m n}
    (h : IsCurveLayout o a b L) (hab : ∀ i j, (a j).IsTransverse (b i))
    (hra : ∀ j, (a' j).range = (a j).range) (hrb : ∀ i, (b' i).range = (b i).range) :
    ∃ L' : Layout m' m n, IsCurveLayout o a' b' L' ∧ L'.value E = L.value E := by
  choose U R' hU hUd hUb hUsgn hUlt hUspan _ using fun j => exists_reparam (hra j).le
  choose W R hW hWd hWb hWsgn hWlt hWspan _ using fun i => exists_reparam (hrb i).le
  choose tA htA using fun p => (hUb (L.lowerCircle p)).2 (L.lowerTime p)
  choose tB htB using fun p => (hWb (L.upperCircle p)).2 (L.upperTime p)
  have hA : ∀ p, a' (L.lowerCircle p) (tA p) = a (L.lowerCircle p) (L.lowerTime p) := fun p => by
    rw [← hU, htA]
  have hB : ∀ p, b' (L.upperCircle p) (tB p) = b (L.upperCircle p) (L.upperTime p) := fun p => by
    rw [← hW, htB]
  let L' : Layout m' m n := ⟨L.upperCircle, L.lowerCircle, tB, tA,
    fun p => L.isPositive p ^^ (R (L.upperCircle p) ^^ R' (L.lowerCircle p))⟩
  refine ⟨L', ⟨⟨fun p q hpq he => ?_, fun p q hpq he => ?_⟩, fun p => ?_, fun i j s t hst => ?_,
    fun p q hp hq he => ?_, fun p => ?_, fun p q hpq => ?_, fun p q hpq => ?_⟩,
    Layout.value_eq_of_reversal h.isSimple rfl rfl R R' (fun p => rfl) (fun p q hpq hlt => ?_)
      fun p q hpq hlt => ?_⟩
  · refine h.isSimple.1 p q hpq ?_
    rw [← htB p, ← htB q, show tB p = tB q from he, show L.upperCircle p = L.upperCircle q from hpq]
  · refine h.isSimple.2 p q hpq ?_
    rw [← htA p, ← htA q, show tA p = tA q from he, show L.lowerCircle p = L.lowerCircle q from hpq]
  · exact (hB p).trans ((h.eq_point p).trans (hA p).symm)
  · obtain ⟨p, hi, hj, hp⟩ := h.exists_crossing i j (W i s) (U j t) (by rw [hW, hU, hst])
    refine ⟨p, hi, hj, ?_⟩
    have := hB p
    rw [hi, hp, hW] at this
    exact this
  · refine h.injective p q hp hq ?_
    have h₁ := hB q
    rw [← show L.upperCircle p = L.upperCircle q from hp] at h₁
    rw [← hB p, ← h₁]
    exact he
  · change (L.isPositive p ^^ (R (L.upperCircle p) ^^ R' (L.lowerCircle p))) = true ↔
      IsPositiveFrame (o.orient (a' (L.lowerCircle p) (tA p))) _
    rw [velocity_of_comp (hUd _) (hU _), velocity_of_comp (hWd _) (hW _), hA, htA, htB,
      isPositiveFrame_pair_smul_iff (hab _ _ _ _ (h.eq_point p).symm) (hUsgn _ _).1 (hWsgn _ _).1,
      ← h.isPositive_iff]
    obtain ⟨hα, hα'⟩ := hUsgn (L.lowerCircle p) (tA p)
    obtain ⟨hβ, hβ'⟩ := hWsgn (L.upperCircle p) (tB p)
    have hprod : 0 < deriv (U (L.lowerCircle p)) (tA p) * deriv (W (L.upperCircle p)) (tB p) ↔
        (R' (L.lowerCircle p) = R (L.upperCircle p)) := by
      rcases lt_or_gt_of_ne hα with h₁ | h₁ <;> rcases lt_or_gt_of_ne hβ with h₂ | h₂ <;>
        simp [mul_pos_iff, h₁, h₂, h₁.not_gt, h₂.not_gt, Bool.eq_iff_iff, hα', hβ']
    rw [hprod]
    cases R' (L.lowerCircle p) <;> cases R (L.upperCircle p) <;> cases L.isPositive p <;> simp
  · refine hWspan (L.upperCircle p) _ _ ?_
    have := h.upper_lt p q hpq
    rw [← htB p, ← htB q, ← show L.upperCircle p = L.upperCircle q from hpq] at this
    exact this
  · refine hUspan (L.lowerCircle p) _ _ ?_
    have := h.lower_lt p q hpq
    rw [← htA p, ← htA q, ← show L.lowerCircle p = L.lowerCircle q from hpq] at this
    exact this
  · rw [← htB p, ← htB q, ← show L.upperCircle p = L.upperCircle q from hpq] at hlt
    exact (hWlt _ _ _).1 hlt
  · rw [← htA p, ← htA q, ← show L.lowerCircle p = L.lowerCircle q from hpq] at hlt
    exact (hUlt _ _ _).1 hlt

/-- The value only depends on the points of the curves. -/
theorem IsCurveValue.congr_range [T2Space F] {z : k}
    (h : IsCurveValue E o a b z) (hab : ∀ i j, (a j).IsTransverse (b i))
    (hra : ∀ j, (a' j).range = (a j).range) (hrb : ∀ i, (b' i).range = (b i).range) :
    IsCurveValue E o a' b' z := by
  obtain ⟨_, _, _, _, _, _, hc, rfl⟩ := h
  obtain ⟨L, hL, hv⟩ := hc.exists_isCurveLayout
  obtain ⟨L', hL', hv'⟩ := hL.exists_reparametrised (E := E) hab hra hrb
  rw [← hv, show E.value L.code = L.value E from rfl, ← hv']
  exact hL'.isCurveValue

/-- The value does not depend on the order of the curves of either family. -/
theorem IsCurveValue.comp_equiv {l l' : ℕ} {z : k} (h : IsCurveValue E o a b z)
    (σ : Fin l ≃ Fin m) (τ : Fin l' ≃ Fin m') : IsCurveValue E o (a ∘ σ) (b ∘ τ) z := by
  obtain ⟨n, upper, lower, s, tA, tB, hc, rfl⟩ := h
  refine ⟨n, upper ∘ τ, lower ∘ σ, s, tA, tB, ⟨hc.mem_Ico,
    fun p => τ.bijective.existsUnique_iff.1 (hc.existsUnique_upper p),
    fun p => σ.bijective.existsUnique_iff.1 (hc.existsUnique_lower p),
    fun i => hc.pairwise_upper _, fun j => hc.pairwise_lower _,
    fun i j => hc.eq_point _ _, fun i j => hc.existsUnique_crossing _ _,
    fun i j => hc.isPositive_iff _ _⟩, ?_⟩
  have hc' : CrossingCode.IsSimple ⟨upper, lower, s⟩ :=
    hc.isSimple (c := ⟨upper, lower, s⟩)
  exact E.value_equiv ⟨upper, lower, s⟩ _ (Equiv.refl _) τ.symm σ.symm hc'
    (fun i => by simp) (fun j => by simp) fun p => rfl

end CodeValue

end Canon

end
