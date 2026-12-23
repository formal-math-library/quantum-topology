import Canon.Lemmas.TangleGeneral.SmoothFaces
import Canon.TangleGeneral.Generation.Proofs.Parameters
import Canon.TangleGeneral.Generation.Proofs.SmoothPart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Turns with a smooth starting direction

The members of the families of extrema and of pairs need starting directions smooth in the
parameter. A continuous family of turns is moved to one with smooth starting directions by adding
to it a small horizontal vector which fades along the turn, and scaling back to unit length. So
the families with smooth starting directions include in all of them by a weak equivalence.

## Main definitions

* `TangleGeneral.Generation.startVector`: the starting direction of a turn, as a vector.
* `TangleGeneral.Generation.smoothTurnSet`, `TangleGeneral.Generation.smoothSignedTurnSet`: the
  families of turns, or of turns with signs, with smooth starting directions.

## Main results

* `TangleGeneral.Generation.hasSmoothing_startVector`: the deformation.
* `TangleGeneral.Generation.isWeakEquivalence_smoothTurnSet_ι`,
  `TangleGeneral.Generation.isWeakEquivalence_smoothSignedTurnSet_ι`: the equivalences.
* `TangleGeneral.Generation.exists_direction_of_mem_smoothTurnSet`: the direction of a member.
-/

open CategoryTheory Metric HigherBord HigherTangle HigherCat
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {r k : ℕ}

/-- The starting direction of a turn, as a vector. -/
def startVector : C(Turn r k, EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) :=
  ⟨fun γ => (Turn.start γ).1,
    continuous_subtype_val.comp (continuous_subtype_val.comp Turn.start.continuous)⟩

/-- **The families of turns with smooth starting directions.** -/
abbrev smoothTurnSet (r k : ℕ) : SSet.Subcomplex (turnSet r k) :=
  smoothPart (startVector (r := r) (k := k))

/-- **The families of turns with signs with smooth starting directions.** -/
abbrev smoothSignedTurnSet (r k : ℕ) : SSet.Subcomplex (signedTurnSet r k) :=
  smoothPart ((startVector (r := r) (k := k)).comp
    (ContinuousMap.fst : C(Turn r k × Bool, Turn r k)))

/-- The orthogonal projection to the horizontal hyperplane. -/
def horizontalPart (r k : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)) :=
  (ℝ ∙ (upward r k : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))))ᗮ.starProjection

/-- The last coordinate of a horizontal part vanishes. -/
theorem horizontalPart_last (v : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) :
    horizontalPart r k v (Sum.inr (Fin.last k)) = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (Submodule.starProjection_apply_mem
      (ℝ ∙ (upward r k : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))))ᗮ v)
  simpa [horizontalPart, upward, EuclideanSpace.inner_single_left] using h

/-- Horizontal vectors are their horizontal parts. -/
theorem horizontalPart_eq_self {v : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))}
    (hv : v (Sum.inr (Fin.last k)) = 0) : horizontalPart r k v = v :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (by simp [upward, EuclideanSpace.inner_single_left, hv]))

/-- **Families of turns deform to smooth starting directions** relative to hyperplanes. -/
theorem hasSmoothing_startVector : HasSmoothing (startVector (r := r) (k := k)) := by
  intro l F x hx
  obtain ⟨G, hG, hnear, hGF⟩ := exists_isSmooth_near (g := fun s => startVector (x s))
    (startVector.comp x).continuous hx (ε := 1 / 2) (by norm_num)
  let w : ExtSimplex l → EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)) :=
    fun s => horizontalPart r k (G s) - startVector (x s)
  have hGc : Continuous G := by
    obtain ⟨G', hG', hG''⟩ := hG
    exact (hG'.continuous.comp continuous_subtype_val).congr hG''
  have hw : Continuous w :=
    ((horizontalPart r k).continuous.comp hGc).sub (startVector.comp x).continuous
  have hw₁ : ∀ s, ‖w s‖ < 1 := fun s => by
    have e : w s = horizontalPart r k (G s - startVector (x s)) := by
      rw [map_sub, horizontalPart_eq_self (v := startVector (x s)) (x s).2.1]
    rw [e]
    calc _ ≤ ‖G s - startVector (x s)‖ := Submodule.norm_starProjection_apply_le _ _
      _ < 1 := (hnear s).trans (by norm_num)
  let vec : (I × ExtSimplex l) × I → EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)) := fun p =>
    ((x p.1.2).1 p.2 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) +
      ((p.1.1 : ℝ) * (1 - (p.2 : ℝ))) • w p.1.2
  have hc : Continuous vec :=
    (continuous_subtype_val.comp
      ((continuous_subtype_val.comp (x.continuous.comp (continuous_snd.comp continuous_fst))).eval
        continuous_snd)).add
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).smul
        (hw.comp (continuous_snd.comp continuous_fst)))
  have hne : ∀ p, vec p ≠ 0 := fun p h => by
    have h₁ := norm_eq_of_mem_sphere ((x p.1.2).1 p.2)
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul] at h₁
    have h₂ : ‖(p.1.1 : ℝ) * (1 - (p.2 : ℝ))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg p.1.1.2.1 (sub_nonneg.2 p.2.2.2))]
      exact mul_le_one₀ p.1.1.2.2 (sub_nonneg.2 p.2.2.2) (by linarith [p.2.2.1])
    have h₃ := mul_le_of_le_one_left (norm_nonneg (w p.1.2)) h₂
    linarith [hw₁ p.1.2]
  let L : C(I × ExtSimplex l, C(I, sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1)) :=
    (⟨fun p => ⟨‖vec p‖⁻¹ • vec p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne p))⟩,
      ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hc).subtype_mk _⟩ :
        C((I × ExtSimplex l) × I, sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1)).curry
  have hL : ∀ p t, (L p t : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) =
      ‖vec (p, t)‖⁻¹ • vec (p, t) := fun _ _ => rfl
  have hunit : ∀ p t, vec (p, t) = ((x p.2).1 t : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) →
      L p t = (x p.2).1 t := fun p t h => Subtype.ext (by
    rw [hL, h, norm_eq_of_mem_sphere, inv_one, one_smul])
  have h₀ : ∀ p : I × ExtSimplex l,
      ((L p 0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k))) = 0 := fun p => by
    have hx0 : ((x p.2).1 0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 :=
      (x p.2).2.1
    have hs : startVector (x p.2) (Sum.inr (Fin.last k)) = 0 := hx0
    simp [hL, vec, w, hx0, hs, horizontalPart_last]
  have h₁ : ∀ p : I × ExtSimplex l, L p 1 = upward r k := fun p =>
    (hunit p 1 (by simp [vec])).trans (x p.2).2.2
  refine ⟨⟨fun p => ⟨L p, h₀ p, h₁ p⟩, L.continuous.subtype_mk _⟩, fun s => ?_, ?_,
    fun i hi t s hs => ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun t => hunit (0, s) t (by simp [vec]))
  · obtain ⟨G', hG', hG''⟩ := hG
    let c : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ :=
      fun y => y + (1 - ∑ j, y j) • (Pi.single 0 1)
    have hcs : ∀ y, ∑ j, c y j = 1 := fun y => by
      simp [c, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hval : ∀ s : ExtSimplex l, vec (((1 : I), s), (0 : I)) = horizontalPart r k (G s) :=
      fun s => by simp [vec, w, startVector, Turn.start]
    have hne' : ∀ y, horizontalPart r k (G' (c y)) ≠ 0 := fun y h => by
      refine hne (((1 : I), ⟨c y, hcs y⟩), (0 : I)) ?_
      rw [hval, ← hG'']
      exact h
    have hsm : ContDiff ℝ ∞ fun y => horizontalPart r k (G' (c y)) :=
      (horizontalPart r k).contDiff.comp (hG'.comp (by fun_prop))
    refine ⟨fun y => ‖horizontalPart r k (G' (c y))‖⁻¹ • horizontalPart r k (G' (c y)),
      ((hsm.norm ℝ hne').inv fun y => norm_ne_zero_iff.2 (hne' y)).smul hsm, fun s => ?_⟩
    change _ = (L (1, s) 0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)))
    rw [hL, hval]
    simp only [show c s.1 = s.1 by simp [c, s.2], hG'']
  · refine Subtype.ext (ContinuousMap.ext fun τ => hunit (t, s) τ ?_)
    have hw0 : w s = 0 := by
      simp only [w, hGF i hi s hs, sub_eq_zero]
      exact horizontalPart_eq_self (x s).2.1
    simp [vec, hw0]

/-- The families of turns with smooth starting directions form a Kan complex. -/
instance kanComplex_smoothTurnSet : SSet.KanComplex (smoothTurnSet r k : SSet.{0}) :=
  hasSmoothing_startVector.kanComplex_smoothPart

/-- The families of turns with signs with smooth starting directions form a Kan complex. -/
instance kanComplex_smoothSignedTurnSet : SSet.KanComplex (smoothSignedTurnSet r k : SSet.{0}) :=
  (hasSmoothing_startVector.prod_fst Bool).kanComplex_smoothPart

/-- **Smooth starting directions suffice for turns.** -/
theorem isWeakEquivalence_smoothTurnSet_ι (r k : ℕ) :
    Canon.IsWeakEquivalence (smoothTurnSet r k).ι :=
  hasSmoothing_startVector.isWeakEquivalence_smoothPart_ι

/-- **Smooth starting directions suffice for turns with signs.** -/
theorem isWeakEquivalence_smoothSignedTurnSet_ι (r k : ℕ) :
    Canon.IsWeakEquivalence (smoothSignedTurnSet r k).ι :=
  (hasSmoothing_startVector.prod_fst Bool).isWeakEquivalence_smoothPart_ι

/-- A family with smooth starting directions has a smooth direction of a line to be a member
over. -/
theorem exists_direction_of_mem_smoothTurnSet {L : SimplexCategoryᵒᵖ}
    (B : (smoothTurnSet 0 k : SSet.{0}).obj L) :
    ∃ u : (Fin (L.unop.len + 1) → ℝ) → Fin k → ℝ, ContDiff ℝ ∞ u ∧
      ∀ (s : ExtSimplex L.unop.len) i,
        ((Turn.start ((show C(ExtSimplex L.unop.len, Turn 0 k) from B.1) s)).1 :
          EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) = u s.1 i := by
  obtain ⟨G, hG, hG'⟩ := B.2
  exact ⟨fun y i => G y (Sum.inr i.castSucc),
    contDiff_pi.2 fun i => (contDiff_euclidean.1 hG) _,
    fun s i => congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
      v (Sum.inr i.castSucc)) (hG' s).symm⟩

end TangleGeneral.Generation
