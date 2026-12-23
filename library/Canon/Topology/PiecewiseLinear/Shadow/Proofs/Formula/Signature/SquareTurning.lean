/-
Turnings along a polygon round one of its triangles.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChartOrientation

/-!
# Turnings along weighted polygons

Let weighted broken segments of a complex, each two triangles from a point `O`, balance at their
ends and stay where an injective function is at least as large as one.  Their turning is that of
the function round a value smaller than one, which is the turning along the one triangle through
that value.

## Main results

* `ShadowSignature.segTurn_sub_eq`: moving the middle.
* `ShadowSignature.turn3_eq_zero`: no turning round a point outside a triangle.
* `ShadowSignature.sum_segTurn_eq_turn3`: weighted polygons.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends HandleCalculus

namespace ShadowSignature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℂ}

/-- Round a value smaller than those on a segment a function turns as round zero, up to a
difference of the ends. -/
theorem segTurn_sub_eq {x y : V} {z : ℂ} (hF : ContinuousOn F (segment ℝ x y))
    (hz : ∀ u ∈ segment ℝ x y, ‖z‖ < ‖F u‖) :
    Complex.segTurn (fun u => F u - z) x y =
      Complex.segTurn F x y + ((1 - z / F y).arg - (1 - z / F x).arg) := by
  have h0 : ∀ u ∈ segment ℝ x y, F u ≠ 0 := fun u hu e => by
    have := hz u hu
    rw [e, norm_zero] at this
    exact (norm_nonneg z).not_gt this
  have hs : ∀ u ∈ segment ℝ x y, 1 - z / F u ∈ Complex.slitPlane := fun u hu => by
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have h : ‖z / F u‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 u hu))]; exact hz u hu
    have := (abs_le.1 (Complex.abs_re_le_norm (z / F u))).2
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hc : ContinuousOn (fun u => 1 - z / F u) (segment ℝ x y) :=
    continuousOn_const.sub (continuousOn_const.div hF h0)
  have e : EqOn (fun u => F u - z) (fun u => F u * (1 - z / F u)) (segment ℝ x y) := fun u hu => by
    have := h0 u hu
    field_simp
  rw [Complex.segTurn_congr e, Complex.segTurn_mul hF hc h0 fun u hu =>
      Complex.slitPlane_ne_zero (hs u hu),
    Complex.segTurn_eq (l := fun u => Complex.log (1 - z / F u)) subset_rfl (hc.clog hs)
      fun u hu => Complex.exp_log (Complex.slitPlane_ne_zero (hs u hu))]
  simp [Complex.log_im]

/-- An injective function does not turn round the value at a point outside a triangle. -/
theorem turn3_eq_zero {U : Set V} {y₀ p q r : V} (hF : ContinuousOn F U) (hinj : InjOn F U)
    (hy : y₀ ∈ U) (hU : convexHull ℝ {p, q, r} ⊆ U) (hout : y₀ ∉ convexHull ℝ ({p, q, r} : Set V)) :
    turn3 F y₀ p q r = 0 :=
  Complex.segTurn_triangle ((hF.mono hU).sub continuousOn_const) fun _ hx h =>
    hout (hinj (hU hx) hy (sub_eq_zero.1 h) ▸ hx)

variable [DecidableEq V] {L : SimplicialComplex ℝ V} {ι : Type*} {S : Finset ι}
  {w : ι → ℝ} {O : V} {P Q R : ι → V} {U : Set V} {y₀ : V} {t₁ : ι}

omit [DecidableEq V] in
/-- A point inside a triangle of a complex is in no other face with at most three points. -/
theorem notMem_convexHull_of_ne {s s₀ : Finset V} (hs : s ∈ L.faces) (hs₀ : s₀ ∈ L.faces)
    (hcard : s.card ≤ s₀.card) (hne : s ≠ s₀) (hy : y₀ ∈ openFace s₀) :
    y₀ ∉ convexHull ℝ (s : Set V) := fun h =>
  hne (Finset.eq_of_subset_of_card_le (face_subset_of_mem hs₀ hs hy h) hcard).symm

/-- **Weighted polygons.**  The turning along weighted polygons balanced at their ends is that
along the triangle through the point. -/
theorem sum_segTurn_eq_turn3 (hP : ∀ t ∈ S, ({O, P t, Q t} : Finset V) ∈ L.faces)
    (hR : ∀ t ∈ S, ({O, Q t, R t} : Finset V) ∈ L.faces) (hF : ContinuousOn F U)
    (hinj : InjOn F U) (hU : ∀ s ∈ L.faces, (∃ t ∈ S, s = {O, P t, Q t} ∨ s = {O, Q t, R t}) →
      convexHull ℝ (s : Set V) ⊆ U)
    (hwP : ∀ φ : V → ℝ, ∑ t ∈ S, w t * φ (P t) = 0)
    (hwR : ∀ φ : V → ℝ, ∑ t ∈ S, w t * φ (R t) = 0)
    (ht₁ : t₁ ∈ S) (hy : y₀ ∈ openFace ({O, P t₁, Q t₁} : Finset V))
    (hcard : ({O, P t₁, Q t₁} : Finset V).card = 3)
    (huniq : ∀ t ∈ S, ({O, P t, Q t} : Finset V) = {O, P t₁, Q t₁} → t = t₁)
    (hother : ∀ t ∈ S, ({O, Q t, R t} : Finset V) ≠ {O, P t₁, Q t₁})
    (hbig : ∀ t ∈ S, ∀ u ∈ segment ℝ (P t) (Q t) ∪ segment ℝ (Q t) (R t), ‖F y₀‖ < ‖F u‖) :
    ∑ t ∈ S, w t * (Complex.segTurn F (P t) (Q t) + Complex.segTurn F (Q t) (R t)) =
      w t₁ * turn3 F y₀ O (P t₁) (Q t₁) := by
  classical
  set G : V → ℂ := fun u => F u - F y₀
  set b : V → ℝ := fun u => (1 - F y₀ / F u).arg
  have hs₀ := hP t₁ ht₁
  have hy₀ : y₀ ∈ U := hU _ hs₀ ⟨t₁, ht₁, .inl rfl⟩ (openFace_subset_convexHull _ hy)
  have hsub₁ : ∀ t ∈ S, convexHull ℝ ({O, P t, Q t} : Set V) ⊆ U := fun t ht => by
    simpa using hU _ (hP t ht) ⟨t, ht, .inl rfl⟩
  have hsub₂ : ∀ t ∈ S, convexHull ℝ ({O, Q t, R t} : Set V) ⊆ U := fun t ht => by
    simpa using hU _ (hR t ht) ⟨t, ht, .inr rfl⟩
  have key : ∀ t ∈ S, w t * (Complex.segTurn F (P t) (Q t) + Complex.segTurn F (Q t) (R t)) =
      w t * (turn3 F y₀ O (P t) (Q t) + turn3 F y₀ O (Q t) (R t)) +
        (w t * (b (P t) - Complex.segTurn G O (P t)) -
          w t * (b (R t) + Complex.segTurn G (R t) O)) := by
    intro t ht
    have h₁ : segment ℝ (P t) (Q t) ⊆ U := (segment_subset_convexHull (by simp) (by simp)).trans
      (hsub₁ t ht)
    have h₂ : segment ℝ (Q t) (R t) ⊆ U := (segment_subset_convexHull (by simp) (by simp)).trans
      (hsub₂ t ht)
    have hout : y₀ ∉ segment ℝ O (Q t) := fun h => by
      have hpair : ({O, Q t} : Finset V).card ≤ 2 := Finset.card_le_two
      refine notMem_convexHull_of_ne (L.down_closed (hP t ht)
        (by simp [Finset.insert_subset_iff] : ({O, Q t} : Finset V) ⊆ {O, P t, Q t}) (by simp))
        hs₀ (by omega) (fun e => by rw [e] at hpair; omega) hy ?_
      rwa [Finset.coe_pair, convexHull_pair]
    have hsym : Complex.segTurn G (Q t) O = -Complex.segTurn G O (Q t) := by
      have hU' : segment ℝ O (Q t) ⊆ U := (segment_subset_convexHull (by simp) (by simp)).trans
        (hsub₁ t ht)
      exact Complex.segTurn_symm ((hF.mono hU').sub continuousOn_const) fun x hx e =>
        hout (hinj (hU' hx) hy₀ (sub_eq_zero.1 e) ▸ hx)
    have e₁ := segTurn_sub_eq (z := F y₀) (hF.mono h₁) fun u hu => hbig t ht u (.inl hu)
    have e₂ := segTurn_sub_eq (z := F y₀) (hF.mono h₂) fun u hu => hbig t ht u (.inr hu)
    simp only [turn3, G, b] at *
    linear_combination (-(w t)) * e₁ + (-(w t)) * e₂ - w t * hsym
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hwP fun u => b u - Complex.segTurn G O u, hwR fun u => b u + Complex.segTurn G u O, sub_zero,
    add_zero]
  refine (Finset.sum_eq_single t₁ (fun t ht hne => ?_) fun h => absurd ht₁ h).trans ?_
  · rw [turn3_eq_zero hF hinj hy₀ (hsub₁ t ht), turn3_eq_zero hF hinj hy₀ (hsub₂ t ht), add_zero,
      mul_zero]
    · simpa using notMem_convexHull_of_ne (hR t ht) hs₀ (hcard ▸ Finset.card_le_three)
        (hother t ht) hy
    · simpa using notMem_convexHull_of_ne (hP t ht) hs₀ (hcard ▸ Finset.card_le_three)
        (fun e => hne (huniq t ht e)) hy
  · rw [turn3_eq_zero hF hinj hy₀ (hsub₂ t₁ ht₁) (by
      simpa using notMem_convexHull_of_ne (hR t₁ ht₁) hs₀ (hcard ▸ Finset.card_le_three)
        (hother t₁ ht₁) hy), add_zero]

end ShadowSignature
