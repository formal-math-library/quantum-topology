/-
Tests for the coordinates near cusps.
-/
import Canon.Lemmas.Links2.Cusp.ChartLink
import Canon.Published2.Cusp.Chart
import Canon.Teichmuller.Decorated.Sanity

/-!
# Tests for the coordinates near cusps

* Example: the group of level two has the quotient of the plane without `0` and `1`, and the width
  of its cusp at `∞` is `2`.
* Example: the quotient by a group of translations is a disc without its centre.  Its only cusp is
  `∞`, and the width is the length of the shortest translation.
* A function is a coordinate near a cusp if and only if high points are identified by the multiples
  of the width alone, and the images of the horoballs are the punctured neighbourhoods of the cusp.
* On a punctured surface with a hyperbolic metric of finite area these are the coordinates of
  `Teichmuller.IsCuspCoordinate`, and there is one at each puncture.
-/

namespace Published2.Cusp.ChartSanity

open UpperHalfPlane Filter Topology Teichmuller Function.Periodic
open Hyperbolic.Pleated Surface Surface.PointPush FareySet.Modular
open Teichmuller.FiniteAreaSanity Teichmuller.DecoratedSanity
open scoped MatrixGroups

/-- The parameter is the coordinate of the quotient by the translations by multiples of `h`. -/
theorem isChart_qParam_iff {h : ℝ} (hh : 0 < h) (h' : ℝ) (x : ℂ) :
    IsChart (fun z : ℍ => qParam h z) x 1 h' ↔ x = 0 ∧ h' = h := by
  have H : IsChart (fun z : ℍ => qParam h z) 0 1 h :=
    ⟨hh, .refl ℂ, trivial, rfl, .of_forall fun z => ⟨trivial, by rw [one_smul]; rfl⟩⟩
  exact ⟨fun H' => H'.unique H, by rintro ⟨rfl, rfl⟩; exact H⟩

/-- The matrix moves the cusp. -/
theorem isChart_smul {h : ℝ} (hh : 0 < h) (σ : SL(2, ℝ)) :
    IsChart (fun z : ℍ => qParam h (σ⁻¹ • z : ℍ)) 0 σ h :=
  ⟨hh, .refl ℂ, trivial, rfl, .of_forall fun z => ⟨trivial, by
    change qParam h (σ⁻¹ • σ • z : ℍ) = _
    rw [inv_smul_smul]⟩⟩

/-- A group of translations has no cusp at `0`. -/
theorem not_isChart_turn (x : ℂ) (h : ℝ) : ¬ IsChart (fun z : ℍ => qParam 1 z) x turn h := by
  intro H
  obtain ⟨A, hA⟩ := H.eventually_eq_iff
  obtain ⟨y, hAy, hy⟩ : ∃ y : ℝ, A ≤ y ∧ 0 < y :=
    ⟨max A 1, le_max_left _ _, one_pos.trans_le (le_max_right _ _)⟩
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  let w : ℍ := ⟨⟨h, y⟩, hy⟩
  obtain ⟨n, hn⟩ := (qParam_eq_iff one_ne_zero).1 ((hA w z hAy hAy).2
    ⟨1, Complex.ext (by simp [z, w]) (by simp [z, w])⟩)
  rw [coe_turn_smul, coe_turn_smul] at hn
  have h0 : 0 < h := H.1
  have h1 := congrArg Complex.im hn
  simp [z, w, Complex.div_im, Complex.normSq_apply] at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 hy.ne')
    ((div_eq_div_iff (by positivity) (by positivity)).1 h1)
  nlinarith

/-- The parameter is a coordinate near a cusp if and only if high points are identified by the
translations by the multiples of the width alone, and the images of the horoballs are the punctured
neighbourhoods of the cusp. -/
theorem isChart_iff_horoballs {X : Type*} [TopologicalSpace X] {p : ℍ → X} (hc : Continuous p)
    (ho : IsOpenMap p) (x : X) (σ : SL(2, ℝ)) {h : ℝ} (hh : 0 < h) :
    IsChart p x σ h ↔
      (∃ A : ℝ, ∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
        (p (σ • z) = p (σ • w) ↔ ∃ n : ℤ, (z : ℂ) = w + n * h)) ∧
      map (fun z => p (σ • z)) atImInfty = 𝓝[≠] x :=
  isChart_iff hc ho hh

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {p : ℍ → S} {ι : S → X} {g n : ℕ}

/-- For a metric of finite area on a punctured surface these are the coordinates at the cusps that
the decorated Teichmüller space uses. -/
theorem isChart_iff_isCuspCoordinate (hp : IsFiniteAreaUniformization p)
    (hι : IsPuncturedSurface ι g n) (q : Puncture ι) (σ : SL(2, ℝ)) :
    IsChart (ι ∘ p) q.1 σ 1 ↔ IsCuspCoordinate ι p q σ := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  rw [isChart_iff_isCuspChart hΔ hι.2.1 q.2]
  exact ⟨fun H => H.isCuspCoordinate hΔ, fun H => H.isCuspChart hΔ hι hp⟩

/-- A metric of finite area on a punctured surface has a cusp at every puncture. -/
theorem exists_isChart (hp : IsFiniteAreaUniformization p) (hι : IsPuncturedSurface ι g n)
    (q : Puncture ι) : ∃ σ, IsChart (ι ∘ p) q.1 σ 1 := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  obtain ⟨D, hD, hDs, hDf⟩ := hp.exists_measurableSet
  obtain ⟨σ, hσ⟩ := hΔ.exists_isCuspChart hι hD hDs hDf q.2
  exact ⟨σ, (isChart_iff_isCuspChart hΔ hι.2.1 q.2).2 hσ⟩

/-- The group of level two has a cusp of width `2` at infinity. -/
theorem isChart_planeProj_iff (h : ℝ) :
    IsChart (incl ∘ planeProj) OnePoint.infty 1 h ↔ h = 2 := by
  have H : IsChart (incl ∘ planeProj) OnePoint.infty 1 2 := by
    obtain ⟨-, e, hx, hx0, he⟩ := (isChart_iff_isCuspCoordinate
      isFiniteAreaUniformization_planeProj isPuncturedSurface_incl inftyPuncture inftyCoord).2
        isCuspCoordinate_infty
    obtain ⟨A, hA⟩ := (atImInfty_mem _).1 he
    refine ⟨two_pos, e, hx, hx0, (atImInfty_mem _).2 ⟨2 * A, fun z hz => ?_⟩⟩
    have h1 : (z : ℂ) = 2 * (inftyCoord⁻¹ • z : ℍ) := by
      rw [← coe_inftyCoord_smul, smul_inv_smul]
    have h2 : z.im = 2 * (inftyCoord⁻¹ • z).im := by simpa using congrArg Complex.im h1
    have h3 := hA (inftyCoord⁻¹ • z) (by linarith)
    rw [Set.mem_ofPred_eq, smul_inv_smul] at h3
    rw [Set.mem_ofPred_eq, one_smul]
    refine ⟨h3.1, h3.2.trans ?_⟩
    rw [qParam, qParam, h1]
    congr 1
    push_cast
    ring
  exact ⟨fun H' => (H'.unique H).2, by rintro rfl; exact H⟩

end Published2.Cusp.ChartSanity
