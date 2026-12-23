/-
Tests of `Published3.reparametrizedLink`: the unit circle with another starting point and with
another speed; the identity and composites of changes of parametrization; every component keeps its
image and its direction, and the link stays in its isotopy class; two links in a normed space
differ by a change of parametrization exactly when their components have the same images and
directions, so the unit circle run backwards is no reparametrized unit circle.
-/
import Canon.Published3.Knot.Reparametrization
import Canon.Knot.Standard
import Canon.Lemmas.Knot.OrientedImage

namespace Published3.ReparametrizationSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Examples -/

/-- Example.  The unit circle `(cos t, sin t, 0)` started a quarter turn later is the curve
`(-sin t, cos t, 0)`. -/
theorem reparametrizedLink_unknot_quarterTurn
    (hφ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun t : ℝ => t + Real.pi / 2)
    (hpos : ∀ (_ : Fin 1) (t : ℝ), 0 < deriv (fun t : ℝ => t + Real.pi / 2) t)
    (hper : ∀ (_ : Fin 1) (t : ℝ),
      t + 2 * Real.pi + Real.pi / 2 = t + Real.pi / 2 + 2 * Real.pi) (t : ℝ) :
    reparametrizedLink Knot.unknot (fun _ t => t + Real.pi / 2) hφ hpos hper 0 t =
      !₂[-Real.sin t, Real.cos t, 0] := by
  show Knot.unknotCurve (t + Real.pi / 2) = _
  simp [Knot.unknotCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem hasDerivAt_add_half_sin (t : ℝ) :
    HasDerivAt (fun t : ℝ => t + Real.sin t / 2) (1 + Real.cos t / 2) t :=
  (hasDerivAt_id t).add ((Real.hasDerivAt_sin t).div_const 2)

/-- Example.  The Hopf link with its first component left as it is and its second one run with the
speed `1 + cos t / 2`: after a quarter of the time the second component is at the angle
`π / 2 + 1 / 2`. -/
theorem exists_reparametrizedLink_hopfLink :
    ∃ (φ : Fin 2 → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
      (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi),
      (∀ t, φ 0 t = t) ∧ (∀ t, φ 1 t = t + Real.sin t / 2) ∧
        reparametrizedLink Knot.hopfLink φ hφ hpos hper 0 (Real.pi / 2) = !₂[0, 1, 0] ∧
          reparametrizedLink Knot.hopfLink φ hφ hpos hper 1 (Real.pi / 2) =
            !₂[1 - Real.sin (1 / 2), 0, Real.cos (1 / 2)] := by
  refine ⟨![fun t => t, fun t => t + Real.sin t / 2], ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_id.add (Real.contDiff_sin.div_const 2)
  · intro i t
    fin_cases i
    · show 0 < deriv (fun t : ℝ => t) t
      simp
    · show 0 < deriv (fun t : ℝ => t + Real.sin t / 2) t
      rw [(hasDerivAt_add_half_sin t).deriv]
      linarith [Real.neg_one_le_cos t]
  · intro i t
    fin_cases i
    · rfl
    · show t + 2 * Real.pi + Real.sin (t + 2 * Real.pi) / 2 = t + Real.sin t / 2 + 2 * Real.pi
      rw [Real.sin_add_two_pi]
      ring
  · show Knot.hopfCurve 0 (Real.pi / 2) = _
    simp [Knot.hopfCurve]
  · show Knot.hopfCurve 1 (Real.pi / 2 + Real.sin (Real.pi / 2) / 2) = _
    rw [Real.sin_pi_div_two, add_comm]
    simp [Knot.hopfCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, sub_eq_add_neg]

/-! ### First properties -/

/-- Property.  The identity of the circle changes nothing. -/
theorem reparametrizedLink_id (L : Knot.Link I M n) :
    reparametrizedLink L (fun _ t => t) (fun _ => contDiff_id) (fun _ _ => by simp)
      (fun _ _ => rfl) = L :=
  Knot.Link.ext fun _ _ => rfl

/-- Property.  A change of parametrization by `φ` followed by one by `ψ` is the change by the
composite `φ ∘ ψ`. -/
theorem reparametrizedLink_comp (L : Knot.Link I M n) (φ ψ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ' : ∀ i t, 0 < deriv (φ i) t)
    (hφp : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψ' : ∀ i t, 0 < deriv (ψ i) t)
    (hψp : ∀ i t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi) :
    ∃ (h₁ : ∀ i, ContDiff ℝ ∞ fun t => φ i (ψ i t)) (h₂ : ∀ i t, 0 < deriv (fun t => φ i (ψ i t)) t)
      (h₃ : ∀ i t, φ i (ψ i (t + 2 * Real.pi)) = φ i (ψ i t) + 2 * Real.pi),
      reparametrizedLink (reparametrizedLink L φ hφ hφ' hφp) ψ hψ hψ' hψp =
        reparametrizedLink L (fun i t => φ i (ψ i t)) h₁ h₂ h₃ := by
  refine ⟨fun i => (hφ i).comp (hψ i), fun i t => ?_, fun i t => by rw [hψp, hφp],
    Knot.Link.ext fun _ _ => rfl⟩
  have h : HasDerivAt (fun t => φ i (ψ i t)) (deriv (φ i) (ψ i t) * deriv (ψ i) t) t :=
    HasDerivAt.comp t ((hφ i).differentiable (by simp) _).hasDerivAt
      ((hψ i).differentiable (by simp) _).hasDerivAt
  rw [h.deriv]
  exact mul_pos (hφ' i _) (hψ' i t)

/-- Property.  Every component keeps its image. -/
theorem range_reparametrizedLink (L : Knot.Link I M n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (i : Fin n) :
    Set.range (reparametrizedLink L φ hφ hpos hper i) = Set.range (L i) := by
  have h := (L.component i).carrier_reparam (fun _ => φ i) (fun _ => hφ i) (fun _ => hpos i)
    fun _ => hper i
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨φ i t, rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨_, s, hs⟩ := Knot.Link.mem_carrier.1 (h.symm.subset (Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩))
    exact ⟨s, hs⟩

/-- Property.  A reparametrized link is isotopic to the original one. -/
theorem isotopic_reparametrizedLink (L : Knot.Link I M n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    L.IsotopicB (reparametrizedLink L φ hφ hpos hper) :=
  L.isotopic_reparam φ hφ hpos hper

/-! ### Oriented links as images with directions -/

/-- Property.  The velocity of a reparametrized component is a positive multiple of the velocity of
the component at the same point: the directions are kept. -/
theorem deriv_reparametrizedLink (L : Knot.Link 𝓘(ℝ, F) F n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (i : Fin n) (t : ℝ) :
    deriv (reparametrizedLink L φ hφ hpos hper i) t = deriv (φ i) t • deriv (L i) (φ i t) :=
  (HasDerivAt.scomp t ((L.contDiff i).differentiable (by simp) _).hasDerivAt
    ((hφ i).differentiable (by simp) _).hasDerivAt).deriv

/-- The source's other description of oriented knots.  Two links in a normed space differ by a
change of parametrization exactly when corresponding components have the same image and, at some
common point, the same direction. -/
theorem exists_eq_reparametrizedLink_iff (L L' : Knot.Link 𝓘(ℝ, F) F n) :
    (∃ (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
      (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi),
        L' = reparametrizedLink L φ hφ hpos hper) ↔
      ∀ i, Set.range (L' i) = Set.range (L i) ∧
        ∃ s t, L' i s = L i t ∧ ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L i) t := by
  constructor
  · rintro ⟨φ, hφ, hpos, hper, rfl⟩ i
    exact ⟨range_reparametrizedLink L φ hφ hpos hper i, 0, φ i 0, rfl, deriv (φ i) 0, hpos i 0,
      deriv_reparametrizedLink L φ hφ hpos hper i 0⟩
  · intro h
    choose φ hφ hpos hper hL using fun i => Knot.Link.exists_reparam_of_range_subset
      (L.contDiff i) (L.periodic i) (L.deriv_ne_zero i) (fun _ _ h => (L.injective h).2)
      (L'.contDiff i) (L'.periodic i) (L'.deriv_ne_zero i) (fun _ _ h => (L'.injective h).2)
      (h i).1.subset (h i).2
    exact ⟨φ, hφ, hpos, hper, Knot.Link.ext hL⟩

/-- Non-example.  The unit circle run backwards, `(cos t, -sin t, 0)`, has the image of the unit
circle but is no reparametrized unit circle: only diffeomorphisms that preserve the orientation are
allowed. -/
theorem reverse_unknot_ne_reparametrizedLink (φ : Fin 1 → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    Set.range (Knot.unknot.reverse 0) = Set.range (Knot.unknot 0) ∧
      Knot.unknot.reverse ≠ reparametrizedLink Knot.unknot φ hφ hpos hper := by
  refine ⟨Set.Subset.antisymm ?_ ?_, fun h => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨-t, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨-t, congrArg (Knot.unknot 0) (neg_neg t)⟩
  · have hc : ∀ t, Knot.unknotCurve (-t) = Knot.unknotCurve (φ 0 t) := fun t =>
      congrArg (fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
        K 0 t) h
    have h1 : HasDerivAt (fun t => Knot.unknotCurve (-t))
        ((-1 : ℝ) • !₂[-Real.sin (-0), Real.cos (-0), 0]) 0 :=
      HasDerivAt.scomp (0 : ℝ) (Knot.hasDerivAt_unknotCurve (-0)) (hasDerivAt_neg 0)
    have h2 : HasDerivAt (fun t => Knot.unknotCurve (φ 0 t))
        (deriv (φ 0) 0 • !₂[-Real.sin (φ 0 0), Real.cos (φ 0 0), 0]) 0 :=
      HasDerivAt.scomp (0 : ℝ) (Knot.hasDerivAt_unknotCurve (φ 0 0))
        ((hφ 0).differentiable (by simp) _).hasDerivAt
    have e := h1.unique (by rwa [show (fun t => Knot.unknotCurve (-t)) = _ from funext hc])
    have e1 : Real.cos (φ 0 0) = 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hc 0)
      simpa [Knot.unknotCurve] using this.symm
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    simp [e1] at e2
    linarith [hpos 0 0]

end Published3.ReparametrizationSanity
