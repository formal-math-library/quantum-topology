import Canon.CobordismGeneral.Generation.Proofs.Legs.StarSqueeze
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.TangleGeneral.Generation.Proofs.OpenCurve

/-!
# Smooth points of a star profile

When the profile of a star fold over an extended simplex is the restriction of a smooth function
and a level is smooth, the point of the fold at that level is smooth, by the implicit function
theorem: the profile rises there.  So the points of a star profile and the times of its two sides
are smooth, and intervals squeezed onto them are intervals of families of tangles.

## Main definitions

* `TangleGeneral.Higher.IsSmoothProfile`: the profile extends smoothly.

## Main results

* `TangleGeneral.Higher.isSmooth_of_eventuallyEq`: smoothness is local on extended simplices.
* `TangleGeneral.Higher.isSmooth_levelPoint`: the points at smooth levels are smooth.
* `TangleGeneral.Higher.isSmooth_sideTime`: the times of the sides are smooth.
-/

open Set Filter Metric HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow
open CobordismLow.Sites (IsStarFold IsLevel levelPoint lowerLevel upperLevel isLevel_lowerLevel
  isLevel_upperLevel)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val continuous_simplexPoint
  contDiff_simplexPoint_val)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ}

/-- **Smoothness is local**: a map which near each point is the restriction of a smooth one is
smooth. -/
theorem isSmooth_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ExtSimplex l → F}
    (h : ∀ s₀, ∃ G : (Fin (l + 1) → ℝ) → F, ContDiff ℝ ∞ G ∧ ∀ᶠ s in 𝓝 s₀, G s.1 = u s) :
    ExtSimplex.IsSmooth u := by
  refine ⟨fun w ↦ u (simplexPoint w), contDiff_iff_contDiffAt.2 fun w ↦ ?_,
    fun s ↦ congrArg u (simplexPoint_val s)⟩
  obtain ⟨G, hG, he⟩ := h (simplexPoint w)
  exact (hG.comp contDiff_simplexPoint_val).contDiffAt.congr_of_eventuallyEq
    ((continuous_simplexPoint.continuousAt.eventually he).mono fun _ e ↦ e.symm)

/-- A function of a time and a point of the extended simplex is the restriction of a smooth
one. -/
def IsSmoothProfile (μ : ℝ × ExtSimplex l → ℝ) : Prop :=
  ∃ G : ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ ∀ X s, G (X, s.1) = μ (X, s)

variable {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k}

/-- **The points at smooth levels are smooth.** -/
theorem isSmooth_levelPoint {μ : ℝ × ExtSimplex l → ℝ} {I : ExtSimplex l → Set ℝ}
    {v : ExtSimplex l → ℝ} (h : IsStarFold D μ I) (hμ : IsSmoothAlongFibres μ univ)
    (hG : IsSmoothProfile μ) (hv : IsLevel D v) (hvs : ExtSimplex.IsSmooth v) :
    ExtSimplex.IsSmooth (levelPoint μ I v) := by
  obtain ⟨G, hG, hGμ⟩ := hG
  obtain ⟨V, hV, hVv⟩ := hvs
  have hvc : Continuous v := (hV.continuous.comp continuous_subtype_val).congr hVv
  refine isSmooth_of_eventuallyEq fun s₀ ↦ ?_
  obtain ⟨hmem, hval⟩ := h.levelPoint_spec hv s₀
  obtain ⟨j, hj⟩ := hv s₀
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, -, hsol⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun z : (Fin (l + 1) → ℝ) × ℝ ↦ G (z.2, z.1) - V z.1)
    ((hG.comp (contDiff_snd.prodMk contDiff_fst)).sub (hV.comp contDiff_fst))
    (p₀ := s₀.1) (y₀ := levelPoint μ I v s₀) (by simp [hGμ, hVv, hval])
    (by simpa [deriv_sub_const, hGμ] using (h.rise s₀ j _ hj _ hmem hval).ne') one_pos
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto s₀).eventually (ball_mem_nhds _ hε),
    (h.continuous_levelPoint hμ hv hvc).continuousAt.eventually (ball_mem_nhds _ hδ)] with s h₁ h₂
  refine ((hsol s.1 h₁).2.2 _ ?_ ?_).symm
  · rwa [← Real.dist_eq]
  · simp [hGμ, hVv, (h.levelPoint_spec hv s).2]

variable {θ : ℝ} (C : StarProfile D) (hC : IsSmoothProfile C.profile)
  (hlo : ∀ j, ExtSimplex.IsSmooth (D.lo 1 j)) (hhi : ∀ j, ExtSimplex.IsSmooth (D.hi 1 j))
include hC hlo hhi

/-- The lower points are smooth. -/
theorem isSmooth_lowerPoint (h₀ : 0 < θ) (h₁ : θ < 1) :
    ExtSimplex.IsSmooth (C.lowerPoint θ h₀ h₁) :=
  isSmooth_levelPoint C.star C.smooth hC (isLevel_lowerLevel h₀ h₁)
    ((hlo 0).add ((ExtSimplex.isSmooth_const θ).mul ((hhi 0).sub (hlo 0))))

/-- The upper points are smooth. -/
theorem isSmooth_upperPoint (h₀ : 0 < θ) (h₁ : θ < 1) :
    ExtSimplex.IsSmooth (C.upperPoint θ h₀ h₁) :=
  isSmooth_levelPoint C.star C.smooth hC (isLevel_upperLevel h₀ h₁)
    ((hhi _).sub ((ExtSimplex.isSmooth_const θ).mul ((hhi _).sub (hlo _))))

omit hC hlo hhi in
/-- **The times of the sides are smooth.** -/
theorem isSmooth_sideTime {a b : C(ExtSimplex l, ℝ)} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) (j : Fin (k 0 + 1)) :
    ExtSimplex.IsSmooth (C.sideTime a b j) := by
  refine isSmooth_of_eventuallyEq fun s₀ ↦ ?_
  by_cases h : D.hi 0 j s₀ ≤ C.centre s₀
  · obtain ⟨A, hA, hAa⟩ := ha
    refine ⟨A, hA, ?_⟩
    filter_upwards [(D.hi 0 j).continuous.continuousAt.eventually_lt
      C.centre.continuous.continuousAt ((C.first_lt_or_gt s₀ j).1 h _ (C.lowerPoint_spec _ _ s₀).1)]
      with s hs
    rw [hAa]
    exact (if_pos hs.le).symm
  · obtain ⟨B, hB, hBb⟩ := hb
    refine ⟨B, hB, ?_⟩
    filter_upwards [C.centre.continuous.continuousAt.eventually_lt
      (D.hi 0 j).continuous.continuousAt (not_le.1 h)] with s hs
    rw [hBb]
    exact (if_neg hs.not_ge).symm

end TangleGeneral.Higher
