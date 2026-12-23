import Canon.Other.Proofs.Lemmas.Manifold.Axis.Push
import Canon.Other.Proofs.Lemmas.Manifold.Graph.LoopAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreDegree

/-!
# A loop off the graph with a non-integral value

In a manifold that a map carries to that of a triple, injectively and locally diffeomorphically
off a closed set covered by curves, a closed curve is moved off that set and off the graph inside
a connected open set that holds a copy of space about an axis of the set or of the graph. If the
class of the triple is non-integral on the circle round the axis, the curve can be moved so that
the class is non-integral on it too: a point of it is first brought next to the axis, and it is
then pushed across the axis if need be.

## Main results

* `Canon.ColouredTriple.exists_isIsotopicToIdIn_loop_class`
-/

noncomputable section

open Set Function
open scoped Real Manifold ContDiff

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r) {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A regular simple closed curve is moved inside a connected open set off the preimage of the
graph and a closed set covered by curves, so that the class is non-integral on it, if the class is
so on a circle round an axis of that set or of the graph in the open set. -/
theorem exists_isIsotopicToIdIn_loop_class {Φ : N → X.manifold.carrier} {Z : Set N}
    (hZ : IsClosed Z) {ι : Type*} [Countable ι] {k : ι → ℝ → N}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) (hZk : Z ⊆ ⋃ j, range (k j))
    (hΦ : ∀ y ∉ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y) (hinj : InjOn Φ Zᶜ)
    {W : Set N} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hQ : ∀ q, X.graph.coupon q '' Icc 0 1 ⊆ Φ '' (W \ Z) ∨
      Disjoint (X.graph.coupon q '' Icc 0 1) (Φ '' (W \ Z)))
    {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) (hper : Periodic c 1)
    (hsimple : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k) (hreg : ∀ t, curveVelocity (𝓡 3) c t ≠ 0)
    (hout : ∀ t, c t ∉ W → c t ∉ Z ∧ Φ (c t) ∉ X.graph.image) (hmeet : ∃ t, c t ∈ W)
    {φ : EuclideanSpace ℝ (Fin 3) → N} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Injective φ) (hφW : range φ ⊆ W)
    (hax : ∀ x, φ x ∈ Z ∪ Φ ⁻¹' X.graph.image ↔ x 0 = 0 ∧ x 1 = 0)
    {μ : C(Circle, ↥X.graph.imageᶜ)}
    (hμ : ∀ w : Circle,
      (μ w : X.manifold.carrier) = Φ (φ !₂[(w : ℂ).re, (w : ℂ).im, 0]))
    (hμS : X.omega (loopHomologyClass μ) ∉ integralDegrees) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ (∀ t, g (c t) ∉ Z ∧ Φ (g (c t)) ∉ X.graph.image) ∧
      ∀ γ : C(Circle, ↥X.graph.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = Φ (g (c t))) →
          X.omega (loopHomologyClass γ) ∉ integralDegrees := by
  set q := φ !₂[1, 0, 0]
  have hqW : q ∈ W := hφW ⟨_, rfl⟩
  have hq : q ∉ Z ∪ Φ ⁻¹' X.graph.image := fun h => by simpa using (hax _).1 h
  have hqZ : q ∉ Z := fun h => hq (.inl h)
  -- a point of the curve next to the axis
  obtain ⟨t₀, ht₀⟩ := hmeet
  obtain ⟨g₀, hg₀, hg₀q⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hW hWc ht₀ hqW
  set W' := W \ {q}
  have hqG : ∀ p, Φ p = Φ q → Φ p ∉ X.graph.image := fun p e => e ▸ fun h => hq (.inr h)
  have hQ' : ∀ j, X.graph.coupon j '' Icc 0 1 ⊆ Φ '' (W' \ Z) ∨
      Disjoint (X.graph.coupon j '' Icc 0 1) (Φ '' (W' \ Z)) := fun j =>
    (hQ j).imp (fun h x hx => by
      obtain ⟨y, hy, rfl⟩ := h hx
      refine ⟨y, ⟨⟨hy.1, fun e => hqG y (congrArg Φ e) ?_⟩, hy.2⟩, rfl⟩
      obtain ⟨p, hp, e'⟩ := hx
      exact e' ▸ X.graph.coupon_mem_image j hp)
      fun h => h.mono_right (image_mono (sdiff_subset_sdiff_left sdiff_subset))
  have hout' : ∀ t, g₀ (c t) ∉ W' → g₀ (c t) ∉ Z ∧ Φ (g₀ (c t)) ∉ X.graph.image := fun t ht => by
    by_cases e : g₀ (c t) = q
    · exact e ▸ ⟨hqZ, hqG q rfl⟩
    · have hn : g₀ (c t) ∉ W := fun h => ht ⟨h, e⟩
      have he : g₀ (c t) = c t := hg₀.bijective.1 (hg₀.apply_of_notMem hn)
      rw [he] at hn ⊢
      exact hout t hn
  obtain ⟨g₁, hg₁, hoff⟩ := X.graph.exists_isIsotopicToIdIn_loop_off_preimage hZ hk hZk hΦ hinj
    (hW.sdiff isClosed_singleton : IsOpen W') hQ' (hg₀.contMDiff.comp hc)
    (fun t => congrArg g₀ (hper t)) hout'
  have hh : IsIsotopicToIdIn (𝓡 3) W (g₁ ∘ g₀) := (hg₁.mono sdiff_subset).comp hg₀
  have hq₀ : g₁ (g₀ (c t₀)) = q := by
    rw [hg₀q]
    exact hg₁.apply_of_notMem fun h => h.2 rfl
  set Z' := Z ∪ Φ ⁻¹' X.graph.image
  have hoff' : ∀ t, g₁ (g₀ (c t)) ∉ Z' := fun t h => h.elim (hoff t).1 (hoff t).2
  have hJc : Continuous fun y : ↥Z'ᶜ => Φ y := continuous_iff_continuousAt.2 fun y =>
    ((hΦ (y : N) fun h => y.2 (.inl h)).contMDiffAt.continuousAt).comp
      continuous_subtype_val.continuousAt
  let J : C(↥Z'ᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun y => ⟨Φ y, fun h => y.2 (.inr h)⟩, hJc.subtype_mk _⟩
  let θ := X.omega.comp (singularHomologyMap 1 J)
  have hθ : ∀ (γ : C(Circle, ↥Z'ᶜ)) (γ' : C(Circle, ↥X.graph.imageᶜ)),
      (∀ t : ℝ, (γ' (Circle.exp (2 * π * t)) : X.manifold.carrier) =
        Φ (γ (Circle.exp (2 * π * t)) : N)) →
      X.omega (loopHomologyClass γ') = θ (loopHomologyClass γ) := fun γ γ' h => by
    simp only [θ, AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
    refine congrArg (fun δ => X.omega (loopHomologyClass δ)) (ContinuousMap.ext fun w => ?_)
    obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    rw [show x = 2 * π * (x / (2 * π)) by field_simp]
    exact Subtype.ext (h _)
  obtain ⟨γ₁, hγ₁⟩ := exists_circleLoop (S := Z'ᶜ) (f := fun t => g₁ (g₀ (c t)))
    ((hh.contMDiff.comp hc).continuous) (fun t => congrArg (g₁ ∘ g₀) (hper t)) hoff'
  by_cases hS : θ (loopHomologyClass γ₁) ∈ integralDegrees
  swap
  · exact ⟨g₁ ∘ g₀, hh, hoff, fun γ hγ => by rwa [hθ γ₁ γ fun t => by rw [hγ t, hγ₁ t]; rfl]⟩
  have hcirc : ∀ w : Circle, φ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ Z' := fun w h => by
    obtain ⟨h₀, h₁⟩ := (hax _).1 h
    exact Circle.coe_ne_zero w (Complex.ext (by simpa using h₀) (by simpa using h₁))
  let μ' : C(Circle, ↥Z'ᶜ) := ⟨fun w => ⟨_, hcirc w⟩, (hφ.contMDiff.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))).subtype_mk _⟩
  obtain ⟨e, he⟩ := hh.exists_diffeomorph
  have hec : ∀ t, e (c t) = g₁ (g₀ (c t)) := fun t => congrFun he (c t)
  obtain ⟨P, hP, γP, hγP, hPS⟩ := exists_axisPush (Z := Z') hφ hφi hax
    (c := fun t => e (c t)) (e.contMDiff.comp hc) (fun t => congrArg e (hper t))
    (fun s t h => hsimple s t (e.injective h))
    (fun t hv => hreg t (by
      have hd : curveVelocity (𝓡 3) (fun t => e (c t)) t =
          mfderiv (𝓡 3) (𝓡 3) e (c t) (curveVelocity (𝓡 3) c t) := by
        rw [curveVelocity, curveVelocity, show (fun t => e (c t)) = e ∘ c from rfl,
          mfderiv_comp t (e.contMDiff.mdifferentiableAt (by simp))
            (hc.mdifferentiableAt (by simp))]
        rfl
      rw [hd] at hv
      exact ((e.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (c t)
        ).map_eq_zero_iff).1 hv))
    (fun t => hec t ▸ hoff' t) ⟨t₀, (hec t₀).trans hq₀ ▸ ⟨_, rfl⟩⟩
    (γ := γ₁) (fun t => (hγ₁ t).trans (hec t).symm) (μ := μ') fun _ => rfl
  have hgood : θ (loopHomologyClass γP) ∉ integralDegrees := hPS θ _ hS <| by
    rwa [← hθ μ' μ fun t => hμ _]
  refine ⟨P ∘ g₁ ∘ g₀, (hP.mono hφW).comp hh, fun t => ?_, fun γ hγ => ?_⟩
  · have h := (γP (Circle.exp (2 * π * t))).2
    rw [hγP t, hec t] at h
    exact ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
  · rwa [hθ γP γ fun t => by rw [hγ t, hγP t, hec t]; rfl]

end Canon.ColouredTriple

end
