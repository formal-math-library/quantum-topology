/-
Tests for the fibre slope of a Seifert fibration.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Links3.Manifold3.SolidTorusLoop
import Canon.Published3.Manifold3.FibreSlope

/-!
# Tests for `Published3.HasFibreSlope`

* `hasFibreSlope_solidTorusLoop_iff`: in the fibred solid torus of type `(p, q)`, the loop
  `z ↦ (z ^ a, z ^ b)` of the boundary torus has the fibre slope exactly when `(a, b)` is `(p, q)`
  or `(-p, -q)`.
* `exists_solidTorus_hasFibreSlope`: in the solid torus `D² × S¹`, fibred by the circles `{z} × S¹`,
  a fibre on the boundary has the fibre slope; a loop that runs twice around it, the meridian, and
  the longitude that also winds once around the meridian have not.
* `HasFibreSlope.congr`, `HasFibreSlope.comp_inv`: the condition depends only on the free homotopy
  class of the loop, and not on its direction.
* `hasFibreSlope_of_injective`: the fibres on the boundary have the fibre slope.
-/

namespace Published3

open Set Metric Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
  {γ γ' : C(Circle, TopManifold.boundary 3 M)}

/-- A loop that runs once around a fibre on the boundary has the fibre slope. -/
theorem hasFibreSlope_of_injective (hγ : Function.Injective γ)
    (h : Subtype.val '' range γ ∈ S.fibres.classes) : HasFibreSlope S γ :=
  ⟨γ, hγ, h, .refl _⟩

/-- Freely homotopic loops of the boundary have the fibre slope together. -/
theorem HasFibreSlope.congr (h : HasFibreSlope S γ) (h' : γ'.Homotopic γ) :
    HasFibreSlope S γ' :=
  let ⟨e, he, hc, hγ⟩ := h
  ⟨e, he, hc, h'.trans hγ⟩

/-- The fibre slope has no direction: the loop run backwards has it as well. -/
theorem HasFibreSlope.comp_inv (h : HasFibreSlope S γ) :
    HasFibreSlope S (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩) := by
  obtain ⟨e, he, hc, hγ⟩ := h
  refine ⟨e.comp ⟨fun z => z⁻¹, continuous_inv⟩, he.comp inv_injective, ?_,
    hγ.comp (.refl _)⟩
  have h : range (e.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩) = range e :=
    (inv_surjective (G := Circle)).range_comp e
  rwa [h]

/-- **The fibre slope of a fibred solid torus.**  In the fibred solid torus of type `(p, q)`, the
loop `z ↦ (z ^ a, z ^ b)` of the boundary torus has the fibre slope exactly when
`(a, b) = (p, q)` or `(a, b) = (-p, -q)`. -/
theorem hasFibreSlope_solidTorusLoop_iff {p q : ℤ} (hpq : IsCoprime p q)
    {S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle)} (hS : S.fibres = fibredSolidTorus p q)
    (a b : ℤ) :
    HasFibreSlope S (solidTorusLoop a b) ↔ (a = p ∧ b = q) ∨ (a = -p ∧ b = -q) := by
  have hc1 := image_range_solidTorusLoop_mem_classes p q one_ne_zero
  have hc2 := image_range_solidTorusLoop_mem_classes p q (neg_ne_zero.2 one_ne_zero)
  rw [one_mul, one_mul, ← hS] at hc1
  rw [neg_one_mul, neg_one_mul, ← hS] at hc2
  constructor
  · rintro ⟨e, he, hc, hγ⟩
    rw [hS] at hc
    obtain ⟨y, hy⟩ := hc
    obtain ⟨m, n, hmn⟩ := hpq
    -- the two coordinates of the boundary torus
    have hn : ∀ x : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle), ‖(x.1.1 : ℂ)‖ = 1 :=
      fun x => TopManifold.boundary_solidTorus.subset x.2
    let f₁ : C(TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle), Circle) :=
      ⟨fun x => ⟨x.1.1, mem_sphere_zero_iff_norm.2 (hn x)⟩, by fun_prop⟩
    let f₂ : C(TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle), Circle) :=
      ⟨fun x => x.1.2, by fun_prop⟩
    -- the fibre of `y'` is the set of the points `(θ ^ p f₁ y', θ ^ q f₂ y')`
    have hy1 : y ∈ Subtype.val '' range e := by
      rw [hy]
      exact (fibredSolidTorus p q).refl y
    obtain ⟨y', -, rfl⟩ := hy1
    have hz : ∀ z, ∃ θ : Circle, f₁ y' = θ ^ p * f₁ (e z) ∧ f₂ y' = θ ^ q * f₂ (e z) := by
      intro z
      have h : (e z).1 ∈ Subtype.val '' range e := ⟨e z, mem_range_self z, rfl⟩
      rw [hy] at h
      obtain ⟨θ, h1, h2⟩ := h
      exact ⟨θ, Circle.ext h1, h2⟩
    -- so `e` is this parametrisation after a simple loop `φ` of the circle
    let φ : C(Circle, Circle) := ⟨fun z => (f₁ (e z) / f₁ y') ^ m * (f₂ (e z) / f₂ y') ^ n,
      ((continuous_zpow m).comp (by fun_prop)).mul ((continuous_zpow n).comp (by fun_prop))⟩
    have hφ : ∀ z, f₁ (e z) = φ z ^ p * f₁ y' ^ (1 : ℤ) ∧
        f₂ (e z) = φ z ^ q * f₂ y' ^ (1 : ℤ) := by
      intro z
      obtain ⟨θ, h1, h2⟩ := hz z
      have h3 : φ z = θ⁻¹ := by
        change (f₁ (e z) / f₁ y') ^ m * (f₂ (e z) / f₂ y') ^ n = θ⁻¹
        rw [h1, h2, div_mul_cancel_right, div_mul_cancel_right, inv_zpow, inv_zpow, ← zpow_mul,
          ← zpow_mul, ← mul_inv, ← zpow_add, mul_comm p, mul_comm q, hmn, zpow_one]
      rw [h3, zpow_one, zpow_one, h1, h2, inv_zpow, inv_zpow, inv_mul_cancel_left,
        inv_mul_cancel_left]
      exact ⟨rfl, rfl⟩
    have hφi : Function.Injective φ := fun z z' h => he <| by
      have h1 := (hφ z).1.trans
        ((congrArg (fun t => t ^ p * f₁ y' ^ (1 : ℤ)) h).trans (hφ z').1.symm)
      have h2 := (hφ z).2.trans
        ((congrArg (fun t => t ^ q * f₂ y' ^ (1 : ℤ)) h).trans (hφ z').2.symm)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun w : Circle => (w : ℂ)) h1)) h2)
    -- compare degrees
    have hd : ∀ (f : C(TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle), Circle)) (c k : ℤ),
        (∀ z, f (solidTorusLoop a b z) = z ^ c) → (∀ z, f (e z) = φ z ^ k * f y' ^ (1 : ℤ)) →
        c = k * Circle.degree φ := by
      intro f c k h1 h2
      have h3 := Circle.degree_zpow_mul_zpow φ (.const Circle (f y')) k 1
      rw [Circle.degree_const, mul_zero, add_zero] at h3
      have h4 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp hγ)
      rw [← h3, ← Circle.degree_zpow c]
      convert h4 using 2
      · exact ContinuousMap.ext fun z => (h1 z).symm
      · exact ContinuousMap.ext fun z => (h2 z).symm
    have d1 := hd f₁ a p (fun _ => rfl) fun z => (hφ z).1
    have d2 := hd f₂ b q (fun _ => rfl) fun z => (hφ z).2
    rcases Circle.degree_eq_one_or_neg_one_of_injective φ hφi with h | h
    · exact Or.inl ⟨by rw [d1, h, mul_one], by rw [d2, h, mul_one]⟩
    · exact Or.inr ⟨by rw [d1, h, mul_neg_one], by rw [d2, h, mul_neg_one]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hasFibreSlope_of_injective (injective_solidTorusLoop hpq) hc1
    · exact hasFibreSlope_of_injective (injective_solidTorusLoop hpq.neg_neg) hc2

/-- In the solid torus `D² × S¹`, fibred by the circles `{z} × S¹`, the loop `z ↦ (1, z)` of the
boundary torus has the fibre slope; the loop `z ↦ (1, z ^ 2)`, which runs twice around this fibre,
the meridian `z ↦ (z, 1)` and the other longitude `z ↦ (z, z)` have not. -/
theorem exists_solidTorus_hasFibreSlope :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus 0 1 ∧
      HasFibreSlope S (solidTorusLoop 0 1) ∧ ¬ HasFibreSlope S (solidTorusLoop 0 2) ∧
      ¬ HasFibreSlope S (solidTorusLoop 1 0) ∧ ¬ HasFibreSlope S (solidTorusLoop 1 1) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_solidTorus (isCoprime_one_right (x := 0)) one_ne_zero
  refine ⟨S, hS, ?_⟩
  simp [hasFibreSlope_solidTorusLoop_iff (isCoprime_one_right (x := 0)) hS]

end Published3
