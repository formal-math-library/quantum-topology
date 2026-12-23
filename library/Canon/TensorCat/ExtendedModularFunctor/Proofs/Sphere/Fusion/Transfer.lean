/-
Maps carrying figures of one chart to figures of another.
-/
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.AxisCoord

/-!
# Carrying figures between charts

A map of manifolds is said to carry a set of data of the cube in one chart to a set in another if
it is regular at all its points and the image of the one pushed by the first chart is the other
pushed by the second.  This is local, so it passes to unions, and holds along ribbons by
coordinates about them and where the map is a fixed map of the cube in the two charts.

## Main definitions

* `BordismPresentation.ModularFunctor.movePoint j`: the action of a map on a datum.
* `BordismPresentation.ModularFunctor.Carries j χ₀ χ T T'`.

## Main results

* `BordismPresentation.ModularFunctor.carries_fibres`, `carries_map`.
* `BordismPresentation.ModularFunctor.isSameCoupon_comp`: coupons follow.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function

noncomputable section

universe w u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} {W W' : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W']

/-- The action of a map on a coloured point with two vectors. -/
def movePoint (j : W → W')
    (z : Σ x : W, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ x : W', TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩

/-- `j` is regular at the points of `T` in the chart `χ₀` and carries them to `T'` in the chart
`χ`. -/
def Carries (j : W → W') (χ₀ : ℝ × ℝ × ℝ → W) (χ : ℝ × ℝ × ℝ → W')
    (T T' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) : Prop :=
  (∀ z ∈ T, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ₀ z.1)) ∧
    movePoint j '' (pushPoint χ₀ '' T) = pushPoint χ '' T'

variable {j : W → W'} {χ₀ : ℝ × ℝ × ℝ → W} {χ : ℝ × ℝ × ℝ → W'}
  {T T' R R' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}

/-- Unions are carried to unions. -/
theorem Carries.union (h : Carries j χ₀ χ T T') (h' : Carries j χ₀ χ R R') :
    Carries j χ₀ χ (T ∪ R) (T' ∪ R') :=
  ⟨fun z hz => hz.elim (h.1 z) (h'.1 z), by rw [image_union, image_union, image_union, h.2, h'.2]⟩

/-- Families of sets are carried to their unions. -/
theorem Carries.iUnion {ι : Sort w} {T T' : ι → Set _}
    (h : ∀ i, Carries (C := C) j χ₀ χ (T i) (T' i)) :
    Carries j χ₀ χ (⋃ i, T i) (⋃ i, T' i) :=
  ⟨fun z hz => let ⟨i, hi⟩ := mem_iUnion.1 hz; (h i).1 z hi, by
    simp only [image_iUnion, (h _).2]⟩

/-- **Ribbons are carried** along coordinates about them. -/
theorem carries_fibres [IsManifold (𝓡∂ (2 + 1)) ∞ W] {I : Set ℝ} {g₀ g : ℂ × ℝ → ℝ × ℝ × ℝ}
    {v₀ v : ℝ → ℝ × ℝ × ℝ} (X : C) (h₀ : ∀ t ∈ I, AxisCoord g₀ t (v₀ t))
    (h : ∀ t ∈ I, AxisCoord g t (v t))
    (hχ₀ : ∀ t ∈ I, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (g₀ (0, t)))
    (hχ : ∀ t ∈ I, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (g (0, t)))
    (he : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0 : ℂ), t), j (χ₀ (g₀ p)) = χ (g p)) :
    Carries j χ₀ χ (⋃ t ∈ I, ribbonFibre (g₀ (0, t)) (v₀ t) X)
      (⋃ t ∈ I, ribbonFibre (g (0, t)) (v t) X) :=
  Carries.iUnion fun t => Carries.iUnion fun ht => by
    obtain ⟨h1, h2⟩ := (h₀ t ht).transfer (h t ht) (hχ₀ t ht) (hχ t ht) (he t ht) X
    refine ⟨fun z hz => ?_, h2⟩
    rwa [fst_of_mem_ribbonFibre hz]

/-- The image of a pushed datum. -/
theorem movePoint_pushPoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (χ₀ z.1))
    (hχ₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ₀ z.1) :
    movePoint j (pushPoint χ₀ z) = pushPoint (j ∘ χ₀) z :=
  map_pushPoint z hj hχ₀

/-- A map which is a regular map `h` of the cube in two regular charts is regular. -/
theorem regular_of_chart_map {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (hb : Bijective (fderiv ℝ h x))
    (hχ₀ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ x)
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (h x))
    (he : ∀ᶠ y in 𝓝 x, j (χ₀ y) = χ (h y)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ₀ x) := by
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ h x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hh.mono fun y hy => hy.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hb)
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hχ₀ (hd.comp _ _ hχ) he

/-- **Where the map is a map `h` of the cube in the two charts** it is regular and carries a set
to its image under `h`. -/
theorem carries_map {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hh : ∀ z ∈ T, (∀ᶠ x in 𝓝 z.1, ContDiffAt ℝ ∞ h x) ∧ Bijective (fderiv ℝ h z.1))
    (hχ₀ : ∀ z ∈ T, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ z.1)
    (hχ : ∀ z ∈ T, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (h z.1))
    (he : ∀ z ∈ T, ∀ᶠ x in 𝓝 z.1, j (χ₀ x) = χ (h x)) :
    Carries j χ₀ χ T
      ((fun z => (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2)) '' T) := by
  have hd : ∀ z ∈ T, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ h z.1 :=
    fun z hz => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ((hh z hz).1.mono fun x hx => hx.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact (hh z hz).2)
  have hj : ∀ z ∈ T, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ₀ z.1) := fun z hz =>
    regular_of_chart_map (hh z hz).1 (hh z hz).2 (hχ₀ z hz) (hχ z hz) (he z hz)
  refine ⟨hj, ?_⟩
  rw [image_image, image_image]
  refine image_congr fun z hz => ?_
  rw [movePoint_pushPoint z ((hj z hz).mdifferentiableAt (by simp))
    ((hχ₀ z hz).mdifferentiableAt (by simp))]
  have e : j ∘ χ₀ =ᶠ[𝓝 z.1] χ ∘ h := he z hz
  have hm := mfderiv_comp z.1 ((hχ z hz).mdifferentiableAt (n := ∞) (by simp))
    ((hd z hz).mdifferentiableAt (n := ∞) (by simp))
  rw [mfderiv_eq_fderiv] at hm
  refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> rw [e.mfderiv_eq, hm] <;> rfl

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] in
/-- A coupon in one chart is carried to a coupon in the other. -/
theorem isSameCoupon_comp {w₀ : unitSquare → ℝ × ℝ × ℝ} {w : unitSquare → W}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hw : IsSameCoupon (χ₀ ∘ w₀) w)
    (he : ∀ s, j (χ₀ (w₀ s)) = χ (h (w₀ s))) : IsSameCoupon (χ ∘ h ∘ w₀) (j ∘ w) := by
  rw [show χ ∘ h ∘ w₀ = j ∘ (χ₀ ∘ w₀) from funext fun s => (he s).symm]
  exact hw.comp_left j

end BordismPresentation.ModularFunctor

end
