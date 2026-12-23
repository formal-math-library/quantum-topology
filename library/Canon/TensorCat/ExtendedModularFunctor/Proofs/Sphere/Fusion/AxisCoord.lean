/-
Coordinates about a ribbon in the cube.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod

/-!
# Coordinates about a ribbon in the cube

A ribbon of the cube framed across the plane of the row has at each point the data
`ribbonFibre p v X`.  Coordinates whose axis runs along the ribbon and whose direction `-i` points
across the plane carry the rods along their axes to these data.  So a map which commutes with
such coordinates is regular on the ribbon and carries rods to the ribbon.

## Main definitions

* `BordismPresentation.ModularFunctor.ribbonFibre p v X`: the data of a ribbon at one point.
* `BordismPresentation.ModularFunctor.AxisCoord g t v`: coordinates about a point of a ribbon.

## Main results

* `BordismPresentation.ModularFunctor.AxisCoord.isLocalDiffeomorphAt`, `image_rod`, `transfer`.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR DGGPR.Spanning Set Filter Function

noncomputable section

universe u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- The data at the point `p` of a ribbon coloured by `X` running along `v` and framed across the
plane of the row. -/
def ribbonFibre (p v : ℝ × ℝ × ℝ) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {w | ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∃ e : ℝ,
    w = (p, c • v, d • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • v, X)}

/-- A datum of a ribbon at `p` is over `p`. -/
theorem fst_of_mem_ribbonFibre {p v : ℝ × ℝ × ℝ} {X : C}
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hw : w ∈ ribbonFibre p v X) : w.1 = p := by
  obtain ⟨c, -, d, -, e, rfl⟩ := hw
  rfl

/-- Coordinates `g` which at `(0, t)` are regular, run along `v` and take `-i` across the plane of
the row. -/
structure AxisCoord (g : ℂ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) (v : ℝ × ℝ × ℝ) : Prop where
  smooth : ∀ᶠ p in 𝓝 ((0 : ℂ), t), ContDiffAt ℝ ∞ g p
  injective : Injective (fderiv ℝ g (0, t))
  along : ∃ k > (0 : ℝ), fderiv ℝ g (0, t) ((0 : ℂ), (1 : ℝ)) = k • v
  across : ∃ a > (0 : ℝ),
    fderiv ℝ g (0, t) (-Complex.I, (0 : ℝ)) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ))

namespace AxisCoord

variable {g : ℂ × ℝ → ℝ × ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ × ℝ}

/-- The coordinates are a local diffeomorphism. -/
theorem regular (h : AxisCoord g t v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g ((0 : ℂ), t) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h.smooth.mono fun p hp => hp.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  show Bijective (fderiv ℝ g (0, t) : ℂ × ℝ → ℝ × ℝ × ℝ)
  exact ⟨h.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ g (0, t)).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 h.injective⟩

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] {χ : ℝ × ℝ × ℝ → W'}
  {Γ : ℂ × ℝ → W} {j : W → W'}

/-- **Regularity** of a map commuting with the coordinates. -/
theorem isLocalDiffeomorphAt (h : AxisCoord g t v)
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (g (0, t)))
    (hΓ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ ((0 : ℂ), t))
    (he : ∀ᶠ p in 𝓝 ((0 : ℂ), t), j (Γ p) = χ (g p)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (Γ (0, t)) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hΓ (h.regular.comp _ _ hχ) he

/-- **The image of a rod** is the ribbon. -/
theorem image_rod (h : AxisCoord g t v)
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (g (0, t)))
    (hΓ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ ((0 : ℂ), t))
    (he : ∀ᶠ p in 𝓝 ((0 : ℂ), t), j (Γ p) = χ (g p)) (X : C) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : W', TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) '' rod Γ {t} X =
      pushPoint χ '' ribbonFibre (g (0, t)) v X := by
  have hj := (h.isLocalDiffeomorphAt hχ hΓ he).mdifferentiableAt (n := ∞) (by simp)
  have hΓd := hΓ.mdifferentiableAt (n := ∞) (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g ((0 : ℂ), t) :=
    (h.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
  have hχd := hχ.mdifferentiableAt (n := ∞) (by simp)
  have key : ∀ w : ℂ × ℝ,
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Γ (0, t))
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t) w) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (g (0, t)) (fderiv ℝ g (0, t) w) := fun w => by
    have h1 := hj.hasMFDerivAt.comp ((0 : ℂ), t) hΓd.hasMFDerivAt
    have h2 := (hχd.hasMFDerivAt.comp ((0 : ℂ), t) hgd.hasMFDerivAt).congr_of_eventuallyEq he
    have h3 := congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w)
      (hasMFDerivAt_unique h1 h2)
    rw [mfderiv_eq_fderiv] at h3
    exact h3
  obtain ⟨k, hk, hk'⟩ := h.along
  obtain ⟨a, ha, ha'⟩ := h.across
  have hc : ∀ c : ℝ, fderiv ℝ g (0, t) ((0 : ℂ), c) = (c * k) • v := fun c => by
    rw [show ((0 : ℂ), c) = c • ((0 : ℂ), (1 : ℝ)) by simp, map_smul, hk', smul_smul]
  have hde : ∀ d e : ℝ, fderiv ℝ g (0, t) (d • (-Complex.I : ℂ), e) =
      (d * a) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (e * k) • v := fun d e => by
    rw [show (d • (-Complex.I : ℂ), e) = d • (-Complex.I, (0 : ℝ)) + ((0 : ℂ), e) by simp,
      map_add, map_smul, ha', hc, smul_smul]
  ext z
  constructor
  · rintro ⟨_, ⟨_, rfl, c, hc0, d, hd, e, rfl⟩, rfl⟩
    refine ⟨_, ⟨c * k, mul_pos hc0 hk, d * a, mul_pos hd ha, e * k, rfl⟩,
      figurePoint_ext he.self_of_nhds.symm ?_ ?_ _⟩
    · rw [key, hc]
    · rw [key, hde]
  · rintro ⟨_, ⟨c, hc0, d, hd, e, rfl⟩, rfl⟩
    refine ⟨_, ⟨t, rfl, c / k, div_pos hc0 hk, d / a, div_pos hd ha, e / k, rfl⟩,
      figurePoint_ext he.self_of_nhds ?_ ?_ _⟩
    · rw [key, hc, div_mul_cancel₀ _ hk.ne']
    · rw [key, hde, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ ha.ne']

/-- The opposite direction. -/
theorem reverse (h : AxisCoord g t v) : AxisCoord (fun p => g (p.1, -p.2)) (-t) (-v) := by
  set L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  have hL : (fun p : ℂ × ℝ => g (p.1, -p.2)) = g ∘ L := rfl
  have hLt : L ((0 : ℂ), -t) = ((0 : ℂ), t) := by simp [L]
  have hd : fderiv ℝ (g ∘ L) (0, -t) = (fderiv ℝ g (0, t)).comp (L : ℂ × ℝ →L[ℝ] ℂ × ℝ) := by
    rw [L.comp_right_fderiv, hLt]
  rw [hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := L.continuous.tendsto' ((0 : ℂ), -t) _ hLt
    filter_upwards [this.eventually h.smooth] with p hp using hp.comp p L.contDiff.contDiffAt
  all_goals rw [hd]
  · exact h.injective.comp L.injective
  · obtain ⟨k, hk, e⟩ := h.along
    refine ⟨k, hk, ?_⟩
    show fderiv ℝ g (0, t) (L (0, 1)) = k • -v
    rw [show L ((0 : ℂ), (1 : ℝ)) = -((0 : ℂ), (1 : ℝ)) by simp [L], map_neg, e, smul_neg]
  · obtain ⟨a, ha, e⟩ := h.across
    refine ⟨a, ha, ?_⟩
    show fderiv ℝ g (0, t) (L (-Complex.I, 0)) = _
    rw [show L (-Complex.I, (0 : ℝ)) = (-Complex.I, (0 : ℝ)) by simp [L], e]

/-- **Transfer of a ribbon** between two charts by a map commuting with coordinates in them. -/
theorem transfer [IsManifold (𝓡∂ (2 + 1)) ∞ W] {χ₀ : ℝ × ℝ × ℝ → W} {g₀ : ℂ × ℝ → ℝ × ℝ × ℝ}
    {v₀ : ℝ × ℝ × ℝ} (h₀ : AxisCoord g₀ t v₀) (h : AxisCoord g t v)
    (hχ₀ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ (g₀ (0, t)))
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (g (0, t)))
    (he : ∀ᶠ p in 𝓝 ((0 : ℂ), t), j (χ₀ (g₀ p)) = χ (g p)) (X : C) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ₀ (g₀ (0, t))) ∧
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : W', TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        (pushPoint χ₀ '' ribbonFibre (g₀ (0, t)) v₀ X) =
      pushPoint χ '' ribbonFibre (g (0, t)) v X := by
  have hΓ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (χ₀ ∘ g₀) ((0 : ℂ), t) :=
    h₀.regular.comp _ _ hχ₀
  refine ⟨h.isLocalDiffeomorphAt hχ hΓ he, ?_⟩
  rw [← h₀.image_rod (j := id) hχ₀ hΓ (Eventually.of_forall fun _ => rfl) X,
    ← h.image_rod hχ hΓ he X]
  refine congrArg _ ((image_congr fun z _ => ?_).trans (image_id _))
  refine figurePoint_ext (x' := z.1) rfl ?_ ?_ z.2.2.2 <;> rw [mfderiv_id] <;> rfl

end AxisCoord

end BordismPresentation.ModularFunctor

end
