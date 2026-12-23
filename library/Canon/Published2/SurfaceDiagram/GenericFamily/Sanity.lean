/-
Tests for generic one-parameter families of surface-knots.
-/
import Canon.Published2.SurfaceDiagram.GenericFamily
import Canon.SurfaceKnot.Projection.Sanity
import Canon.SurfaceKnot.RosemanMove.Sanity

/-!
# Tests for generic one-parameter families of surface-knots

* A movement is generic at the times when the projection is generic, and during a Roseman move it is
  so at all times.
* When one round sphere is pushed into another the movement is generic at the moment of contact,
  though the projection is not.
* The condition depends on the movement near the given time only.
* With more than four points over one point of `ℝ³` no movement is generic.  There is a sphere with
  five such points.
-/

namespace Published2.SurfaceDiagram.GenericFamilySanity

open scoped Manifold ContDiff Topology
open SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- A movement is generic when the projection is. -/
theorem isGenericAt_of_hasGenericProjection {K : ℝ → SurfaceKnot M} {t : ℝ}
    (h : (K t).HasGenericProjection) : IsGenericAt K t := Or.inl h

/-- The condition depends on the movement near the given time only. -/
theorem isGenericAt_congr {K K' : ℝ → SurfaceKnot M} {t : ℝ} (h : K =ᶠ[𝓝 t] K')
    (hK : IsGenericAt K t) : IsGenericAt K' t := by
  have ht : K t = K' t := h.self_of_nhds
  obtain hK | ⟨T, x, ⟨a, τ, φ, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hy⟩ := hK
  · exact Or.inl (ht ▸ hK)
  · have e : (1 / 2 : ℝ) + (t - 1 / 2) = t := by ring
    have hc : Filter.Tendsto (fun sp : ℝ × EuclideanSpace ℝ (Fin 2) => sp.1 + (t - 1 / 2))
        (𝓝 (1 / 2, 0)) (𝓝 t) := by
      have : Continuous fun sp : ℝ × EuclideanSpace ℝ (Fin 2) => sp.1 + (t - 1 / 2) := by fun_prop
      simpa using this.tendsto (1 / 2, 0)
    refine Or.inr ⟨T, x, ⟨a, τ, φ, Φ, h1, ?_, h3, h4, h5, h6, h7, h8, fun i => ?_⟩, ht ▸ hy⟩
    · simpa only [e, ht] using h2
    · obtain ⟨h10, h11, h12, h13⟩ := h9 i
      refine ⟨h10, h11, h12, ?_⟩
      filter_upwards [h13, hc.eventually h] with sp hsp hsp'
      rw [← hsp']
      exact hsp

/-- With more than four points over one point of `ℝ³` no movement is generic. -/
theorem not_isGenericAt_of_five {K : ℝ → SurfaceKnot M} {t : ℝ} {p : Fin 5 → M}
    (hp : Function.Injective p) (h : ∀ i, (K t).shadow (p i) = (K t).shadow (p 0)) :
    ¬ IsGenericAt K t := by
  have key {x : EuclideanSpace ℝ (Fin 3)} (hx : (K t).shadow (p 0) = x) :
      ¬ (K t).IsGenericOver x := fun hK =>
    hK.no_quadruple (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective 4)) fun i =>
      (h i.castSucc).trans hx
  rintro (hK | ⟨T, x, hT, hy⟩)
  · exact key rfl (hK _)
  · by_cases hx : (K t).shadow (p 0) = x
    · obtain ⟨a, τ, φ, Φ, -, hiff, -⟩ := hT
      have e : (1 / 2 : ℝ) + (t - 1 / 2) = t := by ring
      simp only [e] at hiff
      choose g hg using fun j => (hiff (p j)).1 ((h j).trans hx)
      have hg' : Function.Injective g := fun i j hij => hp (by rw [← hg i, ← hg j, hij])
      have h5 := Fintype.card_le_of_injective g hg'
      rw [Fintype.card_fin, Fintype.card_fin] at h5
      cases T <;> exact absurd h5 (by decide)
    · exact key rfl (hy _ hx)

/-- During a Roseman move the movement is generic at all times. -/
theorem exists_isGenericAt_of_isRosemanMove {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    {T : RosemanMoveType} {K : SurfaceKnot M} {K' : SurfaceKnot N} (h : IsRosemanMove T K K') :
    ∃ L : ℝ → SurfaceKnot M, L 0 = K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGenericAt L t := by
  obtain ⟨ψ, -, h0, -, hgen, x, hx, hy⟩ := h
  refine ⟨fun s => K.moved (ψ s), by simp only [h0, RosemanMoveSanity.moved_refl], fun t ht => ?_⟩
  by_cases h : t = 1 / 2
  · subst h
    exact Or.inr ⟨T, x, by simpa only [sub_self, add_zero] using hx, hy⟩
  · exact Or.inl (hgen t ht h)

/-- A movement may be generic at a time when the projection is not: here two spheres touch. -/
theorem exists_isGenericAt_not_hasGenericProjection :
    ∃ (K : ℝ → SurfaceKnot TwoSpheres.Two) (t : ℝ),
      IsGenericAt K t ∧ ¬ (K t).HasGenericProjection := by
  let K (s : ℝ) : SurfaceKnot TwoSpheres.Two := TwoSpheres.pair (-3 / 2 + s)
  have e : K (1 / 2) = TwoSpheres.pair (-1) := congrArg TwoSpheres.pair (by norm_num)
  have e' : (fun s => K (s + (1 / 2 - 1 / 2))) = K := by simp only [sub_self, add_zero]
  refine ⟨K, 1 / 2, Or.inr ⟨.doubleBubble, 0, ?_, fun y hy => ?_⟩, ?_⟩
  · rw [e']
    exact TwoSpheres.exists_contact (z := -3 / 2) (f := fun s => s) contDiff_id (by norm_num)
      (by simp)
  · rw [e]
    exact TwoSpheres.isGenericOver_pair (by norm_num) (Or.inr hy)
  · rw [e]
    exact RosemanMoveSanity.not_hasGenericProjection_tangent

/-- There is a sphere for which no movement is generic. -/
theorem exists_forall_not_isGenericAt :
    ∃ K₀ : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ K : ℝ → SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ∀ t, K t = K₀ → ¬ IsGenericAt K t := by
  let q (z : ℝ) : ℝ := 1 - 29 / 4 * z ^ 2 + 25 / 4 * z ^ 4
  let f (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) := !₂[p 0 - q (p 2), p 1, 0, p 2]
  let g (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) := !₂[y 0 + q (y 3), y 1, y 3]
  have hf : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [f, q] <;> fun_prop
  have hg : Differentiable ℝ g := differentiable_euclidean.2 fun i => by
    fin_cases i <;> simp [g, q] <;> fun_prop
  have hgf (p) : g (f p) = p := by ext i; fin_cases i <;> simp [f, g]
  let z : Fin 5 → ℝ := ![0, 3 / 5, -3 / 5, 1, -1]
  have hz (i : Fin 5) : (!₂[q (z i), 0, z i] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    fin_cases i <;> simp [q, z] <;> norm_num
  have hz' : Function.Injective z := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [z] at h ⊢ <;> norm_num at h
  have hs (i : Fin 5) : (ProjectionSanity.ofSmoothMap f g hf hg hgf).shadow ⟨_, hz i⟩ = 0 := by
    rw [shadow, ProjectionSanity.projection_apply]
    ext j
    fin_cases j <;> simp [ProjectionSanity.ofSmoothMap, f]
  refine ⟨ProjectionSanity.ofSmoothMap f g hf hg hgf, fun K t hK => not_isGenericAt_of_five
    (p := fun i => ⟨_, hz i⟩) (fun i j h => hz' ?_) fun i => ?_⟩
  · simpa using congrArg (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => a.1 2) h
  · rw [hK, hs, hs]

end Published2.SurfaceDiagram.GenericFamilySanity
