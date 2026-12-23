/-
Tests for spaces that are separated by each of their simple closed curves.
-/
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Published2.KlineSphere
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for the separation property of the sphere

The sphere and the plane have the property by the Jordan curve theorem; the circle and the 3-space
do not.  The property is invariant under homeomorphisms, and the form for subsets of a larger space.
-/

namespace Published2.KlineSphere.Sanity

open Set Topology Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The property is invariant under homeomorphisms. -/
theorem SeparatedByCurves.of_homeomorph (h : SeparatedByCurves X) (e : X ≃ₜ Y) :
    SeparatedByCurves Y := by
  rintro _ ⟨γ, hγ, rfl⟩ hc
  refine h (range (e.symm ∘ γ)) ⟨_, e.symm.isEmbedding.comp hγ, rfl⟩ ?_
  rw [range_comp, ← e.symm.image_compl]
  exact hc.image _ e.symm.continuous.continuousOn

/-- For a subset `S` of a larger space: no embedded circle in `S` has a connected complement in
`S`. -/
theorem separatedByCurves_coe_iff (S : Set X) : SeparatedByCurves S ↔
    ∀ γ : Circle → X, IsEmbedding γ → range γ ⊆ S → ¬ IsPreconnected (S \ range γ) := by
  have himage : ∀ γ : Circle → S, (↑) '' (range γ)ᶜ = S \ range fun z => (γ z : X) := fun γ => by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, ← range_comp]
    rfl
  constructor
  · intro h γ hγ hS hc
    let γ' : Circle → S := fun z => ⟨γ z, hS (mem_range_self z)⟩
    refine h (range γ') ⟨γ', IsEmbedding.of_comp (by fun_prop) continuous_subtype_val hγ, rfl⟩ ?_
    rw [← IsInducing.subtypeVal.isPreconnected_image, himage]
    exact hc
  · rintro h _ ⟨γ, hγ, rfl⟩ hc
    refine h (fun z => (γ z : X)) (IsEmbedding.subtypeVal.comp hγ) ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact (γ z).2
    · rw [← himage]
      exact hc.image _ continuous_subtype_val.continuousOn

/-- The Jordan curve theorem on the Riemann sphere. -/
theorem separatedByCurves_onePoint : SeparatedByCurves (OnePoint ℂ) := by
  intro C hC hc
  obtain ⟨U, V, hU, hV, hU', hV', hUV, hun, -, -⟩ := Kleinian.Uniformisation.exists_jordan_pair hC
  obtain ⟨x, hx⟩ := hU'.nonempty
  obtain ⟨y, hy⟩ := hV'.nonempty
  obtain ⟨z, -, hz⟩ := hc U V hU hV hun.ge ⟨x, hun.le (Or.inl hx), hx⟩ ⟨y, hun.le (Or.inr hy), hy⟩
  exact disjoint_left.1 hUV hz.1 hz.2

/-- The 2-sphere is separated by each of its simple closed curves. -/
theorem separatedByCurves_sphere :
    SeparatedByCurves (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  SeparatedByCurves.of_homeomorph separatedByCurves_onePoint
    (onePointEquivSphereOfFinrankEq (by simp))

/-- The plane is separated by each of its simple closed curves. -/
theorem separatedByCurves_complex : SeparatedByCurves ℂ := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact Jordan.not_isPreconnected_compl_range hγ.continuous hγ.injective

/-- The circle is not: its only simple closed curve leaves nothing. -/
theorem not_separatedByCurves_circle : ¬ SeparatedByCurves Circle := fun h =>
  h univ ⟨id, IsEmbedding.id, range_id⟩ (by simpa using isPreconnected_empty)

/-- The 3-space is not: the unit circle of a plane has a connected complement. -/
theorem not_separatedByCurves_prod : ¬ SeparatedByCurves (ℂ × ℝ) := by
  let γ : Circle → ℂ × ℝ := fun z => (z, 0)
  have hγ : IsEmbedding γ :=
    IsEmbedding.of_comp (g := Prod.fst) (by fun_prop) continuous_fst IsEmbedding.subtypeVal
  have hopen : IsOpenMap (Prod.snd : ℂ × ℝ → ℝ) := isOpenMap_snd
  -- the part on each side of the plane lies between an open half-space and its closure
  have h : ∀ I : Set ℝ, Convex ℝ I → 0 ∉ I → IsPreconnected (Prod.snd ⁻¹' closure I \ range γ) := by
    intro I hI hI₀
    refine (hI.linear_preimage (LinearMap.snd ℝ ℂ ℝ)).isPreconnected.subset_closure ?_ ?_
    · rintro x hx
      refine ⟨subset_closure hx, ?_⟩
      rintro ⟨z, rfl⟩
      exact hI₀ hx
    · change _ ⊆ closure (Prod.snd ⁻¹' I)
      rw [← hopen.preimage_closure_eq_closure_preimage continuous_snd]
      exact sdiff_subset
  intro hsep
  refine hsep (range γ) ⟨γ, hγ, rfl⟩ ?_
  have hun : (range γ)ᶜ = (Prod.snd ⁻¹' closure (Ioi 0) \ range γ) ∪
      (Prod.snd ⁻¹' closure (Iio 0) \ range γ) := by
    rw [← union_sdiff_distrib, ← preimage_union, closure_Ioi, closure_Iio, Ici_union_Iic,
      preimage_univ, compl_eq_univ_sdiff]
  have h₀ : ((0 : ℂ), (0 : ℝ)) ∉ range γ := by
    rintro ⟨z, hz⟩
    exact z.coe_ne_zero (congrArg Prod.fst hz)
  rw [hun]
  exact (h _ (convex_Ioi 0) (by simp)).union (0, 0) ⟨by simp, h₀⟩ ⟨by simp, h₀⟩
    (h _ (convex_Iio 0) (by simp))

/-- The line is, because it has no simple closed curves. -/
theorem separatedByCurves_real : SeparatedByCurves ℝ := by
  rintro _ ⟨γ, hγ, rfl⟩
  exfalso
  let f : ℝ → ℝ := fun t => γ (Circle.exp t) - γ (Circle.exp (t + Real.pi))
  have hf : Continuous f := by
    have := hγ.continuous
    fun_prop
  have h₀ : f Real.pi = -f 0 := by
    simp only [f, ← two_mul, Circle.exp_two_pi, zero_add, Circle.exp_zero, neg_sub]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range f := by
    rcases le_total (f 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h⟩ ⟨Real.pi, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨Real.pi, by linarith⟩ ⟨0, h⟩
  have h₁ := hγ.injective (sub_eq_zero.1 ht)
  rw [Circle.exp_add, left_eq_mul] at h₁
  exact Circle.exp_pi_ne_one h₁

end Published2.KlineSphere.Sanity
