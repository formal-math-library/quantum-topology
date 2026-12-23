/-
Tests for systems of thickened incompressible tori.
-/
import Canon.Lemmas.Links3.Manifold3.ThickTorus
import Canon.Manifold3.CutAlong
import Canon.Published3.Manifold3.ThickenedTori

/-!
# Tests for systems of thickened incompressible tori

* A Hausdorff manifold is cut along the tori of a system by removing the middle parts of their
  neighbourhoods.
* The tori of finitely many storeys of `T² × ℝ` form a system, those of infinitely many do not.
* The same torus cannot be taken twice, and the product structure must be smooth in both directions.
* The torus around the core of the open solid torus is compressible.
-/

namespace Published3.ThickenedTori

open Set ThickTorus Topology
open scoped Manifold ContDiff

/-- The tori of a system are disjoint. -/
theorem disjoint_tori {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} {b : ι → (Circle × Circle) × ℝ → M}
    (h : IsThickenedTorusSystem I b) {i j : ι} (hij : i ≠ j) :
    Disjoint (b i '' {p | p.2 = 0}) (b j '' {p | p.2 = 0}) := by
  rw [disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
  exact hij (congrArg Prod.fst (h.injective (a₁ := (j, q)) (a₂ := (i, p)) e)).symm

/-- The manifold is cut along the tori by removing the middle parts of their neighbourhoods. -/
theorem isCutAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] {ι : Type*} {b : ι → (Circle × Circle) × ℝ → M}
    (h : IsThickenedTorusSystem I b) :
    Manifold3.IsCutAlong (⋃ i, b i '' {p | p.2 = 0}) (⋃ i, b i '' {p | |p.2| < 1})ᶜ := by
  have := h.finite
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hF : IsOpenEmbedding fun p : ι × (Circle × Circle) × ℝ => b p.1 p.2 :=
    .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (h.isLocalDiffeomorph i).contMDiff.continuous)
      h.injective (isOpenMap_prod_of_discrete_left.2 fun i => (h.isLocalDiffeomorph i).isOpenMap)
  set S : Set M := ⋃ i, b i '' {p | p.2 = 0} with hS
  have hmem : ∀ (i : ι) (x : Circle × Circle), b i (x, 0) ∈ S := fun i x =>
    mem_iUnion.2 ⟨i, (x, 0), rfl, rfl⟩
  have hSF : ∀ s : S, (s : M) ∈ range fun p : ι × (Circle × Circle) × ℝ => b p.1 p.2 := fun s => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 s.2
    exact ⟨(i, p), hp⟩
  let y : S → ι × (Circle × Circle) × ℝ := fun s => hF.isEmbedding.toHomeomorph.symm ⟨s, hSF s⟩
  have hy : ∀ (i : ι) (x : Circle × Circle), y ⟨b i (x, 0), hmem i x⟩ = (i, x, 0) := fun i x =>
    hF.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  let e : S ≃ₜ ι × (Circle × Circle) :=
    { toFun := fun s => ((y s).1, (y s).2.1)
      invFun := fun q => ⟨b q.1 (q.2, 0), hmem q.1 q.2⟩
      left_inv := by
        rintro ⟨s, hs⟩
        obtain ⟨i, ⟨x, t⟩, rfl, rfl⟩ := mem_iUnion.1 hs
        exact Subtype.ext
          (congrArg (fun q : ι × (Circle × Circle) × ℝ => b q.1 (q.2.1, 0)) (hy i x))
      right_inv := fun q =>
        congrArg (fun q : ι × (Circle × Circle) × ℝ => (q.1, q.2.1)) (hy q.1 q.2)
      continuous_toFun := by
        have hc : Continuous y := hF.isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)
        fun_prop
      continuous_invFun := ((hF.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
        continuous_const)))).subtype_mk _ }
  let g : S × ℝ ≃ₜ ι × (Circle × Circle) × ℝ := (e.prodCongr (.refl ℝ)).trans (.prodAssoc _ _ _)
  have himage : ∀ A : Set ℝ, ((fun p : ι × (Circle × Circle) × ℝ => b p.1 p.2) ∘ g) ''
      {p | p.2 ∈ A} = ⋃ i, b i '' {p | p.2 ∈ A} := fun A => by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(g p).1, (g p).2, hp, rfl⟩
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨g.symm (i, p), hp, congrArg (fun p : ι × (Circle × Circle) × ℝ => b p.1 p.2)
        (g.apply_symm_apply (i, p))⟩
  refine ⟨_, hF.comp g.isOpenEmbedding, fun s => ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := s
    obtain ⟨i, ⟨x, t⟩, rfl, rfl⟩ := mem_iUnion.1 hs
    exact congrArg (fun q : ι × (Circle × Circle) × ℝ => b q.1 (q.2.1, 0)) (hy i x)
  · rw [himage]
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    have hc : {p : (Circle × Circle) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by
      ext
      simp
    rw [hc]
    exact (isCompact_univ.prod isCompact_Icc).image (h.isLocalDiffeomorph i).contMDiff.continuous
  · rw [himage]
    simp only [abs_lt, mem_Ioo]

/-- The tori of finitely many storeys of `T² × ℝ` form a system. -/
theorem isThickenedTorusSystem_storey (S : Finset ℤ) :
    IsThickenedTorusSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun i : S => level (storey i) :=
  ⟨inferInstance, fun i => isLocalDiffeomorph_storey i, fun _ _ e =>
    have h1 := Prod.ext_iff.1 e
    have h2 := storey_injective h1.2
    Prod.ext (Subtype.ext h2.1) (Prod.ext h1.1 h2.2), fun _ => isPi1Injective_level _⟩

/-- The tori of all storeys do not. -/
theorem not_infinite : ¬ IsThickenedTorusSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    fun i : ℤ => level (storey i) := fun h =>
  not_finite_iff_infinite.2 Int.infinite h.finite

/-- The same torus cannot be taken twice. -/
theorem not_twice : ¬ IsThickenedTorusSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    fun _ : Bool => level (storey 0) := fun h =>
  Bool.false_ne_true (congrArg Prod.fst (h.injective (a₁ := (false, (1, 1), 0))
    (a₂ := (true, (1, 1), 0)) rfl))

/-- The inverse of the product structure must be smooth. -/
theorem not_cube : ¬ IsThickenedTorusSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    fun _ : Unit => level (· ^ 3) := by
  intro h
  have h1 := h.isLocalDiffeomorph () ((1, 1), 0)
  have h0 : level (· ^ 3) (((1, 1), 0) : (Circle × Circle) × ℝ) = ((1, 1), 0) := by simp [level]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (h1.localInverse ((1, 1), s)).2) 0 := by
    have h3 := h1.localInverse_mdifferentiableAt (by simp)
    rw [h0] at h3
    exact (MDifferentiableAt.comp _ mdifferentiableAt_snd h3).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  obtain ⟨c, h3⟩ : ∃ c, HasDerivAt (fun s : ℝ => (h1.localInverse ((1, 1), s)).2) c (0 ^ 3) := by
    rw [zero_pow three_ne_zero]
    exact ⟨_, h2.differentiableAt.hasDerivAt⟩
  have h4 := HasDerivAt.comp (h := fun t : ℝ => t ^ 3) 0 h3 (hasDerivAt_pow 3 (0 : ℝ))
  have h5 : (fun t : ℝ => t) =ᶠ[𝓝 0] (fun s : ℝ => (h1.localInverse ((1, 1), s)).2) ∘ (· ^ 3) := by
    have h6 : ContinuousAt (fun t : ℝ => (((1, 1), t) : (Circle × Circle) × ℝ)) 0 := by fun_prop
    filter_upwards [h6.eventually h1.localInverse_eventuallyEq_left] with t ht
    exact (congrArg Prod.snd ht).symm
  have h7 := (hasDerivAt_id (0 : ℝ)).unique (h4.congr_of_eventuallyEq h5)
  norm_num at h7

/-- The torus around the core of the open solid torus is compressible. -/
theorem not_shell : ¬ IsThickenedTorusSystem ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun _ : Unit => shell := fun h =>
  not_isPi1Injective_shell (h.isPi1Injective ())

end Published3.ThickenedTori
