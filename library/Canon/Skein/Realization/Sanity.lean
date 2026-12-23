/-
Tests for the framed links of a marked diagram.
-/
import Canon.Diagram.Marked.Sanity
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedWitness
import Canon.Manifold.IBundle.Sanity
import Canon.Manifold.Models.MoebiusThickening
import Canon.Skein.Realization
import Canon.Skein.TwistedBand.Sanity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Skein.EightBand

/-!
# Tests for the framed links of a marked diagram

The thickened plane is the product `ℝ² × [0, 1]`, an `I`-bundle over the plane with the
projection to the first factor.

* Example: the flat round annulus at the level `1 / 2` is a framed link of every marked diagram
  on the round circle, in particular of the diagram `circle`, for every orientation of the
  thickened plane.
* Non-examples: the cylinder over the round circle is an embedded annulus whose core projects to
  the circle, but it is not parallel to the plane, so it is not a framed link of such a diagram;
  indeed no framed link of a plane diagram lies in the cylinder over the unit circle.  The flat
  annulus is not a framed link of a diagram on the circle of radius `3`.  The projection of `ℝ³`
  onto the plane is not an `I`-bundle, so over it nothing is a framed link.
* General properties: a framed link of a diagram projects onto the diagram, the only framed
  link of the diagram without components is the empty set, and the framed links of a diagram do
  not depend on the numbering of its components.
* The rule at a vertex: for the standard orientation of the thickened plane, two flat annuli, one
  above the other, over two circles which cross in two points form a framed link of a marked
  diagram on the two circles exactly when the marked corners say that the upper circle passes
  over the lower one at both vertices, with the same notion of passing over as in the moves of
  marked diagrams (`Diagram.MarkedDiagram.OverIn`).  Of the sixteen marked diagrams on the two
  circles this holds for four; it fails for the diagrams of the Hopf link.
* A vertex of a component with itself: a flat annulus over the figure-eight curve, with the branch
  through the parameter `0` of the vertex above the branch through `π`, is a framed link of two of
  the four marked figure-eight curves.
* A twisted thickening: the open Möbius strip is not orientable, its twisted thickening (the
  quotient of `ℝ² × [0, 1]` by `(x, y, z) ↦ (x + 1, -y, 1 - z)`) is orientable, and the zero
  section over a closed band around the core circle of the strip, a Möbius band, is a framed
  link of the core circle.  Every framed link of the core circle meets the zero section, so the
  surface over the same band at the levels `1 / 4` and `3 / 4` is not a framed link of it.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff Topology

/-! ### General properties -/

section General

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- A framed link of a marked diagram projects onto the diagram: every point of the curves of
the diagram is the projection of a point of the link. -/
theorem IsRealization.mem_image {D : MarkedDiagram J F n} {o : Manifold.Orientation I M}
    {p : M → F} {L : Set M} (h : D.IsRealization o p L) (i : Fin n) (s : ℝ) :
    D i s ∈ p '' L := by
  obtain ⟨-, b, -, rfl, hc, -⟩ := h
  exact ⟨b i (s, 0), ⟨i, s, 0, by simp, rfl⟩, hc i s⟩

/-- In an `I`-bundle, the only framed link of the marked diagram without components is the empty
link. -/
theorem isRealization_zero_iff (D : MarkedDiagram J F 0) (o : Manifold.Orientation I M)
    {p : M → F} {s : F → M} (hps : Manifold.IsIBundleWithZeroSection I J p s) (L : Set M) :
    D.IsRealization o p L ↔ L = ∅ := by
  have hempty : ∀ b : Fin 0 → ℝ × ℝ → M, Skein.bandSet b = ∅ := by
    intro b
    ext x
    simp only [Skein.bandSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  constructor
  · rintro ⟨-, b, -, rfl, -⟩
    exact hempty b
  · rintro rfl
    refine ⟨⟨s, hps⟩, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
      fun i => i.elim0⟩, (hempty _).symm, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rintro ⟨i, -⟩
    exact i.elim0

/-- The framed links of a marked diagram do not depend on the numbering of its components: the
framed links of the renumbered diagram `D.reindex e` are the framed links of `D`. -/
theorem isRealization_reindex {m : ℕ} (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n)
    (o : Manifold.Orientation I M) (p : M → F) (L : Set M) :
    (D.reindex e).IsRealization o p L ↔ D.IsRealization o p L := by
  have key : ∀ {k l : ℕ} (X : MarkedDiagram J F k) (Y : MarkedDiagram J F l) (σ : Fin l ≃ Fin k),
      (∀ i s, Y i s = X (σ i) s) → (∀ i s, Y.IsAhead i s ↔ X.IsAhead (σ i) s) →
      X.IsRealization o p L → Y.IsRealization o p L := by
    rintro k l X Y σ h1 h2 ⟨hs, b, hb, rfl, hc, hd, hx⟩
    have hsign : ∀ i s, Y.aheadSign i s = X.aheadSign (σ i) s := fun i s => by
      unfold aheadSign
      by_cases hY : Y.IsAhead i s
      · rw [if_pos hY, if_pos ((h2 i s).1 hY)]
      · rw [if_neg hY, if_neg fun h => hY ((h2 i s).2 h)]
    refine ⟨hs, fun i => b (σ i), ⟨fun i => hb.1 (σ i), fun i => hb.2.1 (σ i),
      fun i => hb.2.2.1 (σ i), ?_, fun i => hb.2.2.2.2 (σ i)⟩, ?_, fun i s => ?_,
      fun i s => hd (σ i) s, fun i j s t h hne => ?_⟩
    · intro x hx' y hy' hxy
      have hinj : Set.InjOn (fun x : Fin k × ℝ × ℝ => b x.1 x.2) _ := hb.2.2.2.1
      have h := @hinj (σ x.1, x.2) hx' (σ y.1, y.2) hy' hxy
      exact Prod.ext (σ.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · ext z
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨σ.symm i, s, t, ht, by simp⟩
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨σ i, s, t, ht, rfl⟩
    · rw [h1]
      exact hc (σ i) s
    · obtain ⟨Ψ, hΨ1, hΨ2, hΨ3, hΨ4⟩ := hx (σ i) (σ j) s t (by rw [← h1, ← h1]; exact h)
        fun hsp => hne ⟨σ.injective hsp.1, hsp.2⟩
      refine ⟨Ψ, hΨ1, hΨ2, hΨ3, ?_⟩
      simpa only [hsign] using hΨ4
  refine ⟨key (D.reindex e) D e.symm (fun i s => ?_) (fun i s => ?_),
    key D (D.reindex e) e (fun _ _ => rfl) fun _ _ => Iff.rfl⟩
  · show D i s = D (e (e.symm i)) s
    rw [e.apply_symm_apply]
  · show D.IsAhead i s ↔ D.IsAhead (e (e.symm i)) s
    rw [e.apply_symm_apply]

end General

/-! ### A projection which is not an `I`-bundle -/

/-- The projection `(x, y, z) ↦ (x, y)` of `ℝ³` onto the plane is not an `I`-bundle, its fibres
being whole lines; so over it no subset of `ℝ³` is a framed link of a marked diagram, not even
the empty set of the diagram without components. -/
theorem not_isRealization_euclidean {n : ℕ}
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (L : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ D.IsRealization o
      (fun q : EuclideanSpace ℝ (Fin 3) => (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))) L := by
  rintro ⟨⟨s, hs⟩, -⟩
  obtain ⟨e, hb, -⟩ := hs 0
  have hc : CompactSpace
      ((fun q : EuclideanSpace ℝ (Fin 3) => (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))) ⁻¹' {0}) :=
    (e.preimageSingletonHomeomorph hb).symm.compactSpace
  have hK := (isCompact_iff_compactSpace.2 hc).image
    (show Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 by fun_prop)
  have huniv : (fun q : EuclideanSpace ℝ (Fin 3) => q 2) ''
      ((fun q : EuclideanSpace ℝ (Fin 3) => (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))) ⁻¹' {0}) =
      Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    refine ⟨!₂[0, 0, z], ?_, by simp⟩
    ext i
    fin_cases i <;> simp
  rw [huniv] at hK
  exact noncompact_univ ℝ hK

/-! ### The thickened plane -/

/-- The flat round annulus at the level `1 / 2` of the thickened plane `ℝ² × [0, 1]` is a framed
link of every marked diagram on the round circle, for the projection to the plane and any
orientation of the thickened plane: its core projects to the circle, it is parallel to the plane,
and there is no vertex. -/
theorem isRealization_annulus_of_circle
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = fun t => !₂[Real.cos t, Real.sin t])
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)) :
    D.IsRealization o Prod.fst
      (Skein.bandSet fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1] :
          EuclideanSpace ℝ (Fin 2)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Skein.levelAnnulus_band
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) (by norm_num) (by norm_num)
  refine ⟨⟨_, Manifold.isIBundleWithZeroSection_prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))⟩, _, ⟨fun _ => h1, fun _ => Or.inl h2, fun _ => h3, ?_,
    fun _ s u _ => h5 s u⟩, rfl, fun i s => ?_, fun i s u hu => ?_, fun i j s t h hne => ?_⟩
  · intro x hx y hy hxy
    exact Prod.ext (Subsingleton.elim _ _) (h4 hx hy hxy)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hD]
    simp [Skein.planeAnnulus]
  · exact Skein.injective_mfderiv_planeAnnulus s hu
  · exfalso
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [hD] at h
    exact hne ⟨rfl, circleCurve_injective h⟩

/-- The flat round annulus at the level `1 / 2` is a framed link of the marked diagram `circle`,
for every orientation of the thickened plane. -/
theorem circle_isRealization_annulus
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)) :
    circle.IsRealization o Prod.fst
      (Skein.bandSet fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1] :
          EuclideanSpace ℝ (Fin 2)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) :=
  isRealization_annulus_of_circle circle rfl o

/-- A marked diagram of which the flat round annulus at the level `1 / 2` is a framed link lies
in the annulus of the plane between the radii `1 / 2` and `3 / 2`. -/
theorem IsRealization.sq_add_sq_of_annulus {n : ℕ}
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)}
    (h : D.IsRealization o Prod.fst
      (Skein.bandSet fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1] :
          EuclideanSpace ℝ (Fin 2)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))))
    (i : Fin n) (s : ℝ) :
    1 / 4 ≤ D i s 0 ^ 2 + D i s 1 ^ 2 ∧ D i s 0 ^ 2 + D i s 1 ^ 2 ≤ 9 / 4 := by
  obtain ⟨q, ⟨_, s', u, hu, rfl⟩, hq⟩ := h.mem_image i s
  rw [← hq]
  have e : ((1 + u / 2) * Real.cos s') ^ 2 + ((1 + u / 2) * Real.sin s') ^ 2 = (1 + u / 2) ^ 2 := by
    linear_combination (1 + u / 2) ^ 2 * Real.cos_sq_add_sin_sq s'
  have hu' := abs_le.1 hu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  constructor <;> nlinarith [hu'.1, hu'.2]

/-- The flat round annulus around the unit circle is not a framed link of a marked diagram on the
circle of radius `3`. -/
theorem not_isRealization_annulus_of_circle_three
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = fun t => !₂[3 * Real.cos t, 3 * Real.sin t])
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)) :
    ¬ D.IsRealization o Prod.fst
      (Skein.bandSet fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1] :
          EuclideanSpace ℝ (Fin 2)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) := by
  intro h
  have h2 := (h.sq_add_sq_of_annulus 0 0).2
  rw [hD] at h2
  norm_num at h2

/-- A map of the plane into the unit circle of the plane has no injective differential. -/
theorem not_injective_mfderiv_of_sq_add_sq_eq_one {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {x₀ : ℝ × ℝ} (hG : ∀ᶠ x in 𝓝 x₀, G x 0 ^ 2 + G x 1 ^ 2 = 1) :
    ¬ Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G x₀) := by
  intro hinj
  by_cases hd : DifferentiableAt ℝ G x₀
  · have hA := hd.hasFDerivAt
    set A := fderiv ℝ G x₀ with hAdef
    have key : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G x₀ :
        ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = A := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hAinj : Function.Injective A := by
      intro x y hxy
      refine hinj ?_
      rw [congrFun key x, congrFun key y]
      exact hxy
    have h0 := hasFDerivWithinAt_univ.1
      (hasFDerivWithinAt_euclidean.1 (hasFDerivWithinAt_univ.2 hA) 0)
    have h1 := hasFDerivWithinAt_univ.1
      (hasFDerivWithinAt_euclidean.1 (hasFDerivWithinAt_univ.2 hA) 1)
    have hN := (h0.pow 2).add (h1.pow 2)
    have hN0 : HasFDerivAt (fun x => G x 0 ^ 2 + G x 1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) x₀ :=
      (hasFDerivAt_const (1 : ℝ) x₀).congr_of_eventuallyEq hG
    have hu := hN.unique hN0
    have hperp : ∀ v : ℝ × ℝ, G x₀ 0 * A v 0 + G x₀ 1 * A v 1 = 0 := by
      intro v
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hu
      simp at this
      linarith
    have hg : G x₀ 0 ^ 2 + G x₀ 1 ^ 2 = 1 := hG.self_of_nhds
    set g₀ := G x₀ 0
    set g₁ := G x₀ 1
    -- the images of the two basis vectors are multiples of `(-g₁, g₀)`
    set l₁ := -g₁ * A (1, 0) 0 + g₀ * A (1, 0) 1 with hl₁
    set l₂ := -g₁ * A (0, 1) 0 + g₀ * A (0, 1) 1 with hl₂
    have p1 := hperp (1, 0)
    have p2 := hperp (0, 1)
    have a1 : A (1, 0) 0 = -g₁ * l₁ := by
      rw [hl₁]
      linear_combination (-(A (1, 0) 0)) * hg + g₀ * p1
    have b1 : A (1, 0) 1 = g₀ * l₁ := by
      rw [hl₁]
      linear_combination (-(A (1, 0) 1)) * hg + g₁ * p1
    have a2 : A (0, 1) 0 = -g₁ * l₂ := by
      rw [hl₂]
      linear_combination (-(A (0, 1) 0)) * hg + g₀ * p2
    have b2 : A (0, 1) 1 = g₀ * l₂ := by
      rw [hl₂]
      linear_combination (-(A (0, 1) 1)) * hg + g₁ * p2
    have hv : A (l₂, -l₁) = A 0 := by
      have e : ((l₂, -l₁) : ℝ × ℝ) = l₂ • ((1 : ℝ), (0 : ℝ)) + (-l₁) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, map_smul, map_zero]
      ext i
      fin_cases i
      · simp [a1, a2]
        ring
      · simp [b1, b2]
        ring
    have h2 := hAinj hv
    have hl2 : l₂ = 0 := congrArg Prod.fst h2
    have hl1 : l₁ = 0 := by
      have := congrArg Prod.snd h2
      simpa using this
    have hz : A (1, 0) = A 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · simp [a1, hl1]
      · simp [b1, hl1]
    have h3 := hAinj hz
    exact one_ne_zero (congrArg Prod.fst h3)
  · have hz : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G x₀ = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt fun h => hd (mdifferentiableAt_iff_differentiableAt.1 h)
    rw [hz] at hinj
    have h3 : ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) :=
      @hinj ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) rfl
    exact one_ne_zero (congrArg Prod.fst h3)

/-- A framed link of a marked diagram with one component in the plane is not contained in the
cylinder over the unit circle of the plane: its bands are parallel to the plane, and a band in
the cylinder is nowhere parallel to it. -/
theorem not_isRealization_of_subset_cylinder
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval))
    {L : Set (EuclideanSpace ℝ (Fin 2) × unitInterval)}
    (hL : ∀ q ∈ L, q.1 0 ^ 2 + q.1 1 ^ 2 = 1) : ¬ D.IsRealization o Prod.fst L := by
  rintro ⟨-, b, -, rfl, -, hflat, -⟩
  refine not_injective_mfderiv_of_sq_add_sq_eq_one ?_ (hflat 0 0 0 (by simp))
  have hopen : {x : ℝ × ℝ | x.2 ∈ Set.Ioo (-1 : ℝ) 1} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds (by simp)
  filter_upwards [hopen] with x hx
  exact hL (b 0 x) ⟨0, x.1, x.2, abs_le.2 ⟨hx.1.le, hx.2.le⟩, rfl⟩

/-- The cylinder over the round circle between the heights `1 / 2 - sin 1 / 4` and
`1 / 2 + sin 1 / 4` of the thickened plane is an embedded annulus in the interior whose core
projects onto the round circle. -/
theorem isTwistedBandFamily_cylinder_prod :
    Skein.IsTwistedBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2)),
          (⟨1 / 2 + Real.sin x.2 / 4, by linarith [Real.neg_one_le_sin x.2],
            by linarith [Real.sin_le_one x.2]⟩ : unitInterval)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Skein.levelCylinder_band
    (fun x => (⟨1 / 2 + Real.sin x.2 / 4, by linarith [Real.neg_one_le_sin x.2],
      by linarith [Real.sin_le_one x.2]⟩ : unitInterval)) fun _ => rfl
  refine ⟨fun _ => h1, fun _ => Or.inl h2, fun _ => h3, ?_, fun _ s u _ => h5 s u⟩
  intro x hx y hy hxy
  exact Prod.ext (Subsingleton.elim _ _) (h4 hx hy hxy)

/-- The cylinder over the round circle is an embedded annulus in the thickened plane, but it is
not parallel to the plane: it is not a framed link of any marked diagram with one component in
the plane, although its core projects onto the round circle. -/
theorem not_isRealization_cylinder
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)) :
    ¬ D.IsRealization o Prod.fst
      (Skein.bandSet fun (_ : Fin 1) (x : ℝ × ℝ) =>
        ((!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2)),
          (⟨1 / 2 + Real.sin x.2 / 4, by linarith [Real.neg_one_le_sin x.2],
            by linarith [Real.sin_le_one x.2]⟩ : unitInterval))) := by
  refine not_isRealization_of_subset_cylinder D o ?_
  rintro _ ⟨_, s, u, -, rfl⟩
  simp

/-! ### Two stacked annuli: the rule at a vertex -/

/-- Two flat round annuli in the thickened plane `ℝ² × [0, 1]`, one above the other: the annulus
between the radii `1 / 2` and `3 / 2` around the unit circle, at the level `3 / 4`, and the
annulus of the same radii around the circle of radius `1` with centre `(1, 1)`, at the level
`1 / 4`.  Their cores project to two circles which cross at the points `(1, 0)` and `(0, 1)`. -/
noncomputable def twoAnnuli (i : Fin 2) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) × unitInterval :=
  ![((!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1] : EuclideanSpace ℝ (Fin 2)),
      (⟨3 / 4, by norm_num, by norm_num⟩ : unitInterval)),
    ((!₂[1 + (1 + x.2 / 2) * Real.cos x.1, 1 + (1 + x.2 / 2) * Real.sin x.1] :
      EuclideanSpace ℝ (Fin 2)), (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval))] i

/-- The two annuli above are the stacked annuli of the lemma file. -/
private theorem twoAnnuli_eq : twoAnnuli = Skein.stackedAnnuli := by
  funext i x
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine Prod.ext ?_ rfl
    ext k
    fin_cases k <;> simp [twoAnnuli, Skein.stackedAnnuli, Skein.planeAnnulus]
  · refine Prod.ext ?_ rfl
    ext k
    fin_cases k <;> simp [twoAnnuli, Skein.stackedAnnuli, Skein.planeAnnulus, add_comm]

/-- The sign of the mark depends only on the point of the circle. -/
theorem aheadSign_congr {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] {n : ℕ} (D : MarkedDiagram J F n) (i : Fin n) {s s' : ℝ}
    (hc : Real.cos s = Real.cos s') (hs : Real.sin s = Real.sin s') :
    D.aheadSign i s = D.aheadSign i s' := by
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  have h : D.IsAhead i s ↔ D.IsAhead i s' := by
    rw [show s = s' + k * (2 * Real.pi) by linarith]
    exact isAhead_add_int_mul D i s' k
  unfold aheadSign
  by_cases hh : D.IsAhead i s'
  · rw [if_pos (h.2 hh), if_pos hh]
  · rw [if_neg fun x => hh (h.1 x), if_neg hh]

/-- For a marked diagram on the unit circle and the circle of radius `1` with centre `(1, 1)`,
read in the identity chart of the plane, the branch of the first circle through the parameter
`s` passes over the branch of the second through the parameter `t` exactly when the signs of the
two marks and `sin (t - s)` have a positive product. -/
theorem overIn_twoCircles_iff
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
    (h0 : ∀ t, D 0 t = !₂[Real.cos t, Real.sin t])
    (h1 : ∀ t, D 1 t = !₂[1 + Real.cos t, 1 + Real.sin t]) (s t : ℝ) :
    D.OverIn (OpenPartialHomeomorph.refl _) 0 s 1 t ↔
      0 < D.aheadSign 0 s * D.aheadSign 1 t *
        (Real.cos s * Real.sin t - Real.sin s * Real.cos t) := by
  have e0 : (fun u => (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (D 0 u)) =
      Skein.twoCircles 0 := funext fun u => (h0 u).trans (Skein.twoCircles_zero u).symm
  have e1 : (fun u => (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (D 1 u)) =
      Skein.twoCircles 1 := funext fun u => (h1 u).trans (Skein.twoCircles_one u).symm
  unfold OverIn markedDir
  rw [e0, e1, planeDet_smul_smul, Skein.deriv_twoCircles, Skein.deriv_twoCircles]
  have e : planeDet (!₂[-Real.sin s, Real.cos s] : EuclideanSpace ℝ (Fin 2))
      !₂[-Real.sin t, Real.cos t] = Real.cos s * Real.sin t - Real.sin s * Real.cos t := by
    simp [planeDet]
    ring
  rw [e]

/-- **The rule at a vertex in the thickened plane.**  Let `D` be a marked diagram on the unit
circle and the circle of radius `1` with centre `(1, 1)`, which cross at the points `(1, 0)` and
`(0, 1)`.  For the standard orientation of the thickened plane `ℝ² × [0, 1]`, the two stacked
annuli `twoAnnuli`, the annulus over the first circle lying above the annulus over the second,
form a framed link of `D` exactly when the marked corners say, in the identity chart of the
plane, that the first circle passes over the second at both vertices. -/
theorem isRealization_twoAnnuli_iff
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
    (h0 : ∀ t, D 0 t = !₂[Real.cos t, Real.sin t])
    (h1 : ∀ t, D 1 t = !₂[1 + Real.cos t, 1 + Real.sin t]) :
    D.IsRealization ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1))
        Prod.fst (Skein.bandSet twoAnnuli) ↔
      D.OverIn (OpenPartialHomeomorph.refl _) 0 0 1 (-(Real.pi / 2)) ∧
        D.OverIn (OpenPartialHomeomorph.refl _) 0 (Real.pi / 2) 1 Real.pi := by
  have hDfun : ∀ i, D i = Skein.twoCircles i :=
    Fin.forall_fin_two.2 ⟨funext fun t => (h0 t).trans (Skein.twoCircles_zero t).symm,
      funext fun t => (h1 t).trans (Skein.twoCircles_one t).symm⟩
  have hderiv : ∀ i s, deriv (fun u => (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)))
      (D i u)) s = deriv (Skein.twoCircles i) s := by
    intro i s
    rw [← hDfun i]
    rfl
  have hdiff : ∀ i s, DifferentiableAt ℝ (Skein.twoCircles i) s := fun i s =>
    (Skein.contDiff_twoCircles i).differentiable (by simp) s
  rw [twoAnnuli_eq]
  constructor
  · rintro ⟨-, b, hb, hL, hcore, -, hcross⟩
    have hmem : ∀ i s, ∃ j x u, |u| ≤ 1 ∧ Skein.stackedAnnuli j (x, u) = b i (s, 0) := by
      intro i s
      have h : b i (s, 0) ∈ Skein.bandSet b := ⟨i, s, 0, by simp, rfl⟩
      rw [← hL] at h
      exact h
    have hcont : ∀ i, Continuous fun s : ℝ => b i (s, 0) := fun i =>
      (hb.1 i).continuous.comp (by fun_prop)
    have hh0 : ∀ s, ((b 0 (s, 0)).2 : ℝ) = 3 / 4 := by
      intro s
      rw [Skein.stackedAnnuli_height_eq (hcont 0) (hmem 0) s Real.pi]
      rcases Skein.stackedAnnuli_mem (hmem 0 Real.pi) with h | h
      · exact h.1
      · exfalso
        have hp : (b 0 (Real.pi, 0)).1 = D 0 Real.pi := hcore 0 Real.pi
        have h2 := h.2
        rw [hp, h0] at h2
        norm_num at h2
    have hh1 : ∀ s, ((b 1 (s, 0)).2 : ℝ) = 1 / 4 := by
      intro s
      rw [Skein.stackedAnnuli_height_eq (hcont 1) (hmem 1) s 0]
      rcases Skein.stackedAnnuli_mem (hmem 1 0) with h | h
      · exfalso
        have hp : (b 1 (0, 0)).1 = D 1 0 := hcore 1 0
        have h2 := h.2
        rw [hp, h1] at h2
        norm_num at h2
      · exact h.1
    have key : ∀ s t, D 0 s = D 1 t → D.OverIn (OpenPartialHomeomorph.refl _) 0 s 1 t := by
      intro s t hst
      obtain ⟨Ψ, hΨ, hfib, hor, hev⟩ := hcross 0 1 s t hst fun h => by simpa using h.1
      have h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ),
          (Ψ !₂[τ, 0, 1]).1 = Skein.twoCircles 0 (s + D.aheadSign 0 s * τ) := by
        filter_upwards [hev] with τ hτ
        rw [hτ.1]
        exact (hcore 0 _).trans (congrFun (hDfun 0) _)
      have h₂ : ∀ᶠ τ in 𝓝 (0 : ℝ),
          (Ψ !₂[0, τ, 0]).1 = Skein.twoCircles 1 (t + D.aheadSign 1 t * τ) := by
        filter_upwards [hev] with τ hτ
        rw [hτ.2]
        exact (hcore 1 _).trans (congrFun (hDfun 1) _)
      have hτ0 := hev.self_of_nhds
      have H1 : ((Ψ !₂[0, 0, 1]).2 : ℝ) = 3 / 4 := by
        rw [hτ0.1]
        exact hh0 _
      have H0 : ((Ψ !₂[0, 0, 0]).2 : ℝ) = 1 / 4 := by
        rw [hτ0.2]
        exact hh1 _
      have hpos := Skein.crossingChart_height_level hΨ hfib hor (hdiff 0 s) (hdiff 1 t) h₁ h₂
        (by rw [H0]; norm_num)
      rw [H1, H0] at hpos
      unfold OverIn markedDir
      rw [hderiv, hderiv]
      linarith
    exact ⟨key 0 (-(Real.pi / 2)) (by rw [h0, h1]; simp),
      key (Real.pi / 2) Real.pi (by rw [h0, h1]; simp)⟩
  · rintro ⟨hA, hB⟩
    have hover : ∀ s t, Skein.twoCircles 0 s = Skein.twoCircles 1 t →
        0 < planeDet (D.aheadSign 0 s • deriv (Skein.twoCircles 0) s)
          (D.aheadSign 1 t • deriv (Skein.twoCircles 1) t) := by
      intro s t hst
      have hO : D.OverIn (OpenPartialHomeomorph.refl _) 0 s 1 t := by
        rw [overIn_twoCircles_iff D h0 h1] at hA hB ⊢
        rcases Skein.twoCircles_zero_eq_one hst with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
        · rw [aheadSign_congr D 0 (s' := 0) (by simp [c1]) (by simp [c2]),
            aheadSign_congr D 1 (s' := -(Real.pi / 2)) (by simp [c3]) (by simp [c4]), c1, c2, c3,
            c4]
          simpa using hA
        · rw [aheadSign_congr D 0 (s' := Real.pi / 2) (by simp [c1]) (by simp [c2]),
            aheadSign_congr D 1 (s' := Real.pi) (by simp [c3]) (by simp [c4]), c1, c2, c3, c4]
          simpa using hB
      unfold OverIn markedDir at hO
      rwa [hderiv, hderiv] at hO
    refine ⟨⟨_, Manifold.isIBundleWithZeroSection_prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))⟩, Skein.stackedAnnuli,
      ⟨fun i => (Skein.stackedAnnuli_band i).1, fun i => Or.inl (Skein.stackedAnnuli_band i).2.1,
        fun i => (Skein.stackedAnnuli_band i).2.2.1, Skein.injOn_stackedAnnuli,
        fun i s u _ => (Skein.stackedAnnuli_band i).2.2.2 s u⟩, rfl, fun i s => ?_,
      fun i s u hu => Skein.injective_mfderiv_fst_stackedAnnuli i s hu, fun i j s t hst hne => ?_⟩
    · rw [Skein.stackedAnnuli_core, hDfun]
    · rw [hDfun i, hDfun j] at hst
      have hpos : 0 < planeDet (D.aheadSign i s • deriv (Skein.twoCircles i) s)
          (D.aheadSign j t • deriv (Skein.twoCircles j) t) *
            ((Skein.stackedLevel i : ℝ) - Skein.stackedLevel j) := by
        have hi : i = 0 ∨ i = 1 := by omega
        have hj : j = 0 ∨ j = 1 := by omega
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd ⟨rfl, Skein.twoCircles_eq_self hst⟩ hne
        · have := hover s t hst
          rw [Skein.stackedLevel_zero, Skein.stackedLevel_one]
          linarith
        · have := hover t s hst.symm
          have e : planeDet (D.aheadSign 1 s • deriv (Skein.twoCircles 1) s)
              (D.aheadSign 0 t • deriv (Skein.twoCircles 0) t) =
              -planeDet (D.aheadSign 0 t • deriv (Skein.twoCircles 0) t)
                (D.aheadSign 1 s • deriv (Skein.twoCircles 1) s) := by
            simp only [planeDet]
            ring
          rw [e, Skein.stackedLevel_zero, Skein.stackedLevel_one]
          linarith
        · exact absurd ⟨rfl, Skein.twoCircles_eq_self hst⟩ hne
      obtain ⟨Ψ, k1, k2, k3, k4⟩ := Skein.exists_crossingChart_level
        (Skein.contDiff_twoCircles i) (Skein.contDiff_twoCircles j) (D.aheadSign i s)
        (D.aheadSign j t) (Skein.stackedLevel_mem i) (Skein.stackedLevel_mem j) hst hpos
      refine ⟨Ψ, k1, k2, k3, Filter.Eventually.of_forall fun τ => ⟨?_, ?_⟩⟩
      · rw [(k4 τ).1, Skein.stackedAnnuli_core]
      · rw [(k4 τ).2, Skein.stackedAnnuli_core]

/-- In terms of the marks: at the vertex `(1, 0)` the first circle passes over the second exactly
when one of the two marks is ahead and the other behind, and at the vertex `(0, 1)` exactly when
both marks are ahead or both behind. -/
theorem overIn_twoCircles_marks
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
    (h0 : ∀ t, D 0 t = !₂[Real.cos t, Real.sin t])
    (h1 : ∀ t, D 1 t = !₂[1 + Real.cos t, 1 + Real.sin t]) :
    (D.OverIn (OpenPartialHomeomorph.refl _) 0 0 1 (-(Real.pi / 2)) ↔
        (D.IsAhead 0 0 ↔ ¬ D.IsAhead 1 (-(Real.pi / 2)))) ∧
      (D.OverIn (OpenPartialHomeomorph.refl _) 0 (Real.pi / 2) 1 Real.pi ↔
        (D.IsAhead 0 (Real.pi / 2) ↔ D.IsAhead 1 Real.pi)) := by
  rw [overIn_twoCircles_iff D h0 h1, overIn_twoCircles_iff D h0 h1]
  unfold aheadSign
  constructor
  · by_cases ha : D.IsAhead 0 0 <;> by_cases hb : D.IsAhead 1 (-(Real.pi / 2)) <;> simp [ha, hb]
  · by_cases ha : D.IsAhead 0 (Real.pi / 2) <;> by_cases hb : D.IsAhead 1 Real.pi <;>
      simp [ha, hb]

/-- The marked diagram on the unit circle and the circle of radius `1` with centre `(1, 1)` with
prescribed marks: `a₀` and `a₁` say whether the marked corner at the vertex `(1, 0)` is bounded
by the half-branch ahead on the first and on the second circle, and `b₀`, `b₁` say the same at
the vertex `(0, 1)`. -/
noncomputable def markedTwoCircles (a₀ a₁ b₀ b₁ : Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 :=
  ofCurves Skein.twoCircles Skein.contDiff_twoCircles Skein.periodic_twoCircles
    Skein.deriv_twoCircles_ne_zero Skein.twoCircles_transversal Skein.twoCircles_no_triple
    (fun i s =>
      (i = 0 ∧ (Real.cos s = 1 ∧ Real.sin s = 0 ∧ a₀ = true ∨
        Real.cos s = 0 ∧ Real.sin s = 1 ∧ b₀ = true)) ∨
      (i = 1 ∧ (Real.cos s = 0 ∧ Real.sin s = -1 ∧ a₁ = true ∨
        Real.cos s = -1 ∧ Real.sin s = 0 ∧ b₁ = true)))
    (fun i t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i s h => by
      rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
      · refine ⟨1, -(Real.pi / 2), ?_, fun h' => by simpa using h'.1⟩
        ext k
        fin_cases k <;> simp [Skein.twoCircles, h.1, h.2.1]
      · refine ⟨1, Real.pi, ?_, fun h' => by simpa using h'.1⟩
        ext k
        fin_cases k <;> simp [Skein.twoCircles, h.1, h.2.1]
      · refine ⟨0, 0, ?_, fun h' => by simpa using h'.1⟩
        ext k
        fin_cases k <;> simp [Skein.twoCircles, h.1, h.2.1]
      · refine ⟨0, Real.pi / 2, ?_, fun h' => by simpa using h'.1⟩
        ext k
        fin_cases k <;> simp [Skein.twoCircles, h.1, h.2.1])

/-- The curves of `markedTwoCircles`. -/
theorem markedTwoCircles_apply (a₀ a₁ b₀ b₁ : Bool) (t : ℝ) :
    markedTwoCircles a₀ a₁ b₀ b₁ 0 t = !₂[Real.cos t, Real.sin t] ∧
      markedTwoCircles a₀ a₁ b₀ b₁ 1 t = !₂[1 + Real.cos t, 1 + Real.sin t] :=
  ⟨Skein.twoCircles_zero t, Skein.twoCircles_one t⟩

/-- The marks of `markedTwoCircles` at the two vertices. -/
theorem markedTwoCircles_isAhead (a₀ a₁ b₀ b₁ : Bool) :
    ((markedTwoCircles a₀ a₁ b₀ b₁).IsAhead 0 0 ↔ a₀ = true) ∧
      ((markedTwoCircles a₀ a₁ b₀ b₁).IsAhead 1 (-(Real.pi / 2)) ↔ a₁ = true) ∧
      ((markedTwoCircles a₀ a₁ b₀ b₁).IsAhead 0 (Real.pi / 2) ↔ b₀ = true) ∧
      ((markedTwoCircles a₀ a₁ b₀ b₁).IsAhead 1 Real.pi ↔ b₁ = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : Fin 2) = 0 ∧ _ ∨ (0 : Fin 2) = 1 ∧ _ ↔ _
    simp
  · change (1 : Fin 2) = 0 ∧ _ ∨ (1 : Fin 2) = 1 ∧ _ ↔ _
    simp
  · change (0 : Fin 2) = 0 ∧ _ ∨ (0 : Fin 2) = 1 ∧ _ ↔ _
    simp
  · change (1 : Fin 2) = 0 ∧ _ ∨ (1 : Fin 2) = 1 ∧ _ ↔ _
    simp

/-- The two stacked annuli form a framed link of `markedTwoCircles a₀ a₁ b₀ b₁` exactly when the
marks differ at the vertex `(1, 0)` and agree at the vertex `(0, 1)`: these are the four marked
diagrams, out of sixteen, in which the first circle passes over the second at both vertices. -/
theorem markedTwoCircles_isRealization_iff (a₀ a₁ b₀ b₁ : Bool) :
    (markedTwoCircles a₀ a₁ b₀ b₁).IsRealization
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Prod.fst
        (Skein.bandSet twoAnnuli) ↔ a₀ ≠ a₁ ∧ b₀ = b₁ := by
  have h0 := fun t => (markedTwoCircles_apply a₀ a₁ b₀ b₁ t).1
  have h1 := fun t => (markedTwoCircles_apply a₀ a₁ b₀ b₁ t).2
  obtain ⟨m1, m2, m3, m4⟩ := markedTwoCircles_isAhead a₀ a₁ b₀ b₁
  rw [isRealization_twoAnnuli_iff _ h0 h1, (overIn_twoCircles_marks _ h0 h1).1,
    (overIn_twoCircles_marks _ h0 h1).2, m1, m2, m3, m4]
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> simp

/-- Example: the two stacked annuli are a framed link of a marked diagram with two vertices, a
diagram of two unlinked circles. -/
theorem markedTwoCircles_isRealization :
    (markedTwoCircles true false true true).IsRealization
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Prod.fst
      (Skein.bandSet twoAnnuli) :=
  (markedTwoCircles_isRealization_iff _ _ _ _).2 ⟨by simp, rfl⟩

/-- Non-example: changing the marked corner at one vertex gives a diagram of the Hopf link, and
the two stacked annuli, which are not linked, are not a framed link of it. -/
theorem not_markedTwoCircles_isRealization :
    ¬ (markedTwoCircles true true true true).IsRealization
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Prod.fst
      (Skein.bandSet twoAnnuli) := fun h =>
  ((markedTwoCircles_isRealization_iff _ _ _ _).1 h).1 rfl

/-! ### A vertex of a component with itself -/

/-- A flat annulus in the thickened plane over the figure-eight curve `t ↦ (sin t, sin 2t)`, at the
height `1 / 2 + cos t / 4`: at the origin, which the curve passes at the parameters `0` and `π`,
the branch through `0` lies above the branch through `π`. -/
noncomputable def eightAnnulus (_ : Fin 1) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) × unitInterval :=
  (!₂[Real.sin x.1 - x.2 / 8 * Real.cos (2 * x.1), Real.sin (2 * x.1) + x.2 / 16 * Real.cos x.1],
    ⟨1 / 2 + Real.cos x.1 / 4, by linarith [Real.neg_one_le_cos x.1],
      by linarith [Real.cos_le_one x.1]⟩)

/-- With equal marks the signs at the two parameters of the vertex of the figure-eight agree. -/
theorem aheadSign_markedEight (a : Bool) {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0) :
    (markedEight a a).aheadSign 0 s * (markedEight a a).aheadSign 0 t = 1 := by
  have h {r : ℝ} (hr : Real.sin r = 0) : (markedEight a a).IsAhead 0 r ↔ a = true := by
    change Real.sin r = 0 ∧ (Real.cos r = 1 ∧ a = true ∨ Real.cos r = -1 ∧ a = true) ↔ _
    rw [← or_and_right, ← Real.sin_eq_zero_iff_cos_eq]
    tauto
  unfold aheadSign
  cases a <;> simp [h hs, h ht]

/-- **The rule at a vertex of a component with itself.**  The annulus over the figure-eight curve is
a framed link of the marked figure-eight exactly when the marked corner lies between the two
half-branches ahead or between the two half-branches behind. -/
theorem markedEight_isRealization_iff (a b : Bool) :
    (markedEight a b).IsRealization
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Prod.fst
        (Skein.bandSet eightAnnulus) ↔ a = b := by
  have hdiff (s : ℝ) : DifferentiableAt ℝ eightCurve s :=
    contDiff_eightCurve.differentiable (by simp) s
  obtain ⟨h1, h2, h3, h4, h5⟩ := Skein.eightBand
  constructor
  · rintro ⟨-, c, hc, hL, hcore, -, hcross⟩
    have hmem (s : ℝ) : ∃ t u, |u| ≤ 1 ∧ (Skein.eightStrip (t, u), Skein.eightHeight t) =
        c 0 (s, 0) := by
      have h : c 0 (s, 0) ∈ Skein.bandSet c := ⟨0, s, 0, by simp, rfl⟩
      rw [← hL] at h
      obtain ⟨_, t, u, hu, h⟩ := h
      exact ⟨t, u, hu, h⟩
    obtain ⟨hup, hlow⟩ := Skein.eightBand_height (γ := fun s => c 0 (s, 0))
      ((hc.1 0).continuous.comp (by fun_prop)) (hcore 0) hmem
    obtain ⟨Ψ, hΨ, hfib, hor, hev⟩ := hcross 0 0 0 Real.pi
      ((eightCurve_of_sin_eq_zero Real.sin_zero).trans (eightCurve_of_sin_eq_zero Real.sin_pi).symm)
      (by simpa using not_sameParam_add_pi (0 : Fin 1) 0 0)
    have hev0 := hev.self_of_nhds
    simp only [mul_zero, add_zero] at hev0
    have hpos := Skein.crossingChart_height_level hΨ hfib hor (hdiff 0) (hdiff Real.pi)
      (hev.mono fun τ hτ => by rw [hτ.1]; exact hcore 0 _)
      (hev.mono fun τ hτ => by rw [hτ.2]; exact hcore 0 _) (by rw [hev0.2]; linarith)
    rw [hev0.1, hev0.2, planeDet_smul_smul, planeDet_deriv_eightCurve_zero_pi] at hpos
    have h0 := markedEight_isAhead_zero a b
    have hπ := markedEight_isAhead_pi a b
    unfold aheadSign at hpos
    cases a <;> cases b <;> simp only [h0, hπ] at hpos ⊢ <;> norm_num at hpos <;> linarith
  · rintro rfl
    refine ⟨⟨_, Manifold.isIBundleWithZeroSection_prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))⟩, eightAnnulus,
      ⟨fun _ => h1, fun _ => Or.inl h2, fun _ => h3, fun x hx y hy hxy =>
        Prod.ext (Subsingleton.elim _ _) (h4 hx hy hxy), fun _ s u _ => h5 s u⟩, rfl,
      fun i s => ?_, fun i s u hu => Skein.injective_mfderiv_eightStrip s hu,
      fun i j s t h hne => ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact Skein.eightStrip_core s
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam rfl h hne
      have hsign := aheadSign_markedEight a hs ht
      set σ := (markedEight a a).aheadSign 0 s
      set σ' := (markedEight a a).aheadSign 0 t
      have hlin (r k : ℝ) : ContDiff ℝ ∞ fun τ : ℝ => r + k * τ := by fun_prop
      have hmem (r : ℝ) : 1 / 2 + Real.cos r / 4 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
        ⟨by linarith [Real.neg_one_le_cos r], by linarith [Real.cos_le_one r]⟩
      obtain ⟨Ψ, k1, k2, k3, k4⟩ := Skein.exists_crossingChart
        (contDiff_eightCurve.comp (hlin s σ)) (contDiff_eightCurve.comp (hlin t σ'))
        (contDiff_const.add ((Real.contDiff_cos.comp (hlin s σ)).div_const 4))
        (contDiff_const.add ((Real.contDiff_cos.comp (hlin t σ')).div_const 4))
        (fun τ => hmem _) (fun τ => hmem _)
        (by simpa using show eightCurve s = eightCurve t from h) (by
          have d1 := (Skein.hasDerivAt_comp_affine (hdiff s) σ).deriv
          have d2 := (Skein.hasDerivAt_comp_affine (hdiff t) σ').deriv
          rw [deriv_eightCurve_of_sin_eq_zero hs] at d1
          rw [deriv_eightCurve_of_sin_eq_zero ht] at d2
          have hs2 := Real.sin_sq_add_cos_sq s
          rw [hs] at hs2
          simp only [Function.comp_def, d1, d2]
          have e : (σ * Real.cos s * (σ' * 2) - σ * 2 * (σ' * Real.cos t)) *
              (Real.cos s / 4 - Real.cos t / 4) = 2 := by
            linear_combination (Real.cos s - Real.cos t) ^ 2 / 2 * hsign + 2 * hs2 -
              (3 * Real.cos s - Real.cos t) / 2 * hc
          simp [e])
      refine ⟨Ψ, k1, k2, k3, Filter.Eventually.of_forall fun τ => ⟨?_, ?_⟩⟩
      · exact Prod.ext ((k4 τ).1.trans (Skein.eightStrip_core _).symm) (Subtype.ext (k4 τ).2.1)
      · exact Prod.ext ((k4 τ).2.2.1.trans (Skein.eightStrip_core _).symm)
          (Subtype.ext (k4 τ).2.2.2)

/-! ### A Möbius band in a twisted thickening -/

/-- The core circle of the open Möbius strip, as a marked diagram with one component and no
vertex: the curve `s ↦ (s / 2π, 0)` of the strip, which passes once through each of its
points. -/
noncomputable def moebiusCore : MarkedDiagram 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip 1 where
  toFun _ := Manifold.MoebiusStrip.coreLoop
  finrank_eq_two' := by simp
  contMDiff' _ := Manifold.MoebiusStrip.contMDiff_coreLoop
  periodic' _ := Manifold.MoebiusStrip.coreLoop_periodic
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' _ t := Manifold.MoebiusStrip.mfderiv_coreLoop_ne_zero t
  transversal' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j, Manifold.MoebiusStrip.exists_int_of_coreLoop_eq h⟩ hne
  no_triple' i j _ _ _ _ h _ :=
    Or.inl ⟨Subsingleton.elim i j, Manifold.MoebiusStrip.exists_int_of_coreLoop_eq h⟩
  IsAhead _ _ := False
  isAhead_periodic' _ _ := Iff.rfl
  isAhead_crossing' _ _ h := h.elim

/-- The diagram `moebiusCore` has no vertex: two parameters with the same image are the same
point of the circle. -/
theorem moebiusCore_sameParam {i j : Fin 1} {s t : ℝ} (h : moebiusCore i s = moebiusCore j t) :
    SameParam i j s t :=
  ⟨Subsingleton.elim i j, Manifold.MoebiusStrip.exists_int_of_coreLoop_eq h⟩

open Manifold.MoebiusStrip in
/-- **A Möbius band as a framed link.**  The open Möbius strip is not orientable, and its twisted
thickening, the quotient of `ℝ² × [0, 1]` by `(x, y, z) ↦ (x + 1, -y, 1 - z)` with its projection
to the strip, is orientable and is not a product: no trivialisation is defined over the whole
strip.  For every orientation of the thickening, the part of its zero section over the closed
band `|y| ≤ 1 / 2` around the core circle `y = 0` of the strip is a framed link of the core
circle, a marked diagram with one component and no vertex whose curve reverses the orientation
of the surface.  This framed link is a Möbius band (`Thickening.band_add_two_pi`), not an
annulus. -/
theorem moebiusCore_isRealization :
    ¬ Manifold.IsOrientableB 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip ∧
      Manifold.IsOrientableB (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening ∧
      (¬ ∃ e : Bundle.Trivialization unitInterval thickeningCore.proj, e.baseSet = Set.univ) ∧
      ∀ o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
        moebiusCore.IsRealization o thickeningCore.proj
          (Thickening.zero '' {p : Manifold.MoebiusStrip | |p.1.2| ≤ 1 / 2}) := by
  refine ⟨fun ⟨o⟩ => not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩,
    Thickening.isOrientable, Thickening.not_exists_trivialization_univ, fun o => ?_⟩
  refine ⟨⟨Thickening.zero, fun b => ⟨thickeningCore.localTriv (thickeningCore.indexAt b),
    thickeningCore.mem_baseSet_at b, Thickening.contMDiffOn_localTriv _,
    Thickening.contMDiffOn_localTriv_symm _, fun y _ => ⟨rfl, Thickening.localTriv_zero _ y⟩⟩⟩,
    fun _ => Thickening.band, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · refine ⟨fun _ => Thickening.contMDiff_band, fun _ => Or.inr Thickening.band_add_two_pi,
      fun _ s u _ => Thickening.injective_mfderiv_band (s, u), ?_,
      fun _ s u _ => Thickening.isInteriorPoint_zero _⟩
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy hxy
    exact Prod.ext (Subsingleton.elim i j) (Thickening.injOn_band hx.1 hy.1 hxy)
  · rw [← Thickening.band_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨0, y.1, y.2, hy, rfl⟩
    · rintro ⟨_, s, t, ht, rfl⟩
      exact ⟨(s, t), ht, rfl⟩
  · intro _ s u _
    exact ((isLocalDiffeomorph_coreStrip (s, u)).bijective_mfderiv (by simp)).1
  · intro i j s t h hne
    exact absurd (moebiusCore_sameParam h) hne

open Manifold.MoebiusStrip in
/-- In the twisted thickening a framed link of the core circle of the Möbius strip cannot be
moved off the zero section: every framed link of the core circle contains a point of the zero
section over the core circle, because the levels are reflected when the seam of the strip is
crossed.  In the thickened plane, by contrast, a framed link of a circle lies at any level. -/
theorem IsRealization.exists_zero_mem_of_moebiusCore
    {o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening} {L : Set Thickening}
    (h : moebiusCore.IsRealization o thickeningCore.proj L) :
    ∃ s, Thickening.zero (coreLoop s) ∈ L := by
  obtain ⟨-, b, hb, rfl, hc, -⟩ := h
  obtain ⟨s, hs⟩ := Thickening.exists_eq_of_lifts_coreLoop (a := fun s => b 0 (s, 0))
    (b := fun s => Thickening.zero (coreLoop s))
    ((hb.1 0).continuous.comp (continuous_id.prodMk continuous_const))
    (Thickening.contMDiff_zero.continuous.comp contMDiff_coreLoop.continuous)
    (fun s => hc 0 s) (fun s => rfl)
    (fun s => by
      rcases hb.2.1 0 with h | h
      · exact h s 0
      · simpa using h s 0)
    (fun s => by simp only [coreLoop_periodic s])
  exact ⟨s, hs ▸ ⟨0, s, 0, by simp, rfl⟩⟩

open Manifold.MoebiusStrip in
/-- Non-example: the image in the twisted thickening of the two sheets `z = 1 / 4` and
`z = 3 / 4` over the strip `|y| ≤ 1 / 2` of the thickened plane, which the glide reflection
`(x, y, z) ↦ (x + 1, -y, 1 - z)` exchanges, is not a framed link of the core circle: it misses
the zero section. -/
theorem not_isRealization_moebiusCore_levels
    (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening) :
    ¬ moebiusCore.IsRealization o thickeningCore.proj
      (cover '' {a | |a.1.2| ≤ 1 / 2 ∧ ((a.2 : ℝ) = 1 / 4 ∨ (a.2 : ℝ) = 3 / 4)}) := by
  intro h
  obtain ⟨s, a, ⟨-, ha⟩, hs⟩ := h.exists_zero_mem_of_moebiusCore
  have h2 := coe_snd_of_cover_eq_zero hs
  rcases ha with ha | ha <;> rw [ha] at h2 <;> norm_num at h2

end MarkedDiagram

end Diagram
