/-
Tests for the exterior of the trefoil and its drilling.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Shell
import Canon.Lemmas.Knot.ExteriorOrientable
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TorusKnotGroup
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Knot.TrefoilPants
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Published5.TrefoilExterior

/-!
# Tests for the exterior of the trefoil

The exteriors of the tubes of the torus knot `T(2, 3)` are exteriors of the trefoil, and so are those
of the right-handed trefoil of three-space.  Every exterior of the trefoil is compact, bounded by a
torus, and has the group `⟨x, y | x ^ 2 = y ^ 3⟩`; the exteriors of the unknot are none.

The cylinder without a point is a pair of pants, and the map
`((s, u), θ) ↦ (cos χ u θ ^ 3, sin χ u θ ^ 2)` with `χ = arctan (exp s)` identifies its product with the
circle with the drilled exterior; the whole cylinder will not do.  For every such parametrisation the
circles are the orbits, the surface is the cylinder without a point, and the product is compact outside
open sets around the trefoil and the axes.
-/

noncomputable section

namespace Published5

open scoped Manifold ContDiff
open Set Metric Module Manifold3.WeightedAction Knot

section Exterior

open GaugeAnalysis.KnotExterior

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a tube of a knot, with the orientation of the sphere. -/
def shellOrientation (T : Tube K) : Manifold.Orientation (𝓡∂ 3) (Shell T) :=
  (Manifold.sphereOrientation 3).comap Shell.val (Shell.contMDiff_val.of_le (by simp))
    Shell.bijective_mfderiv_val

/-- **The exterior of every tube of the torus knot `T(2, 3)` is the exterior of the trefoil.** -/
theorem isTrefoilExterior_shell (T : Tube (torusKnot 2 3 (by decide))) :
    IsTrefoilExterior (shellOrientation T) Shell.val :=
  ⟨Shell.contMDiff_val, Shell.isEmbedding_val, Manifold.Orientation.preserves_comap _ _ _ _,
    T, Shell.range_val⟩

/-- So is the exterior of the right-handed trefoil of three-space, placed in the sphere. -/
theorem exists_isTrefoilExterior_rightTrefoil (T : Tube rightTrefoil.toSphere) :
    ∃ ι, IsTrefoilExterior (shellOrientation T) ι := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := ((TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
    (by decide)).trans (torusKnot_isotopic_swap 3 2 (by decide)
      (by decide))).exists_diffeomorph_family_sphere
  have ho : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  refine ⟨ψ 1 ∘ Shell.val, (ψ 1).contMDiff.comp Shell.contMDiff_val,
    (ψ 1).toHomeomorph.isEmbedding.comp Shell.isEmbedding_val, fun x => ?_, ?_⟩
  · exact (ho _).comp (Manifold.Orientation.preserves_comap _ _ _ _ x)
      ((ψ 1).contMDiff.mdifferentiable (by simp) _) (Shell.contMDiff_val.mdifferentiable (by simp) _)
  · have hK : rightTrefoil.toSphere.mapDiffeo (ψ 1) = torusKnot 2 3 (by decide) :=
      Link.ext hψ1
    rw [← hK, range_comp, Shell.range_val]
    exact ⟨T.mapDiffeo (ψ 1), (T.exterior_mapDiffeo (ψ 1)).symm⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {ι : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The exterior of the trefoil is compact and its boundary is a torus. -/
theorem IsTrefoilExterior.compactSpace_and_boundary (h : IsTrefoilExterior o ι) :
    CompactSpace X ∧ Nonempty ((𝓡∂ 3).boundary X ≃ₜ Circle × Circle) := by
  obtain ⟨hc, -, -, ⟨e⟩⟩ := h.isCompactComplement.isOrientableTorusBounded
  let f : X ≃ₜ range ι := h.isEmbedding.toHomeomorph
  refine ⟨?_, ?_⟩
  · have := isCompact_iff_compactSpace.1 hc
    exact f.symm.compactSpace
  · rw [← TopManifold.boundary_eq_modelBoundary]
    exact ⟨(f.image _).trans ((Homeomorph.setCongr (TopManifold.image_boundary f)).trans e)⟩

/-- The trefoil itself lies outside. -/
theorem IsTrefoilExterior.notMem (h : IsTrefoilExterior o ι) (x : X) :
    ι x ∉ (torusKnot 2 3 (by decide)).carrier := by
  obtain ⟨T, hT⟩ := h.isCompactComplement
  exact T.exterior_subset_coe_complement (hT ▸ mem_range_self x)

/-- The group of the exterior is `⟨x, y | x ^ 2 = y ^ 3⟩`. -/
theorem IsTrefoilExterior.nonempty_mulEquiv (h : IsTrefoilExterior o ι) (x : X) :
    Nonempty (FundamentalGroup X x ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) := by
  obtain ⟨T, hT⟩ := h.isCompactComplement
  let f : X ≃ₜ T.exterior := h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hT)
  obtain ⟨e⟩ := nonempty_mulEquiv_fundamentalGroup_complement_torusKnot 2 3 (by decide)
    (f.toHomotopyEquiv.trans T.exteriorHomotopyEquiv x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv _ x).trans e⟩

/-- The group of the exterior is not commutative: it maps onto the permutations of three letters. -/
theorem IsTrefoilExterior.exists_mul_ne (h : IsTrefoilExterior o ι) (x : X) :
    ∃ a b : FundamentalGroup X x, a * b ≠ b * a := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv x
  let g : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, finRotate 3]
  have hg : ∀ r ∈ ({FreeGroup.zpowRelator 2 3} : Set (FreeGroup (Fin 2))), FreeGroup.lift g r = 1 := by
    rintro _ rfl
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    decide
  refine ⟨e.symm (PresentedGroup.of 0), e.symm (PresentedGroup.of 1), fun hab => ?_⟩
  rw [← map_mul, ← map_mul] at hab
  have h := congrArg (PresentedGroup.toGroup hg) (e.symm.injective hab)
  rw [map_mul, map_mul, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h
  exact absurd h (by decide)

theorem IsTrefoilExterior.nonempty (h : IsTrefoilExterior o ι) : Nonempty X := by
  obtain ⟨-, ⟨e⟩⟩ := h.compactSpace_and_boundary
  exact ⟨(e.symm (1, 1)).1⟩

/-- The exterior of the unknot is not the exterior of the trefoil, however it is embedded. -/
theorem not_isTrefoilExterior_unknot (T : Tube unknot.toSphere)
    (o : Manifold.Orientation (𝓡∂ 3) (Shell T))
    (ι : Shell T → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ¬ IsTrefoilExterior o ι := fun h => by
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨a, b, hab⟩ := h.exists_mul_ne x
  let e : FundamentalGroup (Shell T) x ≃* Multiplicative ℤ :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x).trans (unknotGroupEquiv _)
  exact hab (e.injective (by rw [map_mul, map_mul, mul_comm]))

/-- The orientation is the one of the sphere. -/
theorem IsTrefoilExterior.not_neg (h : IsTrefoilExterior o ι) : ¬ IsTrefoilExterior (-o) ι :=
  fun h' => by
  obtain ⟨x⟩ := h.nonempty
  exact Module.Ray.ne_neg_self (o.toFun x)
    (congrArg (fun o : Manifold.Orientation (𝓡∂ 3) X => o.toFun x) (h.preserves.eq_left h'.preserves))

end Exterior

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The map is a homeomorphism onto an open set. -/
theorem IsTrefoilDrilling.isOpenEmbedding (h : IsTrefoilDrilling I φ) :
    Topology.IsOpenEmbedding φ :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- The circles are the orbits, so that the surface is the space of orbits. -/
theorem IsTrefoilDrilling.isOrbit_iff (h : IsTrefoilDrilling I φ) (p q : P × Circle) :
    IsOrbit 3 2 (φ p) (φ q) ↔ p.1 = q.1 :=
  TrefoilPants.isOrbit_iff_fst_eq h.isOpenEmbedding.continuous h.injective
    (fun p => (h.range_eq.le ⟨p, rfl⟩).2) h.isOrbit p q

/-- The surface is diffeomorphic to the cylinder without a point. -/
theorem IsTrefoilDrilling.nonempty_diffeomorph (h : IsTrefoilDrilling I φ) :
    Nonempty (P ≃ₘ^∞⟮I, 𝓘(ℝ, ℝ).prod (𝓡 1)⟯ TrefoilPants.pants) :=
  TrefoilPants.nonempty_diffeomorph h.isLocalDiffeomorph h.injective h.range_eq h.isOrbit

/-- Outside open sets around the trefoil and the axes the product is compact. -/
theorem IsTrefoilDrilling.isCompact_compl_preimage (h : IsTrefoilDrilling I φ)
    {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : IsOpen V)
    (hK : (torusKnot 2 3 (by decide)).carrier ⊆ V) (hz : {x | fstCoord x = 0} ⊆ V)
    (hw : {x | sndCoord x = 0} ⊆ V) : IsCompact (φ ⁻¹' V)ᶜ := by
  refine (h.isOpenEmbedding.isInducing.isCompact_preimage_iff (K := Vᶜ) fun x hx => ?_).2
    hV.isClosed_compl.isCompact
  rw [h.range_eq]
  exact ⟨fun hx' => hx (hK hx'), fun hx' => hx (hz hx'), fun hx' => hx (hw hx')⟩

end Properties

/-- **The product of the cylinder without a point and the circle is the drilled exterior.** -/
theorem isTrefoilDrilling_drilling :
    IsTrefoilDrilling (𝓘(ℝ, ℝ).prod (𝓡 1)) TrefoilPants.drilling :=
  ⟨TrefoilPants.isOfType_pants,
    TrefoilPants.preserves_drilling.isLocalDiffeomorph TrefoilPants.contMDiff_drilling,
    TrefoilPants.isOpenEmbedding_drilling.injective, TrefoilPants.range_drilling,
    TrefoilPants.isOrbit_drilling⟩

/-- The whole cylinder does not give the drilled exterior: the trefoil is still there. -/
theorem not_isTrefoilDrilling_fibrePoint :
    ¬ IsTrefoilDrilling (𝓘(ℝ, ℝ).prod (𝓡 1)) TrefoilPants.fibrePoint := fun h =>
  (h.range_eq.le ⟨((0, 1), 1), rfl⟩).1 ((TrefoilPants.fibrePoint_mem_trefoil_iff _).2 rfl)

end Published5

end
