import Canon.Lemmas.FurtherNotions.PantsBundle.Torus
import Canon.Lemmas.Surface.ClosedSymplecticBasis
import Canon.Lemmas.Surface.TorusCoboundary
import Canon.Surface.MeyerCocycle.Sanity
import Canon.Topology.MappingClassGroup.SignatureCocycle.Atiyah

/-!
# Tests for Atiyah's signature cocycle

Every bundle with the given monodromies has the value as its signature.  The function is a
two-cocycle, and it is minus Meyer's signature on the first homology.  On the torus the value is
`-1` at two Dehn twists and `2` at two quarter turns.
-/

noncomputable section

namespace MappingClassGroup.AtiyahSanity

open AlgebraicTopology Manifold FurtherNotions.PantsBundle Surface Surface.FlatTorusExample
open scoped Manifold ContDiff

section General

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {oY : Manifold.Orientation (𝓡 2) Y}

/-- **The value is the signature of every bundle** `D(φ, ψ)`. -/
theorem isSignature_atiyahCocycle [Nonempty Y] {φ ψ : Surface.Mod oY (∅ : Set Y)}
    (D : PantsBundle oY φ ψ) : Manifold.IsSignature 1 D.orientation (atiyahCocycle oY (φ, ψ)) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨v, hv⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 1 + 1) (by simp)
  have h1 := D.isSignature hv
  rwa [(existsUnique_isSignature oY _ _).unique ⟨D, h1⟩
    (existsUnique_isSignature oY (QuotientGroup.mk f) (QuotientGroup.mk h)).exists.choose_spec]
    at h1

/-- **Meyer's formula**: the value is minus Meyer's signature of the actions on the first
homology. -/
theorem atiyahCocycle_eq_neg [ConnectedSpace Y] {g : ℕ} {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))} (hb : IsSymplecticBasis oY b)
    (φ ψ : Surface.Mod oY (∅ : Set Y)) : atiyahCocycle oY (φ, ψ) =
      -HomeoMod.homologySignature oY b (Mod.toHomeoMod oY ∅ φ, Mod.toHomeoMod oY ∅ ψ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨v, hv⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 1 + 1) (by simp)
  obtain ⟨D⟩ : Nonempty (PantsBundle oY (QuotientGroup.mk f) (QuotientGroup.mk h)) := inferInstance
  refine (isSignature_atiyahCocycle D).eq_of_corners ?_
  convert D.isSignature hv using 2
  exact homologySignature_eq_meyerFormSig hv hb
    (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) f)
    (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) h)

/-- **The function is a two-cocycle** of the mapping class group. -/
theorem atiyahCocycle_mem_cocycles₂ {g : ℕ} (hY : IsOfType Y g 0 0) [Nonempty Y] :
    atiyahCocycle oY ∈
      groupCohomology.cocycles₂ (Rep.trivial ℤ (Surface.Mod oY (∅ : Set Y)) ℤ) := by
  have := hY.connectedSpace
  obtain ⟨b, hb⟩ := hY.exists_isSymplecticBasis_of_closed oY
  refine (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (Surface.Mod oY (∅ : Set Y)) ℤ) _).2 fun φ ψ χ => ?_
  have h := (groupCohomology.mem_cocycles₂_iff (A := Rep.trivial ℤ (HomeoMod oY (∅ : Set Y)) ℤ) _).1
    (meyerCocycle_mem_cocycles₂ fun φ => HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ)
    (Mod.toHomeoMod oY ∅ φ) (Mod.toHomeoMod oY ∅ ψ) (Mod.toHomeoMod oY ∅ χ)
  simp only [atiyahCocycle_eq_neg hb, map_mul]
  exact (neg_add _ _).symm.trans ((congrArg Neg.neg h).trans (neg_add _ _))

end General

/-- The torus is connected. -/
theorem connectedSpace_flatTorus : ConnectedSpace (FlatTorus 2) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))

/-- **Two Dehn twists** of the torus about the same curve have the value `-1`. -/
theorem atiyahCocycle_twist : atiyahCocycle (FlatTorus.orientation 2)
    (QuotientGroup.mk smoothShearMember, QuotientGroup.mk smoothShearMember) = -1 := by
  have := connectedSpace_flatTorus
  rw [atiyahCocycle_eq_neg isSymplecticBasis_circleBasis]
  exact congrArg Neg.neg homologySignature_twist.1

/-- Two quarter turns of the torus have the value `2`. -/
theorem atiyahCocycle_quarterTurn : atiyahCocycle (FlatTorus.orientation 2)
    (QuotientGroup.mk smoothQuarterTurnMember, QuotientGroup.mk smoothQuarterTurnMember) = 2 := by
  have := connectedSpace_flatTorus
  rw [atiyahCocycle_eq_neg isSymplecticBasis_circleBasis]
  exact congrArg Neg.neg Surface.MeyerCocycleSanity.meyerCocycle_quarterTurn

/-- With a trivial second monodromy the value is zero. -/
theorem atiyahCocycle_twist_one : atiyahCocycle (FlatTorus.orientation 2)
    (QuotientGroup.mk smoothShearMember, 1) = 0 := by
  have := connectedSpace_flatTorus
  rw [atiyahCocycle_eq_neg isSymplecticBasis_circleBasis, map_one,
    Surface.MeyerCocycleSanity.meyerSignature_one_class_right, neg_zero]

/-- The bundle whose monodromies are two Dehn twists of the torus is not one with trivial
monodromies: those have the signature zero. -/
theorem not_isSignature_of_one (D : PantsBundle (FlatTorus.orientation 2) 1 1) :
    ¬ Manifold.IsSignature 1 D.orientation (-1) := fun h => by
  have := connectedSpace_flatTorus
  have h1 := h.eq_of_corners (isSignature_atiyahCocycle D)
  rw [atiyahCocycle_eq_neg isSymplecticBasis_circleBasis, map_one,
    Surface.MeyerCocycleSanity.meyerCocycle_one_left] at h1
  simp at h1

end MappingClassGroup.AtiyahSanity

end
