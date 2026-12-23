/-
Tests of the restriction of cohomology classes with compact support.
-/
import Canon.Published3.AlgebraicTopology.RestrictClasses
import Canon.Published3.AlgebraicTopology.SupportedClasses.Sanity

/-!
# Restriction of cohomology classes with compact support, tested

The restriction is that of cohomology, and it is onto the classes of the open subset with compact
support. On totally disconnected spaces it is the restriction of functions.
-/

namespace Published3.RestrictClassesSanity

universe u v w

open AlgebraicTopology Topology CompactSupport CompactSupportMapsSanity SupportedClassesSanity

variable {R : Type w} [CommRing R] {U X : Type u} [TopologicalSpace U] [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- Value.  The restriction is the pull-back of cohomology. -/
theorem coe_restrictClasses (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (c : supportedClasses R A (Set.range i) q) :
    (restrictClasses R A i hi q c : singularCohomologyB R U A q) =
      singularCohomologyB.map R A q i c :=
  rfl

/-- Every class of an open subset with compact support is the restriction of a class of the space
with compact support in that subset. -/
theorem restrictClasses_surjective [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ) :
    Function.Surjective (restrictClasses R A i hi q) := by
  rintro ⟨c, hc⟩
  rw [supportedClasses_univ] at hc
  obtain ⟨z, rfl⟩ := hc
  refine ⟨⟨toCohomology R A q (openMap R A i hi q z), ?_⟩, Subtype.ext ?_⟩
  · rw [supportedClasses_range i hi]
    exact ⟨z, rfl⟩
  · exact map_toCohomology_openMap i hi q z

/-- Example.  On totally disconnected spaces the classes of degree zero are functions, and the
restricted function has the same values on the open subset. -/
theorem restrictClasses_zero_apply [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace U]
    (i : C(U, X)) (hi : IsOpenEmbedding i) (c : supportedClasses R A (Set.range i) 0) (u : U) :
    singularCohomologyZeroEquivFun R U A eq_of_joined_of_totallyDisconnectedSpace
        (restrictClasses R A i hi 0 c) u =
      singularCohomologyZeroEquivFun R X A eq_of_joined_of_totallyDisconnectedSpace c (i u) :=
  singularCohomologyZeroEquivFun_map i _ u

end Published3.RestrictClassesSanity
