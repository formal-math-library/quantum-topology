/-
Tests of the cohomology classes with compact support in a subset.
-/
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Published3.AlgebraicTopology.CompactSupportMaps.Sanity
import Canon.Published3.AlgebraicTopology.SupportedClasses

/-!
# Cohomology classes with compact support in a subset, tested

They are described by cocycles and by restriction to complements.  There is only zero for the empty
subset and, in degree zero, for the whole real line; all classes of a compact space have compact
support; for an open subset they are the extensions by zero.
-/

namespace Published3.SupportedClassesSanity

universe u v w

open AlgebraicTopology TopologicalSpace Topology CompactSupport CompactSupportMapsSanity

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- A class has compact support in `U` exactly when it has a cocycle that vanishes on all singular
simplices outside some compact subset of `U`. -/
theorem mem_supportedClasses_iff {U : Set X} {q : ℕ} {c : singularCohomologyB R X A q} :
    c ∈ supportedClasses R A U q ↔
      ∃ (φ : singularCocyclesB R X A q) (K : Compacts X), (K : Set X) ⊆ U ∧
        (∀ σ, (∀ s, SingularSimplex.toMap σ s ∉ K) → (φ : singularCochain X A q) σ = 0) ∧
          Submodule.Quotient.mk φ = c := by
  constructor
  · rintro ⟨K, hK, c, rfl⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨⟨φ, φ.2.2⟩, K, hK, mem_relativeCochains_iff_forall.1 φ.2.1, rfl⟩
  · rintro ⟨φ, K, hK, h, rfl⟩
    exact ⟨K, hK, Submodule.Quotient.mk ⟨φ, mem_relativeCochains_iff_forall.2 h, φ.2⟩, rfl⟩

/-- By the exact sequence of a pair, a class has compact support in `U` exactly when its restriction
to the complement of some compact subset of `U` is zero. -/
theorem mem_supportedClasses_iff_restrict {U : Set X} {q : ℕ} {c : singularCohomologyB R X A q} :
    c ∈ supportedClasses R A U q ↔ ∃ K : Compacts X, (K : Set X) ⊆ U ∧
      singularCohomologyB.map R A q ((ContinuousMap.id X).restrict (K : Set X)ᶜ) c = 0 := by
  constructor
  · rintro ⟨K, hK, c, rfl⟩
    exact ⟨K, hK, relativeCohomology.map_restrict_forget R A _ q c⟩
  · rintro ⟨K, hK, h⟩
    obtain ⟨c, rfl⟩ := (relativeCohomology.forget_empty_bijective R A (X := X) rfl q).2 c
    have hι : Set.MapsTo ((ContinuousMap.id X).restrict (K : Set X)ᶜ) (Subtype.val ⁻¹' ∅) ∅ :=
      fun _ hx => hx
    rw [map_forget q _ hι] at h
    obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A q
      (Set.mapsTo_empty _ _) hι c ((relativeCohomology.forget_empty_bijective R A
        (Set.preimage_empty (f := Subtype.val)) q).1 (h.trans (map_zero _).symm))
    exact ⟨K, hK, c', by rw [← relativeCohomology.forget_map_id R A q (Set.mapsTo_empty _ _), hc']⟩

/-- Classes with compact support in a subset have compact support in every larger one. -/
theorem supportedClasses_mono {U V : Set X} (h : U ⊆ V) (q : ℕ) :
    supportedClasses R A U q ≤ supportedClasses R A V q :=
  fun _ ⟨K, hK, hc⟩ => ⟨K, hK.trans h, hc⟩

/-- Only the class zero has compact support in the empty set. -/
theorem supportedClasses_empty (q : ℕ) : supportedClasses R A (∅ : Set X) q = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  obtain ⟨φ, K, hK, h, rfl⟩ := mem_supportedClasses_iff.1 hc
  have h0 : φ = 0 := Subtype.ext (funext fun σ => h σ fun s hs => hK hs)
  rw [h0]
  exact Submodule.zero_mem _

/-- The classes with compact support in the whole space are those that come from the cohomology with
compact supports. -/
theorem supportedClasses_univ (q : ℕ) :
    supportedClasses R A (Set.univ : Set X) q = LinearMap.range (toCohomology R A q) := by
  ext c
  constructor
  · rintro ⟨K, -, c, rfl⟩
    exact ⟨_, toCohomology_ι q K c⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨K, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q z
    exact ⟨K, Set.subset_univ _, c, (toCohomology_ι q K c).symm⟩

/-- On a compact space all classes have compact support. -/
theorem supportedClasses_univ_of_compactSpace [CompactSpace X] (q : ℕ) :
    supportedClasses R A (Set.univ : Set X) q = ⊤ := by
  rw [supportedClasses_univ, LinearMap.range_eq_top]
  exact (bijective_toCohomology q).2

/-- On the real line no locally constant function but zero has compact support. -/
theorem supportedClasses_real :
    supportedClasses R A (Set.univ : Set ℝ) 0 = ⊥ := by
  have := CompactSupportCohomologySanity.subsingleton_zero_real R A
  rw [supportedClasses_univ, LinearMap.range_eq_bot]
  exact Subsingleton.elim _ _

/-- The classes with compact support in an open subset are the extensions by zero of the classes
with compact support of that subset. -/
theorem supportedClasses_range [T2Space X] (i : C(Y, X)) (hi : IsOpenEmbedding i) (q : ℕ) :
    supportedClasses R A (Set.range i) q =
      LinearMap.range ((toCohomology R A q).comp (openMap R A i hi q)) := by
  ext c
  constructor
  · rintro ⟨K, hK, c, rfl⟩
    let L := inducedPreimage i hi.isInducing K hK
    have hL : (K : Set X) ⊆ L.map i i.continuous := by
      intro x hx
      obtain ⟨y, rfl⟩ := hK hx
      exact ⟨y, hx, rfl⟩
    refine ⟨compactSupportCohomology.ι R A q L (relativeCohomology.map R A q i
      (mapsTo_compl_map hi.injective L) (relativeCohomology.complRestrict R A q hL c)), ?_⟩
    rw [LinearMap.comp_apply, openMap_ι_map, toCohomology_ι, forget_complRestrict]
  · rintro ⟨z, rfl⟩
    obtain ⟨K, c, rfl⟩ := exists_eq_ι_map i hi q z
    refine ⟨K.map i i.continuous, Set.image_subset_range _ _, c, ?_⟩
    rw [LinearMap.comp_apply, openMap_ι_map, toCohomology_ι]

/-- Example.  On a totally disconnected space the classes of degree zero are functions, and those
with compact support in `U` are the functions that vanish outside some compact subset of `U`. -/
theorem mem_supportedClasses_zero_iff [TotallyDisconnectedSpace X] {U : Set X}
    {c : singularCohomologyB R X A 0} :
    c ∈ supportedClasses R A U 0 ↔ ∃ K : Compacts X, (K : Set X) ⊆ U ∧ ∀ x ∉ K,
      singularCohomologyZeroEquivFun R X A eq_of_joined_of_totallyDisconnectedSpace c x = 0 := by
  rw [mem_supportedClasses_iff]
  constructor
  · rintro ⟨φ, K, hK, h, rfl⟩
    exact ⟨K, hK, fun x hx => h _ fun s => by simpa [SingularSimplex.vertexAt] using hx⟩
  · rintro ⟨K, hK, h⟩
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    refine ⟨φ, K, hK, fun σ hσ => ?_, rfl⟩
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    exact h x (by simpa [SingularSimplex.vertexAt] using hσ default)

end Published3.SupportedClassesSanity
