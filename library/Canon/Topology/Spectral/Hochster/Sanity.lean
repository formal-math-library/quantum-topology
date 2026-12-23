import Canon.Topology.Spectral.Hochster
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Order

open Topology

namespace HochsterSanity

/-- Degenerate cases decided in the module docstring: the one-point space (`Spec` of a field) and
the empty space (`Spec` of the zero ring) are spectral. Would fail under a reading that requires
a nonempty space or a nontrivial ring in condition (1), or under the wrong generality.
Catalogue: nt-def-spectral-space-hochster. -/
theorem spectralSpace_punit_and_empty : SpectralSpace PUnit ∧ SpectralSpace Empty :=
  ⟨{}, {}⟩

/-- Agreement with the sources' condition (3), in Mathlib's fields: T0 and quasi-sober (sober),
quasicompact, and compact opens forming a basis stable under binary intersection. Would fail if
the class carried an extra condition or lost one of them.
Catalogue: nt-def-spectral-space-hochster. -/
theorem spectralSpace_iff_fields {X : Type*} [TopologicalSpace X] :
    SpectralSpace X ↔ T0Space X ∧ CompactSpace X ∧ QuasiSober X ∧ QuasiSeparatedSpace X ∧
      PrespectralSpace X :=
  ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun ⟨_, _, _, _, _⟩ => {}⟩

/-- Non-instance: the indiscrete two-point space is compact and has a basis of compact opens
stable under intersection, and every irreducible closed set has a generic point, but that
generic point is not unique. Would fail if sobriety were read as existence of generic points
only (dropping `T0Space`). Catalogue: nt-def-spectral-space-hochster. -/
theorem not_spectralSpace_indiscrete_bool : ¬ @SpectralSpace Bool ⊤ := by
  intro h
  have h0 := @SpectralSpace.toT0Space Bool ⊤ h
  have : @Inseparable Bool ⊤ true false := by
    show @nhds Bool ⊤ true = @nhds Bool ⊤ false
    rw [nhds_top, nhds_top]
  exact Bool.noConfusion (@Inseparable.eq Bool ⊤ h0 _ _ this)

/-- Non-instance: the discrete space `ℕ` is T0, sober, and has a basis of compact opens (the
points) stable under intersection, but is not quasicompact. Would fail if quasicompactness of
the whole space were dropped. Catalogue: nt-def-spectral-space-hochster. -/
theorem not_spectralSpace_nat : ¬ SpectralSpace ℕ :=
  fun _ => Set.infinite_univ (α := ℕ) isCompact_univ.finite_of_discrete

/-- The source's definition of the specialization relation: `x ⤳ y` iff `y ∈ closure {x}`.
Would fail if `⤳` were read in the opposite direction.
Catalogue: nt-def-specialization-order-on-a-topological-space. -/
theorem specializes_iff_mem_closure_singleton {X : Type*} [TopologicalSpace X] (x y : X) :
    x ⤳ y ↔ y ∈ closure ({x} : Set X) :=
  specializes_iff_mem_closure

/-- Concrete case in the Sierpiński space (`Prop`, open point `True`): the open point specializes
to the closed point `False`, and not conversely. Would fail under the reversed direction or a
symmetric relation (inseparability).
Catalogue: nt-def-specialization-order-on-a-topological-space. -/
theorem sierpinski_true_specializes_false : True ⤳ False ∧ ¬ False ⤳ True := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Specializes, nhds_false]
    exact le_top
  · simpa using h.mem_open isOpen_singleton_true rfl

/-- The generic point `(0)` of `Spec ℤ`. -/
noncomputable def genericPointInt : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

/-- The closed point `(2)` of `Spec ℤ`. -/
noncomputable def twoPointInt : PrimeSpectrum ℤ :=
  ⟨Ideal.span {2},
    (Ideal.span_singleton_prime two_ne_zero).2
      (Int.prime_iff_natAbs_prime.2 (by simpa using Nat.prime_two))⟩

/-- Concrete case in `Spec ℤ`: the generic point `(0)` specializes to the closed point `(2)` and
not conversely. Would fail under the reversed direction, and so guards the convention warning
that on `PrimeSpectrum` Mathlib's `≤` is inclusion, `p ≤ q ↔ p ⤳ q`.
Catalogue: nt-def-specialization-order-on-a-topological-space. -/
theorem generic_specializes_two_int :
    genericPointInt ⤳ twoPointInt ∧ ¬ twoPointInt ⤳ genericPointInt := by
  rw [← PrimeSpectrum.le_iff_specializes, ← PrimeSpectrum.le_iff_specializes]
  refine ⟨bot_le (a := (Ideal.span {2} : Ideal ℤ)), fun h => ?_⟩
  have : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h (Ideal.subset_span rfl)
  simp at this

/-- The source's order: `y` precedes `x` when `x → y`, i.e. `y ≤ x ↔ x ⤳ y` in
`specializationPreorder`. Would fail if the order were the other way round (as Mathlib's `≤` on
`PrimeSpectrum` is). Catalogue: nt-def-specialization-order-on-a-topological-space. -/
theorem specializationPreorder_le_iff {X : Type*} [TopologicalSpace X] (x y : X) :
    (specializationPreorder X).le y x ↔ x ⤳ y :=
  Iff.rfl

end HochsterSanity
