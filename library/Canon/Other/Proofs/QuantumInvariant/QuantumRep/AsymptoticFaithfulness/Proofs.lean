import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Connected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.HandlebodyVanishing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Canon.Other.Proofs.Manifold.Surface.HyperellipticInvolution
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Proofs of asymptotic faithfulness

The local form: a mapping class that moves a skein at the formal parameter is detected at every
large level. The global form of Freedman, Walker and Wang: the kernels meet in the centre.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- Separation of the non-zero generic skeins of connected closed surfaces by pairings. -/
private theorem exists_pairing_ne_zero (Y : ClosedOrientedManifold 2)
    (_ : ConnectedSpace Y.carrier)
    (z : SkeinAlgebra Y.orientation ℂ[T;T⁻¹] SkeinAlgebra.genericParameter) (hz : z ≠ 0) :
    ∃ (g : ℕ) (c : Y.carrier × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Skein.thickeningOrientation Y.orientation)
        (standardHandlebodyOrientation [g]) c)
      (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
      IsBoundaryCollar.pairing hc K hK z ≠ 0 :=
  QuantumRep.exists_pairing_ne_zero_of_connected Y
    (fun g =>
      have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2))
        (HandlebodyProfile.Surface g)
      SkeinAlgebra.free _ _ _ finrank_euclideanSpace_fin)
    (fun _ => LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero) hz

/-- An infinite set of levels and primitive roots reaches every level, as a level has finitely
many roots. -/
private theorem exists_le_fst {P : Set (ℕ × ℂˣ)} (hP : P.Infinite)
    (hroot : ∀ q ∈ P, 3 ≤ q.1 ∧ IsPrimitiveRoot (q.2 : ℂ) (4 * q.1)) (r₀ : ℕ) :
    ∃ q ∈ P, r₀ ≤ q.1 := by
  by_contra h
  push Not at h
  refine hP (Set.Finite.subset ((Set.finite_Iio r₀).biUnion fun r _ =>
    ((primitiveRoots (4 * r) ℂ).finite_toSet.preimage
      Units.val_injective.injOn).image (Prod.mk r)) fun q hq => ?_)
  exact Set.mem_biUnion (Set.mem_Iio.2 (h q hq))
    ⟨q.2, (mem_primitiveRoots (by have := (hroot q hq).1; omega)).2 (hroot q hq).2, rfl⟩

/-- A mapping class that moves a skein at the formal parameter acts non-trivially in the quantum
representation of every large level.

Route: the source deduces this from its asymptotics of curve operators, Theorems 1.3 and 1.4, and
refers to Marché–Narimannejad for details. Neither theorem is used here. That a non-zero skein
gives non-zero operators at all large levels is `QuantumRep.exists_isPairingSeparated_moved`
with `exists_forall_specialize_notMem_nullSkeinIdeal`: some bracket pairing of the skein along a
collar is a non-zero Laurent polynomial. The symbol of the source is the trace function at
`A = -1`: it is non-zero after dividing by powers of `A + 1`, by the basis theorem
(`SkeinAlgebra.free`) and `SkeinAlgebra.exists_eq_pow_smul_specialize_ne_zero`; twisted collars
see it (`StandardSurface.exists_traceForm_map_ne_zero`), and skeins of the handlebody with
vanishing pairings have zero trace (`LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero`).
Surfaces with several components are reduced to connected ones
(`QuantumRep.eventually_quantumRepresentation_ne_one_of_connected`), and those to standard ones
(`StandardSurface.exists_diffeomorph_standardSurface`). -/
theorem eventually_quantumRepresentation_ne_one_proved (S : ClosedOrientedManifold 2)
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hφ : SkeinModule.map (PowerSeries ℂ) QuantumRep.formalParameter
        (Skein.contMDiff_thicken φ.2.1.1)
        ((φ : S.carrier ≃ₜ S.carrier).injective.prodMap Function.injective_id)
        (Skein.isOrientationPreserving_thicken φ.2.1.1 φ.2.2.1) ≠ LinearMap.id) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      quantumRepresentation S.orientation ℂ (-QuantumRep.levelRoot k)
        (MappingClassGroup.mk S.orientation ∅ φ) ≠ 1 := by
  obtain ⟨x, hx⟩ : ∃ x, SkeinModule.map (PowerSeries ℂ) QuantumRep.formalParameter
      (Skein.contMDiff_thicken φ.2.1.1)
      ((φ : S.carrier ≃ₜ S.carrier).injective.prodMap Function.injective_id)
      (Skein.isOrientationPreserving_thicken φ.2.1.1 φ.2.2.1) x ≠ x := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  refine QuantumRep.eventually_quantumRepresentation_ne_one_of_connected exists_pairing_ne_zero φ
    ⟨x, hx⟩

/-- Freedman–Walker–Wang: the kernels of the quantum representations of a closed connected
surface meet in the centre of its mapping class group, along any infinite family of levels, and
every class outside the centre is detected at all large levels.

Route: the sources show that a class outside the centre moves an unoriented simple closed curve
and detect the moved curve by its operators. Here a class is compared through characters: one
that fixes the skein algebra at the formal parameter keeps the trace of every representation of
the fundamental group in `SL(2, ℂ)` (`QuantumRep.fixesCharacters_of_forall_map_eq`), so any
other is detected by the local form. An automorphism of a surface group keeping all characters is
inner, or the genus is at most two and it is the one exceptional class
(`QuantumRep.exists_conj_or_exceptional`). A class acting by a conjugation is trivial
(`Baer.isSmoothlyIsotopicToId_of_inner`), central classes keep all characters
(`QuantumRep.isCharacterFixing_of_mem_center_closed`), and a class of order two keeping them acts
trivially at every parameter (`QuantumRep.quantumRepresentation_eq_one_of_fixesCharacters`),
where the source uses the action of the hyperelliptic involution on curves. -/
theorem asymptoticFaithfulness_quantumRepresentation_proved (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] :
    (∀ h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∈ (quantumRepresentation S.orientation ℂ A).ker) ∧
      (∀ h ∉ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∉ (quantumRepresentation S.orientation ℂ A).ker) ∧
      (∀ A : ℕ → ℂˣ, (∀ k ≥ 1, IsPrimitiveRoot (A k : ℂ) (4 * (k + 2))) →
        (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) =
            Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) ∧
          (∀ g : ℕ, 3 ≤ g → IsSurfaceOfType g 0 S.carrier →
            Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) = ⊥ ∧
              (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) = ⊥) ∧
          (IsSurfaceOfType 2 0 S.carrier →
            ∃ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
              MappingClassGroup.IsHyperellipticInvolution 2 ι ∧
                (∀ ι', MappingClassGroup.IsHyperellipticInvolution 2 ι' → ι' = ι) ∧
                orderOf ι = 2 ∧
                (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) =
                  Subgroup.zpowers ι)) ∧
      ∀ P : Set (ℕ × ℂˣ), P.Infinite →
        (∀ q ∈ P, 3 ≤ q.1 ∧ IsPrimitiveRoot (q.2 : ℂ) (4 * q.1)) →
          (⨅ q ∈ P, (quantumRepresentation S.orientation ℂ q.2).ker) =
            Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) :=
by
  obtain ⟨h₁, h₂, h₃⟩ :=
    QuantumRep.asymptoticFaithfulness_of_standard_inner Baer.isSmoothlyIsotopicToId_of_inner
      (S := S)
  refine ⟨h₁, h₂, h₃, fun P hP hroot => le_antisymm (fun h hh => ?_)
    (le_iInf₂ fun q hq c hc => h₁ c hc q.1 (hroot q hq).1 q.2 (hroot q hq).2)⟩
  by_contra hc
  obtain ⟨r₀, -, hr₀⟩ := h₂ h hc
  obtain ⟨q, hq, hr⟩ := exists_le_fst hP hroot r₀
  exact hr₀ q.1 hr q.2 (hroot q hq).2 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hh q) hq)

end Canon

end
