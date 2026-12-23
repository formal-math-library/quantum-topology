import Canon.Other.Proofs.Lemmas.Manifold.Surface.GenusZeroMappingClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Central
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Hyperelliptic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.InnerTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Involution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.TorusCentre

/-!
# The global form of asymptotic faithfulness

The kernels meet in the centre of the mapping class group, from three facts: central classes fix
the characters, classes of order two fixing the characters are in every kernel, and a class
acting by a conjugation on the fundamental group is trivial.

## Main results

* `Canon.QuantumRep.isCharacterFixing_of_mem_center_closed`
* `Canon.QuantumRep.asymptoticFaithfulness_of_standard_inner`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity HandlebodyProfile

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

/-- Central classes of every closed connected surface fix the characters. -/
theorem isCharacterFixing_of_mem_center_closed
    {h : MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier))) :
    IsCharacterFixing h := by
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have : SecondCountableTopology (Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have hg : IsSurfaceOfType g 0 S.carrier :=
    (StandardSurface.isSurfaceOfType g).of_homeomorph e.toHomeomorph.symm
  rcases g with - | - | g
  · have := MappingClassGroup.subsingleton_of_genus_zero S.orientation hg
    obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
    rw [Subsingleton.elim h (MappingClassGroup.mk S.orientation ∅ 1)]
    exact isCharacterFixing_of_isLoopInducedBy
      (θ := MonoidHom.id (FundamentalGroup S.carrier x)) isLoopInducedBy_id fun _ _ => rfl
  · exact isCharacterFixing_of_mem_center_genus_one hg hh
  · exact isCharacterFixing_of_mem_center (by omega) hg hh

/-- A class with trivial square fixing the characters is in every kernel. -/
theorem quantumRepresentation_eq_one_of_isCharacterFixing
    {h : MappingClassGroup S.orientation (∅ : Set S.carrier)} (hh : IsCharacterFixing h)
    (hsq : h * h = 1) (A : ℂˣ) : quantumRepresentation S.orientation ℂ A h = 1 := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  exact quantumRepresentation_eq_one_of_fixesCharacters S φ hsq hθ (hh φ rfl x θ hθ) A

/-- The theorem of Freedman, Walker and Wang, given that on the standard surfaces of positive
genus a diffeomorphism acting by the identity at a point is isotopic to the identity. -/
theorem asymptoticFaithfulness_of_standard_inner
    (hB : ∀ {g : ℕ}, 1 ≤ g → ∀ f : Surface g ≃ₜ Surface g,
      f ∈ diffeomorphismGroup (𝓡 2) (Surface g) → ∀ {x : Surface g} (p : Path (f x) x),
        (∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (⟨f, f.continuous⟩ : C(Surface g, Surface g)) x a) = a) →
          IsSmoothlyIsotopicToId (𝓡 2) ∅ f) :
    (∀ h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∈ (quantumRepresentation S.orientation ℂ A).ker) ∧
      (∀ h ∉ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∉ (quantumRepresentation S.orientation ℂ A).ker) ∧
      ∀ A : ℕ → ℂˣ, (∀ k ≥ 1, IsPrimitiveRoot (A k : ℂ) (4 * (k + 2))) →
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
                  Subgroup.zpowers ι) :=
  asymptoticFaithfulness_of_inner_eq_one S
    (innerActsTrivially_of_standardSurface hB S)
    (MappingClassGroup.subsingleton_of_genus_zero S.orientation)
    (fun _ hh => isCharacterFixing_of_mem_center_closed hh)
    (fun _ hh hsq A => quantumRepresentation_eq_one_of_isCharacterFixing hh hsq A)
    (exists_and_forall_isHyperellipticInvolution_two S)

end Canon.QuantumRep
