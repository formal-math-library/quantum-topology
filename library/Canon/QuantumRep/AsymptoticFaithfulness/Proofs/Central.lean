/-
Central mapping classes and the skeins that mapping classes move.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.HandlebodyVanishing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra

/-!
# Central mapping classes and moved skeins

On a connected closed oriented surface a mapping class is central exactly when it fixes all
characters of the fundamental group in `SL(2, ℂ)`.  A central class fixes the skein algebra at
every parameter; a class outside the centre moves a generic skein by one that pairings in space
separate from zero, as does every diffeomorphism of a closed surface that moves a skein at some
parameter.

## Main results

* `QuantumRep.AsymptoticFaithfulness.mem_center_iff_isCharacterFixing`
* `QuantumRep.AsymptoticFaithfulness.inducedMap_eq_self_of_mem_center`
* `QuantumRep.AsymptoticFaithfulness.exists_isPairingSeparated_of_moved`
* `QuantumRep.AsymptoticFaithfulness.exists_isPairingSeparated_of_notMem_center`
* `QuantumRep.AsymptoticFaithfulness.center_eq_bot_of_genus`
* `QuantumRep.AsymptoticFaithfulness.orderOf_and_center_eq_zpowers`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace QuantumRep.AsymptoticFaithfulness

open Canon.SkeinAlgebra (genericParameter inducedMap)

variable (S : Canon.ClosedOrientedManifold 2)

/-- On a connected closed surface a class that acts on the fundamental group by a conjugation is
trivial. -/
theorem innerActsTrivially : Canon.QuantumRep.InnerActsTrivially S :=
  Canon.QuantumRep.innerActsTrivially_of_standardSurface
    Canon.Baer.isSmoothlyIsotopicToId_of_inner S

/-- A diffeomorphism of a closed surface that moves a skein at some parameter moves a generic
skein by one that pairings separate from zero. -/
theorem exists_isPairingSeparated_of_moved
    (φ : Canon.markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    {R : Type*} [CommRing R] (ρ : ℂ →+* R) (A : Rˣ)
    (hφ : ∃ x, inducedMap R A φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 x ≠ x) :
    ∃ x, Canon.QuantumRep.IsPairingSeparated
      (inducedMap ℂ[T;T⁻¹] genericParameter φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective
        φ.2.2.1 x - x) := by
  obtain ⟨L, hL⟩ := Canon.SkeinAlgebra.exists_generic_ne_zero_of_moved φ.2.1.1
    (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 ρ A hφ
  exact Canon.QuantumRep.exists_isPairingSeparated_moved
    (fun Y _ z hz => Canon.QuantumRep.exists_pairing_ne_zero_of_connected Y
      (fun g =>
        have : SecondCountableTopology (Canon.HandlebodyProfile.Surface g) :=
          ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
        Canon.SkeinAlgebra.free _ _ _ finrank_euclideanSpace_fin)
      (fun g => Canon.LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero) hz)
    φ ⟨_, fun h => hL (sub_eq_zero.2 h)⟩

variable [ConnectedSpace S.carrier]

/-- A connected closed oriented surface has a genus. -/
theorem exists_isSurfaceOfType : ∃ g, Canon.IsSurfaceOfType g 0 S.carrier := by
  obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface S
  exact ⟨g, (Canon.StandardSurface.isSurfaceOfType g).of_homeomorph e.toHomeomorph.symm⟩

/-- A mapping class is central exactly when it fixes the characters. -/
theorem mem_center_iff_isCharacterFixing
    (h : Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)) :
    h ∈ Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)) ↔
      Canon.QuantumRep.IsCharacterFixing h := by
  obtain ⟨g, hg⟩ := exists_isSurfaceOfType S
  exact ⟨Canon.QuantumRep.isCharacterFixing_of_mem_center_closed, fun hh =>
    hh.mem_center hg (innerActsTrivially S) fun h0 =>
      Canon.MappingClassGroup.subsingleton_of_genus_zero S.orientation (h0 ▸ hg)⟩

/-- A central mapping class squares to one. -/
theorem mul_self_of_mem_center {h : Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : h ∈ Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier))) :
    h * h = 1 := by
  obtain ⟨g, hg⟩ := exists_isSurfaceOfType S
  rcases Nat.eq_zero_or_pos g with h0 | h1
  · have := Canon.MappingClassGroup.subsingleton_of_genus_zero S.orientation (h0 ▸ hg)
    exact Subsingleton.elim _ _
  · exact ((mem_center_iff_isCharacterFixing S h).1 hh).mul_self (innerActsTrivially S) h1 hg

/-- A central mapping class fixes the skein algebra at every parameter over a complex algebra. -/
theorem inducedMap_eq_self_of_mem_center
    (φ : Canon.markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hφ : Canon.MappingClassGroup.mk S.orientation ∅ φ ∈
      Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)))
    {R : Type*} [CommRing R] (ρ : ℂ →+* R) (A : Rˣ)
    (z : Canon.SkeinAlgebra S.orientation R A) :
    inducedMap R A φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 z = z := by
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := Canon.QuantumRep.exists_isLoopInducedBy φ x
  have hfix := (mem_center_iff_isCharacterFixing S _).1 hφ φ rfl x θ hθ
  obtain ⟨p, hp⟩ := hθ
  obtain rfl : θ = (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map (Canon.QuantumRep.markedMap φ) x) := MonoidHom.ext hp
  have hsq := mul_self_of_mem_center S hφ
  rw [← map_mul] at hsq
  have hiso : φ * φ ∈ Canon.isotopicToIdSubgroup S.orientation (∅ : Set S.carrier) :=
    (QuotientGroup.eq_one_iff _).1 hsq
  exact Canon.SkeinAlgebra.map_eq_self_of_involutive finrank_euclideanSpace_fin φ.2.1.1
    (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1
    (fun z => (Canon.SkeinAlgebra.map_comp_apply φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective
      φ.2.2.1 φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 z).symm.trans
      (Canon.SkeinAlgebra.map_apply_of_isSmoothlyIsotopicToId _ _ _ hiso z))
    (Canon.SkeinAlgebra.map_eq_self_of_fixesCharacters S φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 p hfix) ρ A z

/-- A mapping class outside the centre moves a generic skein by one that pairings separate from
zero. -/
theorem exists_isPairingSeparated_of_notMem_center
    (φ : Canon.markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hφ : Canon.MappingClassGroup.mk S.orientation ∅ φ ∉
      Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier))) :
    ∃ x, Canon.QuantumRep.IsPairingSeparated
      (inducedMap ℂ[T;T⁻¹] genericParameter φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective
        φ.2.2.1 x - x) := by
  refine exists_isPairingSeparated_of_moved S φ PowerSeries.C
    Canon.QuantumRep.formalParameter ?_
  by_contra! hfix
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  exact hφ ((mem_center_iff_isCharacterFixing S _).2
    (Canon.QuantumRep.isCharacterFixing_of_isLoopInducedBy
      (Canon.isLoopInducedBy_of_path (Canon.QuantumRep.markedMap φ)
        (PathConnectedSpace.somePath _ x))
      (Canon.QuantumRep.fixesCharacters_of_forall_map_eq finrank_euclideanSpace_fin φ.2.1.1
        (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 _ hfix)))

/-- In genus zero and from genus three on the centre is trivial. -/
theorem center_eq_bot_of_genus {g : ℕ} (hg : Canon.IsSurfaceOfType g 0 S.carrier)
    (h : g = 0 ∨ 3 ≤ g) :
    Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun c hc => ?_
  rcases h with h0 | h3
  · have := Canon.MappingClassGroup.subsingleton_of_genus_zero S.orientation (h0 ▸ hg)
    exact Subsingleton.elim _ _
  · exact ((mem_center_iff_isCharacterFixing S c).1 hc).eq_one (innerActsTrivially S) h3 hg

/-- A hyperelliptic class that fixes the characters and is not trivial has order two and
generates the centre. -/
theorem orderOf_and_center_eq_zpowers {g : ℕ} (h1 : 1 ≤ g)
    (hg : Canon.IsSurfaceOfType g 0 S.carrier)
    {ι : Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hι : Canon.MappingClassGroup.IsHyperellipticInvolution g ι)
    (hfix : Canon.QuantumRep.IsCharacterFixing ι) (hne : ι ≠ 1) :
    orderOf ι = 2 ∧
      Subgroup.center (Canon.MappingClassGroup S.orientation (∅ : Set S.carrier)) =
        Subgroup.zpowers ι := by
  refine ⟨orderOf_eq_prime (by rw [pow_two, hι.mul_self]) hne, le_antisymm (fun h hh => ?_) ?_⟩
  · by_cases h' : h = 1
    · exact h' ▸ one_mem _
    · rw [hfix.eq_of_ne_one (innerActsTrivially S) h1 hg
        ((mem_center_iff_isCharacterFixing S h).1 hh) hne h']
      exact Subgroup.mem_zpowers ι
  · rw [Subgroup.zpowers_le]
    exact (mem_center_iff_isCharacterFixing S ι).2 hfix

end QuantumRep.AsymptoticFaithfulness

end
