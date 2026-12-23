import Canon.Lemmas.Links3.Surface.BoundingPairMap
import Canon.Published3.Surface.SubsurfaceExtension.Sanity
import Canon.Published3.Surface.TorelliGenerators

/-!
# Tests of the generators of the Torelli group

The generators lie in the Torelli group and form a set that mapping classes carry to itself. The
twist about the boundary circle is a generator, in genus one the only one. In genus two there are
bounding pair maps.
-/

namespace Published3.TorelliGeneratorsSanity

open BoundaryAut
open scoped commutatorElement

variable {g : ℕ}

/-- The generators lie in the Torelli group. -/
theorem subset_torelli (g : ℕ) : torelliGenerators g ⊆ torelli g := by
  rintro t (⟨φ, k, e, -, rfl⟩ | ⟨φ, p, h, -, rfl⟩)
  · exact conj_mem_torelli φ (SubsurfaceExtensionSanity.subsurfaceTwist_mem_torelli e)
  · exact boundingPairMap_mem_torelli φ p h

/-- Mapping classes carry generators to generators. -/
theorem conj_mem (φ : BoundaryAut g) {t : MulAut (FreeGroup (Fin g × Fin 2))}
    (ht : t ∈ torelliGenerators g) : φ.1 * t * φ.1⁻¹ ∈ torelliGenerators g := by
  obtain ⟨ψ, k, e, hk, rfl⟩ | ⟨ψ, p, h, hp, rfl⟩ := ht
  · exact Or.inl ⟨φ * ψ, k, e, hk, by simp [mul_assoc]⟩
  · exact Or.inr ⟨φ * ψ, p, h, hp, by simp [boundingPairMap, mul_assoc]⟩

/-- The twist about the boundary circle is a generator. -/
theorem boundaryTwist_mem (hg : 0 < g) :
    MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord g)) ∈ torelliGenerators g :=
  Or.inl ⟨1, g, RelEmbedding.refl _, hg, by
    rw [subsurfaceTwist, SubsurfaceExtensionSanity.stabilise_refl]
    simp⟩

/-- In genus one there is no other generator. -/
theorem torelliGenerators_one :
    torelliGenerators 1 = {MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1))} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (boundaryTwist_mem one_pos))
  rintro t (⟨φ, k, e, hk, rfl⟩ | ⟨φ, p, h, hp, rfl⟩)
  · obtain rfl : k = 1 := le_antisymm (by simpa using Fintype.card_le_of_embedding e.toEmbedding) hk
    obtain rfl : e = RelEmbedding.refl _ := DFunLike.ext _ _ fun j => Subsingleton.elim _ _
    rw [subsurfaceTwist, SubsurfaceExtensionSanity.stabilise_refl]
    have h1 : φ.1 (.mk (FlatConnection.surfaceWord 1)) = _ := MulAction.mem_stabilizer_iff.1 φ.2
    refine MulEquiv.ext fun x => ?_
    change φ.1 (_ * φ.1⁻¹ x * _⁻¹) = _
    rw [map_mul, map_mul, map_inv, h1, MulAut.apply_inv_self, MulAut.conj_apply]
  · exact absurd (Subsingleton.elim p h) hp.ne

/-- In genus two the bounding pair map of the two handles is a generator. -/
theorem boundingPairMap_mem : (boundingPairMap (1 : BoundaryAut 2) 0 1).1 ∈ torelliGenerators 2 :=
  Or.inr ⟨1, 0, 1, by decide, rfl⟩

/-- A disc has no generators. -/
theorem eq_empty : torelliGenerators 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro t (⟨-, k, e, hk, -⟩ | ⟨-, p, -⟩)
  exacts [(e ⟨0, hk⟩).elim0, p.elim0]

/-- A homomorphism to the permutations of three letters that sees the loops around the handles
`p, p + 1, …`. -/
theorem map_handleWord_eq (p : Fin g) {q : ℕ} (h : p < q) :
    FreeGroup.lift (fun x : Fin g × Fin 2 => if x = (p, 0) then Equiv.swap (0 : Fin 3) 1 else
      if x = (p, 1) then .swap 1 2 else 1) (handleWord g p q) =
        ⁅Equiv.swap (0 : Fin 3) 1, .swap 1 2⁆ := by
  rw [← handleWord_mul (Nat.le_succ p) h, map_mul, handleWord_succ, map_commutatorElement,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, map_handleWord _ 1 fun i h1 _ s => ?_]
  · simp
  · have h2 : i ≠ p := fun h2 => by simp [h2] at h1
    simp [h2]

/-- No generator is trivial. -/
theorem one_notMem (g : ℕ) : 1 ∉ torelliGenerators g := by
  rintro (⟨φ, k, e, hk, h⟩ | ⟨φ, p, q, hp, h⟩)
  · have h1 := stabilise_map e (MulAut.conj (.mk (FlatConnection.surfaceWord k))) (.of (⟨0, hk⟩, 0))
    rw [← subsurfaceTwist, conj_eq_one_iff.1 h.symm, MulAut.one_apply, (FreeGroup.map_injective
      (e.injective.prodMap Function.injective_id)).eq_iff, ← handleWord_zero_self] at h1
    have h2 := congrArg (FreeGroup.lift (fun x : Fin k × Fin 2 => if x = (⟨0, hk⟩, 0) then
      Equiv.swap (0 : Fin 3) 1 else if x = (⟨0, hk⟩, 1) then .swap 1 2 else 1)) h1
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_handleWord_eq ⟨0, hk⟩ hk,
      FreeGroup.lift_apply_of, if_pos rfl] at h2
    revert h2
    decide
  · have h1 := boundingPairMap_one_of p q (q, 0)
    have h2 : boundingPairMap φ p q = φ * boundingPairMap 1 p q * φ⁻¹ := by simp [boundingPairMap]
    rw [h2] at h
    rw [conj_eq_one_iff.1 (Subtype.ext h.symm), if_neg fun h => h.2.false, if_pos rfl] at h1
    have h3 := map_handleWord_eq p hp
    rw [mul_eq_right.1 h1.symm, map_one] at h3
    revert h3
    decide

end Published3.TorelliGeneratorsSanity
