import Canon.Algebra.PDG.Restrict

/-!
# The ground ring as a p-DG algebra

The ground ring `k`, in degree zero and with the differential zero, is a p-DG algebra.  Its p-DG
modules are the p-complexes over `k`, and it has a morphism to every other p-DG algebra.

## Main definitions

* `Published3.PDG.ground k p δ`: the ground ring as a p-DG algebra.
* `Published3.PDG.structureMap A`: the morphism from the ground ring to the p-DG algebra `A`.
-/

noncomputable section

namespace Published3.PDG

universe u

variable (k : Type u) [CommRing k] (p : ℕ) [Fact p.Prime] (δ : ℤ)

/-- The ground ring `k` as a p-DG algebra: all of `k` has degree zero, and the differential is zero.
A p-DG module over it is a p-complex over `k`, that is, a graded `k`-module with a `p`-nilpotent
endomorphism of degree `δ`.

See more: khovanov-qi-approach-categorification-some p.15
Convention: `k` is any commutative ring and `δ` any degree; in the source `k` is a field of characteristic `p` and `δ = 2`. -/
def ground : PDG.Alg k p δ where
  carrier := k
  grading i := if i = 0 then ⊤ else ⊥
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := by simp
          mul_mem := fun i j a b ha hb => by
            split_ifs at * <;> simp_all }
      isInternal := by
        refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
        · rcases eq_or_ne i 0 with rfl | hi
          · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg hj).le)
          · exact disjoint_bot_left.mono_left (if_neg hi).le
        · exact top_le_iff.1 (le_iSup_of_le 0 (if_pos rfl).ge)
      leibniz := fun _ _ => by simp
      map_mem := fun _ _ _ => zero_mem _
      pow_eq_zero := zero_pow (Fact.out : p.Prime).ne_zero }

variable {k p δ}

/-- The structure map of a p-DG algebra `A` over `k`, which sends a scalar `c` to `c • 1`, as a
morphism of p-DG algebras from the ground ring `k` to `A`.

See more: khovanov-qi-approach-categorification-some p.47
See more: khovanov-qi-approach-categorification-some p.49
See more: standard notion (the unit of an algebra) -/
def structureMap (A : PDG.Alg k p δ) : PDG.AlgHom (ground k p δ) A where
  toNonUnitalAlgHom := (Algebra.ofId k A.carrier : k →ₙₐ[k] A.carrier)
  map_mem := fun i (c : k) hc => by
    have hc' : c ∈ (if i = 0 then ⊤ else ⊥ : Submodule k k) := hc
    change algebraMap k A.carrier c ∈ A.grading i
    rw [Algebra.algebraMap_eq_smul_one]
    split_ifs at hc' with hi
    · exact hi ▸ (A.grading 0).smul_mem c A.isPDGAlgebra.graded.one_mem
    · rw [(Submodule.mem_bot k).1 hc', zero_smul]
      exact zero_mem _
  map_d := fun (c : k) => by
    have h : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    change algebraMap k A.carrier 0 = A.d (algebraMap k A.carrier c)
    rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

end Published3.PDG
