import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo

/-!
# Cycles of the union of two open sets

Chain forms of the exactness of the Mayer–Vietoris sequence of two open sets `P` and `Q`, with
every chain read in the ambient space. They move cycles into the overlap, and move cycles and
their fillings off a subset `A` of `Q` (take `P` to be the complement of `A`).

## Main results

* `Canon.exists_inter_homologous`: a cycle of `P` that bounds in the union is homologous in `P`
  to one of the overlap.
* `Canon.exists_boundary_eq_left`: a cycle of `P` that bounds in the union bounds in `P`, if the
  cycles of the overlap bounding in `Q` bound in `P`.
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {P Q : Set X} {n : ℕ}

/-- A chain of one of two open sets that bounds in their union bounds a sum of chains of each. -/
theorem exists_pair_boundary_eq (hP : IsOpen P) (hQ : IsOpen Q)
    {z : singularChains X n} (hz : z ∈ chainsWithin P n)
    {c : singularChains X (n + 1)} (hc : c ∈ chainsWithin (P ∪ Q) (n + 1))
    (hcz : singularBoundary X n c = z) :
    ∃ p ∈ chainsWithin P (n + 1), ∃ q ∈ chainsWithin Q (n + 1),
      singularBoundary X n (p + q) = z := by
  obtain ⟨y, rfl⟩ := exists_pushChain_eq hc
  have hyz : pushChain (subtypeInclusion (P ∪ Q)) n (singularBoundary _ n y) = z := by
    rw [pushChain_singularBoundary, hcz]
  have hsmall : singularBoundary _ n y ∈
      chainsWithin (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) n := by
    have := chainRestriction_mem_preimage (U := P ∪ Q) hz
    rwa [← hyz, chainRestriction_pushChain] at this
  obtain ⟨w, hw, hwy⟩ := exists_smallChains_boundary_eq
    (U := fun i : Bool ↦ cond i (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)))
    (bool_isOpen (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val))
    (bool_cover (eq_univ_of_forall fun p ↦ p.2))
    (chainsWithin_le_smallChains _ true hsmall) rfl
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hw
  refine ⟨_, pushChain_mem_chainsWithin (subtypeInclusion _) (fun _ h ↦ h) hp, _,
    pushChain_mem_chainsWithin (subtypeInclusion _) (fun _ h ↦ h) hq, ?_⟩
  rw [← map_add, ← pushChain_singularBoundary, hwy, hyz]

/-- A cycle of one of two open sets that bounds in their union is homologous there to one of the
overlap. -/
theorem exists_inter_homologous (hP : IsOpen P) (hQ : IsOpen Q)
    {z : singularChains X n} (hz : z ∈ chainsWithin P n)
    {c : singularChains X (n + 1)} (hc : c ∈ chainsWithin (P ∪ Q) (n + 1))
    (hcz : singularBoundary X n c = z) :
    ∃ z' ∈ chainsWithin (P ∩ Q) n, ∃ w ∈ chainsWithin P (n + 1),
      singularBoundary X n w = z - z' := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_boundary_eq hP hQ hz hc hcz
  refine ⟨z - singularBoundary X n p,
    mem_chainsWithin_inter (sub_mem hz (singularBoundary_mem_chainsWithin hp)) ?_, p, hp,
    (sub_sub_cancel z _).symm⟩
  rw [← hpq, map_add, add_sub_cancel_left]
  exact singularBoundary_mem_chainsWithin hq

/-- A cycle of the first of two open sets that bounds in their union bounds in the first, if every
chain of the overlap that bounds in the second bounds in the first. -/
theorem exists_boundary_eq_left (hP : IsOpen P) (hQ : IsOpen Q)
    (hover : ∀ y ∈ chainsWithin (P ∩ Q) n, ∀ q ∈ chainsWithin Q (n + 1),
      singularBoundary X n q = y → ∃ r ∈ chainsWithin P (n + 1), singularBoundary X n r = y)
    {z : singularChains X n} (hz : z ∈ chainsWithin P n)
    {c : singularChains X (n + 1)} (hc : c ∈ chainsWithin (P ∪ Q) (n + 1))
    (hcz : singularBoundary X n c = z) :
    ∃ S ∈ chainsWithin P (n + 1), singularBoundary X n S = z := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_boundary_eq hP hQ hz hc hcz
  have hq' : singularBoundary X n q = z - singularBoundary X n p := by
    rw [← hpq, map_add, add_sub_cancel_left]
  obtain ⟨r, hr, hrq⟩ := hover _
    (mem_chainsWithin_inter (sub_mem hz (singularBoundary_mem_chainsWithin hp))
      (hq' ▸ singularBoundary_mem_chainsWithin hq)) q hq hq'
  exact ⟨p + r, add_mem hp hr, by rw [map_add, hrq, add_sub_cancel]⟩

end Canon

end
