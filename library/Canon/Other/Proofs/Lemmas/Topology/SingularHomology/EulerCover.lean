import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# Further rules for the Euler characteristic of a cover

## Main results

* `HasEulerChar.exists_of_cover`: the space and the intersection decide whether a set of an open
  cover has an Euler characteristic.
* `HasEulerChar.union`: two disjoint open subsets.
* `HasEulerChar.prod_contractible`: a contractible factor does not count.
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the space and the intersection of an open cover by two sets have Euler characteristics,
then so does each of the two sets. -/
theorem HasEulerChar.exists_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) {a c : ℤ} (hX : HasEulerChar X a) (hI : HasEulerChar ↥(U ∩ V) c) :
    ∃ b, HasEulerChar U b := by
  obtain ⟨rX, NX, hrX, hNX, -⟩ := hX
  obtain ⟨rI, NI, hrI, hNI, -⟩ := hI
  set U' := addPoint U
  set V' := addPoint V
  have hc' : U' ∪ V' = univ := eq_univ_of_forall <| by
    rintro (x | u)
    · exact hcover.symm.le (mem_univ x)
    · exact Or.inl trivial
  have hI' : addPoint (U ∩ V) = U' ∩ V' := by
    ext (x | u)
    · rfl
    · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  have hle : ∀ n, Module.rank ℤ (ReducedHomology (U ⊕ Unit) n) ≤ rX n + rI n := fun n ↦ by
    let i := coverInclusion U' V' n
    let j := coverSum U' V' n
    have hker : j.toIntLinearMap.ker = i.toIntLinearMap.range := Submodule.ext fun x ↦
      exact_coverInclusion_coverSum (isOpen_addPoint hU) (isOpen_addPoint hV) hc' n x
    have hi : Module.rank ℤ i.toIntLinearMap.range ≤ rI n :=
      (le_self_add.trans_eq (rank_eq_rank_range_add_rank_ker i).symm).trans_eq
        ((reducedEquivOfHomotopyEquiv (((addPointHomeomorph (U ∩ V)).trans
          (Homeomorph.setCongr hI')).symm).toHomotopyEquiv n).toIntLinearEquiv.rank_eq.trans
            (hrI n))
    calc Module.rank ℤ (ReducedHomology (U ⊕ Unit) n)
        = Module.rank ℤ (ReducedHomology U' n) :=
          (reducedEquivOfHomotopyEquiv (addPointHomeomorph U).toHomotopyEquiv
            n).toIntLinearEquiv.rank_eq
      _ ≤ Module.rank ℤ (ReducedHomology U' n × ReducedHomology V' n) :=
          le_self_add.trans_eq (rank_prod_int (ReducedHomology U' n) (ReducedHomology V' n)).symm
      _ = Module.rank ℤ j.toIntLinearMap.range + Module.rank ℤ j.toIntLinearMap.ker :=
          rank_eq_rank_range_add_rank_ker j
      _ ≤ rX n + rI n := by
          rw [hker, ← hrX n]
          exact add_le_add (Submodule.rank_le _) hi
  have hfin : ∀ n, ∃ m : ℕ, Module.rank ℤ (ReducedHomology (U ⊕ Unit) n) = m := fun n ↦
    Cardinal.lt_aleph0.1 ((hle n).trans_lt
      (Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 Cardinal.natCast_lt_aleph0))
  choose r hr using hfin
  refine ⟨_, r, max NX NI, hr, fun n hn ↦ ?_, rfl⟩
  have h := hle n
  rw [hr n, hNX n (le_trans (le_max_left _ _) hn), hNI n (le_trans (le_max_right _ _) hn)] at h
  simpa using h

/-- The Euler characteristic of the union of two disjoint open subsets is the sum. -/
theorem HasEulerChar.union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    {a b : ℤ} (ha : HasEulerChar U a) (hb : HasEulerChar V b) :
    HasEulerChar ↥(U ∪ V) (a + b) :=
  let part : ∀ {W : Set X}, W ⊆ U ∪ V → W ≃ₜ ↥(Subtype.val ⁻¹' W : Set ↥(U ∪ V)) := fun hW ↦
    { toFun := fun x ↦ ⟨⟨x.1, hW x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  HasEulerChar.of_disjoint (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x ↦ x.2)
    (hd.preimage _) (ha.of_homeomorph (part subset_union_left))
    (hb.of_homeomorph (part subset_union_right))

/-- A product with a contractible space has the Euler characteristic of the other factor. -/
theorem HasEulerChar.prod_contractible {a : ℤ} (ha : HasEulerChar X a) [ContractibleSpace Y] :
    HasEulerChar (X × Y) a :=
  ha.of_homotopyEquiv ((((ContinuousMap.HomotopyEquiv.refl X).prodCongr
    (ContractibleSpace.hequiv (Y := Unit) (X := Y)).some).trans
    (Homeomorph.prodUnique X Unit).toHomotopyEquiv).symm)

end Canon

end
