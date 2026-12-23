/-
The longitudes of a closed braid, read off Artin's representation.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.Braid.Perm

/-!
# The longitudes of a closed braid

A braid on `n` strands acts on the free group on the meridians `x_0, …, x_{n-1}` of its strands and
carries every meridian to a conjugate of a meridian.  The conjugating words are the longitudes of
the strands.  Multiplied along the strands of a component of the closed braid, they give the
longitude of the component that is parallel to it in the plane of the diagram.

## Main definitions

* `Published3.closedBraidLongitude β k`: the longitude of the component through the end `k`.
-/

namespace Published3

open Braid

namespace closedBraidLongitude

variable {n : ℕ}

/-- The exponent sum of the generator `x_j` in a word of the free group, as a homomorphism. -/
def exponent (j : Fin n) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (Pi.mulSingle j (Multiplicative.ofAdd 1))

/-- The word `U` is the longitude of the strand of the braid `β` with the lower end `k`: it carries
the meridian `x_j` at the upper end `j` of the strand to the meridian `β(x_k) = U x_j U⁻¹` at its
lower end, and the exponents of `x_j` in `U` add up to zero, as the strand does not cross itself. -/
def IsStrandLongitude (β : BraidGroup n) (k : Fin n) (U : FreeGroup (Fin n)) : Prop :=
  artinRepresentation n β (FreeGroup.of k) = U * FreeGroup.of (BraidGroup.toPerm n β k) * U⁻¹ ∧
    exponent (BraidGroup.toPerm n β k) U = 1

/-- Exponent sums only see the permutation of a braid that conjugates the generators. -/
theorem exponent_artinRepresentation {β : BraidGroup n}
    (h : ∀ k, ∃ U, IsStrandLongitude β k U) (j : Fin n) (g : FreeGroup (Fin n)) :
    exponent (BraidGroup.toPerm n β j) (artinRepresentation n β g) = exponent j g := by
  refine DFunLike.congr_fun (f := (exponent (BraidGroup.toPerm n β j)).comp
    (artinRepresentation n β).toMonoidHom) (FreeGroup.ext_hom _ _ fun k => ?_) g
  obtain ⟨U, hU, -⟩ := h k
  change exponent _ (artinRepresentation n β (FreeGroup.of k)) = _
  rw [hU, map_mul, map_mul, map_inv, mul_inv_cancel_comm, exponent, exponent,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  simp [Pi.mulSingle_apply]

/-- The longitude of a strand of a product of two braids is made up of the longitudes of the two
parts of the strand. -/
theorem IsStrandLongitude.mul {β γ : BraidGroup n} {k : Fin n} {U V : FreeGroup (Fin n)}
    (hV : IsStrandLongitude γ k V) (h : ∀ k, ∃ U, IsStrandLongitude β k U)
    (hU : IsStrandLongitude β (BraidGroup.toPerm n γ k) U) :
    IsStrandLongitude (β * γ) k (artinRepresentation n β V * U) := by
  have hk : BraidGroup.toPerm n (β * γ) k = BraidGroup.toPerm n β (BraidGroup.toPerm n γ k) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [hk, map_mul, MulAut.mul_apply, hV.1, map_mul, map_mul, map_inv, hU.1]
    group
  · rw [hk, map_mul, hU.2, exponent_artinRepresentation h, hV.2, one_mul]

/-- In the generator `σ i` the strand from the lower end `i` passes under the other strand, which
has the meridian `x_i`; the longitudes of the other strands are trivial. -/
theorem isStrandLongitude_σ (i : Fin (n - 1)) (k : Fin n) :
    IsStrandLongitude (BraidGroup.σ i) k (if k.val = i.val then FreeGroup.of k else 1) := by
  have hi := i.isLt
  let p : Fin n := ⟨i.val, by omega⟩
  let q : Fin n := ⟨i.val + 1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hσ : ∀ x, artinRepresentation n (BraidGroup.σ i) x = FreeGroup.artinHom p q x := fun x => by
    rw [artinRepresentation, BraidGroup.lift_σ]
    rfl
  have hperm : BraidGroup.toPerm n (BraidGroup.σ i) = Equiv.swap p q :=
    BraidGroup.toPerm_σ_eq_swap i
  rw [IsStrandLongitude, hσ, hperm]
  split_ifs with hk
  · obtain rfl : k = p := Fin.ext hk
    rw [FreeGroup.artinHom_of_left, Equiv.swap_apply_left, exponent, FreeGroup.lift_apply_of,
      Pi.mulSingle_eq_of_ne hpq]
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, map_one _⟩
    rw [one_mul, inv_one, mul_one]
    rcases eq_or_ne k q with rfl | hkq
    · rw [FreeGroup.artinHom_of_right hpq, Equiv.swap_apply_right]
    · have hkp : k ≠ p := fun h => hk (congrArg Fin.val h)
      rw [FreeGroup.artinHom_of_ne hkp hkq, Equiv.swap_apply_of_ne_of_ne hkp hkq]

/-- Every strand of a braid has a longitude. -/
theorem exists_isStrandLongitude (β : BraidGroup n) : ∀ k, ∃ U, IsStrandLongitude β k U := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ (n := n))) := by
    rw [BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem β h =>
    obtain ⟨i, rfl⟩ := h
    exact fun k => ⟨_, isStrandLongitude_σ i k⟩
  | one => exact fun k => ⟨1, by simp [IsStrandLongitude]⟩
  | mul β γ _ _ hβ hγ =>
    intro k
    obtain ⟨V, hV⟩ := hγ k
    obtain ⟨U, hU⟩ := hβ (BraidGroup.toPerm n γ k)
    exact ⟨_, hV.mul hβ hU⟩
  | inv β _ hβ =>
    intro k
    obtain ⟨j, rfl⟩ := (BraidGroup.toPerm n β).surjective k
    obtain ⟨U, hU, hU'⟩ := hβ j
    have hj : BraidGroup.toPerm n β⁻¹ (BraidGroup.toPerm n β j) = j := by
      rw [map_inv]
      exact (BraidGroup.toPerm n β).symm_apply_apply j
    have hinv : ∀ g, artinRepresentation n β (artinRepresentation n β⁻¹ g) = g := fun g => by
      rw [map_inv, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    refine ⟨(artinRepresentation n β⁻¹ U)⁻¹, ?_, ?_⟩
    · apply (artinRepresentation n β).injective
      rw [hj, hinv, inv_inv, map_mul (artinRepresentation n β), map_mul (artinRepresentation n β),
        map_inv (artinRepresentation n β), hinv, hU]
      group
    · rw [hj, map_inv, ← exponent_artinRepresentation hβ, hinv, hU', inv_one]

/-- Every strand of a braid has exactly one longitude. -/
theorem existsUnique_isStrandLongitude (β : BraidGroup n) (k : Fin n) :
    ∃! U, IsStrandLongitude β k U := by
  obtain ⟨U, hU, hU'⟩ := exists_isStrandLongitude β k
  refine ⟨U, ⟨hU, hU'⟩, fun V hV => ?_⟩
  obtain ⟨j, hj⟩ := FreeGroup.exists_eq_mul_zpow_of_conj_eq (hV.1.symm.trans hU)
  have h := hV.2
  rw [hj, map_mul, hU', one_mul, map_zpow, exponent, FreeGroup.lift_apply_of,
    Pi.mulSingle_eq_same, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul, mul_one] at h
  rw [hj, h, zpow_zero, mul_one]

/-- The longitude of the strand of the braid `β` with the lower end `k`. -/
noncomputable def strand (β : BraidGroup n) (k : Fin n) : FreeGroup (Fin n) :=
  (existsUnique_isStrandLongitude β k).choose

end closedBraidLongitude

open closedBraidLongitude in
/-- The **blackboard longitude of a component of a closed braid**, as a word in the meridians of the
strands.  The braid `β` on `n` strands is closed by arcs from its upper to its lower ends, and the
component is the one through the end `k`.

Let `x_j` be the meridian at the upper end `j`.  By Artin's representation the meridian at the lower
end `k` is `β(x_k) = U_k x_j U_k⁻¹`, where `j` is the upper end of the strand from `k`.  The word
`U_k` is the longitude of this strand, when it is taken with exponent sum zero in `x_j`.  The
longitude of the component is the product `U_k U_j ⋯` over the strands that the component runs up
before it returns to `k`.  In the group `⟨x_0, …, x_{n-1} | x_k = β(x_k)⟩` of the closed braid it
commutes with `x_k`.

Convention: upward orientation, base point at the end `k`, and the parallel in the plane of the closed braid, so that the exponent sum is the number of crossings passed below, with signs; `artinRepresentation` has `σ_i : x_i ↦ x_i x_{i+1} x_i⁻¹`, `x_{i+1} ↦ x_i`.

See more: standard textbooks -/
noncomputable def closedBraidLongitude {n : ℕ} (β : BraidGroup n) (k : Fin n) : FreeGroup (Fin n) :=
  ((List.iterate (BraidGroup.toPerm n β) k
    (Finset.card {j | (BraidGroup.toPerm n β).SameCycle k j})).map (strand β)).prod

end Published3
