import Canon.LinkPoly.KauffmanBracket
import Canon.Published3.LinkDiagram.PottsWeight
import Canon.Published3.LinkDiagram.SubgraphState.Sanity
import Canon.Published3.PottsModel.EdgeFactor
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Potts weights of the crossings of a link diagram

The weights at the parameter of the Kauffman bracket are powers of `A` up to sign, they are the edge
factors of a Potts model up to a power of `A`, and their partition function is the bracket.
-/

namespace Published3.LinkDiagram.PottsWeightSanity

open Diagram LinkPoly

open scoped Graph

variable {R C : Type*} [CommRing R] [DecidableEq C] {D : PD} {χ : D.Dart → Bool}

/-- Values. For `δ = -A² - A⁻²` a positive crossing has the weights `-A³` and `A⁻¹`, for equal and
for different spins, and a negative crossing has the weights `-A⁻³` and `A`. -/
theorem values (A : Rˣ) (c : D.Crossing) {s t : C} (h : s ≠ t) :
    pottsWeight D χ A (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) c s s =
        (if IsPositiveEdge D χ c then -(A : R) ^ 3 else -((A⁻¹ : Rˣ) : R) ^ 3) ∧
      pottsWeight D χ A (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) c s t =
        if IsPositiveEdge D χ c then ((A⁻¹ : Rˣ) : R) else A := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  unfold pottsWeight joinWeight
  rw [if_pos rfl, if_neg h]
  split_ifs with hc
  · exact ⟨by linear_combination -((A⁻¹ : Rˣ) : R) * hA, by simp⟩
  · exact ⟨by linear_combination -(A : R) * hA, by simp⟩

/-- Property. Up to the power `A⁻¹` or `A`, the weight of a crossing is the factor of an edge of the
Potts model with the weight `δ A²` at positive and `δ A⁻²` at negative crossings. -/
theorem eq_edgeFactor (A : Rˣ) (δ : R) (c : D.Crossing) (s t : C) :
    pottsWeight D χ A δ c s t =
      if IsPositiveEdge D χ c then ((A⁻¹ : Rˣ) : R) * PottsModel.edgeFactor (δ * (A : R) ^ 2) s t
      else A * PottsModel.edgeFactor (δ * ((A⁻¹ : Rˣ) : R) ^ 2) s t := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  unfold pottsWeight joinWeight PottsModel.edgeFactor
  split_ifs with hc
  · linear_combination -δ * (A : R) * hA
  · ring
  · linear_combination -δ * ((A⁻¹ : Rˣ) : R) * hA
  · ring

/-- Property. **The Kauffman bracket is a partition function**: for `δ = -A² - A⁻²` and a set of
`δ²` spins, the sum over the spin states of the black regions of the product of the weights of the
crossings is `δ ^ v` times the bracket, where `v` is the number of black regions. -/
theorem sum_prod_eq_bracketAt [Fintype C] (hχ : D.IsCheckerboardColouring χ)
    [Fintype V(taitGraph D hχ)] [DecidableEq V(taitGraph D hχ)] (A : Rˣ) {δ : R}
    (hδ : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (hC : δ ^ 2 = Fintype.card C)
    {u v : D.Crossing → V(taitGraph D hχ)} (huv : ∀ c, (taitGraph D hχ).IsLink c (u c) (v c)) :
    ∑ σ : V(taitGraph D hχ) → C, ∏ c, pottsWeight D χ A δ c (σ (u c)) (σ (v c)) =
      δ ^ Fintype.card V(taitGraph D hχ) * bracketAt A D := by
  have h1 : ∀ c (s t : C), pottsWeight D χ A δ c s t =
      (if IsPositiveEdge D χ c then ((A⁻¹ : Rˣ) : R) else A) +
        if s = t then (if IsPositiveEdge D χ c then (A : R) else ((A⁻¹ : Rˣ) : R)) * δ else 0 := by
    intro c s t
    unfold pottsWeight joinWeight
    split_ifs <;> ring
  have hsetoid : ∀ S : Finset D.Crossing, (Relation.EqvGen.setoid fun a b : V(taitGraph D hχ) =>
      ∃ c ∈ S, (taitGraph D hχ).IsLink c a b) = Relation.EqvGen.setoid fun a b =>
        ∃ c ∈ S, a = u c ∧ b = v c := by
    intro S
    ext a b
    constructor <;> intro h <;> induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b h =>
      obtain ⟨c, hc, h⟩ := h
      first
      | obtain ⟨rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨c, hc, huv c⟩
      | obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h.eq_and_eq_or_eq_and_eq (huv c)
        · exact Relation.EqvGen.rel _ _ ⟨c, hc, Subtype.ext h1, Subtype.ext h2⟩
        · exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ ⟨c, hc, Subtype.ext h2, Subtype.ext h1⟩)
  simp only [h1]
  rw [FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends, bracketAt, ← hδ, Finset.mul_sum,
    ← Fintype.sum_bijective _ (SubgraphStateSanity.subgraphState_bijective hχ) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 := SubgraphStateSanity.numCircles_subgraphState hχ S
  rw [hsetoid, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h2
  have h3 : δ ^ Fintype.card V(taitGraph D hχ) * δ ^ D.numCircles (subgraphState D χ S) =
      δ ^ S.card * (Fintype.card C : R) ^ Nat.card (Quotient (Relation.EqvGen.setoid
        fun a b : V(taitGraph D hχ) => ∃ c ∈ S, a = u c ∧ b = v c)) := by
    rw [← hC, ← pow_mul, ← pow_add, ← pow_add, add_comm (Fintype.card _), h2]
  have h4 : (∏ c ∈ S, if IsPositiveEdge D χ c then (A : R) else ((A⁻¹ : Rˣ) : R)) *
      ∏ c ∈ Sᶜ, (if IsPositiveEdge D χ c then ((A⁻¹ : Rˣ) : R) else A) =
      (A : R) ^ (Finset.univ.filter fun c => subgraphState D χ S c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => subgraphState D χ S c = true).card := by
    have h5 : ∀ (x : R) (b : Bool), x ^ (Finset.univ.filter fun c =>
        subgraphState D χ S c = b).card = ∏ c, if subgraphState D χ S c = b then x else 1 :=
      fun x b => by rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h5, h5, ← Finset.prod_mul_distrib, ← Fintype.prod_ite_mem S, ← Fintype.prod_ite_mem Sᶜ,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold subgraphState
    by_cases hp : IsPositiveEdge D χ c <;> by_cases hc : c ∈ S <;> simp [hp, hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  linear_combination (Fintype.card C : R) ^ Nat.card (Quotient (Relation.EqvGen.setoid
      fun a b : V(taitGraph D hχ) => ∃ c ∈ S, a = u c ∧ b = v c)) * δ ^ S.card * h4 -
    (A : R) ^ (Finset.univ.filter fun c => subgraphState D χ S c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => subgraphState D χ S c = true).card * h3

end Published3.LinkDiagram.PottsWeightSanity
