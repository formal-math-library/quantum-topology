/-
Tests of the values of Milnor's numbers of a link.
-/
import Canon.Topology.Knot.FiniteType.StringLink
import Canon.Knot.MilnorMu.Sanity
import Canon.Lemmas.ComplementaryLemmas.MilnorSelfLinking

/-!
# Tests for `LinkPattern.Link.milnorMuValues`

* Every smooth link of the three-sphere is a link of the pattern.  It has a value for every sequence
  of indices, also where the last index occurs before, as in `μ(1122)`.
* For two equal indices the one value is `0`: a component and its longitude have linking number `0`.
* The Hopf link has the one value `1` for `μ(12)`; a link of Borromean type has the one value `1`
  for `μ(123)` and the one value `-1` for `μ(213)`.
* For the last component of a smooth link and a sequence of the other ones, some value is one in the
  sense of `Knot.Link.IsMilnorNumber`, where the last component is read in the complement of the
  others.
-/

namespace MilnorMuValuesSanity

open Metric
open scoped Manifold

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {γ : (LinkPattern.ofCircles n :
    LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link}

/-- The curves of a link of `LinkPattern` that is a smooth link. -/
theorem curves_eq (h : ∀ (i : Fin n) (t : ℝ), γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t) :
    (fun (i : Fin n) (t : ℝ) => γ.toFun (.inl ⟨i, Circle.exp t⟩)) = fun i => L i :=
  funext fun i => funext (h i)

/-- Every smooth link of the three-sphere is a link of the pattern. -/
theorem exists_link (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ γ : (LinkPattern.ofCircles n :
      LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link,
      ∀ i t, γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t :=
  ComplementaryLemmas.MilnorSelfLinking.exists_link_eq L

/-- Every smooth link has a value for every sequence of indices, also where the last index occurs
before, as in `μ(1122)`. -/
theorem nonempty_milnorMuValues (hn : 0 < n)
    (h : ∀ (i : Fin n) (t : ℝ), γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t) (I : List (Fin n)) :
    (γ.milnorMuValues I).Nonempty := by
  have x : L.complement :=
    (Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
      (Set.subset_univ _)).choose.basePoint ⟨0, hn⟩
  obtain ⟨w, hw⟩ := (Knot.MilnorMuTests.exists_isPeripheralSystem_and_isMilnorWords x I.length).2
  exact ⟨_, w, by rw [curves_eq h]; exact hw, rfl⟩

/-- The longitude of a component has linking number `0` with it: whatever is chosen, `μ(ii) = 0`. -/
theorem milnorMuValues_self
    (h : ∀ (i : Fin n) (t : ℝ), γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t) (i : Fin n) :
    γ.milnorMuValues [i, i] = {0} := by
  refine (nonempty_milnorMuValues i.pos h _).subset_singleton_iff.1 ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [curves_eq h] at hw
  exact ComplementaryLemmas.MilnorSelfLinking.milnorMu_self_eq_zero le_rfl hw i

/-- The complex Hopf link has linking number `1`: whatever is chosen, `μ(12) = 1`. -/
theorem milnorMuValues_complexHopf
    {γ : (LinkPattern.ofCircles 2 :
      LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link}
    (h : ∀ (i : Fin 2) (t : ℝ), γ.toFun (.inl ⟨i, Circle.exp t⟩) = Kirby.complexHopf i t) :
    γ.milnorMuValues [0, 1] = {1} := by
  refine (nonempty_milnorMuValues two_pos h _).subset_singleton_iff.1 ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [curves_eq h] at hw
  exact Knot.MilnorMuTests.milnorMu_complexHopf _ le_rfl w hw

/-- A link of Borromean type: whatever is chosen, `μ(123) = 1` and `μ(213) = -1`. -/
theorem milnorMuValues_commutatorLink
    {γ : (LinkPattern.ofCircles 3 :
      LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link}
    (h : ∀ (i : Fin 3) (t : ℝ),
      γ.toFun (.inl ⟨i, Circle.exp t⟩) = Knot.CommutatorLink.link i t) :
    γ.milnorMuValues [0, 1, 2] = {1} ∧ γ.milnorMuValues [1, 0, 2] = {-1} := by
  constructor <;> refine (nonempty_milnorMuValues three_pos h _).subset_singleton_iff.1 ?_ <;>
    rintro _ ⟨w, hw, rfl⟩ <;> rw [curves_eq h] at hw
  · exact (Knot.MilnorMuTests.milnorMu_commutatorLink _ le_rfl w hw).1
  · exact Knot.MilnorMuTests.milnorMu_commutatorLink_swap _ le_rfl w hw

/-- The numbers of the source, for which the last component is read in the complement of the others:
for every smooth link and every non-empty sequence `K` of components other than the last, some value
of `μ` for `K` followed by the last component is such a number. -/
theorem exists_mem_milnorMuValues_isMilnorNumber {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    {γ : (LinkPattern.ofCircles (m + 1) :
      LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link}
    (h : ∀ (i : Fin (m + 1)) (t : ℝ), γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t)
    (K : List (Fin m)) (hK : K ≠ []) :
    ∃ μ ∈ γ.milnorMuValues (K.map Fin.castSucc ++ [Fin.last m]), L.IsMilnorNumber K μ := by
  obtain ⟨w, hw, hμ⟩ := Knot.MilnorMuTests.exists_isMilnorWords_isMilnorNumber L K hK
  refine ⟨_, ⟨w, ?_, rfl⟩, hμ⟩
  rw [curves_eq h, List.length_append, List.length_map, List.length_singleton]
  exact hw

end MilnorMuValuesSanity
