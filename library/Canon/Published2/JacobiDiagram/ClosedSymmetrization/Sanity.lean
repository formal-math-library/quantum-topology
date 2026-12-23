import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Published2.JacobiDiagram.ClosedSymmetrization

/-!
# Tests for the symmetrization onto circles

The value on a diagram, one label, diagrams with at most one leg of every label, several labels one
after the other, and the link relations.
-/

namespace Published2.ClosedSymmetrizationSanity

open Jacobi Jacobi.TangleSpace
open JacobiDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.circle) (hκ : ∀ t, t ∉ l → κ' t = κ t)

/-- Value. A diagram is sent to the sum of its reorderings, divided by their number. -/
theorem closedSymmetrization_of (D : TangleDiagram S) :
    closedSymmetrization k l κ κ' hl h hκ (of k κ D) =
      (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map (of k κ')).sum := by
  have h1 : symmetrization k l κ (strandKinds κ l) hl
      (fun s hs => ⟨(h s hs).1, strandKinds_of_mem κ hs⟩) (fun _ ht => strandKinds_of_notMem κ ht)
      (of k κ D) = (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map (of k (strandKinds κ l))).sum := lift_of _ _ _ _ _ _ D
  rw [closedSymmetrization, LinearMap.comp_apply, h1, map_smul, map_list_sum, List.map_map]
  exact congrArg (fun x => _ • List.sum x) (List.map_congr_left fun E _ => closeStrands_of ..)

/-- Neighbour. For one label the map is the symmetrization at this site. -/
theorem closedSymmetrization_singleton {s : S}
    (h : ∀ t ∈ [s], κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circle)
    (hκ : ∀ t, t ∉ [s] → κ' t = κ t) :
    closedSymmetrization k [s] κ κ' (List.nodup_singleton s) h hκ =
      symmetrizationAt k s κ κ'
        (Or.inr ⟨Or.inl (h s List.mem_cons_self).1, (h s List.mem_cons_self).2⟩)
        fun t ht => hκ t (by simpa using ht) := by
  refine hom_ext fun D => (closedSymmetrization_of _ h hκ D).trans (Eq.trans ?_
    (lift_of _ _ _ _ _ _ D).symm)
  simp [TangleDiagram.reorderings, Function.comp_def]

/-- Property. The map along the list `s :: l` is the map along `l`, followed by the symmetrization
at the site `s`. -/
theorem closedSymmetrization_cons {s : S} {κ₁ : S → SiteKind} (hl : (s :: l).Nodup)
    (h : ∀ t ∈ s :: l, κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circle)
    (hκ : ∀ t, t ∉ s :: l → κ' t = κ t)
    (h₁ : ∀ t ∈ l, κ t = SiteKind.asterisk ∧ κ₁ t = SiteKind.circle)
    (hκ₁ : ∀ t, t ∉ l → κ₁ t = κ t) (hs : κ₁ s = SiteKind.asterisk)
    (hs' : ∀ t, t ≠ s → κ' t = κ₁ t) :
    closedSymmetrization k (s :: l) κ κ' hl h hκ =
      symmetrizationAt k s κ₁ κ' (Or.inr ⟨Or.inl hs, (h s List.mem_cons_self).2⟩) hs' ∘ₗ
        closedSymmetrization k l κ κ₁ (List.nodup_cons.mp hl).2 h₁ hκ₁ := by
  refine hom_ext fun D => ?_
  have h2 (E : TangleDiagram S) :
      symmetrizationAt k s κ₁ κ' (Or.inr ⟨Or.inl hs, (h s List.mem_cons_self).2⟩) hs' (of k κ₁ E) =
        ((E.numLegs s).factorial : k)⁻¹ •
          ((E.legs s).permutations.map fun p => of k κ' (E.setLegs s p)).sum :=
    lift_of _ _ _ _ _ _ E
  rw [LinearMap.comp_apply, closedSymmetrization_of, closedSymmetrization_of, map_smul,
    map_list_sum, List.map_map, TangleDiagram.reorderings_cons, list_sum_map_flatMap, List.map_cons,
    List.prod_cons, mul_comm, mul_smul, List.smul_sum]
  refine congrArg (fun x => _ • List.sum x) ?_
  rw [List.map_map]
  refine List.map_congr_left fun E hE => ?_
  rw [Function.comp_apply, Function.comp_apply, h2, List.map_map,
    TangleDiagram.numLegs_of_mem_reorderings hE]
  rfl

/-- Value. A diagram with at most one leg of every label of the list is sent to itself. -/
theorem closedSymmetrization_of_numLegs_le_one (D : TangleDiagram S)
    (h1 : ∀ s ∈ l, D.numLegs s ≤ 1) :
    closedSymmetrization k l κ κ' hl h hκ (of k κ D) = of k κ' D := by
  have h2 : (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    rw [Nat.factorial_eq_one.2 (h1 s hs), Nat.cast_one, inv_one]
  rw [closedSymmetrization_of, D.reorderings_of_numLegs_le_one l h1, h2, one_smul,
    List.map_singleton, List.sum_singleton]

/-- Property. The link relations at the labels of the list hold in the target. -/
theorem closedSymmetrization_eq_zero {s : S} (hs : s ∈ l) {x : TangleSpace k κ}
    (hx : x ∈ linkRelators κ s) : closedSymmetrization k l κ κ' hl h hκ x = 0 := by
  refine closeStrands_symmetrization_eq_zero_of_mem_linkRelators hl
    (fun t ht => ⟨(h t ht).1, strandKinds_of_mem κ ht⟩) (fun _ ht => strandKinds_of_notMem κ ht)
    (fun t => ?_) hs (h s hs).2 hx
  by_cases ht : t ∈ l
  · exact Or.inr ⟨strandKinds_of_mem κ ht, (h t ht).2⟩
  · exact Or.inl ((hκ t ht).trans (strandKinds_of_notMem κ ht).symm)

end Published2.ClosedSymmetrizationSanity
