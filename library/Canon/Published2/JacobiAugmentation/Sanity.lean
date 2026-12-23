import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Published2.JacobiAugmentation

/-!
# Tests for the augmentation of the space of Jacobi diagrams

* The augmentation is one at the empty diagram and zero at every diagram with a vertex, for instance
  at an edge, and on every part of positive degree.
* On the part of degree zero it is the coordinate for the empty diagram.
-/

namespace Published2.JacobiAugmentationSanity

open Jacobi JacobiAugmentation

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type)

/-- The empty diagram has the coefficient one. -/
theorem augmentation_empty :
    augmentation k closed Y (BasedSpace.of k closed Y (.empty (X ⊕ Y))) = 1 := by
  rw [augmentation, BasedSpace.lift_of]
  exact if_pos ⟨⟨Empty.elim⟩, ⟨Empty.elim⟩⟩

/-- A diagram with a univalent vertex is not the empty diagram. -/
theorem augmentation_of_leg (D : ListedDiagram (X ⊕ Y)) (l : D.L) :
    augmentation k closed Y (BasedSpace.of k closed Y D) = 0 := by
  rw [augmentation, BasedSpace.lift_of]
  exact if_neg fun h => h.2.false l

/-- A diagram with a trivalent vertex is not the empty diagram. -/
theorem augmentation_of_vertex (D : ListedDiagram (X ⊕ Y)) (v : D.V) :
    augmentation k closed Y (BasedSpace.of k closed Y D) = 0 := by
  rw [augmentation, BasedSpace.lift_of]
  exact if_neg fun h => h.1.false v

/-- The augmentation vanishes on the parts of positive degree. -/
theorem augmentation_of_mem_degreePart {n : ℕ} (hn : n ≠ 0) {a : BasedSpace k closed Y}
    (ha : a ∈ BasedSpace.degreePart k closed Y n) : augmentation k closed Y a = 0 := by
  have h : BasedSpace.degreePart k closed Y n ≤ LinearMap.ker (augmentation k closed Y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, augmentation, BasedSpace.lift_of]
    refine if_neg fun ⟨hV, hL⟩ => hn ?_
    rw [← hD, ListedDiagram.degree, Fintype.card_eq_zero, Fintype.card_eq_zero]
  exact h ha

/-- An element of degree zero is the multiple of the empty diagram with its augmentation as
coefficient. -/
theorem eq_smul_of_mem_degreePart_zero {a : BasedSpace k closed Y}
    (ha : a ∈ BasedSpace.degreePart k closed Y 0) :
    a = augmentation k closed Y a • BasedSpace.of k closed Y (.empty (X ⊕ Y)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    have h : Fintype.card D.V + Fintype.card D.L = 0 := by
      obtain ⟨m, hm⟩ := D.even_card_add_card
      rw [ListedDiagram.degree] at hD
      omega
    have hV : IsEmpty D.V := Fintype.card_eq_zero_iff.1 (by omega)
    have hL : IsEmpty D.L := Fintype.card_eq_zero_iff.1 (by omega)
    have h1 : augmentation k closed Y (BasedSpace.of k closed Y D) = 1 := by
      rw [augmentation, BasedSpace.lift_of]
      exact if_pos ⟨hV, hL⟩
    rw [h1, one_smul]
    have hl (l : List D.L) : l = [] := by
      rcases l with _ | ⟨x, -⟩
      exacts [rfl, hL.elim x]
    refine BasedSpace.of_iso ⟨Equiv.equivOfIsEmpty Empty D.V, Equiv.equivOfIsEmpty Empty D.L, ?_,
      fun x => ?_, fun y => ?_⟩
    · refine Diagram.ext fun x => ?_
      rcases x with ⟨v, -⟩ | l
      exacts [hV.elim v, hL.elim l]
    · rw [hl (D.legs _), hl (List.map _ _)]
      split_ifs
      exacts [.refl _, rfl]
    · rw [hl (D.legs _), hl (List.map _ _)]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
  | smul c a _ ha => rw [map_smul, smul_assoc, ← ha]

end Published2.JacobiAugmentationSanity
