import Canon.Khovanov.AnnularComplex.Sanity
import Canon.Khovanov.TangleHomology
import Canon.Published2.SuturedKhovanov.TangleGenerators

/-!
# Tests for the generators of the sutured Khovanov complex of a tangle

* A smoothing of the closure contributes exactly when none of its arcs turns back, that is, when the
  path from `X` to `O` meets `n` different circles, and then these circles carry the label `v₊` and
  all others carry any label.
* The closed braids on one strand and on two strands with one crossing have one generator each; a
  closed circle beside the puncture has two, and closed cup and cap have none.
* The generators span the chains whose homology is the homology of the tangle.
-/

namespace Published2.SuturedKhovanov.TangleGeneratorsSanity

open Diagram Diagram.Example KhovanovB KhovanovB.AnnularComplexSanity

/-- Let the path from `X` to `O` meet the diagram in `n` points.  Then the generators are the
enhanced states in which these points lie on different circles, all labelled `v₊`. -/
theorem mem_tangleGenerators_iff (A : AnnularPD) (x : EnhancedState A.toPD) :
    x ∈ tangleGenerators A ↔ Function.Injective (A.meetingCircle x.state) ∧
      ∀ i, x.label (A.meetingCircle x.state i) = false := by
  let m := A.meetingCircle x.state
  let E := Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false
  let E' := Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = true
  have hm (C) (hC : A.IsEssential x.state C) : C ∈ Finset.univ.image m := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hC.pos
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  have hE : E ⊆ Finset.univ.image m := fun C hC => hm C (Finset.mem_filter.1 hC).2.1
  constructor
  · intro h
    have h₀ : (E.card : ℤ) - E'.card = A.gamma.length := h
    have h₁ : (Finset.univ.image m).card ≤ A.gamma.length :=
      Finset.card_image_le.trans_eq (Finset.card_fin _)
    have h₂ : E = Finset.univ.image m := Finset.eq_of_subset_of_card_le hE (by omega)
    refine ⟨?_, fun i => ?_⟩
    · have h₃ : (Finset.univ.image m).card = (Finset.univ : Finset (Fin A.gamma.length)).card := by
        rw [Finset.card_fin]
        rw [← h₂] at h₁ ⊢
        omega
      exact fun i j h => Finset.card_image_iff.1 h₃ (Finset.mem_coe.2 (Finset.mem_univ i))
        (Finset.mem_coe.2 (Finset.mem_univ j)) h
    · have h₃ : m i ∈ E := h₂ ▸ Finset.mem_image_of_mem m (Finset.mem_univ i)
      exact (Finset.mem_filter.1 h₃).2.2
  · rintro ⟨h, hl⟩
    have h₁ : Finset.univ.image m ⊆ E := by
      intro C hC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hl i⟩
      have h₂ : (Finset.univ.filter fun j => A.meetingCircle x.state j = m i) = {i} := by
        ext j
        simp [m, h.eq_iff]
      rw [AnnularPD.IsEssential, h₂]
      exact odd_one
    have h₂ : E' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
      obtain ⟨-, hC, hC'⟩ := Finset.mem_filter.1 hC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hm C hC)
      exact Bool.false_ne_true ((hl i).symm.trans hC')
    change (E.card : ℤ) - E'.card = A.gamma.length
    rw [h₂, hE.antisymm h₁, Finset.card_image_of_injective _ h, Finset.card_fin]
    simp

/-- No generator of the closure has a higher grading. -/
theorem kDegree_le_length (A : AnnularPD) (x : EnhancedState A.toPD) :
    kDegree A x ≤ A.gamma.length := by
  have h : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false) ⊆
      Finset.univ.image (A.meetingCircle x.state) := by
    intro C hC
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Finset.mem_filter.1 hC).2.1.pos
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  have h₁ := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_fin] at h₁
  have h₂ : ((Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false).card : ℤ) ≤
    A.gamma.length := by exact_mod_cast h₁
  unfold kDegree
  omega

/-- The closure of one vertical strand has one generator, the circle labelled `v₊`. -/
theorem tangleGenerators_core (b : Bool) :
    tangleGenerators (annularCore b) = {coreGen b false} := by
  ext x
  change kDegree (annularCore b) x = 1 ↔ x = coreGen b false
  revert b x
  decide

/-- The closure of the braid on two strands with one crossing has one generator: the other smoothing
turns back. -/
theorem tangleGenerators_braid : tangleGenerators annularBraid = {braidGen false []} := by
  ext x
  change kDegree annularBraid x = 2 ↔ x = braidGen false []
  revert x
  decide

/-- A closed circle, the tangle on no strands whose closure is a circle beside the puncture, has two
generators. -/
theorem ncard_tangleGenerators_small : (tangleGenerators annularSmall).ncard = 2 := by
  have h : tangleGenerators annularSmall = Set.univ := by
    ext x
    change kDegree annularSmall x = 0 ↔ True
    revert x
    decide
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- The tangle on two strands that consists of a cup and a cap, whose closure is a circle crossed
twice by the path, has no generator. -/
theorem tangleGenerators_smallCrossed : tangleGenerators annularSmallCrossed = ∅ := by
  ext x
  change kDegree annularSmallCrossed x = 2 ↔ False
  revert x
  decide

/-- The homology of the tangle is read off the chains that the generators span. -/
theorem tangleSKh_eq (R : Type) [CommRing R] (A : AnnularPD) :
    tangleSKh R A.gamma.length A = ((Submodule.span R (Pi.basisFun R (EnhancedState A.toPD) ''
      tangleGenerators A)).submoduleOf (LinearMap.ker (annularDifferential R A))).map
        (SKh.class R A) :=
  rfl

end Published2.SuturedKhovanov.TangleGeneratorsSanity
