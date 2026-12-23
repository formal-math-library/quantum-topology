import Canon.Jacobi.StrandSymmetrization
import Canon.Jacobi.Symmetrization.Sanity
import Canon.Published3.Jacobi.SymmetrizationEquiv

/-!
# Tests for the symmetrization isomorphism

The isomorphism `χ` of the spaces of diagrams is the symmetrization map of the library, and its
inverse `σ` sends a diagram on strands to the same diagram with free legs, up to diagrams in which
legs have been merged. Two struts between two colours go to the half sum of the two chords one after
the other and the two crossed chords, so that `χ` is not multiplicative. On series, `χ` and `σ` are
applied to every term; for one colour, closing the strand gives the symmetrization onto a circle.
-/

noncomputable section

namespace Published3.SymmetrizationEquivSanity

open Jacobi TangleSpace TangleDiagram SymmetrizationSanity

section general

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)

/-- Link. The isomorphism is the symmetrization map `Jacobi.symmetrization`. -/
theorem symmetrizationEquiv_apply (x : TangleSpace k κ) :
    symmetrizationEquiv k l κ κ' hl h hκ hno x = symmetrization k l κ κ' hl h hκ x :=
  rfl

/-- Value. A diagram goes to the average of the diagrams with the legs of every colour of the list
in all possible orders: the sum of these diagrams, divided by their number. -/
theorem symmetrizationEquiv_of (D : TangleDiagram S) :
    symmetrizationEquiv k l κ κ' hl h hκ hno (of k κ D) =
      (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map fun E => of k κ' E).sum :=
  symmetrization_of hl h hκ D

/-- Link. The isomorphism is the one of the lemma files, which gives the inverse by a formula. -/
theorem symmetrizationEquiv_eq :
    symmetrizationEquiv k l κ κ' hl h hκ hno = Jacobi.symmetrizationEquiv k l κ κ' hl h hκ hno :=
  LinearEquiv.ext fun _ => rfl

/-- Property. The inverse `σ` sends a diagram on strands to the same diagram with free legs, up to a
combination of diagrams in which two legs on one strand have been merged. -/
theorem symmetrizationEquiv_symm_of_sub_mem (D : TangleDiagram S) :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm (of k κ' D) - of k κ D ∈
      fusionSpan k κ l fun _ => True := by
  rw [symmetrizationEquiv_eq]
  exact symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan hl h hκ hno (P := fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) trivial

/-- Value. The inverse `σ` sends a diagram on strands with at most one leg on every strand of the
list to the same diagram with free legs. -/
theorem symmetrizationEquiv_symm_of_numLegs_le_one (D : TangleDiagram S)
    (h1 : ∀ s ∈ l, D.numLegs s ≤ 1) :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm (of k κ' D) = of k κ D :=
  (LinearEquiv.symm_apply_eq _).mpr (symmetrization_of_numLegs_le_one hl h hκ D h1).symm

/-- Property. For one colour the isomorphism is the map `χ_x` of the sources, the symmetrization map
onto an interval at that colour. -/
theorem symmetrizationEquiv_singleton (x : S) (hx : κ x = SiteKind.asterisk) (a : TangleSpace k κ) :
    symmetrizationEquiv k [x] κ (Function.update κ x SiteKind.interval) (List.nodup_singleton x)
        (fun _ ht => (List.mem_singleton.mp ht).symm ▸ ⟨hx, Function.update_self x _ κ⟩)
        (fun _ ht => Function.update_of_ne (fun e => ht (List.mem_singleton.mpr e)) _ κ) hno a =
      strandSymmetrization k κ x hx a :=
  LinearMap.congr_fun (symmetrization_singleton x κ _
    ⟨hx, Function.update_self x SiteKind.interval κ⟩ fun _ ht => Function.update_of_ne ht _ κ) a

/-- Value. On series the isomorphism is applied to every term. -/
theorem seriesSymmetrization_apply (v : GradedCompletion.space (degreePart k κ)) (d : ℕ) :
    (seriesSymmetrization k l κ κ' hl h hκ hno v : ℕ → TangleSpace k κ') d =
      symmetrization k l κ κ' hl h hκ ((v : ℕ → TangleSpace k κ) d) :=
  rfl

/-- Value. The series whose only term is a diagram with at most one leg of every colour of the list
goes to the series whose only term is the same diagram, these legs placed on the strands. -/
theorem seriesSymmetrization_of_numLegs_le_one (D : TangleDiagram S) (h1 : ∀ s ∈ l, D.numLegs s ≤ 1)
    (v : GradedCompletion.space (degreePart k κ))
    (hv : ∀ d, (v : ℕ → TangleSpace k κ) d = if d = D.degree then of k κ D else 0) (d : ℕ) :
    (seriesSymmetrization k l κ κ' hl h hκ hno v : ℕ → TangleSpace k κ') d =
      if d = D.degree then of k κ' D else 0 := by
  rw [seriesSymmetrization_apply, hv]
  split_ifs
  · exact symmetrization_of_numLegs_le_one hl h hκ D h1
  · exact map_zero _

/-- Value. On series the inverse isomorphism is applied to every term too. -/
theorem seriesSymmetrization_symm_apply (w : GradedCompletion.space (degreePart k κ')) (d : ℕ) :
    ((seriesSymmetrization k l κ κ' hl h hκ hno).symm w : ℕ → TangleSpace k κ) d =
      (symmetrizationEquiv k l κ κ' hl h hκ hno).symm ((w : ℕ → TangleSpace k κ') d) :=
  rfl

end general

section examples

/-- The symmetrization isomorphism for two colours and no other component, over the rational
numbers. -/
abbrev chiTwo : TangleSpace ℚ (fun _ : Fin 2 => SiteKind.asterisk) ≃ₗ[ℚ]
    TangleSpace ℚ (fun _ : Fin 2 => SiteKind.interval) :=
  symmetrizationEquiv ℚ (List.finRange 2) _ _ (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) fun _ => nofun

/-- Value. Two struts between two colours go to the half sum of the two chords one after the other
and the two crossed chords. -/
theorem chiTwo_twoChords : chiTwo (of ℚ _ twoChords) =
    (1 / 2 : ℚ) • of ℚ _ twoChords + (1 / 2 : ℚ) • of ℚ _ crossedChords :=
  symmetrization_twoChords

/-- Value. The inverse sends this half sum to the two struts. -/
theorem chiTwo_symm_halfSum :
    chiTwo.symm ((1 / 2 : ℚ) • of ℚ _ twoChords + (1 / 2 : ℚ) • of ℚ _ crossedChords) =
      of ℚ _ twoChords :=
  (LinearEquiv.symm_apply_eq _).mpr chiTwo_twoChords.symm

/-- Value. The images of two chords one after the other and of two crossed chords under the inverse
have the mean value two struts. -/
theorem chiTwo_symm_add : chiTwo.symm (of ℚ _ twoChords) + chiTwo.symm (of ℚ _ crossedChords) =
    (2 : ℚ) • of ℚ _ twoChords := by
  rw [← map_add, LinearEquiv.symm_apply_eq, map_smul, chiTwo_twoChords]
  module

/-- Value. The inverse does not send the two chords one after the other to the two struts: it is
not enough to free the legs. -/
theorem chiTwo_symm_twoChords_ne : chiTwo.symm (of ℚ _ twoChords) ≠ of ℚ _ twoChords := fun e =>
  symmetrization_twoChords_ne ((LinearEquiv.symm_apply_eq _).mp e).symm

end examples

section circle

open GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- Link. For one colour and no other component, closing the strand in every term of the image of a
series gives the symmetrization onto a circle, `Jacobi.completedSymmetrization`. -/
theorem closeIntervalAt_seriesSymmetrization
    (x : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk)) (d : ℕ) :
    closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
        (fun t ht => absurd (Subsingleton.elim t ()) ht)
        ((seriesSymmetrization k [()] (fun _ : Unit => SiteKind.asterisk)
          (fun _ => SiteKind.interval) (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
          (fun _ => nofun)
          ⟨fun d => component _ d x, fun d => component_mem d x⟩ :
            ℕ → TangleSpace k fun _ : Unit => SiteKind.interval) d) =
      component _ d (completedSymmetrization k x) := by
  rw [seriesSymmetrization_apply, completedSymmetrization, component_mapL]
  exact closeIntervalAt_symmetrization_singleton rfl rfl rfl
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht) _

end circle

end Published3.SymmetrizationEquivSanity

end
