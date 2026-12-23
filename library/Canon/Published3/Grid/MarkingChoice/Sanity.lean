/-
Tests for the choices of one `O` on every component of the link of a grid diagram.
-/
import Canon.Published3.Grid.MarkingChoice
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.GridCurve
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `MarkingChoice`

The number of choices, the diagrams of the trefoil and of the Hopf link, and the numbering of the
source, which puts the chosen `O`s first.
-/

namespace Published3.Grid

open Equiv
open scoped Manifold ContDiff

variable {n l : ℕ}

/-- A choice of one `O` on every component is a family of columns, one on each component. -/
def markingChoiceEquivPi (G : Grid.Diagram n) :
    MarkingChoice G ≃ ∀ c : G.Component, {i : Fin n // i ∈ G.columns c} where
  toFun m c := ⟨m.column c, G.mem_columns.2 (m.comp_column c)⟩
  invFun f := ⟨fun c => f c, fun c => G.mem_columns.1 (f c).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of choices is the product of the numbers of `O`s on the components. -/
theorem card_markingChoice (G : Grid.Diagram n) :
    Nat.card (MarkingChoice G) = ∏ c, G.numO c := by
  rw [Nat.card_congr (markingChoiceEquivPi G), Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun c _ => Fintype.card_coe _

/-- On the diagram of the trefoil with the `O`s on the diagonal and each `X` two rows higher, there
are five choices. -/
theorem card_markingChoice_trefoil :
    Nat.card (MarkingChoice (⟨1, finRotate 5 ^ 2, by decide⟩ : Grid.Diagram 5)) = 5 := by
  rw [card_markingChoice]
  decide

/-- On the diagram of the Hopf link with the `O`s on the diagonal and each `X` two rows higher,
there are four choices: a column among `0, 2` and one among `1, 3`. -/
theorem card_markingChoice_hopf :
    Nat.card (MarkingChoice (⟨1, finRotate 4 ^ 2, by decide⟩ : Grid.Diagram 4)) = 4 := by
  rw [card_markingChoice]
  decide

/-- The `O`s of the columns `0` and `2` of that diagram are not the two chosen ones: they lie on one
component. -/
theorem not_exists_markingChoice_hopf :
    ¬ ∃ m : MarkingChoice (⟨1, finRotate 4 ^ 2, by decide⟩ : Grid.Diagram 4),
      Set.range m.column = {0, 2} := by
  rintro ⟨m, hm⟩
  have h1 : m.column (Grid.Diagram.comp _ 1) ∈ ({0, 2} : Set (Fin 4)) := hm ▸ ⟨_, rfl⟩
  have h2 := m.comp_column (Grid.Diagram.comp _ 1)
  rcases h1 with h | h <;> rw [h] at h2 <;> revert h2 <;> decide

/-- The chosen `O`s lie on different components. -/
theorem MarkingChoice.column_injective {G : Grid.Diagram n} (m : MarkingChoice G) :
    Function.Injective m.column :=
  Function.LeftInverse.injective m.comp_column

/-- On every grid diagram there is a choice of one `O` on every component. -/
theorem nonempty_markingChoice (G : Grid.Diagram n) : Nonempty (MarkingChoice G) :=
  let ⟨f, hf⟩ := G.comp_surjective.hasRightInverse
  ⟨⟨f, hf⟩⟩

/-- If the components are numbered, the chosen `O`s correspond to the different components. -/
theorem bijective_comp_column {G : Grid.Diagram n} (p : MarkingChoice G × (Fin l ≃ G.Component)) :
    Function.Bijective (G.comp ∘ p.1.column ∘ p.2) := by
  have : G.comp ∘ p.1.column ∘ p.2 = p.2 := funext fun k => p.1.comp_column _
  rw [this]
  exact p.2.bijective

/-- The form of the source: to give `l` columns whose `O`s correspond to the different components
of the link is to choose one `O` on every component and to number the components. -/
noncomputable def markedEquivMarkingChoice (G : Grid.Diagram n) :
    {marked : Fin l → Fin n // Function.Bijective (G.comp ∘ marked)} ≃
      MarkingChoice G × (Fin l ≃ G.Component) where
  toFun marked := (⟨fun c => marked.1 ((Equiv.ofBijective _ marked.2).symm c), fun c =>
    (Equiv.ofBijective _ marked.2).apply_symm_apply c⟩, Equiv.ofBijective _ marked.2)
  invFun p := ⟨p.1.column ∘ p.2, bijective_comp_column p⟩
  left_inv marked := Subtype.ext (funext fun k => congrArg marked.1
    ((Equiv.ofBijective _ marked.2).symm_apply_apply k))
  right_inv p := by
    have h : Equiv.ofBijective _ (bijective_comp_column p) = p.2 :=
      Equiv.ext fun k => p.1.comp_column _
    refine Prod.ext (MarkingChoice.ext (funext fun c => congrArg p.1.column ?_)) h
    change p.2 ((Equiv.ofBijective _ (bijective_comp_column p)).symm c) = c
    rw [h, Equiv.apply_symm_apply]

/-- If the `O`s of the columns `marked` correspond to the different components of a link that is
presented by `G`, then they are the chosen ones of a choice of one `O` on every component. -/
theorem exists_markingChoice_of_presentsAt {G : Grid.Diagram n} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt marked K) :
    ∃ m : MarkingChoice G, ∀ k, m.column (G.comp (marked k)) = marked k :=
  ⟨(markedEquivMarkingChoice G ⟨marked, h.bijective⟩).1, fun k => congrArg marked
    ((Equiv.ofBijective _ h.bijective).symm_apply_apply k)⟩

end Published3.Grid
