import Canon.Topology.ThreeManifold.TuraevViro.StateSum
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Pivotal.Sanity
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.CWComplex.TorusSquare
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.PointedSkelLeftRigid
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-!
# Tests for `Canon.Topology.ThreeManifold.TuraevViro.StateSum`

## Equivalent labelings

`Labeling.setoid S C` relates two labelings of the 1-cells of `S` by objects of `C` when their
labels are isomorphic edge by edge. The tests spell this out on chart-oriented and on oriented
edges, check that equivalence is coarser than equality and preserves simplicity, and separate
labelings of the one-edge decomposition of the circle.

## Simple labelings

`Labeling.IsSimple` asks every edge to carry a simple object. The tests read it on oriented
edges, draw the first properties of simple objects for the labels, and decide it for labelings of
the one-edge circle by rational vector spaces: the line is simple, the zero space and the plane
are not; a decomposition without edges has only simple labelings; on the circle with two edges
one zero label is enough to fail.

## The state space of a face

`TuraevViro.faceStateSpace l w` is the space `Hom(𝟙, l(e₁) ⊗ ⋯ ⊗ l(eₙ))` for the boundary word
`w = e₁ ⋯ eₙ` of an oriented 2-cell, an edge run against its chart carrying the dual label. The
tests compute it for short words, show that reading the word from another starting edge gives
an isomorphic space, and evaluate it on the square of the torus (boundary word `b a⁻¹ b⁻¹ a`)
labelled by the lines graded by a group: the space is a line when the degrees of the two
labels commute and zero otherwise; it is a line for the degrees `1`, `2` of `ℤ/3` and zero for
two transpositions of three letters. The last two tests say the same of the bare type: it has
two different elements when the degrees commute, and one element otherwise.

## Boundary words

`IsBoundaryWord S c ε w` says that the loop around the boundary of the 2-cell `c`, run in the
direction `ε`, reads the word `w` of oriented edges. The tests take the square of the torus, run
counterclockwise: `b a⁻¹ b⁻¹ a` is a boundary word, every boundary word has four letters, one
for each side, and neither the empty word nor `b b a⁻¹ b⁻¹ a` is one.

## The words of the square and its state space

The last two tests read the same facts on `TuraevViro.faceStateSpace`: the square of the torus
has a state space for the word `b a⁻¹ b⁻¹ a`, a line for the degrees `1`, `2` of `ℤ/3`; and with
both edges labelled by the line of degree `1` of `ℤ/2` the state space is a line for every
boundary word of the square, a word with a side read twice giving zero.
-/

namespace Topology.CellDecomposition.LabelingSetoidSanity

open CategoryTheory MonoidalCategory Set

universe v u₁ u

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C]

/-- Two labelings are equivalent exactly when their labels are isomorphic on every edge. -/
theorem setoid_r_iff (l₁ l₂ : S.Labeling C) :
    (Labeling.setoid S C).r l₁ l₂ ↔ ∀ e, Nonempty (l₁ e ≅ l₂ e) :=
  Iff.rfl

/-- As printed, on oriented edges: equivalent labelings have isomorphic labels on every oriented
edge, for both orientations of every 1-cell, and conversely. -/
theorem setoid_r_iff_label [MonoidalCategory C] [LeftRigidCategory C] (l₁ l₂ : S.Labeling C) :
    (Labeling.setoid S C).r l₁ l₂ ↔
      ∀ x : @CWComplex.cell M _ univ S 1 × Bool, Nonempty (l₁.label x ≅ l₂.label x) := by
  constructor
  · rintro h ⟨e, b⟩
    obtain ⟨f⟩ := h e
    cases b
    · have g : (ᘁ(l₁ e) : C) ≅ (ᘁ(l₂ e) : C) :=
        ⟨leftAdjointMate f.inv, leftAdjointMate f.hom,
          by rw [← comp_leftAdjointMate, f.hom_inv_id, leftAdjointMate_id],
          by rw [← comp_leftAdjointMate, f.inv_hom_id, leftAdjointMate_id]⟩
      exact ⟨g⟩
    · exact ⟨f⟩
  · intro h e
    exact h (e, true)

/-- A family of isomorphisms of labels is an equivalence of labelings. -/
theorem setoid_r_of_iso (l₁ l₂ : S.Labeling C) (f : ∀ e, l₁ e ≅ l₂ e) :
    (Labeling.setoid S C).r l₁ l₂ :=
  fun e => ⟨f e⟩

/-- Equivalence is coarser than equality: tensoring every label with the unit gives an
equivalent labeling. -/
theorem setoid_r_tensorUnit [MonoidalCategory C] (l : S.Labeling C) :
    (Labeling.setoid S C).r (fun e => 𝟙_ C ⊗ l e) l :=
  fun e => ⟨λ_ (l e)⟩

/-- Equivalent labelings are simple together. -/
theorem isSimple_iff_of_setoid_r [Preadditive C] {l₁ l₂ : S.Labeling C}
    (h : (Labeling.setoid S C).r l₁ l₂) : l₁.IsSimple ↔ l₂.IsSimple := by
  constructor
  · intro h₁ e
    obtain ⟨f⟩ := h e
    have := h₁ e
    exact Simple.of_iso f.symm
  · intro h₂ e
    obtain ⟨f⟩ := h e
    have := h₂ e
    exact Simple.of_iso f

/-- Labelings with non-isomorphic labels on some edge are not equivalent. -/
theorem not_setoid_r_of_not_iso (l₁ l₂ : S.Labeling C) (e : @CWComplex.cell M _ univ S 1)
    (h : IsEmpty (l₁ e ≅ l₂ e)) : ¬ (Labeling.setoid S C).r l₁ l₂ :=
  fun h' => (h' e).elim fun f => h.false f

/-- On the circle with its one-edge decomposition, labelled by the discrete monoidal category
of the monoid `ℕ` under multiplication, the constant labelings `1` and `2` are not equivalent. -/
theorem not_setoid_r_circle :
    ¬ (Labeling.setoid UnitAddCircle.cwComplex (Discrete ℕ)).r
      (fun _ => Discrete.mk 1) (fun _ => Discrete.mk 2) := by
  intro h
  obtain ⟨f⟩ := h ()
  exact absurd (Discrete.eq_of_hom f.hom) (by decide)

/-- Isomorphic labels that are not equal: on the circle, labelled by the category on `Bool`
with exactly one morphism between any two objects, the two constant labelings are equivalent. -/
theorem setoid_r_circle_codiscrete :
    (Labeling.setoid UnitAddCircle.cwComplex (Codiscrete Bool)).r
      (fun _ => Codiscrete.mk true) (fun _ => Codiscrete.mk false) :=
  fun _ => ⟨Codiscrete.iso _ _⟩

/-- Maps in both directions are not enough: on the circle, labelled by types, the labelings
`Bool` and `Unit` are not equivalent. -/
theorem not_setoid_r_circle_type :
    ¬ (Labeling.setoid UnitAddCircle.cwComplex Type).r (fun _ => Bool) (fun _ => Unit) := by
  intro h
  obtain ⟨f⟩ := h ()
  have h1 : f.inv (f.hom true) = true := by simp
  have h2 : f.inv (f.hom false) = false := by simp
  have h3 : f.hom true = f.hom false := rfl
  rw [h3, h2] at h1
  exact Bool.noConfusion h1

/-- On the circle with its one-edge decomposition a labeling is equivalent to the constant
labeling at the label of the edge. -/
theorem setoid_r_circle_const (l : Labeling UnitAddCircle.cwComplex C) :
    (Labeling.setoid UnitAddCircle.cwComplex C).r l (fun _ => l ()) :=
  fun _ => ⟨Iso.refl _⟩

/-- On the circle with its one-edge decomposition, labelings up to equivalence are the objects
of `C` up to isomorphism: here the three objects of the discrete category on `ZMod 3`. -/
theorem card_quotient_circle :
    Nat.card (Quotient (Labeling.setoid UnitAddCircle.cwComplex (Discrete (ZMod 3)))) = 3 := by
  have e : Quotient (Labeling.setoid UnitAddCircle.cwComplex (Discrete (ZMod 3))) ≃ ZMod 3 :=
    { toFun := Quotient.lift (fun l => (l ()).as) fun l₁ l₂ h => by
        obtain ⟨f⟩ := h ()
        exact Discrete.eq_of_hom f.hom
      invFun := fun a => Quotient.mk _ fun _ => Discrete.mk a
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h l => exact Quotient.sound fun _ => ⟨Iso.refl _⟩
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

end Topology.CellDecomposition.LabelingSetoidSanity

namespace Topology.CellDecomposition.LabelingIsSimpleSanity

open CategoryTheory MonoidalCategory Limits Set

universe v u₁ u

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [Preadditive C]

/-- A labeling is simple exactly when the label of every edge is a simple object. -/
theorem isSimple_iff (l : S.Labeling C) : l.IsSimple ↔ ∀ e, Simple (l e) :=
  Iff.rfl

/-- As printed, on oriented edges: where the left dual of a simple object is simple, a labeling
is simple exactly when the label of every oriented edge, of either orientation, is simple. -/
theorem isSimple_iff_forall_simple_label [MonoidalCategory C] [LeftRigidCategory C]
    (hdual : ∀ X : C, Simple X → Simple (ᘁX : C)) (l : S.Labeling C) :
    l.IsSimple ↔ ∀ x : @CWComplex.cell M _ univ S 1 × Bool, Simple (l.label x) := by
  constructor
  · rintro h ⟨e, b⟩
    cases b
    · exact hdual (l e) (h e)
    · exact h e
  · intro h e
    exact h (e, true)

/-- No label of a simple labeling is a zero object. -/
theorem not_isZero_of_isSimple {l : S.Labeling C} (h : l.IsSimple)
    (e : @CWComplex.cell M _ univ S 1) : ¬IsZero (l e) :=
  have := h e
  Simple.not_isZero (l e)

/-- Every nonzero monomorphism into a label of a simple labeling is an isomorphism. -/
theorem isIso_of_isSimple {l : S.Labeling C} (h : l.IsSimple) (e : @CWComplex.cell M _ univ S 1)
    {Y : C} (f : Y ⟶ l e) [Mono f] (hf : f ≠ 0) : IsIso f :=
  have := h e
  isIso_of_mono_of_nonzero hf

/-- Simplicity is a condition on each edge separately: a decomposition without edges has only
simple labelings. -/
theorem isSimple_of_isEmpty [IsEmpty (@CWComplex.cell M _ univ S 1)] (l : S.Labeling C) :
    l.IsSimple :=
  fun e => isEmptyElim e

/-- On the two-point discrete space, whose cell decomposition has no edge, every labeling by
rational vector spaces is simple. -/
theorem isSimple_discrete_bool
    (l : Labeling (CWComplex.ofDiscreteTopology : CellDecomposition Bool) (ModuleCat.{0} ℚ)) :
    l.IsSimple :=
  fun e => PEmpty.elim e

/-- On the circle with its one-edge decomposition a labeling is simple exactly when the label of
the edge is simple. -/
theorem isSimple_circle_iff (l : Labeling UnitAddCircle.cwComplex C) :
    l.IsSimple ↔ Simple (l ()) :=
  ⟨fun h => h (), fun h _ => h⟩

/-- The labeling of the circle by the one-dimensional rational vector space is simple. -/
theorem isSimple_circle_rat :
    Labeling.IsSimple (S := UnitAddCircle.cwComplex) (C := ModuleCat.{0} ℚ)
      (fun _ => ModuleCat.of ℚ ℚ) :=
  fun _ => simple_of_isSimpleModule

/-- The labeling of the circle by the zero vector space is not simple. -/
theorem not_isSimple_circle_zero :
    ¬Labeling.IsSimple (S := UnitAddCircle.cwComplex) (C := ModuleCat.{0} ℚ)
      (fun _ => ModuleCat.of ℚ PUnit) := by
  intro h
  have := h ()
  exact Simple.not_isZero (ModuleCat.of ℚ PUnit) (ModuleCat.isZero_of_subsingleton _)

/-- The labeling of the circle by the plane `ℚ × ℚ`, a nonzero vector space with the proper
nonzero subspace `ℚ × 0`, is not simple. -/
theorem not_isSimple_circle_prod :
    ¬Labeling.IsSimple (S := UnitAddCircle.cwComplex) (C := ModuleCat.{0} ℚ)
      (fun _ => ModuleCat.of ℚ (ℚ × ℚ)) := by
  intro h
  have h₁ : IsSimpleModule ℚ (ℚ × ℚ) := (simple_iff_isSimpleModule).1 (h ())
  rcases eq_bot_or_eq_top (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) with h₂ | h₂
  · have : ((1, 0) : ℚ × ℚ) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by simp
    rw [h₂, Submodule.mem_bot] at this
    exact one_ne_zero (congrArg Prod.fst this)
  · have : ((0, 1) : ℚ × ℚ) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := h₂ ▸ Submodule.mem_top
    simp at this

/-- On the circle with two edges the labeling by the line `ℚ` on both edges is simple. -/
theorem isSimple_subdivided_rat :
    Labeling.IsSimple (S := UnitAddCircle.subdividedCWComplex) (C := ModuleCat.{0} ℚ)
      (fun _ => ModuleCat.of ℚ ℚ) :=
  fun _ => simple_of_isSimpleModule

/-- Simplicity is asked of every edge: on the circle with two edges, a labeling with the line
`ℚ` on one edge and the zero vector space on the other is not simple, whichever edge carries the
line. -/
theorem not_isSimple_subdivided_mixed (b : Bool) :
    ¬Labeling.IsSimple (S := UnitAddCircle.subdividedCWComplex) (C := ModuleCat.{0} ℚ)
      (fun e : Bool => bif e == b then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit) := by
  intro h
  have h₁ : Simple (bif (!b) == b then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit) := h (!b)
  have h₂ : ((!b) == b) = false := by cases b <;> rfl
  rw [h₂] at h₁
  have h₃ : Simple (ModuleCat.of ℚ PUnit.{1}) := h₁
  exact Simple.not_isZero (ModuleCat.of ℚ PUnit.{1}) (ModuleCat.isZero_of_subsingleton _)

end Topology.CellDecomposition.LabelingIsSimpleSanity

namespace TuraevViro.FaceStateSpaceSanity

open CategoryTheory MonoidalCategory Topology CellDecomposition Set

universe w v u₁ u

section Values

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  (l : S.Labeling C) {c : @CWComplex.cell M _ univ S 2} {ε : ℤˣ}

/-- A 2-cell whose boundary is a single vertex has the empty boundary word, and its state space
is the space of endomorphisms of the unit. -/
theorem faceStateSpace_nil (hw : S.IsBoundaryWord c ε []) :
    faceStateSpace l ⟨[], hw⟩ = (𝟙_ C ⟶ 𝟙_ C) :=
  rfl

/-- One edge, run along its chart: `H(c, l) = Hom(𝟙, l(e))`. -/
theorem faceStateSpace_singleton_true (e : @CWComplex.cell M _ univ S 1)
    (hw : S.IsBoundaryWord c ε [(e, true)]) :
    faceStateSpace l ⟨[(e, true)], hw⟩ = (𝟙_ C ⟶ l e) :=
  rfl

/-- One edge, run against its chart: the oppositely oriented edge carries the dual label,
`H(c, l) = Hom(𝟙, l(e)*)`. -/
theorem faceStateSpace_singleton_false (e : @CWComplex.cell M _ univ S 1)
    (hw : S.IsBoundaryWord c ε [(e, false)]) :
    faceStateSpace l ⟨[(e, false)], hw⟩ = (𝟙_ C ⟶ (ᘁ(l e) : C)) :=
  rfl

/-- Three edges `e₁ ē₂ e₃`: `H(c, l) = Hom(𝟙, l(e₁) ⊗ l(e₂)* ⊗ l(e₃))`, the labels in the order
of the word. -/
theorem faceStateSpace_triple (e₁ e₂ e₃ : @CWComplex.cell M _ univ S 1)
    (hw : S.IsBoundaryWord c ε [(e₁, true), (e₂, false), (e₃, true)]) :
    faceStateSpace l ⟨[(e₁, true), (e₂, false), (e₃, true)], hw⟩ =
      (𝟙_ C ⟶ l e₁ ⊗ (ᘁ(l e₂) : C) ⊗ l e₃) :=
  rfl

/-- The state space is the multiplicity space of the labels of the oriented edges of the word,
whatever the 2-cell and its orientation are: it depends on them through the word alone. -/
theorem faceStateSpace_eq_of_val_eq {c' : @CWComplex.cell M _ univ S 2} {ε' : ℤˣ}
    (w : {w // S.IsBoundaryWord c ε w}) (w' : {w // S.IsBoundaryWord c' ε' w})
    (h : w.1 = w'.1) : faceStateSpace l w = faceStateSpace l w' := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨w', hw'⟩ := w'
  obtain rfl : w = w' := h
  rfl

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **Another starting edge.** If the word of a 2-cell is read from the last edge instead of the
first, the state space is the same up to a linear isomorphism, in a category in which every
object is isomorphic to its double dual. -/
theorem nonempty_linearEquiv_of_rotate (p : ∀ X : C, X ≅ (ᘁ(ᘁX : C) : C))
    (x : @CWComplex.cell M _ univ S 1 × Bool) (w : List (@CWComplex.cell M _ univ S 1 × Bool))
    (hw : S.IsBoundaryWord c ε (w ++ [x])) (hw' : S.IsBoundaryWord c ε (x :: w)) :
    Nonempty (faceStateSpace l ⟨w ++ [x], hw⟩ ≃ₗ[k] faceStateSpace l ⟨x :: w, hw'⟩) := by
  have cast : ∀ {L L' : List C}, L = L' →
      Nonempty (MultiplicitySpace L ≃ₗ[k] MultiplicitySpace L') := by
    rintro L _ rfl
    exact ⟨LinearEquiv.refl k _⟩
  obtain ⟨e⟩ := cast (List.map_append (f := l.label) (l₁ := w) (l₂ := [x]))
  exact ⟨e.trans (LinearEquiv.ofBijective (rotateMultiplicity k (w.map l.label) (l.label x)
    (p _)) (MultiplicityPivotalPlumbing.multiplicityRotation_bijective k _ _ _))⟩

end Values

section Torus

open TorusSquare TensorCat

attribute [local instance] PointedSkel.leftRigidCategory

variable {G : Type} [Group G]

/-- The holonomy `h g⁻¹ h⁻¹ g` of the word `b a⁻¹ b⁻¹ a` is trivial exactly when `g` and `h`
commute. -/
theorem torusWord_holonomy_eq_one_iff (g h : G) : h * (g⁻¹ * (h⁻¹ * g)) = 1 ↔ Commute g h := by
  constructor
  · intro e
    have key : g * h = g * (h * (g⁻¹ * (h⁻¹ * g))) * g⁻¹ * (h * g) := by group
    rw [e, mul_one, mul_inv_cancel, one_mul] at key
    exact key
  · intro e
    have key : h * (g⁻¹ * (h⁻¹ * g)) = g⁻¹ * (g * h * (h * g)⁻¹) * g := by group
    rw [key, e.eq, mul_inv_cancel, mul_one, inv_mul_cancel]

/-- **The square of the torus, labelled by graded lines.** The square has the boundary word
`b a⁻¹ b⁻¹ a`. For the edges `a`, `b` labelled by the lines of degrees `g`, `h` of a group, its
state space is `Hom(𝟙, l(b) ⊗ l(a)* ⊗ l(b)* ⊗ l(a))`, the morphisms from the unit to the line
of degree `h g⁻¹ h⁻¹ g`, the holonomy around the square: a line when `g` and `h` commute. -/
theorem finrank_faceStateSpace_torus_of_commute (l : Labeling cwT (PointedSkel ℚ G))
    (c : @CWComplex.cell Tor _ univ cwT 2) (h : Commute (l true).as (l false).as) :
    Module.finrank ℚ (faceStateSpace l ⟨torusWord, torus_boundaryWord c⟩) = 1 :=
  PointedSkel.finrank_hom_of_eq ((torusWord_holonomy_eq_one_iff _ _).2 h).symm

/-- The state space of the square of the torus is zero when the degrees of the two labels do
not commute: the holonomy around the square is not trivial. -/
theorem finrank_faceStateSpace_torus_of_not_commute (l : Labeling cwT (PointedSkel ℚ G))
    (c : @CWComplex.cell Tor _ univ cwT 2) (h : ¬ Commute (l true).as (l false).as) :
    Module.finrank ℚ (faceStateSpace l ⟨torusWord, torus_boundaryWord c⟩) = 0 :=
  PointedSkel.finrank_hom_of_ne fun e => h ((torusWord_holonomy_eq_one_iff _ _).1 e.symm)

/-- **Example**: the torus with the edges `a`, `b` labelled by the lines of degrees `1` and `2`
of `ℤ/3`. The state space of the square is a line. -/
theorem finrank_faceStateSpace_torus_zmod (c : @CWComplex.cell Tor _ univ cwT 2) :
    Module.finrank ℚ (faceStateSpace (S := cwT)
      (fun e : Bool => (⟨Multiplicative.ofAdd (if e then 1 else 2)⟩ :
        PointedSkel ℚ (Multiplicative (ZMod 3)))) ⟨torusWord, torus_boundaryWord c⟩) = 1 :=
  finrank_faceStateSpace_torus_of_commute _ c (Commute.all _ _)

/-- **A labeling without states**: the edges of the torus labelled by the lines of two
transpositions of three letters, which do not commute. The state space of the square is zero. -/
theorem finrank_faceStateSpace_torus_swap (c : @CWComplex.cell Tor _ univ cwT 2) :
    Module.finrank ℚ (faceStateSpace (S := cwT)
      (fun e : Bool => (⟨if e then Equiv.swap 0 1 else Equiv.swap 1 2⟩ :
        PointedSkel ℚ (Equiv.Perm (Fin 3)))) ⟨torusWord, torus_boundaryWord c⟩) = 0 :=
  finrank_faceStateSpace_torus_of_not_commute _ c fun hc =>
    absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hc.eq) (by decide)

end Torus

section TorusStates

open TorusSquare TensorCat

attribute [local instance] PointedSkel.leftRigidCategory

/-- **The square of the torus has a state** when the degrees of the two labels commute: its
state space, taken as a bare type, has two different elements. -/
theorem exists_ne_faceStateSpace_torus_of_commute (G : Type) [Group G]
    (l : Labeling cwT (PointedSkel ℚ G)) (c : @CWComplex.cell Tor _ univ cwT 2)
    (h : Commute (l true).as (l false).as) :
    ∃ x y : faceStateSpace l ⟨torusWord, torus_boundaryWord c⟩, x ≠ y := by
  have h1 := finrank_faceStateSpace_torus_of_commute l c h
  have h2 : Nontrivial (faceStateSpace l ⟨torusWord, torus_boundaryWord c⟩) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [h1]; exact one_pos)
  exact exists_pair_ne _

/-- The square of the torus has no state but zero when the degrees of the two labels do not
commute: any two elements of its state space are equal. -/
theorem eq_of_faceStateSpace_torus_of_not_commute (G : Type) [Group G]
    (l : Labeling cwT (PointedSkel ℚ G)) (c : @CWComplex.cell Tor _ univ cwT 2)
    (h : ¬ Commute (l true).as (l false).as)
    (x y : faceStateSpace l ⟨torusWord, torus_boundaryWord c⟩) : x = y := by
  have hne : (𝟙_ (PointedSkel ℚ G)).as ≠
      (tensorList (torusWord.map (Labeling.label (S := cwT) l))).as :=
    fun e => h ((torusWord_holonomy_eq_one_iff _ _).1 e.symm)
  exact PointedSkel.hom_ext (by rw [PointedSkel.val_eq_zero x hne, PointedSkel.val_eq_zero y hne])

end TorusStates

end TuraevViro.FaceStateSpaceSanity

namespace Topology.CellDecomposition.BoundaryWordSanity

open Set Real TorusSquare

/-- **The square of the torus**, run counterclockwise, has the boundary word `b a⁻¹ b⁻¹ a`, read
from the corner at angle `-π/4`: one-point gaps at the four corners, the four sides as arcs. -/
theorem isBoundaryWord_torusWord (c : @CWComplex.cell Tor _ univ cwT 2) :
    IsBoundaryWord cwT c 1 torusWord :=
  torus_boundaryWord c

/-- **Every edge of the boundary is read once.** A boundary word of the square of the torus has
four letters: the loop is cut at the corners of the square, where it meets the vertex, its gaps
are single corners and its arcs are the four sides. Words running a side twice, such as
`b b a⁻¹ b⁻¹ a`, or leaving one out, are excluded. -/
theorem length_eq_four_of_isBoundaryWord_torus (c : @CWComplex.cell Tor _ univ cwT 2)
    (w : List (@CWComplex.cell Tor _ univ cwT 1 × Bool)) (h : IsBoundaryWord cwT c 1 w) :
    w.length = 4 := by
  rcases h with ⟨-, v, hv⟩ | ⟨θ, θ', hlast, h⟩
  · exfalso
    obtain ⟨m, hm⟩ := (c2_squareLoop_eq_vertex_iff 0).1 (hv 0)
    have h1 : (2 * m + 1 : ℝ) = 0 := by nlinarith [pi_pos]
    have h2 : 2 * m + 1 = 0 := by exact_mod_cast h1
    omega
  · have h4 := torus_word_length c w 4 ⟨θ, θ', by rw [hlast]; push_cast; ring, h⟩
    exact_mod_cast h4

/-- The boundary of the square of the torus is not a single vertex: the empty word is not a
boundary word. -/
theorem not_isBoundaryWord_torus_nil (c : @CWComplex.cell Tor _ univ cwT 2) :
    ¬ IsBoundaryWord cwT c 1 [] :=
  fun h => by simpa using length_eq_four_of_isBoundaryWord_torus c [] h

/-- The word `b b a⁻¹ b⁻¹ a`, which reads the first side twice, is not a boundary word of the
square of the torus. -/
theorem not_isBoundaryWord_torus_cons (c : @CWComplex.cell Tor _ univ cwT 2) :
    ¬ IsBoundaryWord cwT c 1 ((false, true) :: torusWord) :=
  fun h => by simpa [torusWord] using length_eq_four_of_isBoundaryWord_torus c _ h

end Topology.CellDecomposition.BoundaryWordSanity

namespace TuraevViro.FaceStateSpaceSanity

open CategoryTheory MonoidalCategory Topology CellDecomposition Set
open TorusSquare TensorCat

attribute [local instance] PointedSkel.leftRigidCategory

/-- **The word of the square is part of the state space.** The square of the torus has the
boundary word `b a⁻¹ b⁻¹ a`, and with it the state space for the lines of degrees `1` and `2` of
`ℤ/3` is a line. -/
theorem exists_finrank_faceStateSpace_torus_zmod (c : @CWComplex.cell Tor _ univ cwT 2) :
    ∃ w : {w // IsBoundaryWord cwT c 1 w}, w.1 = torusWord ∧
      Module.finrank ℚ (faceStateSpace (S := cwT)
        (fun e : Bool => (⟨Multiplicative.ofAdd (if e then 1 else 2)⟩ :
          PointedSkel ℚ (Multiplicative (ZMod 3)))) w) = 1 :=
  ⟨⟨torusWord, torus_boundaryWord c⟩, rfl, finrank_faceStateSpace_torus_zmod c⟩

/-- **Every side is read once.** Label both edges of the torus by the line of degree `1` of
`ℤ/2`, which is its own dual. Whatever boundary word of the square is taken, the state space is
a line: the word has four letters, and four such lines multiply to the unit. A word reading a
side twice, such as `b b a⁻¹ b⁻¹ a`, would give the zero space. -/
theorem finrank_faceStateSpace_torus_sign (c : @CWComplex.cell Tor _ univ cwT 2)
    (w : {w // IsBoundaryWord cwT c 1 w}) :
    Module.finrank ℚ (faceStateSpace (S := cwT)
      (fun _ : Bool => (⟨Multiplicative.ofAdd 1⟩ :
        PointedSkel ℚ (Multiplicative (ZMod 2)))) w) = 1 := by
  obtain ⟨w, hw⟩ := w
  have h4 := BoundaryWordSanity.length_eq_four_of_isBoundaryWord_torus c w hw
  match w, h4 with
  | [(_, b₁), (_, b₂), (_, b₃), (_, b₄)], _ =>
    refine PointedSkel.finrank_hom_of_eq ?_
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      exact (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 *
        (Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)) by decide)

end TuraevViro.FaceStateSpaceSanity

namespace Topology.CellDecomposition

open CategoryTheory MonoidalCategory Set

universe v u₁ u

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The isomorphism of the reversal law `l(ē) ≅ l(e)*` for the oriented edge `(e, b)`, given
the pivotal isomorphisms `p : X ≅ X**`: the identity from the chart orientation, where the
reversed edge carries the dual by definition, and `p` at the label of the edge from the
opposite orientation, where the dual of the label is the double dual `(l e)**`. -/
def Labeling.labelReverseIso (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (e : @CWComplex.cell M _ univ S 1) : (b : Bool) → (l.label (e, !b) ≅ ᘁ(l.label (e, b)))
  | true => Iso.refl _
  | false => p (l e)

/-- The evaluation on the label of an oriented edge `x` and the label of the reversed edge,
in this order: `X ⊗ X* ⟶ 𝟙` for `X = l e` from the chart orientation, as `ev_X` in (1.10). -/
def Labeling.labelEv (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (x : @CWComplex.cell M _ univ S 1 × Bool) : l.label x ⊗ l.label (x.1, !x.2) ⟶ 𝟙_ C :=
  SphericalGraph.legCap p (l x.1) x.2

/-- The evaluation on the labels is the cap that closes a leg of a coloured graph against its
reverse, with the same handedness. -/
theorem Labeling.labelEv_eq_legCap (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (x : @CWComplex.cell M _ univ S 1 × Bool) :
    l.labelEv p x = SphericalGraph.legCap p (l x.1) x.2 :=
  rfl

/-- From the chart orientation the evaluation on the labels is the evaluation of the exact
pairing of `l e` with its left dual, of type `l e ⊗ (l e)* ⟶ 𝟙`; the pivotal isomorphisms are
not used. -/
theorem Labeling.labelEv_chart (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (e : @CWComplex.cell M _ univ S 1) : l.labelEv p (e, true) = ε_ (ᘁ(l e)) (l e) :=
  rfl

/-- From the opposite orientation the evaluation on the labels, of type `(l e)* ⊗ l e ⟶ 𝟙`,
is the evaluation of the exact pairing of the dual with the double dual, after the pivotal
isomorphism `l e ≅ (l e)**` on the second factor. -/
theorem Labeling.labelEv_opposite (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (e : @CWComplex.cell M _ univ S 1) :
    l.labelEv p (e, false) =
      (ᘁ(l e) : C) ◁ (p (l e)).hom ≫ ε_ (ᘁ(ᘁ(l e) : C) : C) (ᘁ(l e) : C) :=
  rfl

end Topology.CellDecomposition

namespace Topology.CellDecomposition.LabelingSanity

open CategoryTheory MonoidalCategory Set TorusSquare

universe v u₁ u

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The one-edge decomposition of the circle has as many labelings as `C` has objects, a labeling
being the label of the edge: three for the discrete category on `ZMod 3`. -/
theorem card_labeling_circle :
    Nat.card (Labeling UnitAddCircle.cwComplex (Discrete (ZMod 3))) = 3 := by
  have e : Labeling UnitAddCircle.cwComplex (Discrete (ZMod 3)) ≃ ZMod 3 :=
    { toFun := fun l => (l ()).as
      invFun := fun a _ => Discrete.mk a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- The square decomposition of the torus has one vertex, two edges and one face, and `3 ^ 2`
labelings by the discrete category on `ZMod 3`: one label for each of the two edges, none for
the vertex or the face. -/
theorem card_labeling_torus : Nat.card (Labeling cwT (Discrete (ZMod 3))) = 9 := by
  have e : Labeling cwT (Discrete (ZMod 3)) ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun l => ((l true).as, (l false).as)
      invFun := fun a (b : Bool) => Discrete.mk (cond b a.1 a.2)
      left_inv := fun l => funext fun (b : Bool) => by cases b <;> rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

/-- An edge with the orientation of its chart carries the object that the labeling gives it: the
dual sits on the opposite orientation, not on this one. -/
theorem label_chart (l : S.Labeling C) (e : @CWComplex.cell M _ univ S 1) :
    l.label (e, true) = l e :=
  rfl

/-- From the chart orientation the reversal law `l(ē) = l(e)*` is an equality: the edge with
the opposite orientation carries the left dual of the label of the edge. -/
theorem label_reverse (l : S.Labeling C) (e : @CWComplex.cell M _ univ S 1) :
    l.label (e, false) = ᘁ(l.label (e, true)) :=
  rfl

/-- The reversal law `l(ē) ≅ l(e)*` for both orientations of an edge, in a category with a
pivotal structure `X ≅ X**`: the label of an oriented edge with its orientation reversed is
isomorphic to the left dual of its label. -/
theorem nonempty_label_reverse_iso (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (l : S.Labeling C)
    (e : @CWComplex.cell M _ univ S 1) (b : Bool) :
    Nonempty (l.label (e, !b) ≅ ᘁ(l.label (e, b))) :=
  ⟨l.labelReverseIso p e b⟩

/-- A labeling is the same thing as a function `L` on the oriented edges with `L(ē) = L(e)*`
from the chart orientation, as the labelings of the source are: `l ↦ l.label` is a bijection
onto these functions. -/
theorem bijective_label :
    Function.Bijective fun l : S.Labeling C =>
      (⟨l.label, fun _ => rfl⟩ : {L : @CWComplex.cell M _ univ S 1 × Bool → C //
        ∀ e, L (e, false) = ᘁ(L (e, true))}) := by
  refine ⟨fun l₁ l₂ h => funext fun e => ?_, fun L => ⟨fun e => L.1 (e, true), ?_⟩⟩
  · exact congrFun (congrArg Subtype.val h) (e, true)
  · refine Subtype.ext (funext fun x => ?_)
    obtain ⟨e, b⟩ := x
    cases b
    · exact (L.2 e).symm
    · rfl

end Topology.CellDecomposition.LabelingSanity
