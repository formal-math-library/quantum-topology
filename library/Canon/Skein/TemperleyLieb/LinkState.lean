import Canon.PlanarAlgebra.OneBox
import Canon.Lemmas.Planar.RenumberingStrings
import Canon.Skein.Planar.Examples
import Canon.Skein.Planar.Presentation
import Canon.Skein.TemperleyLieb.LinkState.LatticePath
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.List.Cycle
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Circles carrying elements of an algebra with a trace

For a finite-dimensional star algebra with a normalised faithful trace and a real parameter `δ`,
a picture all of whose boxes are `1`-boxes is a family of circles, and its value is the power of
`δ` counting the circles times the traces of the products read around them.

A `1`-box is left by its string at the first marked point (index `0`) and entered at the second
(index `1`), with the positive, unshaded, side on the left.  A circle is read in this direction:
the box after `i` is the one at whose second marked point the string from the first marked point
of `i` ends.

## Main definitions

* `NormalizedFaithfulTrace`: normalised faithful traces.
* `PlanarAlgebra.LabelledPlanarNetwork.partitionFunction`: the value of a network of `1`-boxes.
* `PlanarAlgebra.partitionFunctionLinear`: the same on the formal combinations of classes of
  labelled tangles without outer marked points.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

noncomputable section

open scoped ComplexOrder

universe u

/-- A normalised faithful trace on a finite-dimensional star algebra over the complex numbers: a
linear functional with value `1` at `1`, which does not see the order of two factors, is
nonnegative on every `a* a`, and vanishes there only for `a = 0`.

See more: jones-planar-algebras-i p.70
See more: jones-planar-algebras-i p.70
Convention: the algebra is any finite-dimensional star algebra; the source's case is that of a C*-algebra. -/
structure NormalizedFaithfulTrace (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] where
  /-- The functional. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  /-- The value at the unit is `1`. -/
  map_one' : toLinearMap 1 = 1
  /-- Two factors may be exchanged. -/
  map_mul_comm' : ∀ a b : A, toLinearMap (a * b) = toLinearMap (b * a)
  /-- The functional is positive. -/
  nonneg' : ∀ a : A, 0 ≤ toLinearMap (star a * a)
  /-- The functional is faithful. -/
  faithful' : ∀ a : A, toLinearMap (star a * a) = 0 → a = 0

namespace NormalizedFaithfulTrace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] (TR : NormalizedFaithfulTrace A)

/-- The trace of the product of a cyclic word, which does not depend on its first letter. -/
def cyclicTrace : Cycle A → ℂ :=
  Quotient.lift (s := List.IsRotated.setoid A) (fun l => TR.toLinearMap l.prod)
    fun l l' h => by
      obtain ⟨n, rfl⟩ : l ~r l' := h
      rw [List.rotate_eq_drop_append_take_mod, List.prod_append, TR.map_mul_comm',
        ← List.prod_append, List.take_append_drop]

/-- The trace of the cyclic word of a list is the trace of the product of the list. -/
@[simp]
theorem cyclicTrace_coe (l : List A) : TR.cyclicTrace (l : Cycle A) = TR.toLinearMap l.prod :=
  rfl

end NormalizedFaithfulTrace

namespace PlanarAlgebra

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A]

/-- The value of a family of circles, each given by the cyclic word of its labels: `δ` to the
number of circles times the product of their traces. -/
def networkPartitionFunction (TR : NormalizedFaithfulTrace A) (δ : ℝ)
    (circles : Multiset (Cycle A)) : ℂ :=
  (δ : ℂ) ^ Multiset.card circles * (circles.map TR.cyclicTrace).prod

/-- The element of `A` that is the label of a `1`-box; boxes of other sizes have no labels. -/
def oneBoxElem {A : Type u} : ∀ {k : ℕ}, PlanarAlgebraB.oneBoxLabels A k → A
  | 0, x => PEmpty.elim x
  | 1, a => a
  | _ + 2, x => PEmpty.elim x

/-- The cyclic words `a i, a (f i), a (f (f i)), …` along the cycles of `f`, one for each
cycle. -/
def orbitWords {α : Type*} {n : ℕ} (f : Fin n → Fin n) (a : Fin n → α) : Multiset (Cycle α) :=
  ((Finset.univ.image fun i : Fin n =>
    (((List.range (Function.minimalPeriod f i)).map fun m => f^[m] i : List (Fin n)) :
      Cycle (Fin n))).val).map (Cycle.map a)

/-- Renaming the points along an equivalence that carries `f` onto `f'` does not change the
cyclic words. -/
theorem orbitWords_eq_of_conj {α : Type*} {n n' : ℕ} (f : Fin n → Fin n) (f' : Fin n' → Fin n')
    (e : Fin n ≃ Fin n') (a : Fin n → α) (a' : Fin n' → α) (hf : ∀ i, e (f i) = f' (e i))
    (ha : ∀ i, a' (e i) = a i) : orbitWords f a = orbitWords f' a' := by
  have hs : Function.Semiconj e f f' := hf
  have hit : ∀ k i, e (f^[k] i) = f'^[k] (e i) := fun k i => hs.iterate_right k i
  have hper : ∀ i, Function.minimalPeriod f' (e i) = Function.minimalPeriod f i := by
    intro i
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
      ← hit, e.apply_eq_iff_eq]
  have hW : ∀ i, ((((List.range (Function.minimalPeriod f' (e i))).map
      fun m => f'^[m] (e i) : List (Fin n')) : Cycle (Fin n'))) =
      Cycle.map e (((List.range (Function.minimalPeriod f i)).map
        fun m => f^[m] i : List (Fin n)) : Cycle (Fin n)) := by
    intro i
    rw [hper, Cycle.map_coe, List.map_map]
    exact congrArg (fun l : List (Fin n') => (l : Cycle (Fin n')))
      (List.map_congr_left fun m _ => (hit m i).symm)
  have himg : (Finset.univ.image fun i' : Fin n' => ((((List.range
      (Function.minimalPeriod f' i')).map fun m => f'^[m] i' : List (Fin n'))) : Cycle (Fin n'))) =
      (Finset.univ.image fun i : Fin n => ((((List.range (Function.minimalPeriod f i)).map
        fun m => f^[m] i : List (Fin n))) : Cycle (Fin n))).image (Cycle.map e) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', rfl⟩
      refine ⟨_, ⟨e.symm i', rfl⟩, ?_⟩
      rw [← hW, e.apply_symm_apply]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e i, hW i⟩
  have hinj : Function.Injective (Cycle.map e) := by
    refine Function.LeftInverse.injective (g := Cycle.map e.symm) fun c => ?_
    refine Quotient.inductionOn' c fun l => ?_
    change Cycle.map e.symm (Cycle.map e (l : Cycle (Fin n))) = l
    rw [Cycle.map_coe, Cycle.map_coe, List.map_map, e.symm_comp_self, List.map_id]
  unfold orbitWords
  rw [himg, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
  congr 1
  funext c
  refine Quotient.inductionOn' c fun l => ?_
  change Cycle.map a (l : Cycle (Fin n)) = Cycle.map a' (Cycle.map e (l : Cycle (Fin n)))
  rw [Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]
  exact congrArg (fun l : List α => (l : Cycle α)) (List.map_congr_left fun i _ => (ha i).symm)

open Classical in
/-- The box after the box `i`: the box at whose second marked point the arc that starts at the
first marked point of `i` ends, and `i` itself if there is no such box. -/
def PlanarNetwork.boxAbove (N : PlanarNetwork) (i : Fin N.b) : Fin N.b :=
  if h : ∃ (j : Fin N.b) (a : Fin N.curves.m),
      (∃ p : Fin (2 * N.size i), (p : ℕ) = 0 ∧
        N.curves.endpoint (a, false) = N.chart i (standardBoxMark _ p)) ∧
      ∃ q : Fin (2 * N.size j), (q : ℕ) = 1 ∧
        N.curves.endpoint (a, true) = N.chart j (standardBoxMark _ q)
  then h.choose else i

open Classical in
/-- The disc after the disc `i`: the disc to whose mark `1` the string at the mark `0` of `i`
leads, and `i` itself if there is no such disc. -/
def PlanarTangle.discAbove (T : PlanarTangle) (i : Fin T.diagram.n) : Fin T.diagram.n :=
  if h : ∃ j : Fin T.diagram.n, T.Joins i.succ 0 j.succ 1 then h.choose else i

/-- The circles of a network all of whose boxes are `1`-boxes, each with the cyclic word of its
labels in the direction of the circle: a closed curve has the empty word. -/
def LabelledPlanarNetwork.circleData {A : Type u} [One A]
    (N : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A)) (hN : ∀ i, N.size i = 1) :
    Multiset (Cycle A) :=
  Multiset.replicate N.curves.l Cycle.nil + orbitWords N.boxAbove fun i =>
    oneBoxElem (N.label i (by rw [hN i]; exact ⟨(1 : A)⟩))

/-- The value of a network of circles carrying `1`-boxes labelled by elements of `A`: `δ` to the
number of circles times the product, over the circles, of the trace of `a₁ a₂ ⋯ aₙ`, the labels
being taken in the order in which the oriented circle passes their boxes.

See more: jones-planar-algebras-i p.70
See more: jones-planar-algebras-i p.70
Convention: a circle runs out of the first marked point of each of its boxes and into the second, as the arcs of a network do, and is read in this direction; the networks are those all of whose boxes have size 1, which is a hypothesis; δ is any real number, the source's case being δ > 0. -/
def LabelledPlanarNetwork.partitionFunction (TR : NormalizedFaithfulTrace A) (δ : ℝ)
    (N : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A)) (hN : ∀ i, N.size i = 1) : ℂ :=
  networkPartitionFunction TR δ (N.circleData hN)

/-- The circles of a labelled tangle of `1`-discs without outer marked points, each with the
cyclic word of its labels in the direction that keeps the white side on the left. -/
def LabelledPlanarTangle.circleData {A : Type u}
    (T : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A)) : Multiset (Cycle A) :=
  Multiset.replicate T.diagram.curves.l Cycle.nil +
    orbitWords T.discAbove fun i => oneBoxElem (T.label i)

/-- Renumbering the discs by a diffeomorphism carries successors to successors. -/
theorem PlanarTangle.discAbove_of_isRenumbering {T S : PlanarTangle}
    {σ : Fin T.diagram.n ≃ Fin S.diagram.n} (h : T.IsRenumbering S σ) (i : Fin T.diagram.n) :
    σ (T.discAbove i) = S.discAbove (σ i) := by
  unfold PlanarTangle.discAbove
  by_cases hT : ∃ j : Fin T.diagram.n, T.Joins i.succ 0 j.succ 1
  · have hS : ∃ j : Fin S.diagram.n, S.Joins (σ i).succ 0 j.succ 1 :=
      ⟨σ hT.choose, RenumberingStrings.joins_of_isRenumbering h hT.choose_spec⟩
    rw [dif_pos hT, dif_pos hS]
    exact RenumberingStrings.joins_unique
      (RenumberingStrings.joins_of_isRenumbering h hT.choose_spec) hS.choose_spec
  · have hS : ¬∃ j : Fin S.diagram.n, S.Joins (σ i).succ 0 j.succ 1 := by
      rintro ⟨j, hj⟩
      refine hT ⟨σ.symm j, (RenumberingStrings.joins_iff_of_isRenumbering h).2 ?_⟩
      rwa [σ.apply_symm_apply]
    rw [dif_neg hT, dif_neg hS]

/-- Labelled tangles that differ by a diffeomorphism and a renumbering of their discs have the
same circles with the same words. -/
theorem LabelledPlanarTangle.circleData_eq_of_isRenumbering {A : Type u}
    (T S : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A))
    (σ : Fin T.diagram.n ≃ Fin S.diagram.n) (h : T.IsRenumbering S.toPlanarTangle σ)
    (hl : ∀ i : Fin T.diagram.n,
      (Sigma.mk _ (T.label i) : LabelSet (PlanarAlgebraB.oneBoxLabels A)) =
        Sigma.mk _ (S.label (σ i))) :
    T.circleData = S.circleData := by
  have key : ∀ {k k' : ℕ} (x : PlanarAlgebraB.oneBoxLabels A k)
      (y : PlanarAlgebraB.oneBoxLabels A k'),
      (Sigma.mk k x : LabelSet (PlanarAlgebraB.oneBoxLabels A)) = Sigma.mk k' y →
      oneBoxElem x = oneBoxElem y := by
    intro k k' x y hxy
    obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 hxy
    cases hxy
    rfl
  rw [LabelledPlanarTangle.circleData, LabelledPlanarTangle.circleData,
    RenumberingStrings.l_eq_of_isRenumbering h,
    orbitWords_eq_of_conj T.discAbove S.discAbove σ (fun i => oneBoxElem (T.label i))
      (fun i => oneBoxElem (S.label i)) (PlanarTangle.discAbove_of_isRenumbering h)
      fun i => (key _ _ (hl i)).symm]

/-- The value of a class of labelled tangles: that of any tangle in it. -/
def classPartitionFunction (TR : NormalizedFaithfulTrace A) (δ : ℝ) :
    TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0 → ℂ :=
  Quot.lift (fun T => networkPartitionFunction TR δ T.1.circleData) fun T S h => by
    obtain ⟨σ, hσ, hl⟩ := h
    exact congrArg (networkPartitionFunction TR δ)
      (LabelledPlanarTangle.circleData_eq_of_isRenumbering T.1 S.1 σ hσ hl)

/-- The partition function `Z` of `(A, TR)` and `δ` on formal combinations of classes of
labelled tangles without outer marked points: linear, and on the class of a tangle equal to `δ`
to the number of its circles times the product of the traces of `a₁ a₂ ⋯ aₙ` around them.  It
takes the same value on all tangles of one class.

See more: jones-planar-algebras-i p.70
See more: jones-planar-algebras-i p.70
Convention: a circle is read out of the mark 0 of a disc and into the mark 1, so with the white side on its left; a disc whose mark 0 is not joined to a mark 1 is followed by itself; δ is any real number, the source's case being δ > 0. -/
def partitionFunctionLinear (TR : NormalizedFaithfulTrace A) (δ : ℝ) :
    PlanarTangleAlgebra ℂ (PlanarAlgebraB.oneBoxLabels A) 0 →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (classPartitionFunction TR δ) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

end PlanarAlgebra
