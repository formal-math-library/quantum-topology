import Canon.WKnot.SixTerm
import Canon.Lemmas.WKnot.SixTermQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the arrow diagrams modulo the 6T relation

The group `Ã n` is computed for `n = 0, 1, 2`: it is free of rank `1`, `2` and `7`, with
explicit bases. A 6T relation is written out, the relation is shown to hold for every
triangle, and neither TC nor RI holds. The group maps to the space `𝒜ˢʷ(↑)` of arrow diagrams,
and the additive maps out of it are the functions on diagrams that respect the 6T relation.
-/

namespace WKnot.SixTermQuotient.Sanity

open List

/-- The diagram with two arrows whose ends are read in the order given by `w`. -/
def two (w : List (ℕ ⊕ ℕ)) (h : IsArrowWord w := by decide)
    (h' : (⟨w, h⟩ : ArrowDiagram).degree = 2 := by decide) :
    {D : ArrowDiagram // D.degree = 2} :=
  ⟨⟨w, h⟩, h'⟩

/-- Seven of the twelve diagrams with two arrows: those that begin with a tail not followed by
its head, or with the head of the second arrow. -/
def basisTwo : Fin 7 → {D : ArrowDiagram // D.degree = 2} :=
  ![two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1],
    two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1],
    two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0],
    two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1],
    two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0],
    two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1],
    two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]]

/-- The two diagrams with one arrow: the arrow pointing along the line, and against it. -/
def basisOne : Fin 2 → {D : ArrowDiagram // D.degree = 1} :=
  ![⟨⟨[Sum.inl 0, Sum.inr 0], by decide⟩, by decide⟩,
    ⟨⟨[Sum.inr 0, Sum.inl 0], by decide⟩, by decide⟩]

/-! ### The 6T relation holds -/

/-- Every instance of the 6T relation holds in `Ã n`: for a triangle in a diagram with
`n + 1` arrows, the six diagrams with `n` arrows, with their signs, add up to zero. -/
theorem sum_sixTerms {n : ℕ} {E : ArrowDiagram} {a b c : ℕ} (hE : E.degree = n + 1)
    (h : IsTriangle E.word a b c) :
    ((sixTerms E.word a b c).map fun p => p.1 • cls n p.2).sum = 0 :=
  sum_sixTerms_cls hE h

/-- The 6T relation for three arcs that follow each other along the line, without further
arrows: with `a₁₂·a₁₃` and `a₁₃·a₂₃` both the diagram of two arrows whose tails come first
and whose heads follow in the same order, `a₁₂·a₂₃` two arrows side by side, and `a₁₃·a₁₂`
and `a₂₃·a₁₃` both the diagram of two nested arrows with the tails first, the relation says
that the first plus the second is twice the third. -/
theorem of_parallel_add_of_sideBySide :
    (of ⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩, by decide⟩ +
      of ⟨⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩, by decide⟩ :
        SixTermQuotient 2) =
      2 • of ⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩, by decide⟩ := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have s : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2] 0 1 2 =
      [(1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩)] := by
    decide
  rw [s] at k
  simp (disch := decide) only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul,
    neg_smul, cls_of_degree_eq] at k
  rw [two_smul, ← sub_eq_zero, ← k]
  abel

/-! ### Maps out of the quotient -/

/-- The additive maps out of `Ã n` are the functions on the arrow diagrams that respect the
6T relation: such a function factors through the classes of the diagrams with `n` arrows, in
one way only. -/
theorem existsUnique_lift {n : ℕ} {M : Type*} [AddCommGroup M] (g : ArrowDiagram → M)
    (hg : ∀ (E : ArrowDiagram) (a b c : ℕ), E.degree = n + 1 → IsTriangle E.word a b c →
      ((sixTerms E.word a b c).map fun p => p.1 • g p.2).sum = 0) :
    ∃! φ : SixTermQuotient n →+ M, ∀ D, φ (of D) = g D.1 := by
  obtain ⟨φ, hφ⟩ := exists_lift g hg
  exact ⟨φ, hφ, fun ψ hψ => hom_ext fun D => (hψ D).trans (hφ D).symm⟩

/-- The classes of the diagrams generate `Ã n`. -/
theorem closure_range_of (n : ℕ) :
    AddSubgroup.closure (Set.range (of : _ → SixTermQuotient n)) = ⊤ := by
  have key : ∀ x : SixTermQuotient n, x ∈ AddSubgroup.closure (Set.range of) := fun x => by
    induction x using induction_on with
    | zero => exact zero_mem _
    | of D => exact AddSubgroup.subset_closure ⟨D, rfl⟩
    | add x y hx hy => exact add_mem hx hy
    | neg x hx => exact neg_mem hx
  exact eq_top_iff.2 fun x _ => key x

/-- The augmentation: there is an additive map from `Ã n` to `ℤ` that sends every diagram to
`1`, because a 6T relation has three terms on each side. -/
theorem exists_augmentation' (n : ℕ) :
    ∃ ε : SixTermQuotient n →+ ℤ, ∀ D, ε (of D) = 1 :=
  exists_augmentation n

/-- The augmentation on the diagrams with two arrows. -/
theorem exists_augmentation_two :
    ∃ ε : SixTermQuotient 2 →+ ℤ, ∀ D : {D : ArrowDiagram // D.degree = 2}, ε (of D) = 1 :=
  exists_augmentation 2

/-- No diagram is zero in `Ã n`. -/
theorem of_ne_zero {n : ℕ} (D : {D : ArrowDiagram // D.degree = n}) : of D ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation n
  intro h
  have := hε D
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The 6T relation is the 6T relation of the space `𝒜ˢʷ(↑)` of arrow diagrams on a long
line: sending a diagram to its class there is an additive map on `Ã n`. -/
theorem exists_hom_arrowSpace (n : ℕ) :
    ∃ φ : SixTermQuotient n →+ ArrowSpace, ∀ D, φ (of D) = ArrowSpace.of D.1 :=
  exists_lift ArrowSpace.of fun E a b c _ h => by
    rw [← ArrowSpace.sum_sixTerms_eq_zero h]
    exact congrArg _ (map_congr_left fun p _ => (Int.cast_smul_eq_zsmul ℚ p.1 _).symm)

/-! ### No arrow, one arrow -/

/-- Without arrows there is one diagram and no relation: `Ã 0` is `ℤ`, generated by the class
of the empty diagram. -/
theorem exists_addEquiv_zero :
    ∃ e : SixTermQuotient 0 ≃+ ℤ, e (of ⟨⟨[], by decide⟩, by decide⟩) = 1 := by
  obtain ⟨ε, hε⟩ := exists_augmentation 0
  let ψ : ℤ →+ SixTermQuotient 0 :=
    (smulAddHom ℤ (SixTermQuotient 0)).flip (of ⟨⟨[], by decide⟩, by decide⟩)
  have h1 : ψ.comp ε = AddMonoidHom.id _ := hom_ext fun D => by
    have hD : D = ⟨⟨[], by decide⟩, by decide⟩ :=
      Subtype.ext (ArrowDiagram.ext_word (ArrowDiagram.word_eq_nil_of_degree_eq_zero D.2))
    change ε (of D) • of _ = of D
    rw [hε, one_smul, hD]
  refine ⟨{ ε with
    invFun := ψ
    left_inv := fun x => DFunLike.congr_fun h1 x
    right_inv := fun k => ?_ }, hε _⟩
  change ε (k • of _) = k
  rw [map_zsmul, hε, smul_eq_mul, mul_one]

/-- Coordinates on the diagrams with one arrow. -/
private def coordOne (D : ArrowDiagram) : Fin 2 → ℤ :=
  if D.word = [Sum.inl 0, Sum.inr 0] then ![1, 0]
  else if D.word = [Sum.inr 0, Sum.inl 0] then ![0, 1] else 0

/-- With one arrow there are two diagrams and no relation: `Ã 1` is free of rank two, with
basis the arrow pointing along the line and the arrow pointing against it. -/
theorem exists_addEquiv_one :
    ∃ e : SixTermQuotient 1 ≃+ (Fin 2 → ℤ), ∀ i, e (of (basisOne i)) = Pi.single i 1 := by
  refine exists_addEquiv_of_coord basisOne coordOne
    (fun E a b c hE h => absurd h (not_isTriangle_of_degree_le_two (by omega) a b c))
    (by decide) fun D => ?_
  rcases ArrowDiagram.word_of_degree_eq_one D.2 with h | h
  · obtain rfl : D = basisOne 0 := Subtype.ext (ArrowDiagram.ext_word h)
    rw [Fin.sum_univ_two, show coordOne (basisOne 0).1 = ![1, 0] from rfl]
    simp
  · obtain rfl : D = basisOne 1 := Subtype.ext (ArrowDiagram.ext_word h)
    rw [Fin.sum_univ_two, show coordOne (basisOne 1).1 = ![0, 1] from rfl]
    simp

/-- RI does not hold: the arrow pointing along the line and the arrow pointing against it
have different classes in `Ã 1`. -/
theorem of_rightArrow_ne_of_leftArrow :
    (of ⟨⟨[Sum.inl 0, Sum.inr 0], by decide⟩, by decide⟩ : SixTermQuotient 1) ≠
      of ⟨⟨[Sum.inr 0, Sum.inl 0], by decide⟩, by decide⟩ := by
  obtain ⟨e, he⟩ := exists_addEquiv_one
  intro h
  have h0 := he 0
  have h1 := he 1
  rw [show basisOne 0 = ⟨⟨[Sum.inl 0, Sum.inr 0], by decide⟩, by decide⟩ from rfl, h,
    show (⟨⟨[Sum.inr 0, Sum.inl 0], by decide⟩, by decide⟩ : {D : ArrowDiagram // D.degree = 1}) =
      basisOne 1 from rfl, h1] at h0
  have := congrFun h0 0
  simp at this

/-! ### Two arrows -/

/-- The 6T relation for the three arcs in the order third, first, second. -/
theorem rel1 :
    (of (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]) +
      of (two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]) +
      of (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]) :
        SixTermQuotient 2) =
      of (two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]) +
        of (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]) +
        of (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have s : sixTerms [Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2] 0 1 2 =
      [(1, (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]).1),
        (1, (two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]).1),
        (1, (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1),
        (-1, (two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]).1),
        (-1, (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]).1),
        (-1, (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

/-- The 6T relation for the three arcs in the order second, third, first. -/
theorem rel2 :
    (of (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]) +
      of (two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]) +
      of (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]) :
        SixTermQuotient 2) =
      of (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]) +
        of (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]) +
        of (two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩)
    (a := 1) (b := 2) (c := 0) (by decide) (by decide)
  have s : sixTerms [Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2] 1 2 0 =
      [(1, (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1),
        (1, (two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]).1),
        (1, (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]).1),
        (-1, (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]).1),
        (-1, (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]).1),
        (-1, (two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

/-- The 6T relation for the three arcs in the order second, first, third. -/
theorem rel3 :
    (of (two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]) +
      of (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]) +
      of (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) :
        SixTermQuotient 2) =
      of (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]) +
        of (two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]) +
        of (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0], by decide⟩)
    (a := 1) (b := 2) (c := 0) (by decide) (by decide)
  have s : sixTerms [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 0] 1 2 0 =
      [(1, (two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]).1),
        (1, (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]).1),
        (1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]).1),
        (-1, (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]).1),
        (-1, (two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]).1),
        (-1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

/-- The 6T relation for the three arcs in the order third, second, first. -/
theorem rel4 :
    (of (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]) +
      of (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]) +
      of (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]) :
        SixTermQuotient 2) =
      of (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]) +
        of (two [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]) +
        of (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩)
    (a := 1) (b := 2) (c := 0) (by decide) (by decide)
  have s : sixTerms [Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2] 1 2 0 =
      [(1, (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]).1),
        (1, (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1),
        (1, (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]).1),
        (-1, (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1),
        (-1, (two [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]).1),
        (-1, (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

/-- The 6T relation for the three arcs in the order first, second, third. -/
theorem rel5 :
    (of (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) +
      of (two [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) +
      of (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) :
        SixTermQuotient 2) =
      of (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) +
        of (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) +
        of (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have s : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2] 0 1 2 =
      [(1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1),
        (1, (two [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]).1),
        (1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1),
        (-1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]).1),
        (-1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1),
        (-1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

/-- The 6T relation for the three arcs in the order first, third, second. -/
theorem rel6 :
    (of (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) +
      of (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]) +
      of (two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]) :
        SixTermQuotient 2) =
      of (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) +
        of (two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]) +
        of (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]) := by
  have k := sum_sixTerms_cls (n := 2)
    (E := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have s : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2] 0 1 2 =
      [(1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]).1),
        (1, (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]).1),
        (1, (two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]).1),
        (-1, (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1),
        (-1, (two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]).1),
        (-1, (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]).1)] := by
    decide
  rw [s] at k
  simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, one_smul, neg_smul,
    cls_coe] at k
  linear_combination (norm := module) k

theorem sum_basisTwo (v : Fin 7 → ℤ) :
    ∑ i, v i • of (basisTwo i) =
      v 0 • of (basisTwo 0) + v 1 • of (basisTwo 1) + v 2 • of (basisTwo 2) +
        v 3 • of (basisTwo 3) + v 4 • of (basisTwo 4) + v 5 • of (basisTwo 5) +
        v 6 • of (basisTwo 6) :=
  Fin.sum_univ_seven _

/-- With two arrows there are twelve diagrams, and the 6T relations leave a free group of
rank seven: `Ã 2` has as a basis the classes of the seven diagrams `basisTwo`. -/
theorem exists_addEquiv_two :
    ∃ e : SixTermQuotient 2 ≃+ (Fin 7 → ℤ), ∀ i, e (of (basisTwo i)) = Pi.single i 1 := by
  refine exists_addEquiv_of_coord basisTwo coordTwo
    (fun E a b c hE h => sum_sixTerms_coordTwo hE h) (by decide) fun D => ?_
  rcases word_of_degree_eq_two D.2 with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain rfl : D = two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]).1 =
      ![1, -1, 0, 0, 1, 1, -1] from rfl]
    simp only [basisTwo, Matrix.cons_val]
    linear_combination (norm := module) rel1 + rel3
  · obtain rfl : D = two [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]).1 =
      ![1, 1, 0, 0, -1, -1, 1] from rfl]
    simp only [basisTwo, Matrix.cons_val]
    linear_combination (norm := module) -rel4 - rel1 - rel3
  · obtain rfl : D = two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]).1 =
      ![0, 0, 0, 0, 1, 1, -1] from rfl]
    simp only [basisTwo, Matrix.cons_val]
    linear_combination (norm := module) rel3
  · obtain rfl : D = two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1]).1 =
      ![1, 0, 0, 0, 0, 0, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]).1 =
      ![0, 1, 0, 0, 0, 0, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0]).1 =
      ![0, 0, 1, 0, 0, 0, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]).1 =
      ![0, 0, 0, 0, 1, 1, -1] from rfl]
    simp only [basisTwo, Matrix.cons_val]
    linear_combination (norm := module) rel6
  · obtain rfl : D = two [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]).1 =
      ![0, 0, 0, 0, 0, -1, 2] from rfl]
    simp only [basisTwo, Matrix.cons_val]
    linear_combination (norm := module) rel5
  · obtain rfl : D = two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]).1 =
      ![0, 0, 0, 1, 0, 0, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]).1 =
      ![0, 0, 0, 0, 1, 0, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]).1 =
      ![0, 0, 0, 0, 0, 1, 0] from rfl]
    simp [basisTwo]
  · obtain rfl : D = two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] :=
      Subtype.ext (ArrowDiagram.ext_word h)
    rw [sum_basisTwo, show coordTwo (two [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]).1 =
      ![0, 0, 0, 0, 0, 0, 1] from rfl]
    simp [basisTwo]
/-- TC does not hold: the two diagrams with two arrows and both tails first, which differ by
the order of the tails, have different classes in `Ã 2`. -/
theorem of_parallel_ne_of_nested :
    (of ⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩, by decide⟩ :
        SixTermQuotient 2) ≠
      of ⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩, by decide⟩ := by
  obtain ⟨e, he⟩ := exists_addEquiv_two
  intro h
  have h5 := he 5
  have h6 := he 6
  rw [show basisTwo 5 = ⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩, by decide⟩
    from rfl, h, show (⟨⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩, by decide⟩ :
      {D : ArrowDiagram // D.degree = 2}) = basisTwo 6 from rfl, h6] at h5
  have := congrFun h5 5
  simp at this

/-- A consequence of the 6T relation: the diagram of an arrow against the line followed by an
arrow along it and the diagram of an arrow along the line followed by an arrow against it have
the same class in `Ã 2`. -/
theorem of_leftRight_eq_of_rightLeft :
    (of ⟨⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩, by decide⟩ :
        SixTermQuotient 2) =
      of ⟨⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩, by decide⟩ := by
  have h3 := rel3
  have h6 := rel6
  simp only [two] at h3 h6
  linear_combination (norm := module) h3 - h6

end WKnot.SixTermQuotient.Sanity
