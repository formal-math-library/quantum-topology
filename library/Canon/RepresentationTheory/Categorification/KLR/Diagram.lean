import Canon.FoamCategories.LinearTwoCategory
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Khovanov–Lauda diagrams and the free KLR 2-category

We present a diagram in the strip `ℝ × [0, 1]` as a stack of slices, separated by horizontal lines.
Every slice consists of vertical strands and exactly one elementary piece, which is a dot on a
strand (upward or downward), a crossing of two strands with any orientations, or one of the four
cups and caps of a given colour. Isotopies may not cancel critical points, nor slide them past
crossings or dots. Hence crossings and dots on upward strands cannot be obtained from the downward
ones by means of cups and caps, and all an isotopy can do is to change the relative height of
pieces that lie over disjoint parts of the strip.

It is enough to label the far-left region of a diagram by a weight, since this fixes the labels of
the other regions: going from left to right, one adds `αᵢ` on passing an upward strand of colour
`i` and subtracts `αᵢ` on passing a downward one.

## Main definitions

* `KLR.DiagramCategory I`: the category of sequences in `±I` and diagrams up to such isotopies.
* `KLR.Diagram`, `KLR.KLPair`: diagrams, respectively sequences, together with the weight of the
  far-left region, and their two partial compositions.
* `KLR.degree`: the degree of a diagram with respect to a symmetrized form.
* `KLR.QParameters`: the polynomials `Qᵢⱼ` that serve as parameters.
* `KLR.UTilde`: the strict 2-category formed by weights, pairs and linear combinations of diagrams.

## See more

* [B. Webster, *Knot invariants and higher representation theory*], Section 2.1
-/

noncomputable section

open CategoryTheory

namespace CategoryTheory.Free

variable {k : Type*} [CommRing k]
variable {C : Type*} {B : Type*} [Category C] [Category B]

/-- The linear extension, to combinations of morphisms, of a map from one set of morphisms to
another. -/
def mapHom {X X' : C} {Y Y' : B} (F : (X ⟶ X') → (Y ⟶ Y'))
    (p : Free.of k X ⟶ Free.of k X') : Free.of k Y ⟶ Free.of k Y' :=
  Finsupp.mapDomain F p

section Linearity

variable {X X' : C} {Y Y' : B}
variable (F : (X ⟶ X') → (Y ⟶ Y'))

theorem mapHom_single (m : X ⟶ X') (t : k) :
    mapHom F (Finsupp.single m t : Free.of k X ⟶ Free.of k X') = Finsupp.single (F m) t := by
  exact Finsupp.mapDomain_single

theorem mapHom_zero : mapHom F (0 : Free.of k X ⟶ Free.of k X') = 0 := by
  exact Finsupp.mapDomain_zero

theorem mapHom_add (p q : Free.of k X ⟶ Free.of k X') :
    mapHom F (p + q) = mapHom F p + mapHom F q := by
  exact Finsupp.mapDomain_add

theorem mapHom_mapHom {E : Type*} [Category E] {Z Z' : E}
    (G : (Y ⟶ Y') → (Z ⟶ Z')) (p : Free.of k X ⟶ Free.of k X') :
    mapHom G (mapHom F p) = mapHom (G ∘ F) p := by
  exact Finsupp.mapDomain_comp.symm

end Linearity

theorem mapHom_id {X X' : C} (p : Free.of k X ⟶ Free.of k X') : mapHom id p = p := by
  exact Finsupp.mapDomain_id

theorem mapHom_map_id (Φ : C ⥤ B) (X : C) :
    mapHom Φ.map (𝟙 (Free.of k X)) = 𝟙 (Free.of k (Φ.obj X)) := by
  have key := mapHom_single (k := k) Φ.map (𝟙 X) 1
  rw [Φ.map_id] at key
  exact key

theorem mapHom_map_comp (Φ : C ⥤ B) {X Y Z : C}
    (p : Free.of k X ⟶ Free.of k Y) (q : Free.of k Y ⟶ Free.of k Z) :
    mapHom Φ.map (p ≫ q) = mapHom Φ.map p ≫ mapHom Φ.map q := by
  induction q using Finsupp.induction_linear with
  | zero =>
    erw [Limits.comp_zero, mapHom_zero,
      mapHom_zero, Limits.comp_zero]
  | add u v hu hv =>
    erw [Preadditive.comp_add, mapHom_add, mapHom_add, hu, hv, Preadditive.comp_add]
  | single n t =>
    induction p using Finsupp.induction_linear with
    | zero =>
      erw [Limits.zero_comp, mapHom_zero,
        mapHom_zero, Limits.zero_comp]
    | add u v hu hv =>
      erw [Preadditive.add_comp, mapHom_add, mapHom_add, hu, hv, Preadditive.add_comp]
    | single m t' =>
      erw [Free.single_comp_single, mapHom_single,
        mapHom_single, mapHom_single,
        Free.single_comp_single, Φ.map_comp]
      rfl

theorem mapHom_map_eqToHom (Φ : C ⥤ B) {X X' : C} (e : X = X') :
    mapHom Φ.map (eqToHom (congrArg (Free.of k) e)) =
      eqToHom (congrArg (fun Z : C => Free.of k (Φ.obj Z)) e) := by
  obtain rfl := e
  exact mapHom_map_id Φ _

/-- If two functors are equal, then so are their extensions to linear combinations, once the
objects are identified. -/
theorem mapHom_congr_functor {Φ Ψ : C ⥤ B} (e : Φ = Ψ) {X X' : C}
    (p : Free.of k X ⟶ Free.of k X') :
    mapHom Φ.map p = eqToHom (congrArg (fun H : C ⥤ B => Free.of k (H.obj X)) e) ≫
      mapHom Ψ.map p ≫ eqToHom (congrArg (fun H : C ⥤ B => Free.of k (H.obj X')) e.symm) := by
  obtain rfl := e
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl]

/-- If maps of morphisms form a commuting square, then their extensions to linear combinations
do so too. -/
theorem mapHom_interchange {A₁ : Type*} {A₂ : Type*} [Category A₁] [Category A₂]
    {X X' : A₁} {Y Y' : A₂} {P Q R S : B}
    (F : (X ⟶ X') → (P ⟶ Q)) (G : (Y ⟶ Y') → (Q ⟶ S))
    (G' : (Y ⟶ Y') → (P ⟶ R)) (F' : (X ⟶ X') → (R ⟶ S))
    (square : ∀ m n, F m ≫ G n = G' n ≫ F' m)
    (p : Free.of k X ⟶ Free.of k X') (q : Free.of k Y ⟶ Free.of k Y') :
    mapHom (k := k) F p ≫ mapHom G q = mapHom G' q ≫ mapHom F' p := by
  induction q using Finsupp.induction_linear with
  | zero =>
    erw [mapHom_zero, mapHom_zero,
      Limits.zero_comp, Limits.comp_zero]
  | add u v hu hv =>
    erw [mapHom_add, mapHom_add, Preadditive.comp_add, Preadditive.add_comp, hu, hv]
  | single n t =>
    induction p using Finsupp.induction_linear with
    | zero =>
      erw [mapHom_zero, mapHom_zero,
        Limits.zero_comp, Limits.comp_zero]
    | add u v hu hv =>
      erw [mapHom_add, mapHom_add, Preadditive.add_comp, Preadditive.comp_add, hu, hv]
    | single m t' =>
      erw [mapHom_single, mapHom_single,
        mapHom_single, mapHom_single,
        Free.single_comp_single, Free.single_comp_single,
        square, mul_comm]
      rfl

end CategoryTheory.Free

namespace Matrix.RootDatum

variable {J : Type*} {M : Matrix J J ℤ}
variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
variable (R : M.RootDatum P Q)

/-- The root attached to a letter of `±I`, namely `αᵢ` to `i` and `α₋ᵢ = -αᵢ` to `-i`. -/
def signedRoot (x : J × ℤˣ) : P :=
  (x.2 : ℤ) • R.simpleRoot x.1

/-- The total root of a sequence in `±I`, summed over its letters. -/
def wordWeight (xs : List (J × ℤˣ)) : P :=
  (xs.map R.signedRoot).sum

theorem wordWeight_append (xs ys : List (J × ℤˣ)) :
    R.wordWeight (xs ++ ys) = R.wordWeight xs + R.wordWeight ys := by
  simp only [wordWeight, List.map_append, List.sum_append]

theorem wordWeight_singleton (x : J × ℤˣ) : R.wordWeight [x] = R.signedRoot x := by
  simp [wordWeight]

end Matrix.RootDatum

namespace KLR

variable {I : Type*}

/-! ### Words, elementary pieces and slices -/

/-- A word in the letters `±I = I × {±1}`. It records the strands met by a horizontal line of a
diagram, read from left to right: each letter is the colour of a strand with the sign `1` if the
strand points up and `-1` if it points down.

See more: khovanov-lauda-iii p.10
See more: webster-knot-invariants-higher-rep p.7
Convention: the part defined is auxiliary to blank KL diagrams: the sequence in `±I` read on a horizontal line of a diagram, its bottom and top sequences included; the strands and dots between two such sequences are `KLR.BlankDiagram`. -/
abbrev Word (J : Type*) := List (J × ℤˣ)

/-- The elementary pieces of diagrams, that is, neighbourhoods of a dot, of a crossing or of a
critical point of the height function. The strand carrying a dot has the letter `a`, and may point
up or down. The strands of a crossing have, at the lower edge, the letters `a` (left) and `b`
(right), with any of the four pairs of orientations. For cups and caps, `s` is the orientation at
the left end; at the right end it is reversed.

See more: webster-knot-invariants-higher-rep p.7
Convention: a blank diagram is cut at generic heights into pieces, one in each slice. -/
inductive Generator (I : Type*)
  | dot (a : I × ℤˣ)
  | crossing (a b : I × ℤˣ)
  | cup (i : I) (s : ℤˣ)
  | cap (i : I) (s : ℤˣ)

namespace Generator

/-- The word read along the lower edge of a piece. -/
def bottom : Generator I → Word I
  | dot x => [x]
  | crossing x y => [x, y]
  | cup _ _ => []
  | cap j ε => [(j, ε), (j, -ε)]

/-- The word read along the upper edge of a piece. -/
def top : Generator I → Word I
  | dot x => [x]
  | crossing x y => [y, x]
  | cup j ε => [(j, ε), (j, -ε)]
  | cap _ _ => []

end Generator

/-- A slice with the word `below` at its lower edge and `above` at its upper edge. It contains a
single elementary piece `gen`, between the vertical strands `left` and `right`.

Convention: the part defined is auxiliary to blank KL diagrams: the layer of a blank diagram between two neighbouring generic heights, with a single dot, crossing, cup or cap in it; the diagram itself is the stack of its slices, `KLR.BlankDiagram`. -/
structure Slice (below above : Word I) where
  /-- The vertical strands to the left of the elementary piece. -/
  left : Word I
  /-- The elementary piece in the slice. -/
  gen : Generator I
  /-- The vertical strands to the right of the elementary piece. -/
  right : Word I
  bottom_eq : left ++ gen.bottom ++ right = below
  top_eq : left ++ gen.top ++ right = above

instance : Quiver (Word I) := ⟨fun x y => Slice x y⟩

/-- A blank diagram in normal position, given as the list of its slices from bottom to top.

Convention: a diagram in the strip is given by generators in normal position, one at each height; the heights of distant pieces are forgotten in `KLR.DiagramCategory`. -/
abbrev BlankDiagram (below above : Word I) : Type _ :=
  Quiver.Path below above

/-- The statement that the piece in the slice is `e`, with exactly the strands `p` to its left and
`q` to its right. -/
def Slice.IsAt {x y : Word I} (t : Slice x y)
    (p : Word I) (e : Generator I) (q : Word I) : Prop :=
  t.left = p ∧ t.gen = e ∧ t.right = q

/-- The slice obtained by placing further vertical strands `p` to the left of a slice and `q` to
the right of it.

Convention: the part defined is auxiliary to the composition of KL diagrams: identity strands put beside one slice, by which juxtaposition is built; the composition with its weight condition is `KLR.Diagram.hcomp`. -/
def Slice.whisker (p q : Word I) {x y v' w' : Word I} (t : Slice x y)
    (hx : v' = p ++ x ++ q) (hy : w' = p ++ y ++ q) : Slice v' w' where
  left := p ++ t.left
  gen := t.gen
  right := t.right ++ q
  bottom_eq := by simp only [hx, ← t.bottom_eq, List.append_assoc]
  top_eq := by simp only [hy, ← t.top_eq, List.append_assoc]

theorem Slice.isAt_whisker {p q p₀ q₀ p' q' : Word I} {e : Generator I}
    {x y x' y' : Word I} {t : Slice x y} (ht : t.IsAt p₀ e q₀)
    (hx : x' = p ++ x ++ q) (hy : y' = p ++ y ++ q)
    (hp : p' = p ++ p₀) (hq : q' = q₀ ++ q) :
    (t.whisker p q hx hy).IsAt p' e q' := by
  subst hp hq
  obtain ⟨rfl, rfl, rfl⟩ := ht
  exact ⟨rfl, rfl, rfl⟩

/-! ### Isotopy classes of diagrams -/

/-- Isotopy of stacks of slices. This is the smallest equivalence relation compatible with stacking
that lets two pieces over disjoint parts of the strip trade heights: here `e` is the left piece and
`f` the right one, while `p`, `c` and `q` are the strands left of `e`, between the two pieces and
right of `f`. Critical points are neither created nor cancelled, and none of them passes through a
dot or a crossing. -/
inductive Isotopy : ⦃P Q : Paths (Word I)⦄ → (P ⟶ Q) → (P ⟶ Q) → Prop
  | refl {P Q : Paths (Word I)} (d : P ⟶ Q) : Isotopy d d
  | symm {P Q : Paths (Word I)} {d₁ d₂ : P ⟶ Q} : Isotopy d₁ d₂ → Isotopy d₂ d₁
  | trans {P Q : Paths (Word I)} {d₁ d₂ d₃ : P ⟶ Q} :
      Isotopy d₁ d₂ → Isotopy d₂ d₃ → Isotopy d₁ d₃
  | comp {P Q R : Paths (Word I)} {d₁ d₂ : P ⟶ Q} {e₁ e₂ : Q ⟶ R} :
      Isotopy d₁ d₂ → Isotopy e₁ e₂ → Isotopy (d₁ ≫ e₁) (d₂ ≫ e₂)
  | exchange (p c q : Word I) (e f : Generator I) {x y y' z : Word I}
      (s₁ : Slice x y) (s₂ : Slice y z) (t₁ : Slice x y') (t₂ : Slice y' z)
      (hs₁ : s₁.IsAt p e (c ++ f.bottom ++ q))
      (hs₂ : s₂.IsAt (p ++ e.top ++ c) f q)
      (ht₁ : t₁.IsAt (p ++ e.bottom ++ c) f q)
      (ht₂ : t₂.IsAt p e (c ++ f.top ++ q)) :
      Isotopy ((Paths.of (Word I)).map s₁ ≫ (Paths.of (Word I)).map s₂)
        ((Paths.of (Word I)).map t₁ ≫ (Paths.of (Word I)).map t₂)

/-- `KLR.Isotopy` as a relation on the morphisms of the category of stacks of slices. -/
def isotopy : HomRel (Paths (Word I)) := fun _ _ d e => Isotopy d e

/-- The category whose objects are the words in `±I` and whose morphisms are the isotopy classes
of blank diagrams. Composition is stacking, with `q` on top of `p` in `p ≫ q`.

Convention: the part defined is auxiliary to KL diagrams: blank diagrams up to the isotopy of KL diagrams; as the weight of one region determines the others, a KL diagram is one of these with the weight `L` of the far-left region, which is `KLR.Diagram`, and a KL pair is `KLR.KLPair`. -/
def DiagramCategory (J : Type*) : Type _ :=
  CategoryTheory.Quotient (isotopy (I := J))

instance DiagramCategory.category :
    Category (DiagramCategory I) :=
  inferInstanceAs (Category <| CategoryTheory.Quotient <| isotopy (I := I))

/-- The object of `KLR.DiagramCategory` given by a word.

Convention: the part defined is auxiliary to KL diagrams: the bottom or top sequence of a blank diagram as an object; with a weight `L` it is the KL pair `(i, L)`, which is `KLR.KLPair`. -/
def DiagramCategory.mk (x : Word I) : DiagramCategory I :=
  ⟨x⟩

/-- The class of the diagram whose only slice is `t`. -/
def Slice.hom {x y : Word I} (t : Slice x y) :
    DiagramCategory.mk x ⟶ DiagramCategory.mk y :=
  (CategoryTheory.Quotient.functor _).map ((Paths.of (Word I)).map t)

/-- An elementary piece, with no strands beside it, as a diagram. -/
def Generator.hom (e : Generator I) :
    DiagramCategory.mk e.bottom ⟶ DiagramCategory.mk e.top :=
  Slice.hom ⟨[], e, [], by simp, by simp⟩

theorem Slice.hom_eq_of_isAt {x y x' y' : Word I} (t : Slice x y) (t' : Slice x' y')
    (hx : x = x') (hy : y = y') (ht : t.IsAt t'.left t'.gen t'.right) :
    t.hom = eqToHom (congrArg DiagramCategory.mk hx) ≫ t'.hom ≫
      eqToHom (congrArg DiagramCategory.mk hy.symm) := by
  subst hx hy
  rcases t with ⟨p₁, e₁, q₁, _, _⟩
  rcases t' with ⟨p₂, e₂, q₂, _, _⟩
  obtain ⟨rfl, rfl, rfl⟩ := ht
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl]


/-- Induction on diagrams: what is true of every identity, and remains true when one more slice is
stacked on top, is true of every diagram. -/
theorem DiagramCategory.induction
    {P : ∀ {a b : Word I},
      (DiagramCategory.mk a ⟶ DiagramCategory.mk b) → Prop}
    (id : ∀ a : Word I, P (𝟙 (DiagramCategory.mk a)))
    (comp : ∀ {a b c : Word I}
      (d : DiagramCategory.mk a ⟶ DiagramCategory.mk b) (t : Slice b c), P d → P (d ≫ t.hom))
    {a b : Word I} (d : DiagramCategory.mk a ⟶ DiagramCategory.mk b) :
    P d := by
  suffices onStacks : ∀ p : Quiver.Path a b, P (Quot.mk _ p) from Quot.ind onStacks d
  clear d
  intro p
  induction p with
  | nil => exact id a
  | cons p₀ t ih => exact comp (Quot.mk _ p₀) t ih

/-- A functor on diagrams is determined by its values on sequences and on single slices. -/
theorem DiagramCategory.functor_ext {Φ Ψ : DiagramCategory I ⥤ DiagramCategory I}
    (onWords : ∀ a, Φ.obj (DiagramCategory.mk a) = Ψ.obj (DiagramCategory.mk a))
    (onSlices : ∀ {a b} (t : Slice a b),
      Φ.map t.hom =
        eqToHom (onWords a) ≫ Ψ.map t.hom ≫ eqToHom (onWords b).symm) :
    Φ = Ψ := by
  refine CategoryTheory.Quotient.lift_unique' isotopy Φ Ψ
    (Paths.ext_functor (funext onWords) ?_)
  intro _ _ t
  exact onSlices t

/-! ### Adding strands at the sides, and juxtaposing diagrams -/

/-- Isotopic lists of slices stay isotopic when the same strands are added beside every slice. -/
theorem map_whisker_of_isotopy (p q : Word I) (Φ : Word I → Word I)
    (hΦ : ∀ u, Φ u = p ++ u ++ q) {A B : Paths (Word I)} {d e : A ⟶ B}
    (hde : Isotopy d e) :
    (Paths.lift
      ({ obj := fun a => DiagramCategory.mk (Φ a)
         map := fun {a b} t => Slice.hom (Slice.whisker p q t (hΦ a) (hΦ b)) } :
          Word I ⥤q DiagramCategory I)).map d =
    (Paths.lift
      ({ obj := fun a => DiagramCategory.mk (Φ a)
         map := fun {a b} t => Slice.hom (Slice.whisker p q t (hΦ a) (hΦ b)) } :
          Word I ⥤q DiagramCategory I)).map e := by
  induction hde with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => rw [Functor.map_comp, ih, ih', Functor.map_comp]
  | exchange p₀ c q₀ g g' s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ =>
    refine CategoryTheory.Quotient.sound _ (Isotopy.exchange (p ++ p₀) c (q₀ ++ q) g g'
      (s₁.whisker p q (hΦ _) (hΦ _)) (s₂.whisker p q (hΦ _) (hΦ _))
      (t₁.whisker p q (hΦ _) (hΦ _)) (t₂.whisker p q (hΦ _) (hΦ _))
      (Slice.isAt_whisker hs₁ _ _ rfl ?_) (Slice.isAt_whisker hs₂ _ _ ?_ rfl)
      (Slice.isAt_whisker ht₁ _ _ ?_ rfl) (Slice.isAt_whisker ht₂ _ _ rfl ?_))
    all_goals simp only [List.append_assoc]

/-- Putting the vertical strands `p` to the left and `q` to the right of a diagram, as a functor.
The resulting sequence is given by `Φ`.

Convention: the part defined is auxiliary to the composition of KL diagrams: identity strands put beside a blank diagram; the composition with its weight condition is `KLR.Diagram.hcomp`. -/
def whisker (p q : Word I) (Φ : Word I → Word I)
    (hΦ : ∀ u, Φ u = p ++ u ++ q) : DiagramCategory I ⥤ DiagramCategory I :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := fun a => DiagramCategory.mk (Φ a)
        map := fun {a b} t => Slice.hom (Slice.whisker p q t (hΦ a) (hΦ b)) })
    (fun _ _ _ _ hde => map_whisker_of_isotopy p q Φ hΦ hde)

theorem whisker_map_slice (p q : Word I) (Φ : Word I → Word I)
    (hΦ : ∀ u, Φ u = p ++ u ++ q) {x y : Word I} (t : Slice x y) :
    (whisker p q Φ hΦ).map t.hom =
      (t.whisker p q (hΦ x) (hΦ y)).hom :=
  Category.id_comp _

theorem whisker_congr {p q p' q' : Word I} {Φ Ψ : Word I → Word I}
    {hΦ : ∀ u, Φ u = p ++ u ++ q} {hΨ : ∀ u, Ψ u = p' ++ u ++ q'}
    (hp : p = p') (hq : q = q') :
    whisker p q Φ hΦ = whisker p' q' Ψ hΨ := by
  subst hp hq
  obtain rfl : Φ = Ψ := funext fun u => (hΦ u).trans (hΨ u).symm
  rfl

theorem whisker_nil {Φ : Word I → Word I}
    (hΦ : ∀ u, Φ u = [] ++ u ++ []) :
    whisker [] [] Φ hΦ = 𝟭 (DiagramCategory I) := by
  have fixed : ∀ a, Φ a = a := fun a => by
    simpa only [List.nil_append, List.append_nil] using hΦ a
  refine DiagramCategory.functor_ext
    (fun a => congrArg DiagramCategory.mk (fixed a)) fun {a b} t => ?_
  rw [whisker_map_slice]
  exact Slice.hom_eq_of_isAt _ t (fixed a) (fixed b) ⟨rfl, rfl, List.append_nil _⟩

theorem whisker_comp_whisker {p q p' q' : Word I} {Φ Ψ : Word I → Word I}
    (hΦ : ∀ u, Φ u = p ++ u ++ q)
    (hΨ : ∀ u, Ψ u = p' ++ u ++ q') :
    whisker p q Φ hΦ ⋙ whisker p' q' Ψ hΨ =
      whisker (p' ++ p) (q ++ q') (Ψ ∘ Φ)
        (fun u => by simp only [Function.comp_apply, hΦ, hΨ, List.append_assoc]) := by
  refine DiagramCategory.functor_ext (fun _ => rfl) fun {_ _} t => ?_
  rw [Functor.comp_map]
  iterate 2 erw [whisker_map_slice]
  refine Slice.hom_eq_of_isAt _ _ rfl rfl ⟨?_, rfl, ?_⟩
  · exact (List.append_assoc _ _ _).symm
  · exact List.append_assoc _ _ _

/-- Two diagrams drawn side by side, `d` on the left and `e` on the right.

Convention: the part defined is auxiliary to the composition of KL diagrams: juxtaposition of blank diagrams in reading order, so the horizontal composite `a ∘ b` is the juxtaposition of `b` and `a`; the weight condition and the value `0` otherwise are in `KLR.Diagram.hcomp`. -/
def tensorHom {x x' y y' : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk x')
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk y') :
    DiagramCategory.mk (x ++ y) ⟶ DiagramCategory.mk (x' ++ y') :=
  (whisker [] y (fun u => u ++ y) fun _ => rfl).map d ≫
    (whisker x' [] (fun u => x' ++ u) fun _ => (List.append_nil _).symm).map e

/-- Putting the vertical strands `p` to the left of a diagram, as a functor.

Convention: the part defined is auxiliary to the composition of KL diagrams: an identity diagram put on the left of blank diagrams; the composition with its weight condition is `KLR.Diagram.hcomp`. -/
abbrev DiagramCategory.whiskerLeft (p : Word I) : DiagramCategory I ⥤ DiagramCategory I :=
  whisker p [] (fun u => p ++ u) fun _ => (List.append_nil _).symm

/-- Putting the vertical strands `q` to the right of a diagram, as a functor.

Convention: the part defined is auxiliary to the composition of KL diagrams: an identity diagram put on the right of blank diagrams; the composition with its weight condition is `KLR.Diagram.hcomp`. -/
abbrev DiagramCategory.whiskerRight (q : Word I) : DiagramCategory I ⥤ DiagramCategory I :=
  whisker [] q (fun u => u ++ q) fun _ => rfl

theorem Slice.interchange {x x' y y' : Word I}
    (s : Slice x x') (t : Slice y y') :
    CategoryStruct.comp (Y := DiagramCategory.mk (x ++ y'))
        ((DiagramCategory.whiskerLeft x).map t.hom)
        ((DiagramCategory.whiskerRight y').map s.hom) =
      CategoryStruct.comp (Y := DiagramCategory.mk (x' ++ y))
        ((DiagramCategory.whiskerRight y).map s.hom)
        ((DiagramCategory.whiskerLeft x').map t.hom) := by
  iterate 4 erw [whisker_map_slice]
  obtain ⟨p, e, c, rfl, rfl⟩ := s
  obtain ⟨c', f, q, rfl, rfl⟩ := t
  refine (CategoryTheory.Quotient.sound _ (Isotopy.exchange p (c ++ c') q e f
    (Slice.whisker [] _ ⟨p, e, c, rfl, rfl⟩ rfl rfl)
    (Slice.whisker _ [] ⟨c', f, q, rfl, rfl⟩ (List.append_nil _).symm (List.append_nil _).symm)
    (Slice.whisker _ [] ⟨c', f, q, rfl, rfl⟩ (List.append_nil _).symm (List.append_nil _).symm)
    (Slice.whisker [] _ ⟨p, e, c, rfl, rfl⟩ rfl rfl)
    ⟨rfl, rfl, ?_⟩ ⟨?_, rfl, ?_⟩ ⟨?_, rfl, ?_⟩ ⟨rfl, rfl, ?_⟩)).symm
  all_goals simp only [Slice.whisker, List.append_assoc, List.append_nil, List.nil_append]

theorem DiagramCategory.whiskerLeft_append (p p' : Word I) :
    DiagramCategory.whiskerLeft (p ++ p') =
      DiagramCategory.whiskerLeft p' ⋙ DiagramCategory.whiskerLeft p := by
  refine Eq.trans ?_ (whisker_comp_whisker _ _).symm
  exact whisker_congr rfl rfl

theorem DiagramCategory.whiskerRight_append (q q' : Word I) :
    DiagramCategory.whiskerRight (q ++ q') =
      DiagramCategory.whiskerRight q ⋙ DiagramCategory.whiskerRight q' := by
  refine Eq.trans ?_ (whisker_comp_whisker _ _).symm
  exact whisker_congr rfl rfl

theorem DiagramCategory.whiskerLeft_comp_whiskerRight (p q : Word I) :
    DiagramCategory.whiskerLeft p ⋙ DiagramCategory.whiskerRight q =
      DiagramCategory.whiskerRight q ⋙ DiagramCategory.whiskerLeft p := by
  refine (whisker_comp_whisker _ _).trans (Eq.trans ?_ (whisker_comp_whisker _ _).symm)
  exact whisker_congr (List.append_nil p).symm (List.append_nil q).symm

/-- The interchange law: of two diagrams standing side by side, either one may be drawn below the
other. -/
theorem DiagramCategory.interchange {x x' y y' : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk x')
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk y') :
    CategoryStruct.comp (Y := DiagramCategory.mk (x ++ y'))
        ((DiagramCategory.whiskerLeft x).map e)
        ((DiagramCategory.whiskerRight y').map d) =
      CategoryStruct.comp (Y := DiagramCategory.mk (x' ++ y))
        ((DiagramCategory.whiskerRight y).map d)
        ((DiagramCategory.whiskerLeft x').map e) := by
  -- Two commutative squares with a common edge make up a larger one.
  have paste {A₀ A₁ A₂ B₀ B₁ B₂ : DiagramCategory I}
      {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
      {a : A₀ ⟶ A₁} {a' : A₁ ⟶ A₂} {b : B₀ ⟶ B₁} {b' : B₁ ⟶ B₂}
      {g : A₀ ⟶ A₂} {h : B₀ ⟶ B₂} (hg : g = a ≫ a') (hh : h = b ≫ b')
      (sq : f₀ ≫ b = a ≫ f₁) (sq' : f₁ ≫ b' = a' ≫ f₂) : f₀ ≫ h = g ≫ f₂ := by
    rw [hh, hg, ← Category.assoc, sq, Category.assoc, sq', Category.assoc]
  -- First move a single slice on the right past the whole of `d`.
  have slide : ∀ (u u' : Word I) (t : Slice u u'),
      CategoryStruct.comp (Y := DiagramCategory.mk (x ++ u'))
          ((DiagramCategory.whiskerLeft x).map t.hom)
          ((DiagramCategory.whiskerRight u').map d) =
        CategoryStruct.comp (Y := DiagramCategory.mk (x' ++ u))
          ((DiagramCategory.whiskerRight u).map d)
          ((DiagramCategory.whiskerLeft x').map t.hom) := by
    intro u u' t
    induction d using DiagramCategory.induction with
    | id _ =>
      iterate 2 erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      exact Category.comp_id _
    | comp d s ih =>
      exact paste ((DiagramCategory.whiskerRight u).map_comp d s.hom)
        ((DiagramCategory.whiskerRight u').map_comp d s.hom) ih (Slice.interchange s t)
  -- Then move the slices of `e` one after the other.
  induction e using DiagramCategory.induction with
  | id _ =>
    iterate 2 erw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact (Category.comp_id _).symm
  | comp e t ih =>
    exact (paste ((DiagramCategory.whiskerLeft x).map_comp e t.hom)
      ((DiagramCategory.whiskerLeft x').map_comp e t.hom) ih.symm (slide _ _ t).symm).symm

/-! ### The weights of the regions -/

variable {X : Type*} {Y : Type*}
variable [AddCommGroup X] [AddCommGroup Y]
variable {C : Matrix I I ℤ}

theorem Generator.wordWeight_top (E : C.RootDatum X Y) (e : Generator I) :
    E.wordWeight e.top = E.wordWeight e.bottom := by
  rcases e with _ | _ | _ | _ <;>
    simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot,
      Generator.bottom, Generator.top, add_comm]

/-- A KL diagram. It consists of a blank diagram up to isotopy and a weight `L` for the region
farthest to the left; the weights of the other regions are then forced. -/
structure Diagram (J W : Type*) where
  /-- The weight on the region farthest to the left. -/
  L : W
  /-- The sequence read along the lower boundary. -/
  bottom : Word J
  /-- The sequence read along the upper boundary. -/
  top : Word J
  /-- The underlying isotopy class of blank diagrams. -/
  hom : Quiver.Hom (DiagramCategory.mk bottom) (DiagramCategory.mk top)

/-- A KL pair, that is, a sequence in `±I` with a weight `L` placed before its first letter. -/
structure KLPair (I W : Type*) where
  /-- The letters of the pair. -/
  seq : Word I
  /-- The weight placed before the first letter. -/
  L : W

/-- The weight after the last letter of a pair, obtained from `L` by adding the root of each
letter. -/
def KLPair.R (E : C.RootDatum X Y) (a : KLPair I X) : X :=
  a.L + E.wordWeight a.seq

open scoped Classical in
/-- Vertical composition `d e`: the diagram `d` is stacked on `e`. This requires equal far-left
weights and that `d` begins with the sequence in which `e` ends; otherwise the result is `none`,
which stands for zero. -/
def Diagram.vcomp (d e : Diagram I X) : Option (Diagram I X) :=
  if fit : e.top = d.bottom ∧ d.L = e.L then
    some ⟨e.L, e.bottom, d.top,
      e.hom ≫ eqToHom (congrArg DiagramCategory.mk fit.1) ≫ d.hom⟩
  else none

open scoped Classical in
/-- Horizontal composition `d ∘ e`: the diagram `d` is placed to the right of `e`. This requires
the weight at the far right of `e` to be the one at the far left of `d`; otherwise the result is
`none`. -/
def Diagram.hcomp (E : C.RootDatum X Y) (d e : Diagram I X) : Option (Diagram I X) :=
  if d.L = e.L + E.wordWeight e.bottom then
    some ⟨e.L, e.bottom ++ d.bottom, e.top ++ d.top, tensorHom e.hom d.hom⟩
  else none

open scoped Classical in
/-- What horizontal composition does to pairs: if `L_a = R_b`, the letters of `a` are written after
those of `b`.

Convention: the part defined is the effect of horizontal composition of KL diagrams on their boundary pairs; the composite of the diagrams themselves is `KLR.Diagram.hcomp`. -/
def KLPair.hcomp (E : C.RootDatum X Y) (a b : KLPair I X) : Option (KLPair I X) :=
  if a.L = b.R E then
    some ⟨b.seq ++ a.seq, b.L⟩
  else none

variable {D : C.RootDatum X Y}

/-! ### Parameter polynomials and the degree -/

/-- A choice of polynomials `Qᵢⱼ(u, v)` with coefficients in `A`, where `u` is the variable `0` and
`v` the variable `1`. The conditions are: `Qᵢᵢ = 0`; `Qᵢⱼ(u, v) = Qⱼᵢ(v, u)`; giving `u` the weight
`(αᵢ, αᵢ)` and `v` the weight `(αⱼ, αⱼ)` makes `Qᵢⱼ` homogeneous of degree `-2(αᵢ, αⱼ)`; and the
leading power `u ^ (-cᵢⱼ)` has an invertible coefficient whenever `i ≠ j`. -/
structure QParameters (F : D.SymmetrizedForm) (A : Type*) [CommRing A] where
  Q : I → I → MvPolynomial (Fin 2) A
  Q_self : ∀ a, Q a a = 0
  Q_swap : ∀ a b,
    Q a b = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q b a)
  isHomogeneous : ∀ a b, ∀ m ∈ (Q a b).support,
    F.form (D.simpleRoot a) (D.simpleRoot a) * (m 0 : ℚ) +
        F.form (D.simpleRoot b) (D.simpleRoot b) * (m 1 : ℚ) =
      -2 * F.form (D.simpleRoot a) (D.simpleRoot b)
  isUnit_leading : ∀ a b, a ≠ b →
    IsUnit ((Q a b).coeff (Finsupp.single 0 (-C a b).toNat))

open scoped Classical in
/-- The value `tᵢⱼ` of `Qᵢⱼ` at `u = 1`, `v = 0`; on the diagonal `tᵢᵢ` is set to `1`. -/
def QParameters.t {B : D.SymmetrizedForm} {A : Type*} [CommRing A]
    (q : QParameters B A) (a b : I) : A :=
  if a = b then 1
  else MvPolynomial.eval (Pi.single (0 : Fin 2) (1 : A)) (q.Q a b)

/-- The degree of an elementary piece whose left-hand region has weight `μ`. For a dot it is
`(αᵢ, αᵢ)`. For a crossing it is `-(αᵢ, αⱼ)` when both strands point the same way; when they point
in opposite ways it is `0`, which is also the degree of the crossing obtained from a parallel one
by composing with a cup and a cap. For a cup or cap whose left end has orientation `s`, the region
inside has weight `λ = μ + s αᵢ`, and the degree is `s (λ, αᵢ) - dᵢ` with `2 dᵢ = (αᵢ, αᵢ)`.

Convention: a crossing of oppositely oriented strands has degree 0; the enclosed weight of a cup or cap is `μ + s αᵢ`, `μ` being left of the piece, so both upward-first ones have degree `(λ, αᵢ) - dᵢ` and both downward-first ones `-(λ, αᵢ) - dᵢ`. -/
def Generator.degree (B : D.SymmetrizedForm)
    (μ : X) : Generator I → ℚ
  | dot x => B.form (D.simpleRoot x.1) (D.simpleRoot x.1)
  | crossing x y =>
    if x.2 = y.2 then -B.form (D.simpleRoot x.1) (D.simpleRoot y.1) else 0
  | cup j ε | cap j ε =>
    ((ε : ℤ) : ℚ) * B.form (μ + (ε : ℤ) • D.simpleRoot j) (D.simpleRoot j) -
      B.form (D.simpleRoot j) (D.simpleRoot j) / 2

/-- The total degree of a list of slices is unchanged by isotopy. -/
theorem map_degree_of_isotopy (B : D.SymmetrizedForm) (κ : X)
    {v v' : Paths (Word I)} {d e : v ⟶ v'} (iso : Isotopy d e) :
    (Paths.lift
      ({ obj _ := SingleObj.star _
         map := fun {_ _} t => Multiplicative.ofAdd
           (t.gen.degree B (κ + D.wordWeight t.left)) } :
        Word I ⥤q SingleObj (Multiplicative ℚ))).map d =
    (Paths.lift
      ({ obj _ := SingleObj.star _
         map := fun {_ _} t => Multiplicative.ofAdd
           (t.gen.degree B (κ + D.wordWeight t.left)) } :
        Word I ⥤q SingleObj (Multiplicative ℚ))).map e := by
  induction iso with
  | refl _ => rfl
  | symm _ h => exact h.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | comp _ _ h₁ h₂ => rw [Functor.map_comp, Functor.map_comp, h₁, h₂]
  | exchange u c w g g' s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄ =>
    -- Replacing the bottom of `g` by its top does not affect the weight to the left of `g'`.
    have weight_eq : D.wordWeight (u ++ g.top ++ c) = D.wordWeight (u ++ g.bottom ++ c) := by
      simp only [Generator.wordWeight_top, Matrix.RootDatum.wordWeight_append]
    obtain ⟨left₁, gen₁, -⟩ := h₁
    obtain ⟨left₂, gen₂, -⟩ := h₂
    obtain ⟨left₃, gen₃, -⟩ := h₃
    obtain ⟨left₄, gen₄, -⟩ := h₄
    -- Each of the two pieces has the same degree in both drawings.
    have same : s₁.gen.degree B (κ + D.wordWeight s₁.left) =
        s₄.gen.degree B (κ + D.wordWeight s₄.left) := by
      rw [left₁, gen₁, left₄, gen₄]
    have same' : s₂.gen.degree B (κ + D.wordWeight s₂.left) =
        s₃.gen.degree B (κ + D.wordWeight s₃.left) := by
      rw [left₂, gen₂, left₃, gen₃, weight_eq]
    have swap : ∀ m n m' n' : ℚ, n = n' → m = m' →
        Multiplicative.ofAdd n * (Multiplicative.ofAdd m * 1) =
          Multiplicative.ofAdd m' * (Multiplicative.ofAdd n' * 1) := by
      rintro m n _ _ rfl rfl
      rw [mul_one, mul_one, mul_comm]
    have total := swap _ _ _ _ same' same
    exact total

/-- For a fixed weight `κ` of the far-left region, the degree as a functor into the additive
group `ℚ`. A slice is sent to the degree of its piece, computed with the weight just to the left
of the piece. -/
def degreeFunctor (B : D.SymmetrizedForm) (κ : X) : DiagramCategory I ⥤
    SingleObj (Multiplicative ℚ) :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := fun _ => SingleObj.star _
        map := fun {_ _} t =>
          Multiplicative.ofAdd (t.gen.degree B (κ + D.wordWeight t.left)) })
    (fun _ _ _ _ hiso => map_degree_of_isotopy B κ hiso)

/-- The degree of a diagram whose far-left region has weight `κ`, that is, the degrees of its
elementary pieces added up. -/
def degree (B : D.SymmetrizedForm) (κ : X) {v w : Word I}
    (d : DiagramCategory.mk v ⟶ DiagramCategory.mk w) : ℚ :=
  Multiplicative.toAdd ((degreeFunctor B κ).map d)

/-! ### Pairs as 1-morphisms, combinations of diagrams as 2-morphisms -/

variable (D) in
/-- The pairs that lead from the weight `κ` on the far left to the weight `ξ` on the far right,
recorded by their sequences. -/
abbrev OneMorphism (κ ξ : X) : Type _ :=
  {p : Word I // κ + D.wordWeight p = ξ}

/-- A sequence `p` placed right of the weight `κ`, as a 1-morphism that ends at the weight this
determines on the far right. -/
def OneMorphism.ofWord (κ : X) (p : Word I) :
    OneMorphism D κ (κ + D.wordWeight p) :=
  ⟨p, rfl⟩

/-- Composition of 1-morphisms: concatenate the sequences, with that of the first on the left. -/
def OneMorphism.comp {κ ξ ζ : X} (p : OneMorphism D κ ξ) (q : OneMorphism D ξ ζ) :
    OneMorphism D κ ζ :=
  ⟨p.1 ++ q.1, by
    rw [Matrix.RootDatum.wordWeight_append, ← add_assoc]
    exact (congrArg (· + D.wordWeight q.1) p.2).trans q.2⟩

/-- The identity 1-morphism of `κ`, which has no letters. -/
def OneMorphism.id (κ : X) : OneMorphism D κ κ :=
  ⟨[], add_zero κ⟩

/-- The 1-morphism `Eⱼ` with the single letter `j`; it adds `αⱼ` to the weight. -/
def OneMorphism.E (j : I) (κ : X) : OneMorphism D κ (κ + D.simpleRoot j) :=
  ⟨[(j, 1)], by
    simp [Matrix.RootDatum.signedRoot, Matrix.RootDatum.wordWeight_singleton]⟩

/-- The 1-morphism `Fⱼ` with the single letter `-j`; it subtracts `αⱼ` from the weight. -/
def OneMorphism.F (j : I) (κ : X) : OneMorphism D κ (κ - D.simpleRoot j) :=
  ⟨[(j, -1)], by
    simp [sub_eq_add_neg, Matrix.RootDatum.wordWeight_singleton, Matrix.RootDatum.signedRoot]⟩

variable (D) in
/-- The category whose objects are the pairs from `κ` to `ξ` and whose morphisms are the diagrams
between them. The far-left region of each diagram has weight `κ`, the far-right one `ξ`.

Convention: the part defined is auxiliary to the 2-morphisms: the KL diagrams of which they are the formal combinations; the `k`-linear combinations are `KLR.HomCategory`. -/
abbrev BlankHomCategory (κ ξ : X) : Type _ :=
  InducedCategory (DiagramCategory I) fun p : OneMorphism D κ ξ => DiagramCategory.mk p.1

variable (D) in
/-- The `k`-linear category with the pairs from `κ` to `ξ` as objects and formal combinations of
diagrams as morphisms. -/
abbrev HomCategory (k : Type*) [CommRing k] (κ ξ : X) : Type _ :=
  Free k (BlankHomCategory D κ ξ)

variable (k : Type*) [CommRing k]

/-- A 2-morphism from `p` to `q` is a `k`-linear combination of diagrams that have `p` on the
bottom line and `q` on the top line. -/
abbrev TwoMorphism {κ ξ : X} (p q : OneMorphism D κ ξ) : Type _ :=
  Free.of k (C := BlankHomCategory D κ ξ) p ⟶ Free.of k q

variable {k}

/-- The functor that places the vertical strands of `p` to the left of a diagram. -/
def BlankHomCategory.whiskerLeft {κ ξ ρ : X} (p : OneMorphism D κ ξ) :
    BlankHomCategory D ξ ρ ⥤ BlankHomCategory D κ ρ where
  obj q := p.comp q
  map d := InducedCategory.homMk ((DiagramCategory.whiskerLeft p.1).map d.hom)
  map_id _ := InducedCategory.hom_ext ((DiagramCategory.whiskerLeft p.1).map_id _)
  map_comp _ _ := InducedCategory.hom_ext ((DiagramCategory.whiskerLeft p.1).map_comp _ _)

/-- The functor that places the vertical strands of `q` to the right of a diagram. -/
def BlankHomCategory.whiskerRight {μ ξ ζ : X} (q : OneMorphism D ξ ζ) :
    BlankHomCategory D μ ξ ⥤ BlankHomCategory D μ ζ where
  obj p := p.comp q
  map d := InducedCategory.homMk ((DiagramCategory.whiskerRight q.1).map d.hom)
  map_id _ := InducedCategory.hom_ext ((DiagramCategory.whiskerRight q.1).map_id _)
  map_comp _ _ := InducedCategory.hom_ext ((DiagramCategory.whiskerRight q.1).map_comp _ _)

/-- Horizontal composition of 2-morphisms, the bilinear extension of juxtaposition; `β` is drawn
to the right of `α`. -/
def TwoMorphism.hcomp {κ ξ ζ : X} {p p' : OneMorphism D κ ξ} {q q' : OneMorphism D ξ ζ}
    (β : TwoMorphism k q q') (α : TwoMorphism k p p') :
    TwoMorphism k (p.comp q) (p'.comp q') :=
  α.sum fun d c => β.sum fun d' c' =>
    Finsupp.single (InducedCategory.homMk (tensorHom d.hom d'.hom)) (c * c')

/-- The submodule of the 2-morphisms in which only diagrams of degree `r` occur. -/
def TwoMorphism.gradedPiece (B : D.SymmetrizedForm) {κ ξ : X}
    (p q : OneMorphism D κ ξ) (r : ℚ) : Submodule k (TwoMorphism k p q) :=
  Finsupp.supported k k {d | degree B κ d.hom = r}

/-! ### The free 2-category -/

/-- Weights, as the objects of the free KLR 2-category with coefficients in `A`. -/
@[nolint unusedArguments]
def UTilde.Obj (E : C.RootDatum X Y) (A : Type*) [CommRing A] : Type _ :=
  X

instance :
    CategoryStruct (UTilde.Obj D k) where
  Hom κ ξ := OneMorphism (X := X) D κ ξ
  id κ := OneMorphism.id (X := X) κ
  comp p q := OneMorphism.comp (X := X) p q

instance (κ ξ : UTilde.Obj D k) : Category (κ ⟶ ξ) :=
  inferInstanceAs (Category (HomCategory D k (X := X) κ ξ))

instance (κ ξ : UTilde.Obj D k) : Preadditive (κ ⟶ ξ) :=
  inferInstanceAs (Preadditive (HomCategory D k (X := X) κ ξ))

instance (κ ξ : UTilde.Obj D k) : Linear k (κ ⟶ ξ) :=
  inferInstanceAs (Linear k (HomCategory D k (X := X) κ ξ))

namespace BlankHomCategory

variable {κ ξ ζ τ : X}

theorem whiskerLeft_id : whiskerLeft (ρ := ξ) (OneMorphism.id (D := D) κ) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun p => Subtype.ext (List.nil_append p.1))
    fun p q d => ?_
  refine InducedCategory.hom_ext ?_
  refine (Functor.congr_hom (whisker_nil _) d.hom).trans ?_
  simp only [InducedCategory.eqToHom_hom, InducedCategory.comp_hom]
  rfl

theorem whiskerRight_id : whiskerRight (μ := κ) (OneMorphism.id (D := D) ξ) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun p => Subtype.ext (List.append_nil p.1))
    fun p q d => ?_
  refine InducedCategory.hom_ext ?_
  refine (Functor.congr_hom (whisker_nil _) d.hom).trans ?_
  simp only [InducedCategory.eqToHom_hom, InducedCategory.comp_hom]
  rfl

theorem whiskerLeft_comp (a : OneMorphism D κ ξ) (b : OneMorphism D ξ ζ) :
    whiskerLeft (ρ := τ) (a.comp b) = whiskerLeft b ⋙ whiskerLeft a := by
  refine CategoryTheory.Functor.ext (fun p => Subtype.ext (List.append_assoc a.1 b.1 p.1))
    fun p q d => ?_
  refine InducedCategory.hom_ext ?_
  refine (Functor.congr_hom (DiagramCategory.whiskerLeft_append a.1 b.1) d.hom).trans ?_
  simp only [InducedCategory.eqToHom_hom, InducedCategory.comp_hom]
  rfl

theorem whiskerRight_comp (a : OneMorphism D ξ ζ) (b : OneMorphism D ζ τ) :
    whiskerRight (μ := κ) (a.comp b) = whiskerRight a ⋙ whiskerRight b := by
  refine CategoryTheory.Functor.ext
    (fun p => Subtype.ext (List.append_assoc p.1 a.1 b.1).symm) fun p q d => ?_
  refine InducedCategory.hom_ext ?_
  refine (Functor.congr_hom (DiagramCategory.whiskerRight_append a.1 b.1) d.hom).trans ?_
  simp only [InducedCategory.eqToHom_hom, InducedCategory.comp_hom]
  rfl

theorem whiskerLeft_comp_whiskerRight (a : OneMorphism D κ ξ) (b : OneMorphism D ζ τ) :
    whiskerLeft a ⋙ whiskerRight b = whiskerRight b ⋙ whiskerLeft a := by
  refine CategoryTheory.Functor.ext (fun p => Subtype.ext (List.append_assoc a.1 p.1 b.1))
    fun p q d => ?_
  refine InducedCategory.hom_ext ?_
  refine (Functor.congr_hom
    (DiagramCategory.whiskerLeft_comp_whiskerRight a.1 b.1) d.hom).trans ?_
  simp only [InducedCategory.eqToHom_hom, InducedCategory.comp_hom]
  rfl

end BlankHomCategory

instance : Bicategory (UTilde.Obj D k) where
  whiskerLeft := fun p _ _ α => Free.mapHom (BlankHomCategory.whiskerLeft p).map α
  whiskerRight := fun α q => Free.mapHom (k := k) (BlankHomCategory.whiskerRight q).map α
  associator := fun p q r => eqToIso (Subtype.ext (List.append_assoc p.1 q.1 r.1))
  leftUnitor := fun p => eqToIso (Subtype.ext (List.nil_append p.1))
  rightUnitor := fun p => eqToIso (Subtype.ext (List.append_nil p.1))
  whiskerLeft_id := fun p q => Free.mapHom_map_id (BlankHomCategory.whiskerLeft p) q
  whiskerLeft_comp := fun p _ _ _ α β =>
    Free.mapHom_map_comp (BlankHomCategory.whiskerLeft p) α β
  id_whiskerRight := fun p q => Free.mapHom_map_id (BlankHomCategory.whiskerRight q) p
  comp_whiskerRight := fun α β q =>
    Free.mapHom_map_comp (BlankHomCategory.whiskerRight q) α β
  id_whiskerLeft := fun α => by
    refine (Free.mapHom_congr_functor BlankHomCategory.whiskerLeft_id α).trans ?_
    erw [Free.mapHom_id]
    rfl
  comp_whiskerLeft := fun p q _ _ α => by
    refine (Free.mapHom_congr_functor (BlankHomCategory.whiskerLeft_comp p q) α).trans ?_
    erw [Free.mapHom_mapHom]
    rfl
  whiskerRight_id := fun α => by
    refine (Free.mapHom_congr_functor BlankHomCategory.whiskerRight_id α).trans ?_
    erw [Free.mapHom_id]
    rfl
  whiskerRight_comp := fun α q r => by
    refine (Free.mapHom_congr_functor (BlankHomCategory.whiskerRight_comp q r) α).trans ?_
    erw [Free.mapHom_mapHom]
    rfl
  whisker_assoc := fun p _ _ α r => by
    refine ((Free.mapHom_mapHom (BlankHomCategory.whiskerLeft p).map
      (BlankHomCategory.whiskerRight r).map α).trans (Free.mapHom_congr_functor
        (BlankHomCategory.whiskerLeft_comp_whiskerRight p r) α)).trans ?_
    erw [Free.mapHom_mapHom]
    rfl
  whisker_exchange := fun {κ ξ ζ p p' q q'} α β =>
    Free.mapHom_interchange (k := k) (B := BlankHomCategory (X := X) D κ ζ)
      (A₁ := BlankHomCategory (X := X) D ξ ζ) (A₂ := BlankHomCategory (X := X) D κ ξ)
      (X := q) (X' := q') (Y := p) (Y' := p')
      (BlankHomCategory.whiskerLeft p).map (BlankHomCategory.whiskerRight q').map
      (BlankHomCategory.whiskerRight q).map (BlankHomCategory.whiskerLeft p').map
      (fun d e => InducedCategory.hom_ext (DiagramCategory.interchange e.hom d.hom)) β α
  pentagon := fun p q r s => by
    simp only [eqToIso.hom]
    erw [Free.mapHom_map_eqToHom, Free.mapHom_map_eqToHom,
      eqToHom_trans, eqToHom_trans, eqToHom_trans]
    all_goals
      refine Subtype.ext ?_
      exact List.append_assoc _ _ _
  triangle := fun p q => by
    simp only [eqToIso.hom]
    erw [Free.mapHom_map_eqToHom,
      Free.mapHom_map_eqToHom, eqToHom_trans]
    rfl
    all_goals
      refine Subtype.ext ?_
      first
        | exact List.append_assoc _ _ _
        | exact List.append_nil _
        | exact List.nil_append _

instance :
    Bicategory.Strict (UTilde.Obj D k) where
  id_comp p := Subtype.ext (List.nil_append p.1)
  comp_id p := Subtype.ext (List.append_nil p.1)
  assoc p q r := Subtype.ext (List.append_assoc p.1 q.1 r.1)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance UTilde.Obj.linearBicategory :
    BicategoryLinear k (UTilde.Obj D k) where
  whiskerLeft_add := fun _ _ _ _ _ => Free.mapHom_add _ _ _
  whiskerLeft_smul _ _ _ c α := Finsupp.mapDomain_smul c α
  add_whiskerRight α β _ := Free.mapHom_add _ α β
  smul_whiskerRight c α _ := Finsupp.mapDomain_smul c α

variable (D k) in
/-- The free KLR 2-category `Ũ` over `k`, packaged as a single value: the type of weights together
with its strict 2-category structure. The 1-morphisms `κ → ξ` are the KL pairs having `L = κ` and
`R = ξ`, and they compose by juxtaposition. The 2-morphisms between two pairs are the formal
`k`-linear combinations of KL diagrams, which compose by stacking and by juxtaposition. Read as a
type, `Ũ` is the type of its objects. -/
abbrev UTilde : Bundled fun W : Type _ =>
    {T : FoamCat.LinearTwoCategoryStr k W //
      let _ := T.bicategory
      Bicategory.Strict W} :=
  ⟨UTilde.Obj D k,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance⟩

/-! ### Generators of the 2-morphisms -/

variable (D k)

/-- The 2-morphism `y : Fᵢ → Fᵢ`, a single dot on a downward strand coloured `i`. -/
def dot (i : I) (κ : X) :
    TwoMorphism k (OneMorphism.F (D := D) i κ) (OneMorphism.F i κ) :=
  Finsupp.single
    (InducedCategory.homMk (Generator.dot (i, -1)).hom) 1

/-- The 2-morphism `ψ`: two downward strands cross, the one coloured `i` starting at the bottom
left and the one coloured `j` at the bottom right. -/
def crossing (i j : I) (κ : X) :
    TwoMorphism k
      (OneMorphism.ofWord (D := D) κ [(i, -1), (j, -1)])
      ⟨[(j, -1), (i, -1)],
        congrArg (fun w => κ + w)
          (Generator.crossing (i, -1) (j, -1) |>.wordWeight_top D)⟩ :=
  Finsupp.single
    (InducedCategory.homMk (Generator.crossing (i, -1) (j, -1)).hom) 1

/-- The cup of colour `i` drawn in the region of weight `κ`; the sign `s` is the orientation of
its left end. -/
def cup (i : I) (s : ℤˣ) (κ : X) :
    TwoMorphism k
      (⟨[], add_zero κ⟩ : OneMorphism D κ κ)
      ⟨(Generator.cup i s).top,
        congrArg (fun w => κ + w) (Generator.cup i s |>.wordWeight_top D)
          |>.trans (add_zero κ)⟩ :=
  Finsupp.single
    (InducedCategory.homMk (Generator.cup i s).hom) 1

/-- The cap of colour `i` drawn in the region of weight `κ`; the sign `s` is the orientation of
its left end. -/
def cap (i : I) (s : ℤˣ) (κ : X) :
    TwoMorphism k
      (⟨(Generator.cap i s).bottom,
        congrArg (fun w => κ + w) (Generator.cap i s |>.wordWeight_top D |>.symm)
          |>.trans (add_zero κ)⟩ : OneMorphism D κ κ)
      ⟨[], add_zero κ⟩ :=
  Finsupp.single
    (InducedCategory.homMk (Generator.cap i s).hom) 1

end KLR
