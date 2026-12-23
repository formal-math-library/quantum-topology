/-
Diagrammatic presentation, by generators and relations, of the Khovanov-Lauda-Rouquier
two-category.
-/
import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The 2-category of Khovanov, Lauda and Rouquier

The 2-morphisms of the free two-category `KLR.UTilde` are linear combinations of diagrams.  Here
we pass to its quotient by the relations in §2.2 of Webster, *Knot invariants and higher
representation theory*.

* `KLR.InIdeal` and `KLR.twoIdeal` describe the two-sided ideal that a family of local relations
  generates under every vertical and horizontal composition.
* The relations come in groups.  `KLR.AdjunctionRelation` has the zigzags, the cyclicity of dots
  and the pitchforks.  `KLR.BubbleRelation` and `KLR.InversionRelation` concern bubbles, also the
  fake ones.  `KLR.CurlRelation`, `KLR.DoubleCrossingRelation` and `KLR.MixedRelation` concern
  strands of opposite orientations, and `KLR.QuiverHeckeRelation` strands of equal orientation.
* `KLR.uRelations` collects all of these, and `KLR.U` is the resulting quotient, which is a strict
  `k`-linear 2-category.
-/

noncomputable section

open CategoryTheory

namespace CategoryTheory.Free

variable {k : Type*} [CommRing k]
variable {C C' : Type*} [Category C] [Category C'] {p q : C} {p' q' : C'}

/-- Extending a map of morphisms linearly preserves subtraction. -/
theorem mapHom_sub (F : (p ⟶ q) → (p' ⟶ q')) (x y : Free.of k p ⟶ Free.of k q) :
    mapHom F (x - y) = mapHom F x - mapHom F y :=
  Finsupp.mapDomain_sub

/-- The linear extension of a map of morphisms, bundled as a `k`-linear map. -/
def mapHomLinear (F : (p ⟶ q) → (p' ⟶ q')) :
    (Free.of k p ⟶ Free.of k q) →ₗ[k] (Free.of k p' ⟶ Free.of k q') :=
  { toFun := mapHom F, map_add' := mapHom_add F, map_smul' := Finsupp.mapDomain_smul }

end CategoryTheory.Free

namespace KLR

variable {I X Y : Type*}
variable [AddCommGroup X] [AddCommGroup Y]
variable {C : Matrix I I ℤ} {D : C.RootDatum X Y}
variable {k : Type*} [CommRing k]

/-! ### Linear combinations of diagrams with fixed ends -/

/-- Linear combinations over `K` of the blank diagrams that go from the word `s` at the bottom to
the word `t` at the top. -/
abbrev LocalHom (K : Type*) [CommRing K] (s t : Word I) : Type _ :=
  Free.of K (DiagramCategory.mk s) ⟶ Free.of K (DiagramCategory.mk t)

/-- The combination consisting of a single diagram, taken once. -/
abbrev lin (K : Type*) [CommRing K] {w w' : Word I}
    (d : DiagramCategory.mk w ⟶ DiagramCategory.mk w') : LocalHom K w w' :=
  Finsupp.single d 1

/-- The diagram with one generator `x`, vertical strands `l` to its left and vertical strands `r`
to its right. -/
abbrev gAt (l : Word I) (x : Generator I) (r : Word I) :
    DiagramCategory.mk (l ++ x.bottom ++ r) ⟶ DiagramCategory.mk (l ++ x.top ++ r) :=
  Slice.hom ⟨l, x, r, rfl, rfl⟩

/-- The same one-generator diagram, where the bottom and top words are given in advance and are
checked to be the right ones. -/
abbrev gBetween {w w' : Word I} (l : Word I) (x : Generator I) (r : Word I)
    (hb : l ++ x.bottom ++ r = w := by simp [Generator.bottom])
    (ht : l ++ x.top ++ r = w' := by simp [Generator.top]) : DiagramCategory.mk w ⟶
      DiagramCategory.mk w' := Slice.hom ⟨l, x, r, hb, ht⟩

/-- The strand labelled `c` carrying a given number of dots, with `l` to its left and `r` to its
right. -/
def dotsOn (l : Word I) (c : I × ℤˣ) (r : Word I) :
    ℕ → (DiagramCategory.mk (l ++ [c] ++ r) ⟶ DiagramCategory.mk (l ++ [c] ++ r))
  | 0 => 𝟙 _
  | n + 1 => dotsOn l c r n ≫ gAt l (.dot c) r

/-- The downward strand of colour `c` carrying `m` dots, with `l` to its left and `r` to its
right. -/
def dotsAt (l : Word I) (c : I) (r : Word I) (m : ℕ) :
    DiagramCategory.mk (l ++ [(c, -1)] ++ r) ⟶ DiagramCategory.mk (l ++ [(c, -1)] ++ r) :=
  dotsOn l (c, -1) r m

/-- The circle of colour `c` whose downward half carries the given number of dots.  The downward
half is on the right when the Boolean is `true`, and on the left when it is `false`. -/
def bubble (c : I) :
    Bool → ℕ → (DiagramCategory.mk ([] : Word I) ⟶ DiagramCategory.mk [])
  | true, n => (Generator.cup c 1).hom ≫ dotsAt [(c, 1)] c [] n ≫ (Generator.cap c 1).hom
  | false, n =>
    (Generator.cup c (-1)).hom ≫ dotsAt [] c [(c, - -1)] n ≫ (Generator.cap c (-1)).hom

/-- Two parallel strands of colours `p` and `q` and common orientation `o` (`1` is up, `-1` is
down), decorated by `f (y₁, y₂)`, where `y₁` and `y₂` are the dots on the first and the second
strand. -/
def polyDots (o : ℤˣ) (p q : I) (f : MvPolynomial (Fin 2) k) :
    LocalHom k [(p, o), (q, o)] [(p, o), (q, o)] :=
  ∑ x ∈ f.support, f.coeff x • lin k (w := [(p, o), (q, o)]) (w' := [(p, o), (q, o)])
    (dotsOn [] (p, o) [(q, o)] (x 0) ≫ dotsOn [(p, o)] (q, o) [] (x 1))

/-- Three parallel strands of colours `p`, `q`, `p` and common orientation `o`, decorated by the
divided difference `(f (y₁, y₂) - f (y₃, y₂)) / (y₁ - y₃)`.  A monomial `u ^ a * v ^ b` of `f`
contributes the terms `y₁ ^ (a - 1 - c) y₂ ^ b y₃ ^ c` with `c < a`. -/
def braidCorrection (o : ℤˣ) (p q : I) (f : MvPolynomial (Fin 2) k) :
    LocalHom k [(p, o), (q, o), (p, o)] [(p, o), (q, o), (p, o)] :=
  ∑ x ∈ f.support, ∑ c ∈ Finset.range (x 0), f.coeff x •
    lin k (w := [(p, o), (q, o), (p, o)]) (w' := [(p, o), (q, o), (p, o)])
      (dotsOn [] (p, o) [(q, o), (p, o)] (x 0 - 1 - c) ≫
        dotsOn [(p, o)] (q, o) [(p, o)] (x 1) ≫ dotsOn [(p, o), (q, o)] (p, o) [] c)

/-! ### Bubbles, real and fake -/

/-- How many dots give a bubble in the region `κ` degree zero: `-⟨α_c^∨, κ⟩ - 1` in the case `true`
and `⟨α_c^∨, κ⟩ - 1` in the case `false`.  This integer can be negative. -/
def bubbleDots (D : C.RootDatum X Y) (κ : X) (c : I) :
    Bool → ℤ
  | true => -D.pairing (D.simpleCoroot c) κ - 1
  | false => D.pairing (D.simpleCoroot c) κ - 1

/-- For a sequence `z` of combinations of closed diagrams, the coefficients of the power series
inverse to `1 + ∑_{n ≥ 1} z n tⁿ`, computed recursively. -/
def seriesInverse (z : ℕ → LocalHom k ([] : Word I) []) :
    ℕ → LocalHom k ([] : Word I) []
  | 0 => 𝟙 _
  | n + 1 => -∑ l : Fin (n + 1), seriesInverse z l ≫ z (n + 1 - l)
termination_by n => n
decreasing_by exact l.isLt

/-- The bubble lying `n` steps above degree zero.  It should carry `bubbleDots D κ c o + n` dots,
and is the actual circle if this is a natural number.  Otherwise it is a fake bubble, defined as
the `tⁿ`-coefficient of the inverse of the series formed by the oppositely oriented circles. -/
def bubbleSeries (D : C.RootDatum X Y) (κ : X) (c : I) (o : Bool) (n : ℕ) :
    LocalHom k ([] : Word I) [] :=
  if 0 ≤ bubbleDots D κ c o + n then
    lin k (bubble c o (bubbleDots D κ c o + n).toNat)
  else
    seriesInverse (fun l => lin k (bubble c (!o) (bubbleDots D κ c (!o) + l).toNat)) n

/-! ### The ideal generated by local relations -/

/-- Membership in the ideal generated by the relations `R`, for combinations of diagrams whose
far-left region has the weight given first.  It is the smallest linear family containing `R` that
is preserved when diagrams are stacked below or above and when strands are placed on the left or
on the right. -/
inductive InIdeal (D : C.RootDatum X Y) (R : X → ∀ {s t : Word I}, LocalHom k s t → Prop) :
    X → ∀ {w : Word I} {w' : Word I}, LocalHom k w w' → Prop
  /-- Every relation of `R` belongs to the ideal. -/
  | rel {κ : X} {s t : Word I} {x : LocalHom k s t} (hx : R κ x) : InIdeal D R κ x
  /-- The zero combination belongs to the ideal. -/
  | zero {κ : X} {s t : Word I} : InIdeal D R κ (0 : LocalHom k s t)
  /-- The ideal is closed under addition. -/
  | add {κ : X} {s t : Word I} {x y : LocalHom k s t}
      (hx : InIdeal D R κ x) (hy : InIdeal D R κ y) : InIdeal D R κ (x + y)
  /-- The ideal is closed under scalars. -/
  | smul {κ : X} {s t : Word I} (r : k) {x : LocalHom k s t}
      (hx : InIdeal D R κ x) : InIdeal D R κ (r • x)
  /-- One may stack a diagram underneath. -/
  | compLeft {κ : X} {q s t : Word I} (d : DiagramCategory.mk q ⟶ DiagramCategory.mk s)
      {x : LocalHom k s t} (hx : InIdeal D R κ x) : InIdeal D R κ (lin k d ≫ x)
  /-- One may stack a diagram on top. -/
  | compRight {κ : X} {s t q : Word I} (d : DiagramCategory.mk t ⟶ DiagramCategory.mk q)
      {x : LocalHom k s t} (hx : InIdeal D R κ x) : InIdeal D R κ (x ≫ lin k d)
  /-- One may place strands on the left; the far-left weight then changes by theirs. -/
  | whiskerLeft {κ : X} {s t : Word I} (l : Word I) {x : LocalHom k s t}
      (hx : InIdeal D R (κ + D.wordWeight l) x) :
      InIdeal D R κ
        (Free.mapHom (DiagramCategory.whiskerLeft l).map x : LocalHom k (l ++ s) (l ++ t))
  /-- One may place strands on the right. -/
  | whiskerRight {κ : X} {s t : Word I} (r : Word I) {x : LocalHom k s t}
      (hx : InIdeal D R κ x) :
      InIdeal D R κ
        (Free.mapHom (DiagramCategory.whiskerRight r).map x : LocalHom k (s ++ r) (t ++ r))

section Ideal

variable {R : X → ∀ {s t : Word I}, LocalHom k s t → Prop}

variable (D R) in
/-- For a fixed far-left weight and fixed end words, the members of the ideal form a submodule. -/
def localIdeal (κ : X) (s t : Word I) : Submodule k (LocalHom k s t) where
  carrier := {z | InIdeal D R κ z}
  add_mem' := .add
  zero_mem' := .zero
  smul_mem' _ _ hz := .smul _ hz

/-- Stacking any linear combination of diagrams underneath stays in the ideal. -/
theorem InIdeal.comp_below {κ : X} {q s t : Word I} (lower : LocalHom k q s)
    {x : LocalHom k s t} (hx : InIdeal D R κ x) : InIdeal D R κ (lower ≫ x) := by
  induction lower using Finsupp.induction_linear with
  | zero =>
    erw [Limits.zero_comp]
    exact .zero
  | add y z ihy ihz =>
    erw [Preadditive.add_comp]
    exact .add ihy ihz
  | single e c =>
    rw [← Finsupp.smul_single_one e c]
    erw [Linear.smul_comp]
    exact .smul c (.compLeft e hx)

/-- Stacking any linear combination of diagrams on top stays in the ideal. -/
theorem InIdeal.comp_above {κ : X} {s t q : Word I} (upper : LocalHom k t q)
    {x : LocalHom k s t} (hx : InIdeal D R κ x) : InIdeal D R κ (x ≫ upper) := by
  induction upper using Finsupp.induction_linear with
  | zero =>
    erw [Limits.comp_zero]
    exact .zero
  | add y z ihy ihz =>
    erw [Preadditive.comp_add]
    exact .add ihy ihz
  | single e c =>
    rw [← Finsupp.smul_single_one e c]
    erw [Linear.comp_smul]
    exact .smul c (.compRight e hx)

variable (k) in
/-- The linear map that erases the weights of the regions and leaves blank diagrams. -/
def forgetWeights {κ τ : X} (p q : OneMorphism D κ τ) :
    TwoMorphism k p q →ₗ[k] LocalHom k p.1 q.1 :=
  Free.mapHomLinear (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom

variable (R) in
/-- The 2-morphisms from `p` to `q` whose underlying blank combination lies in the ideal. -/
def twoIdeal {κ τ : X} (p q : OneMorphism D κ τ) : Submodule k (TwoMorphism k p q) :=
  (localIdeal D R κ p.1 q.1).comap (forgetWeights k p q)

/-- Erasing the weights of a vertical composite gives the composite of the erased factors. -/
theorem mapHom_hom_comp {κ τ : X} {p q r : OneMorphism D κ τ} (x : TwoMorphism k p q)
    (y : TwoMorphism k q r) :
    Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom (x ≫ y) =
      (Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom x :
          LocalHom k p.1 q.1) ≫
        Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom y :=
  Free.mapHom_map_comp (inducedFunctor fun o : OneMorphism D κ τ => DiagramCategory.mk o.1) x y

/-- Precomposing a member of the ideal with any 2-morphism gives a member of the ideal. -/
theorem comp_mem_twoIdeal_left {κ τ : X} {p q r : OneMorphism D κ τ} (y : TwoMorphism k p q)
    {x : TwoMorphism k q r} (hx : x ∈ twoIdeal R q r) :
    y ≫ x ∈ twoIdeal R p r := by
  change InIdeal D R κ (Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom _)
  rw [mapHom_hom_comp]
  refine InIdeal.comp_below _ ?_
  exact hx

/-- Postcomposing a member of the ideal with any 2-morphism gives a member of the ideal. -/
theorem comp_mem_twoIdeal_right {κ τ : X} {p q r : OneMorphism D κ τ} (y : TwoMorphism k q r)
    {x : TwoMorphism k p q} (hx : x ∈ twoIdeal R p q) :
    x ≫ y ∈ twoIdeal R p r := by
  change InIdeal D R κ (Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom _)
  rw [mapHom_hom_comp]
  refine InIdeal.comp_above _ ?_
  exact hx

/-- Whiskering by a 1-morphism on the left preserves the ideal. -/
theorem whiskerLeft_mem_twoIdeal {κ τ σ : X} (o : OneMorphism D κ τ)
    {p q : OneMorphism D τ σ} {x : TwoMorphism k p q} (hx : x ∈ twoIdeal R p q) :
    Free.mapHom (BlankHomCategory.whiskerLeft o).map x ∈
      twoIdeal R (o.comp p) (o.comp q) := by
  obtain ⟨l, rfl⟩ := o
  have erased : InIdeal D R (κ + D.wordWeight l)
      (Free.mapHom (C := BlankHomCategory D (κ + D.wordWeight l) σ)
        InducedCategory.Hom.hom x) := hx
  have placed := InIdeal.whiskerLeft l erased
  erw [Free.mapHom_mapHom] at placed
  change InIdeal D R κ (Free.mapHom (C := BlankHomCategory D κ σ) InducedCategory.Hom.hom _)
  erw [Free.mapHom_mapHom]
  exact placed

/-- Whiskering by a 1-morphism on the right preserves the ideal. -/
theorem whiskerRight_mem_twoIdeal {κ τ σ : X} (o : OneMorphism D τ σ)
    {p q : OneMorphism D κ τ} {x : TwoMorphism k p q} (hx : x ∈ twoIdeal R p q) :
    Free.mapHom (BlankHomCategory.whiskerRight o).map x ∈
      twoIdeal R (p.comp o) (q.comp o) := by
  have erased : InIdeal D R κ
      (Free.mapHom (C := BlankHomCategory D κ τ) InducedCategory.Hom.hom x) := hx
  have placed := InIdeal.whiskerRight o.1 erased
  erw [Free.mapHom_mapHom] at placed
  change InIdeal D R κ (Free.mapHom (C := BlankHomCategory D κ σ) InducedCategory.Hom.hom _)
  erw [Free.mapHom_mapHom]
  exact placed

end Ideal

/-! ### The defining relations -/

/-- In the pitchfork relation a strand `(q, o')` slides past a cap or cup of colour `p`, whose left
end is oriented by `o`.  This is the coefficient of the left side: `t q p` if `o` and `o'` are both
`1`, and one otherwise. -/
def pitchforkLeft {F : D.SymmetrizedForm} (Q : QParameters F k) (p q : I) (o o' : ℤˣ) : k :=
  if o' = 1 ∧ o = 1 then Q.t q p else 1

/-- The coefficient of the right side of the pitchfork relation: `t q p` if `o' = 1` and `o = -1`,
and one otherwise. -/
def pitchforkRight {F : D.SymmetrizedForm} (Q : QParameters F k) (p q : I) (o o' : ℤˣ) : k :=
  if o' = 1 ∧ o = -1 then Q.t q p else 1

/-- The pitchfork relations (2.2a) and (2.2b) and their mirror images: a strand `(q, o')` slides past
a cap or cup of colour `p`. The scalar `t q p` appears when the sliding strand points up, and no
scalar appears when it points down. -/
inductive PitchforkRelation {F : D.SymmetrizedForm}
    (P : QParameters F k) : ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- Sliding past a cap. -/
  | cap (p q : I) (o o' : ℤˣ) : PitchforkRelation P
      (pitchforkLeft P p q o o' • lin k
          ((gBetween [] (.crossing (p, o) (q, o')) [(p, -o)] : DiagramCategory.mk
              [(p, o), (q, o'), (p, -o)] ⟶ DiagramCategory.mk [(q, o'), (p, o), (p, -o)]) ≫
            (gBetween [(q, o')] (.cap p o) [] : _ ⟶ DiagramCategory.mk [(q, o')])) -
        pitchforkRight P p q o o' • lin k
          ((gBetween [(p, o)] (.crossing (q, o') (p, -o)) [] : DiagramCategory.mk
              [(p, o), (q, o'), (p, -o)] ⟶ DiagramCategory.mk [(p, o), (p, -o), (q, o')]) ≫
            (gBetween [] (.cap p o) [(q, o')] : _ ⟶ DiagramCategory.mk [(q, o')])))
  /-- Sliding past a cup. -/
  | cup (p q : I) (o o' : ℤˣ) : PitchforkRelation P
      (pitchforkLeft P p q o o' • lin k
          ((gBetween [(q, o')] (.cup p o) [] : DiagramCategory.mk
              [(q, o')] ⟶ DiagramCategory.mk [(q, o'), (p, o), (p, -o)]) ≫
            (gBetween [] (.crossing (q, o') (p, o)) [(p, -o)] : _ ⟶ DiagramCategory.mk
              [(p, o), (q, o'), (p, -o)])) -
        pitchforkRight P p q o o' • lin k
          ((gBetween [] (.cup p o) [(q, o')] : DiagramCategory.mk
              [(q, o')] ⟶ DiagramCategory.mk [(p, o), (p, -o), (q, o')]) ≫
            (gBetween [(p, o)] (.crossing (p, -o) (q, o')) [] : _ ⟶ DiagramCategory.mk
              [(p, o), (q, o'), (p, -o)])))

/-- The relations saying that caps and cups are the units and counits of a biadjunction, and that
dots and crossings respect it. They consist of the two zigzag identities for each orientation, the
cyclicity of the dot (rotating a downward dot by a half turn, in either direction, yields the
upward dot), and the pitchfork relations with their scalars. -/
inductive AdjunctionRelation {F : D.SymmetrizedForm}
    (P : QParameters F k) : ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- Straightening a zigzag that has its cup on the right of the strand coming in. -/
  | zigzagLeft (c : I) (o : ℤˣ) : AdjunctionRelation P
      (lin k
          ((gBetween [(c, o)] (.cup c (-o)) [] : DiagramCategory.mk
              [(c, o)] ⟶ DiagramCategory.mk [(c, o), (c, -o), (c, o)]) ≫
            (gBetween [] (.cap c o) [(c, o)] : _ ⟶ DiagramCategory.mk [(c, o)])) -
        lin k (𝟙 _))
  /-- Straightening a zigzag that has its cup on the left of the strand coming in. -/
  | zigzagRight (c : I) (o : ℤˣ) : AdjunctionRelation P
      (lin k
          ((gBetween [] (.cup c o) [(c, o)] : DiagramCategory.mk
              [(c, o)] ⟶ DiagramCategory.mk [(c, o), (c, -o), (c, o)]) ≫
            (gBetween [(c, o)] (.cap c (-o)) [] : _ ⟶ DiagramCategory.mk [(c, o)])) -
        lin k (𝟙 _))
  /-- The upward dot is the first zigzag with a downward dot on its middle strand. -/
  | dotCyclic (c : I) : AdjunctionRelation P
      (lin k
          ((gBetween [(c, 1)] (.cup c (-1)) [] : DiagramCategory.mk
              [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
            gAt [(c, 1)] (.dot (c, -1)) [(c, 1)] ≫
            (gBetween [] (.cap c 1) [(c, 1)] : DiagramCategory.mk
              [(c, 1), (c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1)])) -
        lin k (gBetween [] (.dot (c, 1)) [] : DiagramCategory.mk
          [(c, 1)] ⟶ DiagramCategory.mk [(c, 1)]))
  /-- The upward dot is also the second zigzag with a downward dot on its middle strand. -/
  | dotCyclicRight (c : I) : AdjunctionRelation P
      (lin k
          ((gBetween [] (.cup c 1) [(c, 1)] : DiagramCategory.mk
              [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
            gAt [(c, 1)] (.dot (c, -1)) [(c, 1)] ≫
            (gBetween [(c, 1)] (.cap c (-1)) [] : DiagramCategory.mk
              [(c, 1), (c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1)])) -
        lin k (gBetween [] (.dot (c, 1)) [] : DiagramCategory.mk
          [(c, 1)] ⟶ DiagramCategory.mk [(c, 1)]))
  /-- The pitchfork relations belong to this group. -/
  | pitchfork {s t : Word I} {x : LocalHom k s t} (hx : PitchforkRelation P x) :
      AdjunctionRelation P x

/-- The values of single bubbles of degree at most zero: a bubble of negative degree is zero, and
one of degree zero is the empty diagram. -/
inductive BubbleRelation (F : D.SymmetrizedForm) : X → ∀ {s t : Word I}, LocalHom k s t → Prop
  /-- A bubble of negative degree is zero. -/
  | neg (κ : X) (c : I) (o : Bool) (n : ℕ) (hd : degree F κ (bubble c o n) < 0) :
      BubbleRelation F κ (lin k (bubble c o n))
  /-- A bubble of degree zero is the empty diagram. -/
  | zero (κ : X) (c : I) (o : Bool) (n : ℕ) (hd : degree F κ (bubble c o n) = 0) :
      BubbleRelation F κ (lin k (bubble c o n) - lin k (𝟙 _))

/-- The map from the strands `p q` to the strands `q p`, with common orientation `o`, that is the
identity if `p = q` and zero otherwise. It plays the role of a Kronecker delta. -/
def crossingIdentity (o : ℤˣ) (p q : I) :
    LocalHom k [(p, o), (q, o)] [(q, o), (p, o)] :=
  open scoped Classical in
  if h : p = q then lin k (eqToHom (by rw [h])) else 0

/-- The factor by which a crossing of strands `p` and `q` with common orientation `o` is multiplied
in the quiver Hecke relations. It is `1` for downward strands. An upward crossing is a half turn of
a downward one up to the pitchfork scalars, and this makes its factor `-1` if `p = q` and `t p q`
otherwise. -/
def crossingScalar {F : D.SymmetrizedForm} (Q : QParameters F k)
    (o : ℤˣ) (p q : I) : k :=
  open scoped Classical in
  if o = 1 then (if p = q then -1 else Q.t p q) else 1

/-- The crossing that represents the quiver Hecke generator: the strands `p` and `q`, both oriented
by `o`, cross between the words `l` and `r`, and the result is scaled by `KLR.crossingScalar`. -/
abbrev heckeCrossing {F : D.SymmetrizedForm} (Q : QParameters F k)
    (o : ℤˣ) (l : Word I) (p q : I) (r : Word I) {w w' : Word I}
    (hb : l ++ [(p, o), (q, o)] ++ r = w := by simp)
    (ht : l ++ [(q, o), (p, o)] ++ r = w' := by simp) : LocalHom k w w' :=
  crossingScalar Q o p q •
    lin k (gBetween l (.crossing (p, o) (q, o)) r hb ht)

/-- The quiver Hecke relations (2.6), for strands of one common orientation, so that they involve
either only the `Eᵢ` or only the `Fᵢ`. Let `ψ` stand for `KLR.heckeCrossing` and `yₘ` for a dot on
the `m`-th strand from the left, and let the rightmost factor of a product be the lowest diagram.
For strands of colours `i` and `j` the relations read `y₂ψ - ψy₁ = δᵢⱼ`, `y₁ψ - ψy₂ = -δᵢⱼ` and
`ψψ = Qᵢⱼ(y₁, y₂)`. For three strands, `ψ₂ψ₁ψ₂ - ψ₁ψ₂ψ₁` is the divided difference of `Qᵢⱼ` if the
colours are `i, j, i` with `i ≠ j`, and is zero in all other cases.

Convention: all orientations of a crossing are generators; for `ψ` the downward crossing is taken as it is and the upward one times `-1` for `i = j` and `tᵢⱼ` for `i ≠ j`, as its rotation by the pitchfork relations requires. -/
inductive QuiverHeckeRelation {F : D.SymmetrizedForm}
    (P : QParameters F k) : ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- A dot passes the crossing on the strand whose bottom end is on the left. -/
  | slideLeft (o : ℤˣ) (p q : I) : QuiverHeckeRelation P
      (((heckeCrossing P o [] p q [] : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) ≫
          lin k (gAt [(q, o)] (.dot (p, o)) []) : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) -
        (lin k (gAt [] (.dot (p, o)) [(q, o)]) : LocalHom k [(p, o), (q, o)] [(p, o), (q, o)]) ≫
          (heckeCrossing P o [] p q [] : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) -
        crossingIdentity o p q)
  /-- A dot passes the crossing on the strand whose bottom end is on the right. -/
  | slideRight (o : ℤˣ) (p q : I) : QuiverHeckeRelation P
      (((heckeCrossing P o [] p q [] : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) ≫
          lin k (gAt [] (.dot (q, o)) [(p, o)]) : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) -
        (lin k (gAt [(p, o)] (.dot (q, o)) []) : LocalHom k [(p, o), (q, o)] [(p, o), (q, o)]) ≫
          (heckeCrossing P o [] p q [] : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) +
        crossingIdentity o p q)
  /-- A double crossing is the polynomial `Q p q` evaluated at the dots of its strands. -/
  | quadratic (o : ℤˣ) (p q : I) : QuiverHeckeRelation P
      ((heckeCrossing P o [] p q [] : LocalHom k [(p, o), (q, o)] [(q, o), (p, o)]) ≫
          heckeCrossing P o [] q p [] - polyDots o p q (P.Q p q))
  /-- The braid relation holds when the outer colours differ or all three colours are equal. -/
  | braid (o : ℤˣ) (p q r : I) (hne : ¬(p = r ∧ p ≠ q)) : QuiverHeckeRelation P
      ((heckeCrossing P o [(p, o)] q r [] :
          LocalHom k [(p, o), (q, o), (r, o)] [(p, o), (r, o), (q, o)]) ≫
          (heckeCrossing P o [] p r [(q, o)] : LocalHom k _ [(r, o), (p, o), (q, o)]) ≫
          (heckeCrossing P o [(r, o)] p q [] : LocalHom k _ [(r, o), (q, o), (p, o)]) -
        (heckeCrossing P o [] p q [(r, o)] :
          LocalHom k [(p, o), (q, o), (r, o)] [(q, o), (p, o), (r, o)]) ≫
          (heckeCrossing P o [(q, o)] p r [] : LocalHom k _ [(q, o), (r, o), (p, o)]) ≫
          (heckeCrossing P o [] q r [(p, o)] : LocalHom k _ [(r, o), (q, o), (p, o)]))
  /-- If the colours are `p, q, p` with `p ≠ q`, the braid relation has a correction term. -/
  | braidCorr (o : ℤˣ) (p q : I) (hne : p ≠ q) : QuiverHeckeRelation P
      ((heckeCrossing P o [(p, o)] q p [] :
          LocalHom k [(p, o), (q, o), (p, o)] [(p, o), (p, o), (q, o)]) ≫
          (heckeCrossing P o [] p p [(q, o)] : LocalHom k _ [(p, o), (p, o), (q, o)]) ≫
          (heckeCrossing P o [(p, o)] p q [] : LocalHom k _ [(p, o), (q, o), (p, o)]) -
        (heckeCrossing P o [] p q [(p, o)] :
          LocalHom k [(p, o), (q, o), (p, o)] [(q, o), (p, o), (p, o)]) ≫
          (heckeCrossing P o [(q, o)] p p [] : LocalHom k _ [(q, o), (p, o), (p, o)]) ≫
          (heckeCrossing P o [] q p [(p, o)] : LocalHom k _ [(p, o), (q, o), (p, o)]) -
        braidCorrection o p q (P.Q p q))

/-- Relation (2.3b): the generating series of the bubbles of one orientation, real and fake, is
inverse to the generating series for the other orientation. -/
inductive InversionRelation (D : C.RootDatum X Y) : X → ∀ {s t : Word I}, LocalHom k s t → Prop
  /-- In positive degree `n + 1` the coefficient of the product is zero. -/
  | coeff (κ : X) (c : I) (n : ℕ) : InversionRelation D κ
      (∑ m ∈ Finset.range (n + 2),
        bubbleSeries (k := k) D κ c true m ≫ bubbleSeries D κ c false (n + 1 - m))

/-- The curl relations (2.4a) and (2.4b) for a strand of colour `c`, with the weight on the far left
fixed. Both are expressed by the sum over `a + b = -1` of a cap or cup with `a` dots times a bubble
with `b` dots, the bubble being fake if `b` is negative. The crossing followed by a cap is minus
this sum; the cup followed by a crossing is plus this sum. -/
inductive CurlRelation (D : C.RootDatum X Y) : X → ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- Resolving a crossing that is closed by a cap. -/
  | cap (κ : X) (c : I) : CurlRelation D κ
      (lin k
          ((gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
              [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
            (gBetween [] (.cap c 1) [] : _ ⟶ DiagramCategory.mk [])) +
        ∑ m ∈ Finset.range (D.pairing (D.simpleCoroot c) κ + 1).toNat,
          lin k (w := [(c, -1), (c, 1)]) (w' := [])
            ((dotsAt [] c [(c, 1)] ((D.pairing (D.simpleCoroot c) κ).toNat - m) :
                DiagramCategory.mk [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
              (gBetween [] (.cap c (-1)) [] : _ ⟶ DiagramCategory.mk [])) ≫
          bubbleSeries D κ c true m)
  /-- Resolving a crossing that is closed by a cup. -/
  | cup (κ : X) (c : I) : CurlRelation D κ
      (lin k
          ((gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
              [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
            (gBetween [] (.crossing (c, -1) (c, 1)) [] : _ ⟶ DiagramCategory.mk
              [(c, 1), (c, -1)])) -
        ∑ m ∈ Finset.range (1 - D.pairing (D.simpleCoroot c) κ).toNat,
          bubbleSeries D κ c false m ≫
          lin k (w := []) (w' := [(c, 1), (c, -1)])
            ((gBetween [] (.cup c 1) [] : DiagramCategory.mk
                [] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
              dotsAt [(c, 1)] c [] ((-D.pairing (D.simpleCoroot c) κ).toNat - m)))

/-- Relations (2.4c) and (2.4d), for strands of one colour `c`, where `κ` is the far-left weight.
Two parallel strands of opposite orientation equal the negative of their double crossing plus a
sum of terms, each made of a cap with dots, a bubble and a cup with dots.  The three numbers of
dots add up to `-2`, and a bubble with a negative number of dots is fake. -/
inductive DoubleCrossingRelation
    (D : C.RootDatum X Y) : X → ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- The strands are downward, upward from left to right. -/
  | doubleLeft (κ : X) (c : I) :
      DoubleCrossingRelation D κ (lin k (𝟙 (DiagramCategory.mk [(c, -1), (c, 1)])) + lin k
          ((gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
              [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
            (gBetween [] (.crossing (c, 1) (c, -1)) [] : _ ⟶ DiagramCategory.mk
              [(c, -1), (c, 1)])) -
        ∑ a ∈ Finset.range (D.pairing (D.simpleCoroot c) κ).toNat,
          ∑ b ∈ Finset.range ((D.pairing (D.simpleCoroot c) κ).toNat - a),
            lin k (w := [(c, -1), (c, 1)]) (w' := [])
              ((dotsAt [] c [(c, 1)] a : DiagramCategory.mk
                  [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
                (gBetween [] (.cap c (-1)) [] : _ ⟶
                  DiagramCategory.mk [])) ≫ bubbleSeries D κ c true b ≫
            lin k (w := []) (w' := [(c, -1), (c, 1)])
              ((gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
                  [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫ dotsAt [] c [(c, 1)]
                ((D.pairing (D.simpleCoroot c) κ).toNat - 1 - a - b)))
  /-- The strands are upward, downward from left to right. -/
  | doubleRight (κ : X) (c : I) :
      DoubleCrossingRelation D κ (lin k (𝟙 (DiagramCategory.mk [(c, 1), (c, -1)])) + lin k
          ((gBetween [] (.crossing (c, 1) (c, -1)) [] : DiagramCategory.mk
              [(c, 1), (c, -1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
            (gBetween [] (.crossing (c, -1) (c, 1)) [] : _ ⟶ DiagramCategory.mk
              [(c, 1), (c, -1)])) -
        ∑ a ∈ Finset.range (-D.pairing (D.simpleCoroot c) κ).toNat,
          ∑ b ∈ Finset.range ((-D.pairing (D.simpleCoroot c) κ).toNat - a),
            lin k (w := [(c, 1), (c, -1)]) (w' := [])
              ((dotsAt [(c, 1)] c [] a : DiagramCategory.mk
                  [(c, 1), (c, -1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
                (gBetween [] (.cap c 1) [] : _ ⟶
                  DiagramCategory.mk [])) ≫ bubbleSeries D κ c false b ≫
            lin k (w := []) (w' := [(c, 1), (c, -1)])
              ((gBetween [] (.cup c 1) [] : DiagramCategory.mk
                  [] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫ dotsAt [(c, 1)] c []
                ((-D.pairing (D.simpleCoroot c) κ).toNat - 1 - a - b)))

/-- Relations (2.5), for distinct colours `p` and `q` read from the left at the bottom.  A double
crossing of two strands of opposite orientation can be pulled straight at the cost of a scalar:
`Q.t p q` if the upward strand is the left one (2.5a), `Q.t q p` if it is the right one (2.5b). -/
inductive MixedRelation {F : D.SymmetrizedForm}
    (Q : QParameters F k) : ∀ {w w' : Word I}, LocalHom k w w' → Prop
  /-- Left strand upward, right strand downward. -/
  | upLeft (p q : I) (hne : p ≠ q) :
      MixedRelation Q (lin k
          ((gBetween [] (.crossing (p, 1) (q, -1)) [] : DiagramCategory.mk
              [(p, 1), (q, -1)] ⟶ DiagramCategory.mk [(q, -1), (p, 1)]) ≫
            (gBetween [] (.crossing (q, -1) (p, 1)) [] : _ ⟶ DiagramCategory.mk
              [(p, 1), (q, -1)])) -
        Q.t p q • lin k (𝟙 _))
  /-- Left strand downward, right strand upward. -/
  | upRight (p q : I) (hne : p ≠ q) :
      MixedRelation Q (lin k
          ((gBetween [] (.crossing (p, -1) (q, 1)) [] : DiagramCategory.mk
              [(p, -1), (q, 1)] ⟶ DiagramCategory.mk [(q, 1), (p, -1)]) ≫
            (gBetween [] (.crossing (q, 1) (p, -1)) [] : _ ⟶ DiagramCategory.mk
              [(p, -1), (q, 1)])) -
        Q.t q p • lin k (𝟙 _))

/-- What Webster's displays (2.2) to (2.5) impose when the far-left weight is `κ`: pitchforks with
their scalars, inversion of the bubble series, curls and double crossings in one colour, and
double crossings of opposite strands in two colours. -/
def FigureRelations {F : D.SymmetrizedForm}
    (Q : QParameters F k) (κ : X) {s t : Word I} (x : LocalHom k s t) : Prop :=
  PitchforkRelation Q x ∨ InversionRelation D κ x ∨ CurlRelation D κ x ∨
    DoubleCrossingRelation D κ x ∨ MixedRelation Q x

/-- The full list of relations defining `U`, for the far-left weight `κ`.  It consists of the
biadjunction relations together with cyclicity of dots and pitchforks, the bubble relations, the
quiver Hecke relations for upward and for downward strands, and the displays (2.2) to (2.5). -/
def uRelations {F : D.SymmetrizedForm}
    (Q : QParameters F k) (κ : X) {s t : Word I} (x : LocalHom k s t) : Prop :=
  AdjunctionRelation Q x ∨ BubbleRelation F κ x ∨ QuiverHeckeRelation Q x ∨ FigureRelations Q κ x

/-! ### The quotient two-category -/

section U

variable {S : D.SymmetrizedForm}
variable (P : QParameters S k)

/-- The congruence on 2-morphisms: `x` and `y` are related if `x - y` lies in the two-sided ideal
that the relations generate. -/
def uHomRel (κ ξ : X) :
    HomRel (HomCategory D k κ ξ) :=
  fun s t x y => x - y ∈ twoIdeal (uRelations P) s t

instance (κ ξ : X) :
    Congruence (uHomRel P κ ξ) where
  equivalence :=
    { refl := fun a => by
        change a - a ∈ _
        rw [sub_self a]
        exact zero_mem _
      symm := fun {a b} hab => by
        change b - a ∈ _
        rw [show b - a = -(a - b) from (neg_sub a b).symm]
        exact neg_mem hab
      trans := fun {a b c} hab hbc => by
        change a - c ∈ _
        rw [show a - c = (a - b) + (b - c) from (sub_add_sub_cancel a b c).symm]
        exact add_mem hab hbc }
  comp_left := by
    intro _ _ _ p q q' hq
    change p ≫ q - p ≫ q' ∈ _
    rw [← Preadditive.comp_sub]
    exact comp_mem_twoIdeal_left _ hq
  comp_right := by
    intro _ _ _ p p' q hp
    change p ≫ q - p' ≫ q ∈ _
    rw [← Preadditive.sub_comp]
    exact comp_mem_twoIdeal_right _ hp

/-- Sums of related 2-morphisms are related. -/
theorem uHomRel_add (κ ξ : X) ⦃s t : HomCategory D k κ ξ⦄
    (x x' y y' : s ⟶ t) (hx : uHomRel P κ ξ x x')
    (hy : uHomRel P κ ξ y y') : uHomRel P κ ξ (x + y) (x' + y') := by
  change (x + y) - (x' + y') ∈ _
  rw [show (x + y) - (x' + y') = (x - x') + (y - y') from add_sub_add_comm _ _ _ _]
  exact add_mem hx hy

/-- Scalar multiples of related 2-morphisms are related. -/
theorem uHomRel_smul (κ ξ : X) (z : k)
    ⦃s t : HomCategory D k κ ξ⦄ (x x' : s ⟶ t) (hx : uHomRel P κ ξ x x') :
    uHomRel P κ ξ (z • x) (z • x') := by
  change z • x - z • x' ∈ _
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ hx

/-- The hom-category of `U` from `κ` to `ξ`: its objects are the 1-morphisms, its maps the
2-morphisms modulo the relations. -/
abbrev UHomCategory (κ ξ : X) : Type _ := CategoryTheory.Quotient (uHomRel P κ ξ)

instance UHomCategory.category (κ ξ : X) :
    Category (UHomCategory P κ ξ) := CategoryTheory.Quotient.category (uHomRel P κ ξ)

/-- The projection that sends a 2-morphism of the free two-category to its class. -/
abbrev UHomCategory.functor (κ ξ : X) :
    HomCategory D k κ ξ ⥤ UHomCategory P κ ξ := CategoryTheory.Quotient.functor (uHomRel P κ ξ)

instance UHomCategory.preadditive (κ ξ : X) :
    Preadditive (UHomCategory P κ ξ) :=
  CategoryTheory.Quotient.preadditive
    (uHomRel P κ ξ) (uHomRel_add P κ ξ)

instance UHomCategory.functor_additive (κ ξ : X) :
    (UHomCategory.functor P κ ξ).Additive :=
  CategoryTheory.Quotient.functor_additive
    (uHomRel P κ ξ) (uHomRel_add P κ ξ)

instance UHomCategory.linear (κ ξ : X) :
    Linear k (UHomCategory P κ ξ) :=
  CategoryTheory.Quotient.linear k
    (uHomRel P κ ξ) (uHomRel_smul P κ ξ)

/-- The functor between free hom-categories that puts the 1-morphism `u` on the left. -/
def HomCategory.whiskerLeft {κ ξ : X} (ζ : X)
    (u : OneMorphism D κ ξ) : HomCategory D k ξ ζ ⥤ HomCategory D k κ ζ :=
  Bicategory.precomp
    (B := UTilde.Obj D k) ζ u

/-- The functor between free hom-categories that puts the 1-morphism `v` on the right. -/
def HomCategory.whiskerRight (κ : X) {ξ ζ : X}
    (v : OneMorphism D ξ ζ) : HomCategory D k κ ξ ⥤ HomCategory D k κ ζ :=
  Bicategory.postcomp
    (B := UTilde.Obj D k) κ v

/-- Whiskering with `u` on the left, as a functor on the quotient hom-categories. -/
def UHomCategory.whiskerLeft {κ ξ : X} (ζ : X)
    (u : OneMorphism D κ ξ) : UHomCategory P ξ ζ ⥤ UHomCategory P κ ζ :=
  CategoryTheory.Quotient.lift _
    (HomCategory.whiskerLeft ζ u ⋙ UHomCategory.functor P κ ζ)
    fun _ _ _ _ hrel => CategoryTheory.Quotient.sound _ (by
      have hmem := whiskerLeft_mem_twoIdeal u hrel
      erw [Free.mapHom_sub] at hmem
      exact hmem)

/-- Whiskering with `v` on the right, as a functor on the quotient hom-categories. -/
def UHomCategory.whiskerRight (κ : X) {ξ ζ : X}
    (v : OneMorphism D ξ ζ) : UHomCategory P κ ξ ⥤ UHomCategory P κ ζ :=
  CategoryTheory.Quotient.lift _
    (HomCategory.whiskerRight κ v ⋙ UHomCategory.functor P κ ζ)
    fun _ _ _ _ hrel => CategoryTheory.Quotient.sound _ (by
      have hmem := whiskerRight_mem_twoIdeal v hrel
      erw [Free.mapHom_sub] at hmem
      exact hmem)

/-- The type of objects of `KLR.U`, which is the weight lattice. -/
@[nolint unusedArguments]
def UObj : QParameters S k → Type _ := fun _ => X

instance :
    CategoryStruct (UObj P) where
  Hom κ ξ := UHomCategory (X := X) P κ ξ
  id κ := ⟨OneMorphism.id (D := D) (X := X) κ⟩
  comp p q := ⟨OneMorphism.comp p.as q.as⟩

instance (κ ξ : UObj P) :
    Category (κ ⟶ ξ) := UHomCategory.category (X := X) P κ ξ

instance (κ ξ : UObj P) :
    Preadditive (κ ⟶ ξ) := UHomCategory.preadditive (X := X) P κ ξ

instance (κ ξ : UObj P) :
    Linear k (κ ⟶ ξ) := UHomCategory.linear (X := X) P κ ξ

/-- Functors carry a composite of three maps to the composite of the three images. -/
theorem map_eq_three {A A' : Type*} [Category A]
    [Category A'] (G : A ⥤ A') {w x y z : A}
    {θ : w ⟶ z} {f : w ⟶ x} {g : x ⟶ y}
    {h : y ⟶ z} (hθ : θ = f ≫ g ≫ h) : G.map θ =
      G.map f ≫ G.map g ≫ G.map h := by
  subst hθ
  simp only [G.map_comp]

instance :
    Bicategory (UObj P) where
  homCategory κ ξ := UHomCategory.category (X := X) P κ ξ
  whiskerLeft {_ _ ρ} f {_ _} η := (UHomCategory.whiskerLeft P ρ f.as).map η
  whiskerRight {μ _ _ _ _} η h := (UHomCategory.whiskerRight P μ h.as).map η
  associator p q r :=
    (UHomCategory.functor P _ _).mapIso <|
      Bicategory.associator (B := UTilde.Obj D k) p.as q.as r.as
  leftUnitor p :=
    (UHomCategory.functor P _ _).mapIso <|
      Bicategory.leftUnitor (B := UTilde.Obj D k) p.as
  rightUnitor p :=
    (UHomCategory.functor P _ _).mapIso <|
      Bicategory.rightUnitor (B := UTilde.Obj D k) p.as
  whiskerLeft_id := fun _ _ => CategoryTheory.Functor.map_id _ _
  whiskerLeft_comp := fun _ _ _ _ _ _ => CategoryTheory.Functor.map_comp _ _ _
  id_whiskerLeft {_ _ _ _} η := by
    induction η using CategoryTheory.Quotient.induction with | h x =>
      exact map_eq_three
        (UHomCategory.functor P _ _) (Bicategory.id_whiskerLeft (B := UTilde.Obj D k) x)
  comp_whiskerLeft := fun {_ _ _ _} p q {_ _} η => by
    induction η using CategoryTheory.Quotient.induction with | h x =>
      exact map_eq_three
        (UHomCategory.functor P _ _)
        (Bicategory.comp_whiskerLeft (B := UTilde.Obj D k) p.as q.as x)
  id_whiskerRight := fun _ _ => CategoryTheory.Functor.map_id _ _
  comp_whiskerRight := fun _ _ _ => CategoryTheory.Functor.map_comp _ _ _
  whiskerRight_id {_ _ _ _} η := by
    induction η using CategoryTheory.Quotient.induction with | h x =>
      exact map_eq_three
        (UHomCategory.functor P _ _) (Bicategory.whiskerRight_id (B := UTilde.Obj D k) x)
  whiskerRight_comp := fun {_ _ _ _ _ _} η p q => by
    induction η using CategoryTheory.Quotient.induction with | h x =>
      exact map_eq_three
        (UHomCategory.functor P _ _)
        (Bicategory.whiskerRight_comp (B := UTilde.Obj D k) x p.as q.as)
  whisker_assoc := fun {_ _ _ _} p {_ _} η q => by
    induction η using CategoryTheory.Quotient.induction with | h x =>
      exact map_eq_three
        (UHomCategory.functor P _ _)
        (Bicategory.whisker_assoc (B := UTilde.Obj D k) p.as x q.as)
  whisker_exchange := fun {_ _ _ _ _ _ _} η θ => by
    induction η using CategoryTheory.Quotient.induction with | h x =>
    induction θ using CategoryTheory.Quotient.induction with | h y =>
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg
        (UHomCategory.functor P _ _).map
        (Bicategory.whisker_exchange (B := UTilde.Obj D k) x y))
      |>.trans (CategoryTheory.Functor.map_comp _ _ _)
  pentagon p q r s := by
    exact (map_eq_three (UHomCategory.functor P _ _) rfl).symm.trans ((congrArg
      (UHomCategory.functor P _ _).map (Bicategory.pentagon
      (B := UTilde.Obj D k) p.as q.as r.as s.as)).trans (CategoryTheory.Functor.map_comp _ _ _))
  triangle p q := by
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg
      (UHomCategory.functor P _ _).map
      (Bicategory.triangle (B := UTilde.Obj D k) p.as q.as))

instance :
    Bicategory.Strict (UObj P) where
  id_comp p := congrArg CategoryTheory.Quotient.mk
    (Bicategory.Strict.id_comp (B := UTilde.Obj D k) p.as)
  comp_id p := congrArg CategoryTheory.Quotient.mk
    (Bicategory.Strict.comp_id (B := UTilde.Obj D k) p.as)
  assoc p q r := congrArg CategoryTheory.Quotient.mk
    (Bicategory.Strict.assoc (B := UTilde.Obj D k) p.as q.as r.as)
  leftUnitor_eqToIso p := Iso.ext
    ((congrArg (fun t => ((UHomCategory.functor P _ _).mapIso t).hom)
      (Bicategory.Strict.leftUnitor_eqToIso (B := UTilde.Obj D k) p.as)).trans
      (eqToHom_map (UHomCategory.functor P (X := X) _ _)
        (Bicategory.Strict.id_comp (B := UTilde.Obj D k) p.as)))
  rightUnitor_eqToIso p := Iso.ext
    ((congrArg (fun t => ((UHomCategory.functor P _ _).mapIso t).hom)
      (Bicategory.Strict.rightUnitor_eqToIso (B := UTilde.Obj D k) p.as)).trans
      (eqToHom_map (UHomCategory.functor P (X := X) _ _)
        (Bicategory.Strict.comp_id (B := UTilde.Obj D k) p.as)))
  associator_eqToIso p q r := Iso.ext
    ((congrArg (fun t => ((UHomCategory.functor P _ _).mapIso t).hom)
      (Bicategory.Strict.associator_eqToIso (B := UTilde.Obj D k) p.as q.as r.as)).trans
      (eqToHom_map (UHomCategory.functor P (X := X) _ _)
        (Bicategory.Strict.assoc (B := UTilde.Obj D k) p.as q.as r.as)))

/-- Whiskering in `KLR.U` is `k`-linear in the 2-morphism, on the left as well as on the right.  This
is inherited from the linear combinations of diagrams that represent the classes. -/
instance UObj.linearBicategory :
    BicategoryLinear k (UObj P) where
  whiskerLeft_add := fun p _ _ η θ => by
    obtain ⟨x⟩ := η
    obtain ⟨y⟩ := θ
    refine
      congrArg (UHomCategory.functor (X := X) P _ _).map <|
        Free.mapHom_add (BlankHomCategory.whiskerLeft p.as).map x y
  whiskerLeft_smul := fun p _ _ z η => by
    obtain ⟨x⟩ := η
    refine
      congrArg (UHomCategory.functor (X := X) P _ _).map <|
        Finsupp.mapDomain_smul z x
  add_whiskerRight := fun η θ q => by
    obtain ⟨x⟩ := η
    obtain ⟨y⟩ := θ
    refine
      congrArg (UHomCategory.functor (X := X) P _ _).map <|
        Free.mapHom_add (BlankHomCategory.whiskerRight q.as).map x y
  smul_whiskerRight := fun z η q => by
    obtain ⟨x⟩ := η
    refine
      congrArg (UHomCategory.functor (X := X) P _ _).map <|
        Finsupp.mapDomain_smul z x

end U

/-- The Khovanov-Lauda-Rouquier 2-category `U`: the quotient of the free 2-category `KLR.UTilde` by
the two-sided ideal generated by `KLR.uRelations`.  Its objects are the weights, its 1-morphisms are
the words in the `Eᵢ` and `Fᵢ`, and its 2-morphisms are linear combinations of diagrams, taken
modulo the ideal.  Like `KLR.UTilde`, it is given as a type of objects bundled with a strict
`k`-linear 2-category structure.

See more: webster-knot-invariants-higher-rep p.9
See more: webster-knot-invariants-higher-rep p.10
See more: webster-knot-invariants-higher-rep p.9
Convention: crossings of all orientations are generators; `tⱼᵢ` sits on pitchforks with `j` upward; (2.5) has `tᵢⱼ` for `i` up, `j` down; the E-word relations are the half turns of the F-word ones, which the printed pitchforks scale: `tᵢⱼ tⱼᵢ ψψ = Qᵢⱼ`, identity terms with opposite signs. -/
abbrev U {F : D.SymmetrizedForm} (R : QParameters F k) :
    Bundled fun T : Type _ => { W : FoamCat.LinearTwoCategoryStr k T //
      let _ := W.bicategory
      Bicategory.Strict T } :=
  ⟨UObj R, ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩⟩

end KLR
