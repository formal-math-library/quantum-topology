/-
Tests of `RibbonGraphB` and `RibbonGraphB.Colouring`.
-/
import Canon.RibbonGraph.Graph
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.CategoryTheory.OrderedGroupCat
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Lemmas.RibbonGraph.FullTwist
import Canon.Lemmas.RibbonGraph.GluedPieces
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.Witness
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for ribbon graphs and their colourings

* Every base of a ribbon is of exactly one kind: free, a base of an annulus, or attached at one
  place of one base of one coupon; the count that follows; configurations that no ribbon graph
  has.
* Examples: a ribbon, an annulus, an annulus beside a coupon with a ribbon on each base, a coupon
  with a ribbon leaving and coming back to its bottom base, a coupon with any ribbons; their
  free bases.
* The pieces glued along their attached bases: the correspondence with `RibbonGraph`, the glued
  space, the bands with their transverse direction, the order along coupons, the agreement of
  directions and colours.
* Diagrams: a graph with a coupon, with the free bases on the faces of the cube; a single annulus;
  two framings of one embedded ribbon, with the same graph.
* Iterated tensor products: small values, concatenation in a strict category, the product of a
  list in a monoid.
* Colours of coupons: the objects carried by the bases of the coupons of the examples, the
  evaluation as a colour, the dual space for vector spaces; a ribbon parametrised the other way
  contributes the same object; every morphism between the objects of the two bases colours the
  coupon of a corolla; without coupons a colouring is a family of colours of the ribbons; the
  direction of the colour of a coupon, colours of ribbons that extend to no colouring, and the
  colourings of a corolla with a ribbon directed downwards, in the category of an ordered
  abelian group.
-/

namespace RibbonGraphB

open CategoryTheory MonoidalCategory

universe v u

/-- In a ribbon graph the two bases of an annulus are attached to no coupon. -/
theorem not_isFree_of_annular (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (e : Bool)
    (h : Γ.annular r = true) : ¬ Γ.IsFree (r, e) := by
  intro hf
  exact Bool.noConfusion (h.symm.trans hf.1)

namespace GraphSanity

/-! ### Every base is attached at most once -/

/-- The free bases, two for each annulus, and the places of attachment to coupons of a ribbon
graph are together twice as many as its ribbons: every base of a ribbon is counted once. -/
theorem bases_count (Γ : RibbonGraphB) :
    {b | Γ.IsFree b}.ncard + 2 * {r | Γ.annular r = true}.ncard +
      ∑ c, ∑ top, (Γ.legs c top).length = 2 * Γ.ribbons :=
  Γ.ncard_isFree_add_two_mul_ncard_annular_add_sum_length_legs

/-- A base of a ribbon is free, or a base of an annulus, or attached to a coupon. -/
theorem isFree_or_annular_or_attached (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) :
    Γ.IsFree b ∨ Γ.annular b.1 = true ∨ ∃ c top, b ∈ Γ.legs c top :=
  Γ.isFree_or_annular_or_mem_legs b

/-- No ribbon graph has a base of a ribbon attached to both bases of a coupon. -/
theorem no_base_on_both_bases :
    ¬ ∃ (Γ : RibbonGraphB) (c : Fin Γ.coupons) (b : Fin Γ.ribbons × Bool),
      b ∈ Γ.legs c true ∧ b ∈ Γ.legs c false := by
  rintro ⟨Γ, c, b, h, h'⟩
  exact Bool.noConfusion (Γ.eq_of_mem_legs h h').2

/-- No ribbon graph has a base of a ribbon attached to two coupons. -/
theorem no_base_on_two_coupons :
    ¬ ∃ (Γ : RibbonGraphB) (c c' : Fin Γ.coupons) (top top' : Bool) (b : Fin Γ.ribbons × Bool),
      c ≠ c' ∧ b ∈ Γ.legs c top ∧ b ∈ Γ.legs c' top' := by
  rintro ⟨Γ, c, c', top, top', b, hc, h, h'⟩
  exact hc (Γ.eq_of_mem_legs h h').1

/-- No ribbon graph has a base of a ribbon attached at two places of a base of a coupon. -/
theorem no_base_attached_twice :
    ¬ ∃ (Γ : RibbonGraphB) (c : Fin Γ.coupons) (top : Bool) (b : Fin Γ.ribbons × Bool),
      List.Sublist [b, b] (Γ.legs c top) := by
  rintro ⟨Γ, c, top, b, h⟩
  have h1 := (Γ.legs_nodup c top).sublist h
  simp at h1

/-- No ribbon graph has an annulus with a base attached to a coupon. -/
theorem no_annulus_on_coupon :
    ¬ ∃ (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (e : Bool) (c : Fin Γ.coupons) (top : Bool),
      Γ.annular r = true ∧ (r, e) ∈ Γ.legs c top := by
  rintro ⟨Γ, r, e, c, top, h, h'⟩
  exact Γ.annular_not_leg r e c top h h'

/-! ### Examples -/

/-- Both bases of a single ribbon are free. -/
theorem strandGraph_isFree (d : Bool) (b : Fin 1 × Bool) : (strandGraph d).IsFree b :=
  ⟨rfl, fun c => c.elim0⟩

/-- No base of a single annulus is free. -/
theorem annulusGraph_not_isFree (d : Bool) (b : Fin 1 × Bool) : ¬ (annulusGraph d).IsFree b :=
  fun h => Bool.noConfusion h.1

/-- The free bases of `sampleGraph` are the bottom base of the ribbon below the coupon and the
top base of the ribbon above it. -/
theorem sampleGraph_isFree (b : Fin 3 × Bool) :
    sampleGraph.IsFree b ↔ b = (1, false) ∨ b = (2, true) := by
  have key : sampleGraph.IsFree b ↔ (![true, false, false] b.1 = false ∧
      ∀ (_ : Fin 1) (top : Bool),
        b ∉ (if top then [((2 : Fin 3), false)] else [((1 : Fin 3), true)])) := Iff.rfl
  rw [key]
  obtain ⟨r, e⟩ := b
  fin_cases r <;> cases e <;> simp

/-- The graph `sampleGraph` has three ribbons, one of them an annulus, and two places of
attachment, so two free bases: the count of `bases_count` reads `2 + 2 * 1 + 2 = 2 * 3`. -/
theorem sampleGraph_count :
    {b : Fin 3 × Bool | sampleGraph.IsFree b}.ncard = 2 ∧
      {r : Fin 3 | sampleGraph.annular r = true}.ncard = 1 ∧
      ∑ c : Fin 1, ∑ top, (sampleGraph.legs c top).length = 2 := by
  have h1 : {b : Fin 3 × Bool | sampleGraph.IsFree b} =
      {((1 : Fin 3), false), ((2 : Fin 3), true)} := by
    ext b
    exact sampleGraph_isFree b
  have h2 : {r : Fin 3 | sampleGraph.annular r = true} = {(0 : Fin 3)} := by
    ext r
    change ![true, false, false] r = true ↔ r = 0
    fin_cases r <;> simp
  refine ⟨?_, ?_, rfl⟩
  · rw [h1, Set.ncard_pair (by decide)]
  · rw [h2, Set.ncard_singleton]

/-- The only ribbon of `hookGraph` has both bases attached to the coupon. -/
theorem hookGraph_not_isFree (b : Fin 1 × Bool) : ¬ hookGraph.IsFree b := by
  intro h
  have h1 : b ∉ [((0 : Fin 1), false), ((0 : Fin 1), true)] := h.2 (0 : Fin 1) false
  obtain ⟨r, e⟩ := b
  have hr : r = 0 := Subsingleton.elim r 0
  subst hr
  cases e <;> simp at h1

/-- Parametrising a ribbon the other way exchanges its two bases; a base is then free exactly
when the corresponding base was. -/
theorem turnRibbon_isFree_iff (Γ : RibbonGraphB) (r : Fin Γ.ribbons)
    (b : Fin Γ.ribbons × Bool) : (Γ.turnRibbon r).IsFree (turnBase r b) ↔ Γ.IsFree b :=
  Γ.turnRibbon_isFree r b

/-! ### The pieces and their gluing -/

/-- The records of attachments correspond to the ribbon graphs made of glued bands and squares. -/
theorem pieces_bijective : Function.Bijective pieces :=
  equivRibbonGraph.bijective

/-- A ribbon graph and the one made of its glued pieces have the same ribbons, directions,
annuli and free bases, and agree on the directions of ribbons at coupons. -/
theorem pieces_agree (Γ : RibbonGraphB) :
    Γ.pieces.ribbons = Γ.ribbons ∧ Γ.pieces.up = Γ.dir ∧ Γ.pieces.closed = Γ.annular ∧
      (∀ b, Γ.pieces.IsFree b ↔ Γ.IsFree b) ∧
      ∀ top b, ((Γ.pieces.up b.1 == b.2) ^^ top) = Γ.upward b !top :=
  ⟨rfl, rfl, rfl, Γ.pieces_isFree_iff, Γ.pieces_sign⟩

/-- In the space of glued pieces nothing is attached to a free base: its points come from no
other point of a band or of a coupon. -/
theorem free_base_unglued (Γ : RibbonGraphB) {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b)
    (s : unitInterval) {x : (Fin Γ.ribbons × unitInterval × unitInterval) ⊕
      (Fin Γ.coupons × unitInterval × unitInterval)}
    (h : Γ.pieces.pt x = Γ.pieces.base b s) :
    x = .inl (b.1, if b.2 then 1 else 0, s) :=
  Γ.pieces_eq_of_pt_eq_base hb s h

/-- A ribbon stays a band in the space of glued pieces: over each point inside its core the lines
of the transverse interval stay distinct, and distinct bands do not meet there. -/
theorem band_framed (Γ : RibbonGraphB) (r r' : Fin Γ.ribbons) {t : unitInterval} (h0 : t ≠ 0)
    (h1 : t ≠ 1) (t' s s' : unitInterval)
    (h : Γ.pieces.pt (.inl (r', t', s')) = Γ.pieces.pt (.inl (r, t, s))) :
    r' = r ∧ t' = t ∧ s' = s := by
  simpa using Γ.pieces_eq_of_pt_eq_band r h0 h1 s h

/-- The band of `annulusGraph` closes up without a twist: the two ends of each line parallel to
its core become one point. -/
theorem annulusGraph_closed (d : Bool) (s : unitInterval) :
    (annulusGraph d).pieces.base ((0 : Fin 1), false) s =
      (annulusGraph d).pieces.base ((0 : Fin 1), true) s :=
  (annulusGraph d).pieces_base_of_annular _ rfl s

/-- Bases of ribbons listed along a base of a coupon are glued onto disjoint intervals of it,
from the first to the last. -/
theorem legs_in_order (Γ : RibbonGraphB) (c : Fin Γ.coupons) (top : Bool)
    {k l : Fin (Γ.legs c top).length} (h : k < l) :
    ∃ f g : unitInterval → unitInterval,
      (∀ s t, f s < g t) ∧
      (∀ s, Γ.pieces.base ((Γ.legs c top).get k) s =
        Γ.pieces.pt (.inr (c, f s, if top then 1 else 0))) ∧
      ∀ t, Γ.pieces.base ((Γ.legs c top).get l) t =
        Γ.pieces.pt (.inr (c, g t, if top then 1 else 0)) :=
  ⟨_, _, fun _ _ => slotPos_lt_slotPos h _ _, Γ.pieces_base_leg c top k,
    Γ.pieces_base_leg c top l⟩

/-- Glued pieces and the record of attachments put the same object on a base of a coupon: the
iterated product, over its places, of the colour for the sign `+` and of the dual for `-`. -/
theorem baseColour_eq_signed_places {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) :
    Γ.baseColour col c top = tensorList (List.ofFn fun k : Fin (Γ.pieces.arity c top) =>
      if (Γ.pieces.up (Γ.pieces.slot ⟨c, top, k⟩).1 == (Γ.pieces.slot ⟨c, top, k⟩).2) ^^ top then
        col (Γ.pieces.slot ⟨c, top, k⟩).1
      else (col (Γ.pieces.slot ⟨c, top, k⟩).1)ᘁ) :=
  Γ.baseColour_eq_tensorList_pieces col c top

/-- The graph of one coupon with a ribbon on each base is embedded in the cube as the diagram of
any morphism; its free bases go to the bottom and top faces and its framings are nowhere tangent
to the ribbons. -/
theorem exists_diagram_elementaryGraph {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    ∃ (A B : Boundary C) (D : Diagram A B), D.graph = elementaryGraph ∧
      (∀ b, D.graph.IsFree b → ∃ top, (D.strand b.1 (level b.2)).2.2 = level top) ∧
      ∀ r, ∀ s ∈ Set.Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (D.strand r) s, D.framing r s] := by
  refine ⟨_, _, Diagram.elementary f, rfl, fun b hb => ?_,
    (Diagram.elementary f).framing_independent⟩
  obtain ⟨top, a, -, -, -, h, -, -⟩ := (Diagram.elementary f).free_end b hb
  exact ⟨top, by rw [h]⟩

/-- A single annulus, of either direction and any colour, is embedded in the cube with both its
core and its framing closing up. -/
theorem exists_diagram_annulusGraph {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) (d : Bool) :
    ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty, D.graph = annulusGraph d ∧
      ∀ r, Function.Periodic (D.strand r) 1 ∧ Function.Periodic (D.framing r) 1 ∧
        D.colouring.ribbon r = X :=
  ⟨Diagram.roundAnnulus X d, rfl, fun _ => ⟨periodic_roundStrand, fun _ => rfl, rfl⟩⟩

/-- Embedded ribbon graphs with the same graph and the same cores may differ in their framings:
the straight ribbon and the ribbon with a full turn, which at some height is framed backwards. -/
theorem exists_diagrams_two_framings {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) (ε : Bool) :
    ∃ (A B : Boundary C) (D D' : Diagram A B), D.graph = strandGraph ε ∧
      D'.graph = strandGraph ε ∧ D.support = D'.support ∧ D.figure ≠ D'.figure := by
  refine ⟨_, _, Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε,
    Diagram.fullTwist X ε, rfl, rfl, rfl, fun he => ?_⟩
  obtain ⟨s, hs, hθ⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, twistAngle s = Real.pi := by
    refine intermediate_value_Icc zero_le_one contDiff_twistAngle.continuous.continuousOn ?_
    rw [twistAngle, twistAngle, smoothStep_of_le (by norm_num) (by norm_num),
      smoothStep_of_ge (by norm_num) (by norm_num)]
    constructor <;> linarith [Real.pi_pos]
  have hmem : ((((1 / 2 : ℝ), (1 / 2 : ℝ), s), (0, 0, 1 * outward ε), (-1, 0, 0), X) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (Diagram.fullTwist X ε).figure.1 :=
    (Diagram.mem_fullTwist_figure X ε _).2
      ⟨s, hs, 1, one_pos, 1, one_pos, 0, by simp [hθ]⟩
  rw [← he, Diagram.vertical_figure] at hmem
  obtain ⟨t, -, x, -, y, hy, w, h⟩ := hmem
  simp only [Prod.mk.injEq, mul_one] at h
  linarith [h.2.2.1.1]

/-! ### The direction of a ribbon at a coupon -/

/-- A ribbon that hangs below a coupon from its top base, or stands on a coupon by its bottom
base, is directed upwards there exactly when its direction is `+`. -/
theorem upward_of_usual (Γ : RibbonGraphB) (r : Fin Γ.ribbons) :
    Γ.upward (r, true) true = Γ.dir r ∧ Γ.upward (r, false) false = Γ.dir r := by
  cases h : Γ.dir r <;> simp [upward, h]

/-- A ribbon that hangs below a coupon from its bottom base, or stands on a coupon by its top
base, is directed upwards there exactly when its direction is `-`. -/
theorem upward_of_turned (Γ : RibbonGraphB) (r : Fin Γ.ribbons) :
    Γ.upward (r, false) true = !Γ.dir r ∧ Γ.upward (r, true) false = !Γ.dir r := by
  cases h : Γ.dir r <;> simp [upward, h]

/-! ### Iterated tensor products -/

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor products of the lists of length at most three: the unit object, the object,
`X ⊗ Y` and `X ⊗ (Y ⊗ Z)`. -/
theorem tensorList_small (X Y Z : C) :
    tensorList ([] : List C) = 𝟙_ C ∧ tensorList [X] = X ∧ tensorList [X, Y] = X ⊗ Y ∧
      tensorList [X, Y, Z] = X ⊗ (Y ⊗ Z) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In a strict monoidal category, where the tensor product of objects is associative and unital
on the nose, the tensor product of a concatenation of lists is the tensor product of the tensor
products: brackets play no role. -/
theorem tensorList_append_of_strict (hassoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z))
    (hleft : ∀ X : C, 𝟙_ C ⊗ X = X) (hright : ∀ X : C, X ⊗ 𝟙_ C = X) (L L' : List C) :
    tensorList (L ++ L') = tensorList L ⊗ tensorList L' := by
  induction L with
  | nil => exact (hleft _).symm
  | cons X L ih =>
    cases L with
    | nil =>
      cases L' with
      | nil => exact (hright X).symm
      | cons Y L'' => rfl
    | cons Y L₁ =>
      change X ⊗ tensorList (Y :: L₁ ++ L') = (X ⊗ tensorList (Y :: L₁)) ⊗ tensorList L'
      rw [ih, hassoc]

end Monoidal

/-- In the monoidal category of a monoid, with the elements as objects and the multiplication
as tensor product, the tensor product of a list is its product, in the same order. -/
theorem tensorList_discrete {M : Type u} [Monoid M] (L : List M) :
    (tensorList (L.map Discrete.mk)).as = L.prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => simp [tensorList]
    | cons y L₁ =>
      change x * (tensorList ((y :: L₁).map Discrete.mk)).as = _
      rw [ih, List.prod_cons, List.prod_cons, List.prod_cons]

/-! ### Colours of coupons -/

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupon of `sampleGraph` is coloured by a morphism from the colour of the ribbon below
it, which is directed upwards, to the dual of the colour of the ribbon above it, which is
directed downwards. -/
theorem sampleGraph_baseColour (col : Fin 3 → C) :
    sampleGraph.baseColour col (0 : Fin 1) false = col 1 ∧
      sampleGraph.baseColour col (0 : Fin 1) true = (col 2)ᘁ :=
  ⟨rfl, rfl⟩

/-- The coupon of `hookGraph` is coloured by a morphism from `Xᘁ ⊗ X` to the unit object, for
the colour `X` of its ribbon: the ribbon leaves the bottom base downwards and comes back
upwards, and nothing is attached to the top base. -/
theorem hookGraph_baseColour (col : Fin 1 → C) :
    hookGraph.baseColour col (0 : Fin 1) false = (col 0)ᘁ ⊗ col 0 ∧
      hookGraph.baseColour col (0 : Fin 1) true = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- The evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C` colours the coupon of `hookGraph` with its ribbon coloured by
`X`. -/
theorem hookColouring_apply (X : C) :
    (hookColouring X).ribbon (0 : Fin 1) = X ∧ (hookColouring X).coupon (0 : Fin 1) = ε_ X Xᘁ :=
  ⟨rfl, rfl⟩

/-- A morphism `Y ⟶ Zᘁ` colours the coupon of `sampleGraph` with its ribbons coloured by `X`,
`Y` and `Z`. -/
theorem sampleColouring_apply (X Y Z : C) (f : Y ⟶ Zᘁ) :
    (sampleColouring X Y Z f).ribbon (0 : Fin 3) = X ∧
      (sampleColouring X Y Z f).ribbon (1 : Fin 3) = Y ∧
      (sampleColouring X Y Z f).ribbon (2 : Fin 3) = Z ∧
      (sampleColouring X Y Z f).coupon (0 : Fin 1) = f :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The bottom base of the coupon of a corolla, whose ribbons below have the colours `V i` and
the directions `ε i`, carries the tensor product of the objects `V i` for `ε i = +` and
`(V i)ᘁ` for `ε i = -`, in order. -/
theorem corolla_baseColour_false {n m : ℕ} (ε : Fin n → Bool) (η : Fin m → Bool) (V : Fin n → C)
    (W : Fin m → C) :
    (corolla ε η).baseColour (Fin.append V W) (0 : Fin 1) false =
      tensorList (List.ofFn fun i => if ε i then V i else (V i)ᘁ) := by
  simp only [baseColour, corolla, List.ofFn_eq_map, List.map_map, Bool.false_eq_true, if_false]
  refine congrArg tensorList (List.map_congr_left fun i _ => ?_)
  have h : legColour (corolla ε η) (Fin.append V W) true (Fin.castAdd m i, true) =
      if Fin.append ε η (Fin.castAdd m i) then Fin.append V W (Fin.castAdd m i)
      else (Fin.append V W (Fin.castAdd m i))ᘁ := by
    simp [legColour, upward, corolla]
  refine h.trans ?_
  rw [Fin.append_left, Fin.append_left]

/-- The top base of the coupon of a corolla, whose ribbons above have the colours `W j` and the
directions `η j`, carries the tensor product of the objects `W j` for `η j = +` and `(W j)ᘁ` for
`η j = -`, in order. -/
theorem corolla_baseColour_true {n m : ℕ} (ε : Fin n → Bool) (η : Fin m → Bool) (V : Fin n → C)
    (W : Fin m → C) :
    (corolla ε η).baseColour (Fin.append V W) (0 : Fin 1) true =
      tensorList (List.ofFn fun j => if η j then W j else (W j)ᘁ) := by
  simp only [baseColour, corolla, List.ofFn_eq_map, List.map_map, if_true]
  refine congrArg tensorList (List.map_congr_left fun j _ => ?_)
  have h : legColour (corolla ε η) (Fin.append V W) false (Fin.natAdd n j, false) =
      if Fin.append ε η (Fin.natAdd n j) then Fin.append V W (Fin.natAdd n j)
      else (Fin.append V W (Fin.natAdd n j))ᘁ := by
    simp [legColour, upward, corolla]
  refine h.trans ?_
  rw [Fin.append_right, Fin.append_right]

/-- Parametrising a ribbon the other way, which exchanges its bases and its two directions,
changes the object carried by no base of a coupon. -/
theorem turnRibbon_baseColour_eq (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) (top : Bool) :
    (Γ.turnRibbon r).baseColour col c top = Γ.baseColour col c top :=
  Γ.turnRibbon_baseColour r col c top

/-- Every morphism from the tensor product of the objects `V i` or their duals, according to
the directions `ε i`, to the tensor product of the objects `W j` or their duals, according to
the directions `η j`, is the colour of the coupon in a colouring of the corolla whose ribbons
below the coupon have the colours `V i` and the directions `ε i` and whose ribbons above it
have the colours `W j` and the directions `η j`. -/
theorem corolla_colouring_exists {n m : ℕ} (ε : Fin n → Bool) (η : Fin m → Bool) (V : Fin n → C)
    (W : Fin m → C)
    (f : tensorList (List.ofFn fun i => if ε i then V i else (V i)ᘁ) ⟶
      tensorList (List.ofFn fun j => if η j then W j else (W j)ᘁ)) :
    ∃ κ : Colouring C (corolla ε η),
      κ.ribbon = Fin.append V W ∧ Arrow.mk (κ.coupon (0 : Fin 1)) = Arrow.mk f := by
  have key : ∀ {X X' Y Y' : C} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    intro X X' Y Y' h h' g
    subst h h'
    simp
  exact ⟨⟨Fin.append V W, fun _ => eqToHom (corolla_baseColour_false ε η V W) ≫ f ≫
    eqToHom (corolla_baseColour_true ε η V W).symm⟩, rfl, key _ _ f⟩

/-- A ribbon graph without coupons is coloured by colouring its ribbons by any objects: its
colourings correspond to the families of colours of its ribbons. In particular the colour of an
annulus is any object. -/
theorem colouring_ribbon_bijective_of_coupons_eq_zero (Γ : RibbonGraphB) (h : Γ.coupons = 0) :
    Function.Bijective fun κ : Colouring C Γ => κ.ribbon := by
  constructor
  · rintro ⟨col, f⟩ ⟨col', f'⟩ hκ
    obtain rfl : col = col' := hκ
    congr
    funext c
    exact (Fin.cast h c).elim0
  · exact fun col => ⟨⟨col, fun c => (Fin.cast h c).elim0⟩, rfl⟩

end Colouring

/-- For finite-dimensional vector spaces the top base of the coupon of `sampleGraph`, whose
ribbon is directed downwards and coloured by `col 2`, carries the dual space of `col 2`. -/
theorem sampleGraph_baseColour_fgModuleCat {K : Type u} [Field K]
    (col : Fin 3 → FGModuleCat.{u} K) :
    (sampleGraph.baseColour col (0 : Fin 1) true).obj =
      ModuleCat.of K (Module.Dual K (col 2)) :=
  rfl

/-- In the category of an ordered abelian group, where there is a morphism `a ⟶ b` exactly when
`a ≤ b`, the tensor product is the sum and the dual is the opposite, a colouring of `sampleGraph`
colours the ribbon below the coupon by an element that is at most the opposite of the colour of
the ribbon above it: the colour of the coupon goes from the object of its bottom base to the
object of its top base, and not the other way. -/
theorem ordered_sampleGraph_colouring {G : Type u} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (κ : Colouring (OrderedGroupCat G) sampleGraph) :
    (κ.ribbon (1 : Fin 3)).val ≤ -(κ.ribbon (2 : Fin 3)).val :=
  OrderedGroupCat.le_of_hom (κ.coupon (0 : Fin 1))

/-- In the category of an ordered abelian group every triple of elements `a`, `b`, `c` with
`b ≤ -c` colours the ribbons of `sampleGraph` in a colouring. -/
theorem ordered_sampleGraph_colouring_exists {G : Type u} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (a b c : G) (h : b ≤ -c) :
    ∃ κ : Colouring (OrderedGroupCat G) sampleGraph, κ.ribbon = ![⟨a⟩, ⟨b⟩, ⟨c⟩] :=
  ⟨sampleColouring ⟨a⟩ ⟨b⟩ ⟨c⟩ (OrderedGroupCat.homOfLE h), rfl⟩

/-- In the category of the ordered group of integers no colouring of `sampleGraph` colours the
ribbon below the coupon by `1` and the ribbon above it by `0`: the coupon would be coloured by a
morphism from `1` to `-0`, and there is none. -/
theorem not_colouring_sampleGraph :
    ¬ ∃ κ : Colouring (OrderedGroupCat ℤ) sampleGraph,
      κ.ribbon (1 : Fin 3) = ⟨1⟩ ∧ κ.ribbon (2 : Fin 3) = ⟨0⟩ := by
  rintro ⟨κ, h1, h2⟩
  have h := ordered_sampleGraph_colouring κ
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- In the category of an ordered abelian group, the corolla with two ribbons below the coupon,
the first directed upwards and the second downwards, and one ribbon above it, directed upwards,
has a colouring in which the ribbons have the colours `a`, `b` and `c` exactly when
`a - b ≤ c`: the bottom base carries the product of the colour of the first ribbon and the dual
of the colour of the second. -/
theorem ordered_corolla_colouring_iff {G : Type u} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (a b c : G) :
    (∃ κ : Colouring (OrderedGroupCat G) (corolla ![true, false] ![true]),
      κ.ribbon = Fin.append ![⟨a⟩, ⟨b⟩] ![⟨c⟩]) ↔ a - b ≤ c := by
  rw [sub_eq_add_neg]
  constructor
  · rintro ⟨κ, hκ⟩
    have h := OrderedGroupCat.le_of_hom (κ.coupon (0 : Fin 1))
    rw [hκ, corolla_baseColour_false, corolla_baseColour_true] at h
    exact h
  · intro h
    obtain ⟨κ, hκ, -⟩ := corolla_colouring_exists (C := OrderedGroupCat G) ![true, false] ![true]
      ![⟨a⟩, ⟨b⟩] ![⟨c⟩] (OrderedGroupCat.homOfLE h)
    exact ⟨κ, hκ⟩

end GraphSanity

end RibbonGraphB
