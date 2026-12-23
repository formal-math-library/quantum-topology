/-
Tests for the closure of a braid as a diagram of a coloured ribbon graph.
-/
import Canon.RibbonDiagram.BraidClosure
import Canon.RibbonDiagram.Basic.Sanity
import Canon.RibbonDiagram.LinkCode.Sanity
import Canon.RibbonDiagram.LinkCode
import Canon.RibbonDiagram.Renormalized
import Canon.RibbonDiagram.Witnesses.Links
import Canon.Braid.Basic
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Linking
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonDiagram.Sweep.DrawnCode
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.ModifiedTrace.ColoredUnit

/-!
# Tests for `RibbonDiagramB.braidClosure`

* The letters and the word: drawing the diagram of a letter or of a word on three strands shows
  which strands cross, which of them passes over, and that the first letter of a word is on top;
  the picture of the closure of a word on three strands begins with these crossings, and in the
  picture of the closure of a word on five strands each of the four generators crosses its own
  two strands.
* Real examples: the closure of the empty word on one strand is the unknot; the closures of the
  generator on two strands, of its square, of its cube and of the word of the figure-eight knot
  on three strands are drawn as planar link diagrams with the numbers of components, the writhes
  and the linking numbers of the unknot with framing `1`, the Hopf link, the trefoil with
  framing `3` and a knot with framing `0`, and these numbers are those of the closed braid
  diagram `Braid.closureDiagram` of the same word; so is a word on five strands in which every
  generator occurs once, a knot.
* Values: in the pointed category of the example `ModifiedTrace.Example.signTwist`, where a
  crossing of two strands of degree `1` is the scalar `2`, the full twist is `3` and a circle is
  `-1`, the closure of a word on `m + 1` strands with exponent sum `e` has the value
  `2 ^ e * (-1) ^ (m + 1)`, and the word with its first strand left open has the value of the
  twist for the generator on two strands: a new strand with a new generator adds a full twist.
* What it is not: the closures of the generator and of its inverse are not isotopic, the closure
  of the square of the generator is not isotopic to the closure of the empty word on two
  strands, and the closure of the generator on two strands is not isotopic to the unknot with
  framing `0`.
* The closure and the renormalised invariant: the closure is cut at its first strand, so that a
  scalar value `c` of the word with its first strand open gives the value `d * c`.
* Isotopies: removing a generator followed by its inverse from the beginning of a word does not
  change the closure up to isotopy.
* The value as a trace: for a twist, the Reshetikhin–Turaev value of the closure of a braid is
  the trace, over all the strands, of the value of the braid; hence the closures of the words
  `w w'` and `w' w` have the same value (the first Markov move), and the closure of the
  generator on two strands has the value of the unknot with one full twist (the second Markov
  move changes the framing); the closure of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the figure-eight knot
  has as value the trace of the product `(R ⊗ Id) (Id ⊗ R⁻¹) (R ⊗ Id) (Id ⊗ R⁻¹)` of the
  braiding `R` of the colour and its inverse.
* The closure depends only on the braid: words that are equal in Artin's braid group, by the
  far commutations, the braid relation and free reduction, have isotopic closures.
* The closure of the braid on no strand is the empty link, with no component and the value `1`.
* The closure of every braid word has no coupon and draws a link diagram.
-/

namespace RibbonDiagramB

namespace BraidClosureSanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace
  ModifiedTrace.Example

/-! ### General facts -/

section General

/-- The row `strands V k` has `k` strands. -/
theorem width_strands {C : Type u} (V : C) (k : ℕ) : width (strands V k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The braid diagram of the empty word on one strand, with no strand to close, is isotopic to
the single strand. -/
theorem isotopic_braidTangle_nil (V : C) :
    IsotopicB (braidTangle V (m := 0) [])
      (RibbonDiagramB.id (C := C) (FreeMonoidalCategory.of (V, true))) := by
  have h₁ : IsotopicB (braidTangle V (m := 0) [])
      ((RibbonDiagramB.struct (C := C) (λ_ (FreeMonoidalCategory.of (V, true))).inv).comp
        (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom)) :=
    IsotopicB.comp (IsotopicB.refl _) (IsotopicB.id_comp _)
  have h₂ := (IsotopicB.struct_comp (C := C) (λ_ (FreeMonoidalCategory.of (V, true))).inv
    (λ_ (FreeMonoidalCategory.of (V, true))).hom).symm
  rw [Iso.inv_hom_id] at h₂
  exact (h₁.trans h₂).trans (IsotopicB.struct_id _)

/-- The closure of the empty word on one strand is the unknot with the framing `0`: the closure
of a single strand. -/
theorem isotopic_braidClosure_nil (V : C) :
    IsotopicB (braidClosure V (n := 1) []) (Links.unknot V) :=
  IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp
    (IsotopicB.tensor (IsotopicB.comp (isotopic_braidTangle_nil V) (IsotopicB.refl _))
      (IsotopicB.refl _)) (IsotopicB.refl _))

variable [BraidedCategory C]

/-- The Reshetikhin–Turaev evaluation of the closure of a braid: the coevaluation, the
evaluation of the word with its first strand open followed by the twist, the braiding and the
evaluation. -/
theorem eval_braidClosure (θ : 𝟭 C ≅ 𝟭 C) (V : C) {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    eval θ (braidClosure V w) =
      η_ V Vᘁ ≫ (eval θ (braidTangle V w) ≫ θ.hom.app V) ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ :=
  eval_closure θ _

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C]

/-- The closure of a braid is cut at its first strand: in a ribbon category, if the word with
its first strand open evaluates to the scalar `c` on `V`, then `d * c` is a value of the
renormalised invariant of the closure for the colour `V` with the scalar `d`. -/
theorem isRenormalizedValueAt_braidClosure {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (V : C)
    (hV : ModifiedTrace.IsSimple k V) (d c : k) {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : eval θ (braidTangle V w) = c • 𝟙 V) :
    IsRenormalizedValueAt θ V d (braidClosure V w) (d * c) :=
  ⟨hθ, hV, braidTangle V w, c, IsotopicB.refl _, h, rfl⟩

end General

/-! ### The letters and the word, drawn -/

section Drawn

/-- The colour of the strands of the pictures. -/
abbrev red : ColoredUnit ℤ := ⟨true⟩

/-- Three strands directed upwards, on the arcs `0`, `1` and `2` from the left. -/
abbrev threeStrands : List (LinkStrand (ColoredUnit ℤ)) :=
  [(0, red, true), (1, red, true), (2, red, true)]

/-- The state of a picture in which the arcs `0`, `1` and `2` have been numbered and nothing
has been drawn. -/
abbrev threeArcs : LinkState (ColoredUnit ℤ) := (3, [], fun x => x, [], true)

/-- The arcs and the over bit of a crossing of a picture: the arc that arrives from the bottom
left, the arc that arrives from the bottom right, the arcs that leave at the top right and at
the top left, and whether the strand from the bottom right passes over. -/
def shape (c : LinkCrossing (ColoredUnit ℤ)) : ℕ × ℕ × ℕ × ℕ × Bool :=
  (c.1.1, c.2.1.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2)

/-- The letter `σ₀` on three strands is one crossing, of the strands at the positions `0` and
`1` from the left, in which the strand that comes from the bottom left passes over; the third
strand is not touched. -/
theorem draw_braidLetter_zero :
    (draw (braidLetter red true 3 0) threeStrands threeArcs).2.crossings.map shape =
        [(0, 1, 3, 4, false)] ∧
      (draw (braidLetter red true 3 0) threeStrands threeArcs).1.map Prod.fst = [4, 3, 2] := by
  decide

/-- The letter `σ₁` on three strands is one crossing, of the strands at the positions `1` and
`2`, and the first strand is not touched. -/
theorem draw_braidLetter_one :
    (draw (braidLetter red true 3 1) threeStrands threeArcs).2.crossings.map shape =
        [(1, 2, 3, 4, false)] ∧
      (draw (braidLetter red true 3 1) threeStrands threeArcs).1.map Prod.fst = [0, 4, 3] := by
  decide

/-- The inverse of `σ₀` is the crossing of the same two strands in which the strand that comes
from the bottom right passes over. -/
theorem draw_braidLetter_inv :
    (draw (braidLetter red false 3 0) threeStrands threeArcs).2.crossings.map shape =
      [(0, 1, 3, 4, true)] := by
  decide

/-- A letter whose index is not one of `0, …, k - 2` draws no crossing. -/
theorem draw_braidLetter_out_of_range :
    (draw (braidLetter red true 3 2) threeStrands threeArcs).2.crossings.length = 0 ∧
      (draw (braidLetter red true 3 7) threeStrands threeArcs).2.crossings.length = 0 ∧
      (draw (braidLetter red true 1 0) [(0, red, true)]
        (1, [], fun x => x, [], true)).2.crossings.length = 0 := by
  decide

/-- The first letter of a word is on top: in the word `σ₀ σ₁⁻¹` on three strands, drawn from
the bottom, the first crossing is that of `σ₁⁻¹`, between the strands at the positions `1` and
`2`, and the second one is that of `σ₀`, between the first strand and the strand that has just
arrived at the position `1`. -/
theorem draw_braidWord :
    (draw (braidWord red 3 [(0, true), (1, false)]) threeStrands threeArcs).2.crossings.map shape =
      [(1, 2, 3, 4, true), (0, 4, 5, 6, false)] := by
  decide

/-- The empty word draws no crossing and leaves the strands where they are. -/
theorem draw_braidWord_nil :
    draw (braidWord red 3 []) threeStrands threeArcs = (threeStrands, threeArcs) := rfl

/-- The closure of the word `σ₀ σ₁⁻¹` on three strands, drawn from the bottom, has eight
crossings.  The two crossings of the braid come first, the last letter first: that of `σ₁⁻¹`,
between the strands at the positions `1` and `2`, in which the strand from the bottom right
passes over, then that of `σ₀`, between the first strand and the strand that has just arrived
at the position `1`, in which the strand from the bottom left passes over.  The other six are
the curl and the crossing of each of the three closing arcs. -/
theorem draw_braidClosure :
    ((draw (braidClosure red (n := 3) [(0, true), (1, false)]) []
        (0, [], fun x => x, [], true)).2.crossings.map shape).take 2 =
        [(1, 2, 3, 4, true), (0, 4, 5, 6, false)] ∧
      (draw (braidClosure red (n := 3) [(0, true), (1, false)]) []
        (0, [], fun x => x, [], true)).2.crossings.length = 8 := by
  decide

/-- On five strands every letter is drawn between its own two strands.  In the closure of the
word `σ₃ σ₁⁻¹ σ₂ σ₀`, drawn from the bottom, the crossing of `σ₀` comes first, between the
arcs `0` and `1`; then that of `σ₂`, between the arcs `2` and `3`; then that of `σ₁⁻¹`, between
the strands that have arrived at the positions `1` and `2`, in which the strand from the bottom
right passes over; then that of `σ₃`, between the strand that has arrived at the position `3`
and the arc `4`.  The other ten crossings are the curl and the crossing of each of the five
closing arcs. -/
theorem draw_braidClosure_five :
    ((draw (braidClosure red (n := 5) [(3, true), (1, false), (2, true), (0, true)]) []
        (0, [], fun x => x, [], true)).2.crossings.map shape).take 4 =
        [(0, 1, 5, 6, false), (2, 3, 7, 8, false), (5, 8, 9, 10, true), (7, 4, 11, 12, false)] ∧
      (draw (braidClosure red (n := 5) [(3, true), (1, false), (2, true), (0, true)]) []
        (0, [], fun x => x, [], true)).2.crossings.length = 14 := by
  decide

end Drawn

/-! ### The closures of short words as link diagrams -/

section Pictures

set_option maxRecDepth 100000 in
/-- The closure of the empty word on one strand is drawn as a planar diagram of one component
with the framing `0`. -/
theorem linkCode_braidClosure_nil :
    ∃ x ∈ linkCode (braidClosure red (n := 1) []),
      x.1.IsPlanar ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 0 ∧
        ∀ a, (x.2.2 a).color = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The closure of the empty word on two strands is drawn as two components that are not
linked, each with the framing `0`, as is the closed braid diagram of the empty word. -/
theorem linkCode_braidClosure_nil_two :
    (∃ x ∈ linkCode (braidClosure red (n := 2) []),
      x.1.IsPlanar ∧ x.1.numComponentsB = 2 ∧
        ∀ p : x.1.Component × x.1.Component, x.1.linkingMatrix x.2.1 p.1 p.2 = 0) ∧
      (Braid.closureDiagram (n := 2) []).numComponentsB = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The closure of the generator on two strands is drawn as a planar diagram of one component
with the framing `1`, and the closure of its inverse as one with the framing `-1`; the closed
braid diagrams of the two words have the same numbers. -/
theorem linkCode_braidClosure_sigma :
    (∃ x ∈ linkCode (braidClosure red (n := 2) [(0, true)]),
      x.1.IsPlanar ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 1) ∧
      (∃ x ∈ linkCode (braidClosure red (n := 2) [(0, false)]),
        x.1.IsPlanar ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = -1) ∧
      (Braid.closureDiagram (n := 2) [(0, true)]).numComponentsB = 1 ∧
      (Braid.closureDiagram (n := 2) [(0, true)]).writhe (Braid.closureOrientation _) = 1 ∧
      (Braid.closureDiagram (n := 2) [(0, false)]).writhe (Braid.closureOrientation _) = -1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The closure of the square of the generator on two strands is drawn as the Hopf link with
linking number `1` and framings `0`, both components with the colour of the strands; the closed
braid diagram of the word has the same linking matrix. -/
theorem linkCode_braidClosure_hopf :
    (∃ x ∈ linkCode (braidClosure red (n := 2) [(0, true), (0, true)]),
      x.1.IsPlanar ∧ x.1.numComponentsB = 2 ∧ (∀ a, (x.2.2 a).color = true) ∧
        ∀ p : x.1.Component × x.1.Component,
          x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then 0 else 1) ∧
      ∀ p : (Braid.closureDiagram (n := 2) [(0, true), (0, true)]).Component ×
          (Braid.closureDiagram (n := 2) [(0, true), (0, true)]).Component,
        (Braid.closureDiagram (n := 2) [(0, true), (0, true)]).linkingMatrix
          (Braid.closureOrientation _) p.1 p.2 = if p.1 = p.2 then 0 else 1 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), Diagram.PD.isPlanar _,
    ?_, ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

set_option maxRecDepth 100000 in
/-- The closure of the cube of the generator on two strands is drawn as a planar diagram of a
knot with the framing `3`, the writhe of the closed braid diagram of the word. -/
theorem linkCode_braidClosure_trefoil :
    (∃ x ∈ linkCode (braidClosure red (n := 2) [(0, true), (0, true), (0, true)]),
      x.1.IsPlanar ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 3) ∧
      (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).writhe
        (Braid.closureOrientation _) = 3 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), Diagram.PD.isPlanar _,
    ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

set_option maxRecDepth 100000 in
/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose closure is the figure-eight knot, is
drawn as a planar diagram of a knot with the framing `0`. -/
theorem linkCode_braidClosure_figureEight :
    (∃ x ∈ linkCode (braidClosure red (n := 3) [(0, true), (1, false), (0, true), (1, false)]),
      x.1.IsPlanar ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 0) ∧
      (Braid.closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)]).numComponentsB
        = 1 ∧
      (Braid.closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)]).writhe
        (Braid.closureOrientation _) = 0 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), Diagram.PD.isPlanar _,
    ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

set_option maxRecDepth 100000 in
/-- The closure of the word `σ₃ σ₁⁻¹ σ₂ σ₀` on five strands, in which every generator or its
inverse occurs once, is drawn as a diagram of a knot with the framing `2`; the closed
braid diagram of the word has the same numbers. -/
theorem linkCode_braidClosure_five :
    (∃ x ∈ linkCode (braidClosure red (n := 5) [(3, true), (1, false), (2, true), (0, true)]),
      x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 2) ∧
      (Braid.closureDiagram (n := 5) [(3, true), (1, false), (2, true), (0, true)]).numComponentsB
        = 1 ∧
      (Braid.closureDiagram (n := 5) [(3, true), (1, false), (2, true), (0, true)]).writhe
        (Braid.closureOrientation _) = 2 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

end Pictures

/-! ### Values in the pointed example -/

section Values

/-- In the example the closure of the empty word on one strand has the value `4 = -1` of the
unknot coloured by the object of degree `1`. -/
theorem scalar_eval_braidClosure_nil :
    scalar (eval signTwist (braidClosure (ob 1) (n := 1) [])) = 4 := by
  decide

/-- The closure of the empty word on two strands is two circles: `(-1) ^ 2 = 1`. -/
theorem scalar_eval_braidClosure_nil_two :
    scalar (eval signTwist (braidClosure (ob 1) (n := 2) [])) = 1 := by
  decide

/-- The closure of the generator on two strands is the unknot with the framing `1`: its value
is `2 = 3 * 4`, the twist times the value of the unknot; the closure of the inverse has the
value `3 = 2 * 4`, the inverse twist times the value of the unknot. -/
theorem scalar_eval_braidClosure_sigma :
    scalar (eval signTwist (braidClosure (ob 1) (n := 2) [(0, true)])) = 2 ∧
      scalar (eval signTwist (braidClosure (ob 1) (n := 2) [(0, false)])) = 3 := by
  decide

/-- The generator on two strands with its first strand open is the full twist, with the value
`3`, and the inverse of the generator is the opposite full twist, with the value `2`. -/
theorem scalar_eval_braidTangle_sigma :
    scalar (eval signTwist (braidTangle (ob 1) (m := 1) [(0, true)])) = 3 ∧
      scalar (eval signTwist (braidTangle (ob 1) (m := 1) [(0, false)])) = 2 := by
  decide

/-- The closure of the square of the generator on two strands has the value `4` of the Hopf
link, and the closure of its cube the value `3 = 2 ^ 3`. -/
theorem scalar_eval_braidClosure_hopf :
    scalar (eval signTwist (braidClosure (ob 1) (n := 2) [(0, true), (0, true)])) = 4 ∧
      scalar (eval signTwist (braidClosure (ob 1) (n := 2) [(0, true), (0, true), (0, true)])) =
        3 := by
  decide

/-- On three strands: the closure of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the figure-eight knot has
the value `4 = (-1) ^ 3` and the closure of `σ₀ σ₁` the value `1 = 2 ^ 2 * (-1) ^ 3`. -/
theorem scalar_eval_braidClosure_three :
    scalar (eval signTwist
        (braidClosure (ob 1) (n := 3) [(0, true), (1, false), (0, true), (1, false)])) = 4 ∧
      scalar (eval signTwist (braidClosure (ob 1) (n := 3) [(0, true), (1, true)])) = 1 := by
  decide

end Values

/-! ### What the closure is not -/

section Not

/-- The closures of the generator and of its inverse on two strands are not isotopic: the
unknots with the framings `1` and `-1`. -/
theorem not_isotopic_braidClosure_sigma_inv :
    ¬ IsotopicB (braidClosure (ob 1) (n := 2) [(0, true)])
      (braidClosure (ob 1) (n := 2) [(0, false)]) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The closure of the square of the generator, the Hopf link, is not isotopic to the closure
of the empty word on two strands, two circles that are not linked. -/
theorem not_isotopic_braidClosure_hopf_nil :
    ¬ IsotopicB (braidClosure (ob 1) (n := 2) [(0, true), (0, true)])
      (braidClosure (ob 1) (n := 2) []) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The framing counts: the closure of the generator on two strands is not isotopic to the
unknot with the framing `0`. -/
theorem not_isotopic_braidClosure_sigma_unknot :
    ¬ IsotopicB (braidClosure (ob 1) (n := 2) [(0, true)]) (Links.unknot (ob 1)) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

end Not

/-! ### Isotopies of closures -/

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Closing the last strand of isotopic diagrams gives isotopic diagrams. -/
theorem isotopic_closeLast (V : C) {X Y : FreeMonoidalCategory (C × Bool)}
    {f f' : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (V, true)))
      (Y.tensor (FreeMonoidalCategory.of (V, true)))} (h : IsotopicB f f') :
    IsotopicB (closeLast V f) (closeLast V f') :=
  IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp
    (IsotopicB.refl _) (IsotopicB.comp (IsotopicB.tensor h (IsotopicB.refl _)) (IsotopicB.refl _))))

/-- Closing all strands but the first of isotopic diagrams gives isotopic diagrams. -/
theorem isotopic_closeStrands (V : C) : ∀ (k : ℕ)
    {f f' : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))},
    IsotopicB f f' → IsotopicB (closeStrands V k f) (closeStrands V k f')
  | 0, _, _, h => h
  | k + 1, _, _, h => isotopic_closeStrands V k (isotopic_closeLast V h)

/-- The letter at the last two strands: the crossing of the last two strands beside parallel
strands. -/
theorem braidLetter_last (V : C) (s : Bool) (k : ℕ) :
    braidLetter V s (k + 2) k =
      (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, true))).hom).comp
        (((RibbonDiagramB.id (strands V k)).tensor
            (bif s then RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true))
              else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true)))).comp
          (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, true))).inv)) := by
  show (if k = k then _ else _) = _
  exact if_pos rfl

/-- A letter that does not cross the last two strands: the letter on one strand less, beside
one more strand. -/
theorem braidLetter_of_ne (V : C) (s : Bool) {k i : ℕ} (h : i ≠ k) :
    braidLetter V s (k + 2) i =
      (braidLetter V s (k + 1) i).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))) := by
  show (if i = k then _ else _) = _
  exact if_neg h

/-- Two diagrams on the last two strands that cancel each other still cancel beside parallel
strands, whatever the bracketing. -/
theorem isotopic_assoc_conj_comp {X P : FreeMonoidalCategory (C × Bool)}
    {x x' : RibbonDiagramB C (P.tensor P) (P.tensor P)}
    (hx : IsotopicB (x'.comp x) (RibbonDiagramB.id (P.tensor P))) :
    IsotopicB
      (((RibbonDiagramB.struct (α_ X P P).hom).comp
          (((RibbonDiagramB.id X).tensor x').comp (RibbonDiagramB.struct (α_ X P P).inv))).comp
        ((RibbonDiagramB.struct (α_ X P P).hom).comp
          (((RibbonDiagramB.id X).tensor x).comp (RibbonDiagramB.struct (α_ X P P).inv))))
      (RibbonDiagramB.id ((X.tensor P).tensor P)) := by
  have e1 : IsotopicB ((RibbonDiagramB.struct (α_ X P P).inv).comp
      (RibbonDiagramB.struct (C := C) (α_ X P P).hom)) (RibbonDiagramB.id _) :=
    (IsotopicB.struct_comp _ _).symm.trans (by
      rw [Iso.inv_hom_id]
      exact IsotopicB.struct_id _)
  have e2 : IsotopicB (((RibbonDiagramB.id X).tensor x').comp ((RibbonDiagramB.id X).tensor x))
      (RibbonDiagramB.id _) :=
    ((IsotopicB.tensor_comp _ _ _ _).symm.trans
      (IsotopicB.tensor (IsotopicB.id_comp _) hx)).trans (IsotopicB.tensor_id _ _)
  have e3 : IsotopicB ((RibbonDiagramB.struct (α_ X P P).hom).comp
      (RibbonDiagramB.struct (C := C) (α_ X P P).inv)) (RibbonDiagramB.id _) :=
    (IsotopicB.struct_comp _ _).symm.trans (by
      rw [Iso.hom_inv_id]
      exact IsotopicB.struct_id _)
  refine (IsotopicB.assoc _ _ _).trans ((IsotopicB.comp (IsotopicB.refl _) ?_).trans e3)
  refine (IsotopicB.assoc _ _ _).trans ?_
  refine (IsotopicB.comp (IsotopicB.refl _) ((IsotopicB.assoc _ _ _).symm.trans
    ((IsotopicB.comp e1 (IsotopicB.refl _)).trans (IsotopicB.id_comp _)))).trans ?_
  exact (IsotopicB.assoc _ _ _).symm.trans
    ((IsotopicB.comp e2 (IsotopicB.refl _)).trans (IsotopicB.id_comp _))

/-- A letter of a braid word followed by the opposite letter at the same place is isotopic to
parallel strands: the second Reidemeister move. -/
theorem isotopic_braidLetter_comp (V : C) (s : Bool) : ∀ k i : ℕ,
    IsotopicB ((braidLetter V (!s) k i).comp (braidLetter V s k i)) (RibbonDiagramB.id (strands V k))
  | 0, _ => IsotopicB.id_comp _
  | 1, _ => IsotopicB.id_comp _
  | k + 2, i => by
    by_cases h : i = k
    · subst h
      rw [braidLetter_last, braidLetter_last]
      cases s
      · exact isotopic_assoc_conj_comp (IsotopicB.crossing_crossingInv _ _)
      · exact isotopic_assoc_conj_comp (IsotopicB.crossingInv_crossing _ _)
    · rw [braidLetter_of_ne V _ h, braidLetter_of_ne V _ h]
      exact ((IsotopicB.tensor_comp _ _ _ _).symm.trans
        (IsotopicB.tensor (isotopic_braidLetter_comp V s (k + 1) i) (IsotopicB.id_comp _))).trans
        (IsotopicB.tensor_id _ _)

/-- Removing a generator followed by its inverse, or an inverse followed by the generator, from
the beginning of a braid word does not change the closure up to isotopy. -/
theorem isotopic_braidClosure_cons_cons (V : C) {m : ℕ} (i : Fin (m + 1 - 1)) (s : Bool)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    IsotopicB (braidClosure V ((i, s) :: (i, !s) :: w)) (braidClosure V w) := by
  refine isotopic_closure (IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp ?_ (IsotopicB.refl _)))
  refine isotopic_closeStrands V m ?_
  simp only [List.map_cons, braidWord]
  exact (IsotopicB.assoc _ _ _).trans ((IsotopicB.comp (IsotopicB.refl _)
    (isotopic_braidLetter_comp V s (m + 1) i)).trans (IsotopicB.comp_id _))

/-- Closing the strands one after the other gives the same as closing them all at once: up to
isotopy a diagram on `k + 1` strands has the same closure as the diagram with its last `k`
strands closed. -/
theorem isotopic_closure_closeStrands {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (V : C) : ∀ (k : ℕ)
    (f : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))),
    IsotopicB (closure f) (closure (closeStrands V k f))
  | 0, _ => IsotopicB.refl _
  | k + 1, f => by
    let _ := Row.rightRigid (C := C)
    exact (Row.isotopic ((Row.mk_closure f).trans
      ((TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace (Row.isTwist (C := C))
        (V := (strands V (k + 1) : Row C)) (X := Row.pos V) (Row.mk f)).trans
          (Row.mk_closure (closeLast V f)).symm))).trans
      (isotopic_closure_closeStrands V k (closeLast V f))

/-- The closure of a braid is the closure of its diagram on all the strands at once, the trace of
the braid in the category of coloured ribbon graphs. -/
theorem isotopic_closure_braidWord {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (V : C) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsotopicB (closure (braidWord V n (w.map fun x => (x.1.val, x.2))))
      (braidClosure V w) := by
  obtain _ | m := n
  · obtain rfl : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    let _ := Row.rightRigid (C := C)
    refine Row.isotopic ((Row.mk_closure _).trans ?_)
    exact TensorCat.ribbonDim_unit _ Row.isTwist.app_unit
  let _ := Row.rightRigid (C := C)
  refine (isotopic_closure_closeStrands V m _).trans (Row.isotopic ?_)
  have e := TensorCat.ribbonTrace_conj (Row.twist (C := C))
    (MonoidalCategory.leftUnitor (Row.pos V))
    (Row.mk (closeStrands V m (braidWord V (m + 1) (w.map fun x => (x.1.val, x.2)))))
  exact (Row.mk_closure (closeStrands V m _)).trans (e.symm.trans
    (Row.mk_closure (braidTangle V w)).symm)

end Isotopy

/-! ### The closure of a braid, not only of a word -/

section BraidGroupAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The generator on the last two strands: the braiding beside parallel strands. -/
def braidStep {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D] (X P : D) :
    (X ⊗ P) ⊗ P ⟶ (X ⊗ P) ⊗ P :=
  (α_ X P P).hom ≫ X ◁ (β_ P P).hom ≫ (α_ X P P).inv

/-- The generator on the last two strands commutes with a morphism of the other strands. -/
theorem braidStep_comm {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (X P : D) (f : X ⟶ X) :
    (f ▷ P ▷ P) ≫ braidStep X P = braidStep X P ≫ (f ▷ P ▷ P) := by
  simp only [braidStep, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- The generators of two neighbouring pairs of strands satisfy the braid relation, by the
Yang–Baxter equation of the braiding. -/
theorem braidStep_braid {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (X P : D) :
    braidStep X P ▷ P ≫ braidStep (X ⊗ P) P ≫ braidStep X P ▷ P =
      braidStep (X ⊗ P) P ≫ braidStep X P ▷ P ≫ braidStep (X ⊗ P) P := by
  simp only [braidStep]
  calc _ = (α_ (X ⊗ P) P P).hom ≫ (α_ X P (P ⊗ P)).hom ≫ X ◁ (α_ P P P).inv ≫
        X ◁ ((β_ P P).hom ▷ P ⊗≫ P ◁ (β_ P P).hom ⊗≫ (β_ P P).hom ▷ P) ≫
        X ◁ (α_ P P P).hom ≫ (α_ X P (P ⊗ P)).inv ≫ (α_ (X ⊗ P) P P).inv := by monoidal
    _ = _ := by rw [BraidedCategory.yang_baxter']; monoidal

/-- The row of `k` strands, in the category of ribbon graphs. -/
abbrev row (V : C) (k : ℕ) : Row C := strands V k

/-- The class of the letter of the generator `σ i` on `k` strands. -/
def letterHom (V : C) (k i : ℕ) : row V k ⟶ row V k :=
  Row.mk (braidLetter V true k i)

/-- The letter on the last two strands is the crossing beside parallel strands. -/
theorem letterHom_last (V : C) (k : ℕ) :
    letterHom V (k + 2) k = braidStep (row V k) (Row.pos V) := by
  rw [letterHom, braidLetter_last]
  rfl

/-- A letter away from the last two strands is the letter on one strand less beside a strand. -/
theorem letterHom_of_ne (V : C) {k i : ℕ} (h : i ≠ k) :
    letterHom V (k + 2) i = letterHom V (k + 1) i ▷ Row.pos V := by
  rw [letterHom, braidLetter_of_ne V true h]
  rfl

/-- Letters whose indices differ by at least two commute up to isotopy. -/
theorem letterHom_far (V : C) : ∀ k i j : ℕ, i + 2 ≤ j → j + 1 < k →
    letterHom V k i ≫ letterHom V k j = letterHom V k j ≫ letterHom V k i
  | 0, _, _, _, h => absurd h (by omega)
  | 1, _, _, _, h => absurd h (by omega)
  | k + 2, i, j, hij, hj => by
    by_cases hk : j = k
    · subst hk
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      rw [letterHom_last, letterHom_of_ne V (by omega : i ≠ l + 1),
        letterHom_of_ne V (by omega : i ≠ l)]
      exact braidStep_comm _ _ _
    · rw [letterHom_of_ne V hk, letterHom_of_ne V (by omega : i ≠ k)]
      exact (comp_whiskerRight _ _ _).symm.trans
        ((congrArg (fun g => g ▷ _) (letterHom_far V (k + 1) i j hij (by omega))).trans
          (comp_whiskerRight _ _ _))

/-- Letters with neighbouring indices satisfy the braid relation up to isotopy: the third
Reidemeister move. -/
theorem letterHom_braid (V : C) : ∀ k i : ℕ, i + 2 < k →
    letterHom V k i ≫ letterHom V k (i + 1) ≫ letterHom V k i =
      letterHom V k (i + 1) ≫ letterHom V k i ≫ letterHom V k (i + 1)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | k + 2, i, hi => by
    by_cases hk : i + 1 = k
    · subst hk
      rw [letterHom_last, letterHom_of_ne V (by omega : i ≠ i + 1), letterHom_last]
      exact braidStep_braid _ _
    · rw [letterHom_of_ne V hk, letterHom_of_ne V (by omega : i ≠ k)]
      have h := congrArg (fun g => g ▷ Row.pos V) (letterHom_braid V (k + 1) i (by omega))
      exact ((comp_whiskerRight _ _ _).trans (congrArg _ (comp_whiskerRight _ _ _))).symm.trans
        (h.trans ((comp_whiskerRight _ _ _).trans (congrArg _ (comp_whiskerRight _ _ _))))

/-- The class of a letter as an automorphism of the row, the class of the opposite letter being
its inverse. -/
def letterAut (V : C) (k i : ℕ) : Aut (row V k) where
  hom := letterHom V k i
  inv := Row.mk (braidLetter V false k i)
  hom_inv_id := Row.sound (isotopic_braidLetter_comp V false k i)
  inv_hom_id := Row.sound (isotopic_braidLetter_comp V true k i)

/-- The classes of the letters satisfy Artin's relations. -/
theorem letterAut_relators (V : C) (k : ℕ) : ∀ r ∈ Braid.artinRelators k,
    FreeGroup.lift (fun i : Fin (k - 1) => letterAut V k i) r = 1 := by
  rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, FreeGroup.lift_apply_of]
    exact Iso.ext (letterHom_far V k i j hij (by omega)).symm
  · rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, FreeGroup.lift_apply_of]
    refine Iso.ext ?_
    show letterHom V k i ≫ letterHom V k j ≫ letterHom V k i =
      letterHom V k j ≫ letterHom V k i ≫ letterHom V k j
    rw [← hij]
    exact letterHom_braid V k i (by omega)

/-- The homomorphism from the braid group on `k` strands to the automorphisms of the row of `k`
strands that sends a generator to the class of its letter. -/
def braidAction (V : C) (k : ℕ) : Braid.BraidGroup k →* Aut (row V k) :=
  PresentedGroup.toGroup (letterAut_relators V k)

/-- The homomorphism sends the braid of a word to the class of the diagram of the word. -/
theorem braidAction_mk (V : C) (k : ℕ) : ∀ w : List (Fin (k - 1) × Bool),
    (braidAction V k (Braid.BraidGroup.mk k (FreeGroup.mk w))).hom =
      Row.mk (braidWord V k (w.map fun x => (x.1.val, x.2))) := by
  intro w
  have hmk : ∀ g, braidAction V k (Braid.BraidGroup.mk k g) =
      FreeGroup.lift (fun i : Fin (k - 1) => letterAut V k i) g := fun g => by
    refine DFunLike.congr_fun (?_ : (braidAction V k).comp (Braid.BraidGroup.mk k) = _) g
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [FreeGroup.lift_apply_of]
    exact PresentedGroup.toGroup.of (letterAut_relators V k)
  rw [hmk, FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons]
    show ((_ : Aut (row V k))).hom ≫ _ = _
    rw [ih]
    obtain ⟨i, s⟩ := x
    cases s <;> rfl

/-- The closure depends only on the braid: two words on `n` strands that are equal in Artin's
braid group have isotopic closures. -/
theorem isotopic_braidClosure_of_mk_eq (V : C) : ∀ {n : ℕ} (w w' : List (Fin (n - 1) × Bool)),
    Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w') →
      IsotopicB (braidClosure V w) (braidClosure V w')
  | 0, _, _, _ => IsotopicB.refl _
  | m + 1, w, w', h => by
    have e := congrArg (fun g => (braidAction V (m + 1) g).hom) h
    simp only [braidAction_mk] at e
    exact isotopic_closure (IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp
      (isotopic_closeStrands V m (Row.isotopic e)) (IsotopicB.refl _)))

end BraidGroupAction

/-! ### The braid on no strand -/

section Empty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure of the braid on no strand has the value `1` of the empty graph. -/
theorem eval_braidClosure_zero [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    eval θ (braidClosure V (n := 0) []) = 𝟙 (𝟙_ C) :=
  rfl

/-- In the example the closure of the braid on no strand has the value `1`, while that of the
trivial braid on one strand has the value `4`. -/
theorem scalar_eval_braidClosure_zero :
    scalar (eval signTwist (braidClosure (ob 1) (n := 0) [])) = 1 := by
  decide

/-- The closure of the braid on no strand is not isotopic to the unknot with the framing `0`. -/
theorem not_isotopic_braidClosure_zero_unknot :
    ¬ IsotopicB (braidClosure (ob 1) (n := 0) []) (Links.unknot (ob 1)) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

set_option maxRecDepth 100000 in
/-- The closure of the braid on no strand is drawn as the empty link, with no component and no
crossing, as is the closed braid diagram of the empty word on no strand. -/
theorem linkCode_braidClosure_zero :
    (∃ x ∈ linkCode (braidClosure red (n := 0) []), x.1.numComponentsB = 0 ∧
      x.1.numCrossings = 0) ∧
      (Braid.closureDiagram (n := 0) []).numComponentsB = 0 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

end Empty

/-! ### The Reshetikhin–Turaev value -/

section Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The value of a diagram with its last strand closed is the partial trace of its value over
the last strand. -/
theorem eval_closeLast (θ : 𝟭 C ≅ 𝟭 C) (V : C) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (V, true)))
      (Y.tensor (FreeMonoidalCategory.of (V, true)))) :
    eval θ (closeLast V f) = ModifiedTrace.rightPartialTrace θ V (eval θ f) :=
  eval_closeRight_eq_rightPartialTrace θ V f

/-- The trace of a conjugate by an isomorphism is the trace. -/
theorem ribbonTrace_conj (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    ribbonTrace θ (e.hom ≫ f ≫ e.inv) = ribbonTrace θ f := by
  rw [ribbonTrace_comm, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- For a twist, closing all strands but the first does not change the trace of the value. -/
theorem ribbonTrace_eval_closeStrands {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C) : ∀ (k : ℕ)
    (f : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))),
    ribbonTrace θ (eval θ (closeStrands V k f)) = ribbonTrace θ (eval θ f)
  | 0, _ => rfl
  | k + 1, f =>
    ((ribbonTrace_eval_closeStrands hθ V k (closeLast V f)).trans
      (congrArg (ribbonTrace θ) (eval_closeLast θ V f))).trans
      (ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ (eval θ f)).symm

/-- For a twist, the value of the closure of a braid is the trace, over all the strands, of the
value of the braid. -/
theorem eval_braidClosure_eq_ribbonTrace_braidWord {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C)
    {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    eval θ (braidClosure V w) =
      ribbonTrace θ (eval θ (braidWord V (m + 1) (w.map fun x => (x.1.val, x.2)))) := by
  refine (eval_closure_eq_ribbonTrace θ (braidTangle V w)).trans ?_
  show ribbonTrace θ (((FreeMonoidalCategory.project signedObj).mapIso
      (λ_ (FreeMonoidalCategory.of (V, true))).symm).hom ≫
    eval θ (closeStrands V m (braidWord V (m + 1) (w.map fun x => (x.1.val, x.2)))) ≫
      ((FreeMonoidalCategory.project signedObj).mapIso
        (λ_ (FreeMonoidalCategory.of (V, true))).symm).inv) = _
  exact (ribbonTrace_conj θ _ _).trans (ribbonTrace_eval_closeStrands hθ V m _)

/-- The value of the braid of a concatenated word is the composite of the values, the second
word first. -/
theorem eval_braidWord_append (θ : 𝟭 C ≅ 𝟭 C) (V : C) (k : ℕ) (w w' : List (ℕ × Bool)) :
    eval θ (braidWord V k (w ++ w')) = eval θ (braidWord V k w') ≫ eval θ (braidWord V k w) := by
  induction w with
  | nil => exact (Category.comp_id _).symm
  | cons x w ih => simp only [List.cons_append, braidWord, eval_comp, ih, Category.assoc]

/-- The first Markov move: for a twist, the closures of the braids of the words `w w'` and
`w' w` have the same value. -/
theorem eval_braidClosure_append_comm {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C) {m : ℕ}
    (w w' : List (Fin (m + 1 - 1) × Bool)) :
    eval θ (braidClosure V (w ++ w')) = eval θ (braidClosure V (w' ++ w)) := by
  rw [eval_braidClosure_eq_ribbonTrace_braidWord hθ, eval_braidClosure_eq_ribbonTrace_braidWord hθ,
    List.map_append, List.map_append, eval_braidWord_append, eval_braidWord_append]
  exact ribbonTrace_comm θ _ _

/-- The value of the closure of the trivial braid on one strand is the dimension of the
colour. -/
theorem eval_braidClosure_nil (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    eval θ (braidClosure (n := 1) V []) = ribbonDim θ V := by
  have h : eval θ (braidTangle (m := 0) V []) = 𝟙 V := by
    show (FreeMonoidalCategory.project signedObj).map
        (λ_ (FreeMonoidalCategory.of (V, true))).inv ≫ 𝟙 _ ≫
      (FreeMonoidalCategory.project signedObj).map
        (λ_ (FreeMonoidalCategory.of (V, true))).hom = 𝟙 V
    rw [Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id]
    exact CategoryTheory.Functor.map_id _ _
  exact (eval_closure_eq_ribbonTrace θ _).trans (congrArg (ribbonTrace θ) h)

/-- The second Markov move changes the framing: for a twist, the closure of the generator on two
strands has the value of the unknot with one full twist, the trace of the twist of the colour. -/
theorem eval_braidClosure_generator {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C) :
    eval θ (braidClosure (n := 2) V [(0, true)]) = ribbonTrace θ (θ.hom.app V) := by
  refine (eval_braidClosure_eq_ribbonTrace_braidWord hθ V _).trans ?_
  show ribbonTrace θ (𝟙 ((𝟙_ C ⊗ V) ⊗ V) ≫ (α_ (𝟙_ C) V V).hom ≫
    (𝟙 (𝟙_ C) ⊗ₘ (β_ V V).hom) ≫ (α_ (𝟙_ C) V V).inv) = ribbonTrace θ (θ.hom.app V)
  rw [Category.id_comp, id_tensorHom, ribbonTrace_comm, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, id_whiskerLeft, ribbonTrace_comm, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  exact congrArg (ribbonTrace θ) (ModifiedTrace.rightPartialTrace_braiding θ V)

/-- The factor `R ⊗ Id` on three strands coloured `V`: the braiding `R` of `V` with itself on
the first two strands. -/
def braidingFirst (V : C) : ((𝟙_ C ⊗ V) ⊗ V) ⊗ V ⟶ ((𝟙_ C ⊗ V) ⊗ V) ⊗ V :=
  ((α_ (𝟙_ C) V V).hom ≫ 𝟙_ C ◁ (β_ V V).hom ≫ (α_ (𝟙_ C) V V).inv) ▷ V

/-- The factor `Id ⊗ R⁻¹` on three strands coloured `V`: the inverse of the braiding `R` of `V`
with itself on the last two strands. -/
def braidingInvLast (V : C) : ((𝟙_ C ⊗ V) ⊗ V) ⊗ V ⟶ ((𝟙_ C ⊗ V) ⊗ V) ⊗ V :=
  (α_ (𝟙_ C ⊗ V) V V).hom ≫ (𝟙_ C ⊗ V) ◁ (β_ V V).inv ≫ (α_ (𝟙_ C ⊗ V) V V).inv

/-- The homomorphism of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the figure-eight knot: for a twist, the
closure of this word on three strands has as value the trace of the product of four factors
`(R ⊗ Id) (Id ⊗ R⁻¹) (R ⊗ Id) (Id ⊗ R⁻¹)`, written here in the order of composition.  A letter
`σ₀` gives the factor `R ⊗ Id`, a letter `σ₁⁻¹` the factor `Id ⊗ R⁻¹`, and the last letter of
the word acts first. -/
theorem eval_braidClosure_figureEight {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C) :
    eval θ (braidClosure (n := 3) V [(0, true), (1, false), (0, true), (1, false)]) =
      ribbonTrace θ
        (braidingInvLast V ≫ braidingFirst V ≫ braidingInvLast V ≫ braidingFirst V) := by
  refine (eval_braidClosure_eq_ribbonTrace_braidWord hθ V _).trans ?_
  refine congrArg (ribbonTrace θ) ?_
  show (((𝟙 (((𝟙_ C ⊗ V) ⊗ V) ⊗ V) ≫
      ((α_ (𝟙_ C ⊗ V) V V).hom ≫ (𝟙 (𝟙_ C ⊗ V) ⊗ₘ (β_ V V).inv) ≫ (α_ (𝟙_ C ⊗ V) V V).inv)) ≫
      (((α_ (𝟙_ C) V V).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ (β_ V V).hom) ≫ (α_ (𝟙_ C) V V).inv) ⊗ₘ 𝟙 V)) ≫
      ((α_ (𝟙_ C ⊗ V) V V).hom ≫ (𝟙 (𝟙_ C ⊗ V) ⊗ₘ (β_ V V).inv) ≫ (α_ (𝟙_ C ⊗ V) V V).inv)) ≫
      (((α_ (𝟙_ C) V V).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ (β_ V V).hom) ≫ (α_ (𝟙_ C) V V).inv) ⊗ₘ 𝟙 V) = _
  simp only [braidingFirst, braidingInvLast, Category.id_comp, Category.assoc, id_tensorHom,
    tensorHom_id]

end Evaluation

/-! ### The link diagram drawn by the closure -/

section Drawing

open LinkCodeSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A letter of a braid word has no coupon. -/
theorem noCoupon_braidLetter (V : C) (s : Bool) : ∀ k i : ℕ, NoCoupon (braidLetter V s k i)
  | 0, _ => trivial
  | 1, _ => trivial
  | k + 2, i => by
    by_cases h : i = k
    · subst h
      rw [braidLetter_last]
      cases s <;> exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
    · rw [braidLetter_of_ne V s h]
      exact ⟨noCoupon_braidLetter V s (k + 1) i, trivial⟩

/-- The diagram of a braid word has no coupon. -/
theorem noCoupon_braidWord (V : C) (k : ℕ) : ∀ w : List (ℕ × Bool), NoCoupon (braidWord V k w)
  | [] => trivial
  | x :: w => ⟨noCoupon_braidWord V k w, noCoupon_braidLetter V x.2 k x.1⟩

/-- Closing strands of a diagram without coupons gives a diagram without coupons. -/
theorem noCoupon_closeStrands (V : C) : ∀ (k : ℕ)
    (f : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))),
    NoCoupon f → NoCoupon (closeStrands V k f)
  | 0, _, h => h
  | k + 1, f, h => noCoupon_closeStrands V k (closeLast V f)
      ⟨trivial, ⟨trivial, trivial⟩, trivial, ⟨h, trivial⟩, trivial,
        ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩

/-- The closure of a braid has no coupon. -/
theorem noCoupon_braidClosure (V : C) : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
    NoCoupon (braidClosure V w)
  | 0, _ => trivial
  | m + 1, w => ⟨trivial, ⟨⟨⟨trivial, noCoupon_closeStrands V m _ (noCoupon_braidWord V (m + 1)
    (w.map fun x => (x.1.val, x.2))), trivial⟩, trivial⟩, trivial⟩, trivial, trivial⟩

/-- The closure of a braid draws a link diagram. -/
theorem isSome_linkCode_braidClosure (V : C) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (linkCode (braidClosure V w)).isSome = true :=
  (linkCode_isSome_iff _).2 (noCoupon_braidClosure V w)

end Drawing

end BraidClosureSanity

end RibbonDiagramB
