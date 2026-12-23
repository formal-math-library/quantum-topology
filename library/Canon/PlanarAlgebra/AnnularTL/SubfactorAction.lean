/-
Annular Temperley–Lieb tangles acting on planar algebras, after V. F. R. Jones.
-/
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.Star

/-!
# Annular Temperley–Lieb tangles acting on a planar algebra

An annular Temperley–Lieb tangle is drawn in generic position as a rectangle with one hole: cups
and caps above the hole, some strings passing the hole on its left and on its right, and cups and
caps below it. Surrounding by such a tangle maps the levels of a planar algebra to each other.
Besides the levels `k ≥ 1` there are two levels without marked points, the spaces of closed
networks with unshaded and with shaded outer region; the second is realised inside level one by
putting a straight string on the left.

## Main definitions

* `PlanarAlgebraB.AnnularTLTangle`: annular Temperley–Lieb tangles in generic position, with
  their gluing and their inversion.
* `PlanarAlgebraB.Presentation.levelSpace`: the spaces of a planar algebra at the objects of the
  shaded annular category, with the form `PlanarAlgebraB.Presentation.levelForm`.
* `PlanarAlgebraB.Presentation.annularMap`: the map given by an annular tangle.
* `PlanarAlgebraB.Presentation.IsAnnularSubmodule`,
  `PlanarAlgebraB.Presentation.IsIrreducibleAnnularSubmodule`.
-/

universe u v w

namespace PlanarAlgebraB

open AnnularTL

variable {L : ℕ → Type u}

/-! ### Boundaries -/

/-- The shading of the region at the distinguished interval of a boundary.

See more: jones-planar-algebras-i p.108
See more: jones-annular-structure-subfactors p.6
Convention: a boundary with marked points has its distinguished interval unshaded. -/
def markShade : ShadedObj → Bool
  | .empty s => s
  | .marked _ => false

/-- The level of a planar algebra in which the space of a boundary lies: a network with shaded
outer region is drawn on the right of a straight string, at level one.

See more: jones-planar-algebras-i p.21
See more: jones-planar-algebras-i p.22
Convention: the networks with shaded outer region are read behind a straight string at level one, in the right half of the box, as the source reads them in `P_{1,1}`. -/
def levelIndex : ShadedObj → ℕ
  | .empty false => 0
  | .empty true => 1
  | .marked k => k

/-! ### Lists of cups and caps -/

/-- A cup (`false`) or cap (`true`) at a position as a slice over any labels. -/
def plainSlice (g : ℕ × Bool) : Slice L :=
  (g.1, Sum.inl g.2)

/-- A list of cups and caps as a list of slices over any labels. -/
def plainWord (w : List (ℕ × Bool)) : List (Slice L) :=
  w.map plainSlice

/-- A list of cups and caps fits between rows of `a` and `b` end points. -/
def PlainValid (a : ℕ) (w : List (ℕ × Bool)) (b : ℕ) : Prop :=
  Valid (L := fun _ => Empty) false a (plainWord w) b

instance PlainValid.decidable (a : ℕ) (w : List (ℕ × Bool)) (b : ℕ) :
    Decidable (PlainValid a w b) := by
  unfold PlainValid
  infer_instance

/-- The cups and caps of a list moved `i` strings to the right. -/
def plainShift (i : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.map fun g => (i + g.1, g.2)

/-- A list of cups and caps reflected in a horizontal line. -/
def plainStar (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (w.map fun g => (g.1, !g.2)).reverse

/-- Nested caps with `i` strings on their left, the outermost first. -/
def plainCaps (i n : ℕ) : List (ℕ × Bool) :=
  (List.range n).map fun t => (i + t, true)

/-- Nested cups with `i` strings on their left, the innermost first. -/
def plainCups (i n : ℕ) : List (ℕ × Bool) :=
  (List.range n).reverse.map fun t => (i + t, false)

theorem plainWord_append (w w' : List (ℕ × Bool)) :
    (plainWord (w ++ w') : List (Slice L)) = plainWord w ++ plainWord w' :=
  List.map_append

theorem plainWord_plainShift (i : ℕ) (w : List (ℕ × Bool)) :
    (plainWord (plainShift i w) : List (Slice L)) = (plainWord w).map (Slice.shift i) := by
  simp [plainWord, plainShift, plainSlice, Slice.shift, Function.comp_def]

namespace PlainValid

variable {a b c : ℕ} {w w' : List (ℕ × Bool)}

/-- A list of cups and caps is valid over any labels and any shading. -/
theorem valid (h : PlainValid a w b) (s : Bool) : Valid s a (plainWord w : List (Slice L)) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨p, _ | _⟩ := g
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, ih h.2⟩

theorem append (h : PlainValid a w b) (h' : PlainValid b w' c) : PlainValid a (w ++ w') c := by
  unfold PlainValid
  rw [plainWord_append]
  exact Valid.append h h'

theorem shift (h : PlainValid a w b) (i r : ℕ) :
    PlainValid (i + a + r) (plainShift i w) (i + b + r) := by
  unfold PlainValid
  rw [plainWord_plainShift]
  exact (h.valid (shade false i)).shift r

theorem star (h : PlainValid a w b) : PlainValid b (plainStar w) a := by
  have e : (plainWord (plainStar w) : List (Slice fun _ => Empty)) =
      @starWord _ (fun _ => ⟨id⟩) (plainWord w) := by
    simp [plainWord, plainStar, starWord, plainSlice, Slice.star, Function.comp_def]
  unfold PlainValid
  rw [e]
  exact @Valid.star _ (fun _ => ⟨id⟩) _ _ _ _ h

theorem cast {a' b' : ℕ} (h : PlainValid a w b) (ha : a = a') (hb : b = b') :
    PlainValid a' w b' :=
  ha ▸ hb ▸ h

/-- Nested caps add `2 * n` strings. -/
theorem caps {i : ℕ} (h : i ≤ a) (n : ℕ) : PlainValid a (plainCaps i n) (a + (n + n)) := by
  have e : plainCaps i n = plainShift i (plainCaps 0 n) := by
    simp [plainCaps, plainShift]
  have h₀ : PlainValid (a - i) (plainCaps 0 n) (a - i + (n + n)) := by
    have := valid_caps (L := fun _ => Empty) false (a - i) n
    unfold PlainValid
    simp [plainWord, plainCaps, plainSlice, Function.comp_def]
    exact this
  rw [e]
  exact (h₀.shift i 0).cast (by omega) (by omega)

/-- Nested cups remove `2 * n` strings. -/
theorem cups {i : ℕ} (h : i ≤ a) (n : ℕ) : PlainValid (a + (n + n)) (plainCups i n) a := by
  have e : plainCups i n = plainShift i (plainCups 0 n) := by
    simp [plainCups, plainShift]
  have h₀ : PlainValid (a - i + (n + n)) (plainCups 0 n) (a - i) := by
    have := valid_cups (L := fun _ => Empty) false (a - i) n
    unfold PlainValid
    simp [plainWord, plainCups, plainSlice, Function.comp_def, List.map_reverse]
    rw [List.map_reverse] at this
    exact this
  rw [e]
  exact (h₀.shift i 0).cast (by omega) (by omega)

end PlainValid

/-! ### Annular Temperley–Lieb tangles -/

/-- An annular Temperley–Lieb tangle from the boundary `a` to the boundary `b`, in generic
position: the annulus lies between an inner rectangle, the hole, with the marked points of `a`
half on its top and half on its bottom edge, and an outer rectangle with those of `b`; both
distinguished intervals are the left edges. Read from the top, there are cups and caps, then the
hole with `left` strings passing on its left and `right` on its right, then cups and caps; there
are no further discs. The shading of the far left region is that of `b`, and it gives the left
edge of the hole the shading of `a`.

See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.108
Convention: marked points sit half on the top and half on the bottom edge of a rectangle, the distinguished interval on the left; a boundary without marked points records the shading next to it; tangles are taken in generic position, not yet up to isotopy. -/
structure AnnularTLTangle (a b : ShadedObj) : Type where
  /-- The number of strings that pass the hole on its left. -/
  left : ℕ
  /-- The number of strings that pass the hole on its right. -/
  right : ℕ
  /-- The cups and caps above the hole. -/
  above : List (ℕ × Bool)
  /-- The cups and caps below the hole. -/
  below : List (ℕ × Bool)
  above_valid : PlainValid (b.weight) above (left + a.weight + right)
  below_valid : PlainValid (left + a.weight + right) below (b.weight)
  shade_left : shade (markShade b) left = markShade a

namespace AnnularTLTangle

variable {a b c : ShadedObj}

/-- The shadings left of the holes combine when annuli are glued. -/
theorem shade_left_add (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) :
    shade (markShade c) (S.left + T.left) = markShade a := by
  rw [shade_add, S.shade_left, T.shade_left]

/-- Turned inside out, the shading left of the hole is the former one outside. -/
theorem shade_left_symm (T : AnnularTLTangle a b) :
    shade (markShade a) T.left = markShade b := by
  rw [← T.shade_left, shade_shade]

/-- The tangle with only radial strings: the identity at a boundary.

See more: jones-planar-algebras-i p.17
See more: standard notion (Jones, The annular structure of subfactors, §2) -/
protected def id (a : ShadedObj) : AnnularTLTangle a a where
  left := 0
  right := 0
  above := []
  below := []
  above_valid := (Nat.zero_add (a.weight)).symm
  below_valid := Nat.zero_add (a.weight)
  shade_left := by simp [shade]

/-- Gluing of annuli: `comp S T` puts the outer rectangle of `T` into the hole of `S`.

See more: jones-planar-algebras-i p.16 -/
def comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) : AnnularTLTangle a c where
  left := S.left + T.left
  right := T.right + S.right
  above := S.above ++ plainShift S.left T.above
  below := plainShift S.left T.below ++ S.below
  above_valid :=
    (S.above_valid.append (T.above_valid.shift S.left S.right)).cast rfl (by omega)
  below_valid :=
    ((T.below_valid.shift S.left S.right).append S.below_valid).cast (by omega) rfl
  shade_left := S.shade_left_add T

/-- The annulus turned inside out by reflection in its middle circle: the parts above and below
the hole are reflected upside down, and the strings that passed the hole become nested caps and
cups around the new hole.

See more: jones-annular-structure-subfactors p.7
Convention: the reflection reverses orientation and fixes both distinguished intervals. -/
def adjoint (T : AnnularTLTangle a b) : AnnularTLTangle b a where
  left := T.left
  right := T.right
  above := plainCaps (a.weight) T.right ++
    (plainCaps 0 T.left ++ plainShift T.left (plainStar T.above))
  below := plainShift T.left (plainStar T.below) ++
    (plainCups 0 T.left ++ plainCups (a.weight) T.right)
  above_valid := by
    have h₁ := PlainValid.caps (Nat.le_refl (a.weight)) T.right
    have h₂ := PlainValid.caps (Nat.zero_le (a.weight + (T.right + T.right))) T.left
    have h₃ := T.above_valid.star.shift T.left T.right
    exact h₁.append ((h₂.cast rfl (by omega)).append h₃)
  below_valid := by
    have h₁ := T.below_valid.star.shift T.left T.right
    have h₂ := PlainValid.cups (Nat.zero_le (a.weight + (T.right + T.right))) T.left
    have h₃ := PlainValid.cups (Nat.le_refl (a.weight)) T.right
    exact h₁.append ((h₂.cast (by omega) rfl).append h₃)
  shade_left := T.shade_left_symm

/-- The slices of the tangle read from the top, the hole being one slice without a label. Two
tangles differ by one isotopy move of the annulus, keeping both rectangles fixed, when these lists
differ by a zigzag or by an exchange of heights. -/
def word (T : AnnularTLTangle a b) : List (Slice (Holed fun _ => Empty)) :=
  plainWord T.above ++ (T.left, Sum.inr ⟨a.weight, none⟩) :: plainWord T.below

/-- One isotopy move of the annulus keeping both rectangles fixed: the lists of slices, the hole
being one slice, differ by removing a zigzag or by exchanging the heights of two distant slices;
the hole itself makes no full turn.

See more: jones-planar-algebras-i p.98
See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.17
Convention: one of the two changes that an isotopy in general position makes, read in one direction: two distant slices, the hole counting as one, exchange heights, or a zigzag at an inflection is removed; as both boundaries stay fixed, the hole never turns. -/
def IsIsotopyMove (T T' : AnnularTLTangle a b) : Prop :=
  Step (fun x => x.2.isSome) T.word T'.word

/-- Two tangles are isotopic, by an isotopy of the annulus that fixes both rectangles pointwise,
when they are connected by removals and insertions of zigzags and by exchanges of the heights of
distant slices, the hole counting as a slice.  Smooth isotopies that fix the boundary connect the
same tangles, by `ComparisonTheorems.AnnularIsotopy.isIsotopic_iff_isIsotopic_of_realizes_proved`.

See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.17
Convention: isotopy of tangles in generic position is the equivalence generated by these moves; the hole makes no full turn, as both boundaries stay fixed; smooth isotopies of the annulus that fix its boundary are proved to connect the same tangles. -/
def IsIsotopic (T T' : AnnularTLTangle a b) : Prop :=
  Relation.EqvGen IsIsotopyMove T T'

/-- `T'` is `T` with one contractible circle removed: somewhere among the slices of `T` a cap is
directly followed by the cup on the same two strings, and `T'` has the other slices.

See more: jones-annular-structure-subfactors p.4
Convention: the circle is in standard form, one cap directly followed by its cup, at any height and any place along it, hence in any region; removal is not closed under isotopy, a circle drawn otherwise being first brought to this form by `IsIsotopic`. -/
def IsCircleRemoval (T T' : AnnularTLTangle a b) : Prop :=
  ∃ (u v : List (Slice (Holed fun _ => Empty))) (p : ℕ),
    T.word = u ++ [Slice.cap p, Slice.cup p] ++ v ∧ T'.word = u ++ v

/-- The tangle that fills the hole of an annular Temperley–Lieb tangle with a tangle.

See more: jones-planar-algebras-i p.17
Convention: this is the action of the annular tangles without labelled boxes, those of `A(∅)`. -/
def insert (T : AnnularTLTangle a b) :
    TangleB L (markShade a) (a.weight) (a.weight) →
      TangleB L (markShade b) (b.weight) (b.weight) :=
  Quot.map
    (fun w => ⟨plainWord T.above ++ w.1.map (Slice.shift T.left) ++ plainWord T.below,
      ((T.above_valid.valid _).append (Valid.shift (T.shade_left.symm ▸ w.2) T.right)).append
        (T.below_valid.valid _)⟩)
    fun _ _ h => ((h.map_shift T.left).append_left _).append_right _

theorem insert_ofWord (T : AnnularTLTangle a b) (w : List (Slice L))
    (hw : Valid (markShade a) (a.weight) w (a.weight)) :
    T.insert (TangleB.ofWord w hw) =
      TangleB.ofWord (plainWord T.above ++ w.map (Slice.shift T.left) ++ plainWord T.below)
        (((T.above_valid.valid _).append (Valid.shift (T.shade_left.symm ▸ hw) T.right)).append
          (T.below_valid.valid _)) :=
  rfl

end AnnularTLTangle

/-! ### The action on a planar algebra -/

namespace Presentation

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The element that a combination of tangles presents at a boundary; a combination of closed
networks with shaded outer region presents its image behind a straight string at level one.

See more: jones-planar-algebras-i p.22
See more: jones-planar-algebras-i p.17
See more: jones-planar-algebras-i p.21
Convention: at the shaded empty boundary the combinations are all those of closed networks with shaded outer region, read in the right half of the box at level one as in the partition function of the source; a network left of the string has unshaded outer region and belongs to the other empty boundary. -/
noncomputable def levelMap (Φ : Presentation K L P incl) : (a : ShadedObj) →
    MonoidAlgebra K (TangleB L (markShade a) (a.weight) (a.weight)) →ₗ[K]
      P (levelIndex a)
  | .empty false => (Φ.toFun 0).toLinearMap
  | .empty true =>
    (Φ.toFun 1).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K TangleB.addStrandLeft
  | .marked k => (Φ.toFun k).toLinearMap

/-- The graded piece of a planar algebra at an object of the shaded annular category, one of the
spaces between which the annular tangles act: at `[k]` the whole of `P k = P₀,ₖ`, at the empty
boundary with unshaded region `P 0 = P₀,₀`, and at the empty boundary with shaded region what
closed networks with shaded outer region present, such a network being seen in the right half of
the box at level one, where the partition function reads it. In a planar algebra this last space
is `P₁,₁ = straight 1 1`; in a general presentation `P₁,₁` also has the networks left of the
string, which lie in the other empty boundary.

See more: jones-annular-structure-subfactors p.3
See more: jones-planar-algebras-i p.22
See more: jones-planar-algebras-i p.21
Convention: the graded pieces P₀^± and P_k of the planar algebra, an empty boundary named by shading, not by a sign, as sources differ on which of P₀^± is shaded; the shaded one is read in P₁ from networks right of a string, as Z reads them; not the family P_{j,k} (`straight`); it is P₁,₁ when dim P₀ = 1. -/
noncomputable def levelSpace (Φ : Presentation K L P incl) (a : ShadedObj) :
    Submodule K (P (levelIndex a)) :=
  LinearMap.range (Φ.levelMap a)

theorem levelMap_mem (Φ : Presentation K L P incl) (a : ShadedObj)
    (y : MonoidAlgebra K (TangleB L (markShade a) (a.weight) (a.weight))) :
    Φ.levelMap a y ∈ Φ.levelSpace a :=
  ⟨y, rfl⟩

open Classical in
/-- A combination of tangles presenting an element of the space of a boundary, one with the
property `q` if there is one. -/
noncomputable def levelLift (Φ : Presentation K L P incl) {a : ShadedObj} (x : Φ.levelSpace a)
    (q : MonoidAlgebra K (TangleB L (markShade a) (a.weight) (a.weight)) → Prop := fun _ => True) :
    MonoidAlgebra K (TangleB L (markShade a) (a.weight) (a.weight)) :=
  if h : ∃ y, Φ.levelMap a y = x ∧ q y then h.choose
  else Classical.choose (LinearMap.mem_range.1 x.2)

/-- The combination chosen for an element of the space of a boundary presents that element. -/
theorem levelMap_levelLift (Φ : Presentation K L P incl) {a : ShadedObj} (x : Φ.levelSpace a)
    {q : MonoidAlgebra K (TangleB L (markShade a) (a.weight) (a.weight)) → Prop} :
    Φ.levelMap a (Φ.levelLift x q) = x := by
  unfold levelLift
  split
  · next h => exact h.choose_spec.1
  · exact Classical.choose_spec (LinearMap.mem_range.1 x.2)

/-- The map `Z_T` of an annular Temperley–Lieb tangle `T`: an element of the space of the inner
boundary is presented by a combination of tangles, these are put into the hole, and the result is
read in the space of the outer boundary.

See more: jones-planar-algebras-i p.16
See more: jones-planar-algebras-i p.17
Convention: only annular tangles without labelled boxes, those of `A(∅)`, act; one presenting combination is chosen; the result does not depend on it, since the kernel of a presentation is stable under annular tangles, a string beside a shaded empty hole being taken into the hole. -/
noncomputable def annularMap (Φ : Presentation K L P incl) {a b : ShadedObj}
    (T : AnnularTLTangle a b) (x : Φ.levelSpace a) : Φ.levelSpace b :=
  ⟨Φ.levelMap b (MonoidAlgebra.mapDomain T.insert (Φ.levelLift x)), Φ.levelMap_mem b _⟩

/-- A family of subspaces of the spaces of a planar algebra is a submodule for annular
Temperley–Lieb when every annular Temperley–Lieb tangle carries it into itself.

See more: jones-annular-structure-subfactors p.8
See more: jones-planar-algebras-i p.108
Convention: submodules for the annular Temperley–Lieb tangles, those of `A(∅)`; tangles with labelled discs beside the hole are not required to preserve the subspaces. -/
def IsAnnularSubmodule (Φ : Presentation K L P incl)
    (W : ∀ a, Submodule K (Φ.levelSpace a)) : Prop :=
  ∀ ⦃a b : ShadedObj⦄ (T : AnnularTLTangle a b), ∀ x ∈ W a, Φ.annularMap T x ∈ W b

/-- An irreducible submodule for annular Temperley–Lieb: a submodule that is not zero and whose
only submodules are zero and itself.

See more: jones-annular-structure-subfactors p.7
Convention: irreducible for the tangles of `A(∅)` alone. -/
def IsIrreducibleAnnularSubmodule (Φ : Presentation K L P incl)
    (W : ∀ a, Submodule K (Φ.levelSpace a)) : Prop :=
  Φ.IsAnnularSubmodule W ∧ (∃ a, W a ≠ ⊥) ∧
    ∀ U : ∀ a, Submodule K (Φ.levelSpace a), Φ.IsAnnularSubmodule U → (∀ a, U a ≤ W a) →
      (∀ a, U a = ⊥) ∨ U = W

end CommRing

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- The inner product `⟨x, y⟩ = Z(y* x)` on the space of a boundary of a planar *-algebra, `y*` being
the adjoint of `y` in the star algebra `P`. A combination of tangles that presents `y*`, the adjoint
of one that presents `y`, is stacked with one that presents `x`, all strings are closed and the
closed network is evaluated, without normalisation, the outer region having the shading of the
boundary.

See more: jones-annular-structure-subfactors p.8
See more: jones-planar-algebras-i p.27
Convention: linear in x, conjugate-linear in y; closed around the right, as around the left when spherical; for planar *-algebras with dim P₀ = dim P₁,₁ = 1, where Z is the partition function and lifts agree; outside, where lifts may disagree, the partition function's value (zero off scalars) for one pair of lifts. The lift of y is one whose adjoint presents y*, if there is one. -/
noncomputable def levelForm (Φ : Presentation 𝕜 L P incl) {a : ShadedObj}
    (x y : Φ.levelSpace a) : 𝕜 :=
  Φ.partitionFunction (markShade a)
    (MonoidAlgebra.mapDomain (TangleB.closureRight (a.weight))
      (TangleB.starCombination (Φ.levelLift y fun g =>
          Φ.levelMap a (TangleB.starCombination g) = star (y : P (levelIndex a))) *
        Φ.levelLift x))

end CStar

end Presentation

end PlanarAlgebraB
