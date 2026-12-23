/-
The category of coloured ribbon graphs between sequences of coloured signs, with its tensor
product, after Turaev, Quantum invariants of knots and 3-manifolds, Chapter I, as recalled by
Blanchet, Costantino, Geer and Patureau-Mirand, Non semi-simple TQFTs, Section 2.2.
-/
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.RowJoin
import Mathlib.CategoryTheory.InducedCategory

/-!
# The category of coloured ribbon graphs between sequences

The objects of this category are finite sequences of objects of `C` with signs. Such a sequence
is drawn as a row of equally spaced points on the centre line of the square, which is the line
of the picture plane seen by the viewer, and a morphism between two sequences is a linear
combination of isotopy classes of coloured ribbon graphs between their rows. The tensor product
concatenates sequences and places graphs side by side.

The isotopy classes are the morphisms of `Published3.RibbonIsotopyCat` over the open square: an
isotopy moves space or deforms a graph through ribbon graphs, so coupons may bend and ribbons may
slide along them.

## Main definitions

* `RibbonGraphB.RibCat.row`: the row of points of a sequence.
* `RibbonGraphB.RibCat.Seq`: the category of sequences and linear combinations of isotopy classes
  of graphs between rows.
* `RibbonGraphB.RibCat.joinFigure`: the ribbons that join two rows, placed side by side in the
  two halves of the square, to the row of the concatenated sequence.
* `RibbonGraphB.RibCat.IsSideBySide`: an isotopy class of graphs between the rows of two
  concatenated sequences shows two isotopy classes side by side.
* `RibbonGraphB.RibCat.tensorHom`: the tensor product of two morphisms between rows.
* `RibbonGraphB.RibCat.ofGraph`: the morphism that a coloured ribbon graph gives.
* `RibbonGraphB.RibCat`: the category of coloured ribbon graphs between sequences with its
  tensor product.
-/

open CategoryTheory MonoidalCategory Set
open ComplementaryLemmas (exists_join exists_mk_toSurface_eq isIso_mk_join)
open Published3 (RibbonIsotopyCat)

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibCat

variable {C : Type u}

/-- The point that the entry `i` of a sequence of `n` coloured signs gives, where entries are
counted from `0`: it lies on the centre line of the square at `(1 / 2, (2 i + 1) / (2 n))`, is
framed by the first coordinate direction, and has the colour of the entry. A band that ends at
the point is directed upwards when the Boolean of the entry is `true`, which is the sign `+`,
and downwards when it is `false`, which is the sign `-`. -/
def rowPt (η : List (C × Bool)) (i : Fin η.length) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, (2 * (i : ℕ) + 1 : ℝ) / (2 * η.length)), (1, 0), (η.get i).1, (η.get i).2)

/-- The points of a row lie in the open square. -/
theorem rowPt_mem_openSquare (η : List (C × Bool)) (i : Fin η.length) :
    (rowPt η i).1 ∈ openSquare := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (η.length : ℝ) := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < 2 * (η.length : ℝ) := by linarith
  have h1 : (0 : ℝ) < (2 * ((i : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ)) :=
    div_pos (by linarith) hn
  have h2 : (2 * ((i : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ)) < 1 := by
    rw [div_lt_one hn]
    linarith
  exact ⟨⟨by norm_num [rowPt], by norm_num [rowPt]⟩, h1, h2⟩

/-- The points of a row have non-zero framing vectors. -/
theorem rowPt_framing_ne_zero (η : List (C × Bool)) (i : Fin η.length) : (rowPt η i).2.1 ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.fst h)

/-- Two entries of a sequence that give points at the same position are the same entry. -/
theorem rowPt_position_injective (η : List (C × Bool)) {i j : Fin η.length}
    (h : (rowPt η i).1 = (rowPt η j).1) : i = j := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (η.length : ℝ) := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (2 * (η.length : ℝ)) ≠ 0 := by linarith
  have h2 : (2 * ((i : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ)) =
      (2 * ((j : ℕ) : ℝ) + 1) / (2 * (η.length : ℝ)) := congrArg Prod.snd h
  rw [div_left_inj' hn] at h2
  have h3 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h3)

/-- The row of a sequence of coloured signs: the object of the category of ribbon diagrams over
the square whose points are those of the entries of the sequence. The entries stand on the
centre line of the square, equally spaced and in their order, from left to right for a viewer
on the side of the positive first coordinate who looks back at the square, with the heights
upwards; all points are framed towards this viewer. -/
def row (η : List (C × Bool)) : Boundary C where
  pts := range (rowPt η)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact rowPt_mem_openSquare η i
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact rowPt_framing_ne_zero η i
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [rowPt_position_injective η h]

/-- The row of a sequence is the sequence placed by equal strips: the entry `j` of a sequence
of `n` entries gives the centre point of the strip `j / n < y < (j + 1) / n` of the square. -/
theorem row_isPlaced (η : List (C × Bool)) : (row η).IsPlaced η (Block.strip η.length) := by
  show range (rowPt η) = _
  ext a
  simp only [mem_range, mem_iUnion, mem_image]
  have key : ∀ j : Fin η.length,
      Boundary.movePt (Block.strip η.length j) ((1 / 2, 1 / 2), (1, 0), (η.get j).1, (η.get j).2) =
        rowPt η j := by
    intro j
    have hn : (η.length : ℝ) ≠ 0 := by
      have : 0 < η.length := (Nat.zero_le _).trans_lt j.2
      exact_mod_cast this.ne'
    simp only [Boundary.movePt, Block.strip, Block.app_rect, Block.lin_rect, rowPt]
    refine Prod.ext (Prod.ext (by norm_num) ?_)
      (Prod.ext (Prod.ext (by norm_num) (by norm_num)) rfl)
    show (j : ℝ) / η.length + 1 / η.length * (1 / 2) = (2 * (j : ℝ) + 1) / (2 * η.length)
    field_simp
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, _, rfl, key j⟩
  · rintro ⟨j, b, hb, rfl⟩
    refine ⟨j, ?_⟩
    have hb' : b = ((1 / 2, 1 / 2), (1, 0), (η.get j).1, (η.get j).2) := hb
    rw [hb', key j]

/-- The row of a sequence of coloured signs, as an object of the category of `C`-coloured ribbon
diagrams over the square with coefficients in `k`. -/
def rowObj (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (η : List (C × Bool)) : RibbonCat k C :=
  row η

/-- The row of a sequence of coloured signs, as an object of the category of isotopy classes of
`C`-coloured ribbon graphs over the open square. -/
abbrev rowEnds {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (η : List (C × Bool)) : RibbonIsotopyCat openSquareOpens C :=
  .of (row η).toSurface

/-- The category of sequences: an object is a finite sequence of pairs `(V, ε)` of an object
`V` of `C` and a sign `ε`, and the morphisms from `η` to `η'` are the linear combinations, with
coefficients in `k`, of the isotopy classes of `C`-coloured ribbon graphs from the row of `η` to
the row of `η'`, with their composition and identities. -/
abbrev Seq (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Type u :=
  InducedCategory (Free k (RibbonIsotopyCat openSquareOpens C)) fun η : List (C × Bool) =>
    Free.of k (rowEnds η)

/-- Morphisms between sequences are composed as those between their rows. -/
instance (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Category (Seq k C) :=
  inferInstanceAs (Category (InducedCategory _ _))

/-- A sequence of coloured signs as an object of the category of sequences. -/
def Seq.of (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (η : List (C × Bool)) : Seq k C :=
  η

variable [Category.{v} C]

/-- The figure of the ribbons that join two rows placed side by side to the row of the
concatenated sequence. The row of `η`, retracted into the half `y < 1 / 2` of the square, and
the row of `η'`, retracted into the half `y > 1 / 2`, slide straight to their places in the row
of `η ++ η'`: if the sequences have `n` and `n'` entries, the first row goes to the strip
`y < n / (n + n')` of the square and the second to the strip `y > n / (n + n')`. -/
def joinFigure (η η' : List (C × Bool)) : Figure C :=
  (row η).tubeFigure (Block.slide Block.lHalf
      (Block.rect 0 1 0 (η.length / (η.length + η'.length)))) ⊔
    (row η').tubeFigure (Block.slide Block.rHalf
      (Block.rect 0 1 (η.length / (η.length + η'.length))
        (η'.length / (η.length + η'.length))))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The isotopy class `z` of graphs between the rows of the concatenated sequences shows the
isotopy classes `x` and `y` side by side, `x` on the side of the earlier entries. Let `J` be the
juxtaposition of a graph `F` of the class `x` and a graph `G` of the class `y` in the two halves
of the square, and let `S` and `S'` be the graphs of the ribbons that join the sources and the
targets of `F` and `G`, placed in the two halves, to the rows of the concatenated sequences
(`RibbonGraphB.RibCat.joinFigure`). Then `S` followed by `z` is `J` followed by `S'`. -/
def IsSideBySide {η θ η' θ' : List (C × Bool)} (x : rowEnds η ⟶ rowEnds θ)
    (y : rowEnds η' ⟶ rowEnds θ') (z : rowEnds (η ++ η') ⟶ rowEnds (θ ++ θ')) : Prop :=
  ∃ (F : Diagram (row η) (row θ)) (G : Diagram (row η') (row θ'))
    (J : Diagram ((row η).tensor (row η')) ((row θ).tensor (row θ')))
    (S : Diagram ((row η).tensor (row η')) (row (η ++ η')))
    (S' : Diagram ((row θ).tensor (row θ')) (row (θ ++ θ'))),
    RibbonIsotopyCat.mk F.toSurface = x ∧ RibbonIsotopyCat.mk G.toSurface = y ∧ F.IsTensor G J ∧
      S.figure = joinFigure η η' ∧ S'.figure = joinFigure θ θ' ∧
      RibbonIsotopyCat.mk S.toSurface ≫ z =
        RibbonIsotopyCat.mk J.toSurface ≫ RibbonIsotopyCat.mk S'.toSurface

/-- Two isotopy classes of graphs between rows are shown side by side by an isotopy class. -/
theorem exists_isSideBySide {η θ η' θ' : List (C × Bool)} (x : rowEnds η ⟶ rowEnds θ)
    (y : rowEnds η' ⟶ rowEnds θ') : ∃ z, IsSideBySide x y z := by
  obtain ⟨F, rfl⟩ := exists_mk_toSurface_eq x
  obtain ⟨G, rfl⟩ := exists_mk_toSurface_eq y
  obtain ⟨J, hJ⟩ := F.exists_isTensor G
  obtain ⟨S, hS⟩ := exists_join (row_isPlaced η) (row_isPlaced η') (row_isPlaced (η ++ η'))
  obtain ⟨S', hS'⟩ := exists_join (row_isPlaced θ) (row_isPlaced θ') (row_isPlaced (θ ++ θ'))
  have := isIso_mk_join (row_isPlaced η) (row_isPlaced η') (row_isPlaced (η ++ η')) hS
  exact ⟨inv (RibbonIsotopyCat.mk S.toSurface) ≫ RibbonIsotopyCat.mk J.toSurface ≫
    RibbonIsotopyCat.mk S'.toSurface, F, G, J, S, S', rfl, rfl, hJ, hS, hS', by simp⟩

variable (k : Type w) [CommRing k]

/-- The tensor product of two isotopy classes of graphs between rows: the isotopy class that shows
them side by side, with the coefficient `1`. There is exactly one such class. -/
def sideBySide {η θ η' θ' : List (C × Bool)} (x : rowEnds η ⟶ rowEnds θ)
    (y : rowEnds η' ⟶ rowEnds θ') :
    Free.of k (rowEnds (η ++ η')) ⟶ Free.of k (rowEnds (θ ++ θ')) :=
  (Free.embedding k _).map (exists_isSideBySide x y).choose

/-- The tensor product of two morphisms between rows: the bilinear map that sends two isotopy
classes, each with the coefficient `1`, to their tensor product `RibbonGraphB.RibCat.sideBySide`. -/
def tensorHom {η θ η' θ' : List (C × Bool)} :
    (Free.of k (rowEnds (C := C) η) ⟶ Free.of k (rowEnds θ)) →ₗ[k]
      (Free.of k (rowEnds (C := C) η') ⟶ Free.of k (rowEnds θ')) →ₗ[k]
        (Free.of k (rowEnds (C := C) (η ++ η')) ⟶ Free.of k (rowEnds (θ ++ θ'))) :=
  Finsupp.linearCombination k fun x => Finsupp.linearCombination k fun y => sideBySide k x y

/-- The morphism between two sequences that a coloured ribbon graph between their rows gives: its
isotopy class, with the coefficient `1`. -/
def ofGraph {η θ : List (C × Bool)} (F : Diagram (row η) (row θ)) : Seq.of k η ⟶ Seq.of k θ :=
  InducedCategory.homMk ((Free.embedding k _).map (RibbonIsotopyCat.mk F.toSurface))

end RibCat

/-- The category of `C`-coloured ribbon graphs between sequences, with coefficients in `k`, and
its tensor product.

An object is a finite sequence of pairs `(V, ε)` of an object `V` of `C` and a sign `ε`: the
band that ends at the entry is directed upwards for the sign `+`, which is `true`, and downwards
for the sign `-`, which is `false`. At a coupon a vertical band from an entry `(V, +)` counts as
`V`, and one from `(V, -)` as the dual of `V`. Turaev's graphs become these when the directions of
all their bands and annuli are reversed.

A morphism from `η` to `η'` is a formal linear combination, with coefficients in `k`, of isotopy
classes of `C`-coloured ribbon graphs whose free ends are the points of the row of `η` on the
bottom face and those of the row of `η'` on the top face, in the order of the sequences and with
the colours and directions of their entries (`RibbonGraphB.RibCat.Seq`). Graphs are composed by
stacking, the first below the second, bilinearly, and the identity of a sequence is the class of
vertical bands.

The declaration is the tensor product of this category. The tensor product of two sequences is
their concatenation, and the unit is the empty sequence. The tensor product of morphisms is the
bilinear map whose value on the classes of two graphs is the class that shows the two side by
side, the second on the side of the later entries (`RibbonGraphB.RibCat.IsSideBySide`): there is
exactly one such class. The associator and the unitors are the identities that the equalities of
sequences give.

See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.7
Convention: the plane is the unit square, entry i of n (from 0) at (1/2, (2i+1)/(2n)) framed by (1, 0); the sign + is `true`: a band directed upwards, which a coupon counts as V; Turaev directs such a band downwards, so all bands and annuli are directed opposite to his; associator and unitors are identities. -/
@[instance_reducible]
def RibCat (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : MonoidalCategoryStruct (RibCat.Seq k C) where
  tensorObj η η' := RibCat.Seq.of k (List.append η η')
  tensorUnit := RibCat.Seq.of k []
  tensorHom f g := InducedCategory.homMk (RibCat.tensorHom k f.hom g.hom)
  whiskerLeft η _ _ g :=
    InducedCategory.homMk (RibCat.tensorHom k (𝟙 (Free.of k (RibCat.rowEnds η))) g.hom)
  whiskerRight f η :=
    InducedCategory.homMk (RibCat.tensorHom k f.hom (𝟙 (Free.of k (RibCat.rowEnds η))))
  associator η η' η'' := eqToIso (List.append_assoc η η' η'')
  leftUnitor η := eqToIso (List.nil_append η)
  rightUnitor η := eqToIso (List.append_nil η)

end RibbonGraphB

end
