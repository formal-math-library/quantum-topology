import Canon.Topology.Knot.Khovanov.BarNatan
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Data.ZMod.Defs

noncomputable section

open CategoryTheory Bicategory Set Finsupp
open scoped ContDiff Polynomial

/-- Rolfsen's index of the knot the table numbers `10_k`: Rolfsen's `10_162`, equal to `10_161` (the
Perko pair), is dropped, so `10_k` is Rolfsen's `10_k` for `k ≤ 161` and `10_(k+1)` for `k ≥ 162`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §4.3, p. 358, prose
(Acknowledgement and Warning).
Catalogue: qt-not-knot-numbering-convention-for-the-table-rolfsen-numbering-pe. -/
def KnotTable.rolfsenIndexTen (k : ℕ) : ℕ := if k < 162 then k else k + 1

/-- `I' = I ⊔ {a}` follows from the fields. Not claimed: the two resolutions (`numCircles` reads
one chosen representative of `D(L)`), nor §5.2's `x(D₁) = x(D) + 1`, `y(D₁) = y(D)` (the signs
of the other crossings kept). Of signs, what holds: `a` is counted by `numNeg`, Khovanov's
`x(D₁)`, and not by `numPos`, his `y(D₁)`.
See more: Khovanov, A categorification of the Jones polynomial, §5.2, unnumbered (prose).
Catalogue: qt-def-right-twisted-curl-move. -/
def Khovanov.PlaneDiagram.IsRightTwistedCurl (D : PlaneDiagram) (K : Set (ℝ × ℝ))
    (D₁ : PlaneDiagram) (a : ℝ × ℝ) : Prop :=
  D.IsCurlMove (-1) K D₁ ∧ a ∈ D₁.crossings ∩ K

namespace FlatTangle

variable {m n : ℕ}

open DottedCobordismCategory in
/-- `S'` is `S` with a handle attached: in a smooth chart `e` of the cube inside the open box, `S'`
is the tube `x² + y² = 1/4` and `S` the cut tube `x² + y² + f(z) = 1/4` (`f` as in neck cutting),
`S' = S` off the chart, and the two sides of the cut lie on one component of `S`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §9.3, unnumbered (text around
Figure 14).
Catalogue: qt-not-the-handle-variable-h. -/
def Cobordism.IsHandleAttachment {a b : FlatTangle m n} (S S' : Cobordism a b) : Prop :=
  ∃ (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (f : ℝ → ℝ), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    ContDiff ℝ ∞ f ∧ (∀ z, f (-z) = f z) ∧ AntitoneOn f (Ici 0) ∧ (∀ z, 1 / 2 ≤ |z| → f z = 0) ∧
    1 / 4 < f 0 ∧ (∀ z, f z = 1 / 4 → deriv f z ≠ 0) ∧
    e '' cube ⊆ {p | p.1.2 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1} ∧
    S'.carrier \ e '' cube = S.carrier \ e '' cube ∧
    e ⁻¹' S'.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 = 1 / 4} ∧
    e ⁻¹' S.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 + f q.2 = 1 / 4} ∧
    e ((1 / 2, 0), 3 / 4) ∈ connectedComponentIn S.carrier (e ((1 / 2, 0), -3 / 4))

/-- The handle relations over `𝔽₂[H]`, Bar-Natan's `H` being `Polynomial.X`: a surface `S'` with a
handle attached is `H` times the surface `S` without that handle, the instances `[S'] - H [S]`.
A tube that is knotted or linked with the rest of the surface counts as a handle: only the
chart is local.
The printed relation lives in `𝔽₂ ⊗ Cob³/l`: users quotient by the sphere, torus and `4Tu`
relations as well. `deg H = -2` is carried by the grading `CobordismCategory.handleGrading`.
Not claimed: that each instance is homogeneous there (`χ(S') = χ(S) - 2`).
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §9.3, unnumbered (text around
Figure 14).
Catalogue: qt-not-the-handle-variable-h. -/
def CobordismCategory.handleRelations (a b : FlatTangle m n) :
    Set (Quot (@Cobordism.Isotopic m n a b) →₀ (ZMod 2)[X]) :=
  {r | ∃ S S' : Cobordism a b, S.IsHandleAttachment S' ∧
    r = single (Quot.mk _ S') 1 - single (Quot.mk _ S) Polynomial.X}

/-- The objects of `TL`, carrying the bicategory of `T` as an instance.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
def TwoCategory.Carrier (_ : TwoCategory) : Type := TwoCategory.Obj

/-- `TL` as a Mathlib bicategory on `T.Carrier`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
instance (T : TwoCategory) : Bicategory T.Carrier := T.bicategory

/-- `η : a ⟶ b` (flat `(m, n)`-tangles) has degree `d`: it has a representative `S` with
`χ(S) = n + m + d`, `χ` the Euler characteristic of rational singular homology.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
def TwoCategory.HasDegree (T : TwoCategory) {X Y : T.Carrier} {f g : X ⟶ Y} (η : f ⟶ g)
    (d : ℤ) : Prop :=
  ∃ S : Cobordism (T.hom₁ X Y f) (T.hom₁ X Y g), T.hom₂ f g η = Quot.mk _ S ∧
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S.carrier)).homologyEulerChar =
        TwoCategory.Obj.as X + TwoCategory.Obj.as Y + d

/-- The Euler–Temperley–Lieb 2-category `ETL` over `TL = tl`, with equation (11) as laws: degrees
(`χ - n - m`) are `0` on identities and structure isomorphisms and add under composition.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
structure EulerTemperleyLieb where
  /-- The 2-category `TL` of flat tangles and admissible surfaces. -/
  tl : TwoCategory
  hasDegree_id : ∀ {X Y : tl.Carrier} (f : X ⟶ Y), tl.HasDegree (𝟙 f) 0
  hasDegree_comp : ∀ {X Y : tl.Carrier} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (d e : ℤ),
    tl.HasDegree η d → tl.HasDegree θ e → tl.HasDegree (η ≫ θ) (d + e)
  hasDegree_whiskerLeft : ∀ {X Y Z : tl.Carrier} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) (d : ℤ),
    tl.HasDegree η d → tl.HasDegree (f ◁ η) d
  hasDegree_whiskerRight : ∀ {X Y Z : tl.Carrier} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z)
    (d : ℤ), tl.HasDegree η d → tl.HasDegree (η ▷ h) d
  hasDegree_inv : ∀ {X Y : tl.Carrier} {f g : X ⟶ Y} (e : f ≅ g) (d : ℤ),
    tl.HasDegree e.hom d → tl.HasDegree e.inv (-d)
  hasDegree_associator : ∀ {X Y Z W : tl.Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W),
    tl.HasDegree (α_ f g h).hom 0
  hasDegree_leftUnitor : ∀ {X Y : tl.Carrier} (f : X ⟶ Y), tl.HasDegree (λ_ f).hom 0
  hasDegree_rightUnitor : ∀ {X Y : tl.Carrier} (f : X ⟶ Y), tl.HasDegree (ρ_ f).hom 0

namespace EulerTemperleyLieb

variable (E : EulerTemperleyLieb)

/-- The objects of `ETL`: those of `TL`, `n ≥ 0`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
structure Obj (E : EulerTemperleyLieb) where
  /-- The object `n` of `TL`. -/
  as : E.tl.Carrier

/-- A 1-morphism `(a, j)` of `ETL`: a 1-morphism `a` of `TL` (a flat tangle) and an integer `j`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
structure Hom {E : EulerTemperleyLieb} (X Y : E.Obj) where
  /-- The 1-morphism `a` of `TL`. -/
  tangle : X.as ⟶ Y.as
  /-- The integer `j`. -/
  shift : ℤ

/-- A 2-morphism `(a, j₁) ⟶ (b, j₂)` of `ETL`: a 2-morphism of `TL` with a representative `S` of
`χ(S) = n + m + j₂ - j₁`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
@[ext]
structure Hom₂ {E : EulerTemperleyLieb} {X Y : E.Obj} (F G : Hom X Y) where
  /-- The class of admissible surfaces, a 2-morphism of `TL`. -/
  cell : F.tangle ⟶ G.tangle
  hasDegree : E.tl.HasDegree cell (G.shift - F.shift)

/-- `𝟙 n = (Vert_{2n}, 0)` and `(a, j) ≫ (b, k) = (ba, j + k)`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
instance : CategoryStruct E.Obj where
  Hom := Hom
  id X := ⟨𝟙 X.as, 0⟩
  comp F G := ⟨F.tangle ≫ G.tangle, F.shift + G.shift⟩

/-- The hom categories of `ETL`: 2-morphisms composed as in `TL`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
instance homCategory (X Y : E.Obj) : Category (X ⟶ Y) where
  Hom F G := Hom₂ F G
  id F := ⟨𝟙 F.tangle, by convert E.hasDegree_id F.tangle using 2; omega⟩
  comp η θ := ⟨η.cell ≫ θ.cell, by
    convert E.hasDegree_comp _ _ _ _ η.hasDegree θ.hasDegree using 2; omega⟩
  id_comp η := Hom₂.ext (Category.id_comp η.cell)
  comp_id η := Hom₂.ext (Category.comp_id η.cell)
  assoc η θ ι := Hom₂.ext (Category.assoc η.cell θ.cell ι.cell)

/-- An isomorphism of `ETL` from a degree-`0` isomorphism of `TL` between equal integers.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
def isoMk {X Y : E.Obj} {F G : X ⟶ Y} (e : Hom.tangle F ≅ Hom.tangle G)
    (h : Hom.shift F = Hom.shift G) (he : E.tl.HasDegree e.hom 0) : F ≅ G where
  hom := (⟨e.hom, by rw [h, sub_self]; exact he⟩ : Hom₂ F G)
  inv := (⟨e.inv, by
    rw [h, sub_self]; simpa only [neg_zero] using E.hasDegree_inv e 0 he⟩ : Hom₂ G F)
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- `ETL` is a 2-category: whiskering, associator and unitors are those of `TL`.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, equation (11).
Catalogue: qt-con-the-euler-temperley-lieb-2-category-etl. -/
instance : Bicategory E.Obj where
  whiskerLeft F G H η := (⟨Hom.tangle F ◁ Hom₂.cell η, by
    exact (congrArg (E.tl.HasDegree _) (add_sub_add_left_eq_sub _ _ _)).mpr
      (E.hasDegree_whiskerLeft _ _ _ (Hom₂.hasDegree η))⟩ : Hom₂ (F ≫ G) (F ≫ H))
  whiskerRight {_ _ _} {F G} η H := (⟨Hom₂.cell η ▷ Hom.tangle H, by
    exact (congrArg (E.tl.HasDegree _) (add_sub_add_right_eq_sub _ _ _)).mpr
      (E.hasDegree_whiskerRight _ _ _ (Hom₂.hasDegree η))⟩ : Hom₂ (F ≫ H) (G ≫ H))
  associator F G H := E.isoMk (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H)
    (α_ (Hom.tangle F) (Hom.tangle G) (Hom.tangle H)) (add_assoc _ _ _)
    (E.hasDegree_associator _ _ _)
  leftUnitor {X _} F := E.isoMk (F := 𝟙 X ≫ F) (G := F) (λ_ (Hom.tangle F)) (zero_add _)
    (E.hasDegree_leftUnitor _)
  rightUnitor {_ Y} F := E.isoMk (F := F ≫ 𝟙 Y) (G := F) (ρ_ (Hom.tangle F)) (add_zero _)
    (E.hasDegree_rightUnitor _)
  whiskerLeft_id F G := Hom₂.ext (whiskerLeft_id (Hom.tangle F) (Hom.tangle G))
  whiskerLeft_comp F _ _ _ η θ := Hom₂.ext (whiskerLeft_comp _ (Hom₂.cell η) (Hom₂.cell θ))
  id_whiskerLeft η := Hom₂.ext (id_whiskerLeft (Hom₂.cell η))
  comp_whiskerLeft F G _ _ η := Hom₂.ext (comp_whiskerLeft _ _ (Hom₂.cell η))
  id_whiskerRight F G := Hom₂.ext (id_whiskerRight (Hom.tangle F) (Hom.tangle G))
  comp_whiskerRight η θ H := Hom₂.ext (comp_whiskerRight (Hom₂.cell η) (Hom₂.cell θ) _)
  whiskerRight_id η := Hom₂.ext (whiskerRight_id (Hom₂.cell η))
  whiskerRight_comp η G H := Hom₂.ext (whiskerRight_comp (Hom₂.cell η) _ _)
  whisker_assoc F _ _ η H := Hom₂.ext (whisker_assoc _ (Hom₂.cell η) _)
  whisker_exchange η θ := Hom₂.ext (whisker_exchange (Hom₂.cell η) (Hom₂.cell θ))
  pentagon F G H I := Hom₂.ext (pentagon (Hom.tangle F) (Hom.tangle G) (Hom.tangle H) _)
  triangle F G := by apply Hom₂.ext; exact triangle (Hom.tangle F) (Hom.tangle G)

/-- The forgetful 2-functor `ETL → TL`: `(a, j) ↦ a`, the identity on objects and 2-morphisms.
See more: Khovanov, A functor-valued invariant of tangles, §2.3, unnumbered.
Catalogue: qt-con-forgetful-functor-etl-tl. -/
def forget : Pseudofunctor E.Obj E.tl.Carrier where
  obj X := X.as
  map F := Hom.tangle F
  map₂ η := Hom₂.cell η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator F G H := by
    show (α_ (Hom.tangle F) (Hom.tangle G) (Hom.tangle H)).hom =
      𝟙 ((Hom.tangle F ≫ Hom.tangle G) ≫ Hom.tangle H) ≫
      𝟙 (Hom.tangle F ≫ Hom.tangle G) ▷ Hom.tangle H ≫ (α_ _ _ _).hom ≫
      Hom.tangle F ◁ 𝟙 (Hom.tangle G ≫ Hom.tangle H) ≫
      𝟙 (Hom.tangle F ≫ Hom.tangle G ≫ Hom.tangle H)
    simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]
  map₂_left_unitor F := by
    show (λ_ (Hom.tangle F)).hom = 𝟙 (𝟙 _ ≫ Hom.tangle F) ≫ 𝟙 (𝟙 _) ▷ Hom.tangle F ≫ (λ_ _).hom
    simp only [id_whiskerRight, Category.id_comp]
  map₂_right_unitor F := by
    show (ρ_ (Hom.tangle F)).hom = 𝟙 (Hom.tangle F ≫ 𝟙 _) ≫ Hom.tangle F ◁ 𝟙 (𝟙 _) ≫ (ρ_ _).hom
    simp only [whiskerLeft_id, Category.id_comp]

end EulerTemperleyLieb

/-- The part of degree `d` of `Quot Isotopic →₀ 𝔽₂[H]`: the `𝔽₂`-span of the monomials `H^k [S]`
with `χ(S) - (m + n) - 2k = d`, `χ` the Euler characteristic of rational singular homology; so
`deg [S] = χ(S) - (m + n)` (the formula of `TwoCategory.HasDegree`; not printed in §9.3) and
`deg H = -2`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §9.3, unnumbered (text around
Figure 14).
Catalogue: qt-not-the-handle-variable-h. -/
def CobordismCategory.handleGrading (a b : FlatTangle m n) (d : ℤ) :
    Submodule (ZMod 2) (Quot (@Cobordism.Isotopic m n a b) →₀ (ZMod 2)[X]) :=
  Submodule.span (ZMod 2) {r | ∃ (S : Cobordism a b) (k : ℕ),
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S.carrier)).homologyEulerChar = m + n + d + 2 * k ∧
    r = single (Quot.mk _ S) (Polynomial.X ^ k)}

end FlatTangle
