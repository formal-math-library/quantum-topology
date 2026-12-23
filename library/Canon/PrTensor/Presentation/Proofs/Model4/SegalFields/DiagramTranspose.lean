import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringTranspose

/-!
# Exchanging the two directions in the diagram of strings of grids

A condition on grids gives one on the transposed grids. Transposition identifies the categories of
strings of the two conditions, strictly compatibly with restriction, so the diagram of strings with
the first index fixed is, up to isomorphism, that of the transposed condition with the second index
fixed. Conditions on diagrams of strings therefore need to be proved in one direction only.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition.transpose`: the condition on transposed grids.
* `BraidedDualizability.BrTensModel.GridCondition.atFirstIso`: the isomorphism of diagrams.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' R R' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder R] [Preorder R']

/-- On one of the categories, a functor out of a disjoint union of categories is its component. -/
theorem sigma_incl_desc.{w, v₁, u₁, v₂, u₂} {I : Type w} {D : I → Type u₁}
    [∀ i, Category.{v₁} (D i)] {E : Type u₂} [Category.{v₂} E] (F : ∀ i, D i ⥤ E) (i : I) :
    CategoryTheory.Sigma.incl i ⋙ CategoryTheory.Sigma.desc F = F i :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Two commutations of functors combine. -/
theorem comp_eq_of_eq {A B B' D E : Type (u + 1)} [Category.{u + 1} A] [Category.{u + 1} B]
    [Category.{u + 1} B'] [Category.{u + 1} D] [Category.{u + 1} E] {F : A ⥤ B} {G : B ⥤ D}
    {H : D ⥤ E} {F' : A ⥤ B'} {G' : B' ⥤ D} {K : B' ⥤ E} (h : F ⋙ G = F' ⋙ G')
    (h' : G' ⋙ H = K) : F ⋙ G ⋙ H = F' ⋙ K := by
  rw [← Functor.assoc, h, Functor.assoc, h']

namespace GridString

/-- Functors to strings on equal vertices are equal when they agree on strings and morphisms. -/
theorem functor_heq {X : Type (u + 1)} [Category.{u + 1} X] {W W' : R → GridData k m P Q}
    (hW : W = W') (F : X ⥤ GridString W) (G : X ⥤ GridString W')
    (obj : ∀ x, HEq (F.obj x) (G.obj x))
    (map : ∀ {x y : X} (η : x ⟶ y), HEq (F.map η) (G.map η)) : HEq F G := by
  subst hW
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x ↦ eq_of_heq (obj x)) fun _ _ η ↦ map η)

/-- Transposing strings twice is the identity, up to equality of vertices. -/
theorem heq_transposeFunctor_comp_transposeFunctor (W : R → GridData k m P Q) :
    HEq (transposeFunctor (V := W) ⋙ transposeFunctor) (𝟭 (GridString W)) :=
  functor_heq (funext fun β ↦ (W β).transpose_transpose) _ _
    (fun x ↦ x.heq_transpose_transpose) fun η ↦ heq_transposeFunctor_map_transpose η

/-- Transposition commutes with restriction, up to equality of vertices. -/
theorem heq_pullbackFunctor_comp_transposeFunctor (W : R → GridData k m P Q)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    HEq (pullbackFunctor (V := W) φ f e r ⋙ transposeFunctor)
      (transposeFunctor (V := W) ⋙ pullbackFunctor φ e f r) :=
  functor_heq (funext fun β ↦ (W (r β)).transpose_pullback φ f e) _ _
    (fun x ↦ x.heq_transpose_pullback φ f e r) fun η ↦ heq_transposeFunctor_pullback η φ f e r

end GridString

namespace GridCondition

variable (C : GridCondition k)

/-- The condition that the transposed grid satisfies a condition. -/
def transpose : GridCondition k where
  holds L := C.holds L.transpose
  pullback {_ _ _ _ _ _ _ _ _ _ L} φ f e h :=
    Eq.subst (motive := fun M ↦ C.holds M) (L.transpose_pullback φ f e).symm
      (C.pullback φ e f h)

/-- A grid satisfies the transposed condition when its transpose satisfies the condition. -/
theorem transpose_holds (L : GridData k m P Q) : C.transpose.holds L = C.holds L.transpose :=
  rfl

/-- A grid satisfies the transpose of the transposed condition exactly when it satisfies the
condition. -/
theorem transpose_transpose_holds (L : GridData k m P Q) :
    C.transpose.transpose.holds L ↔ C.holds L := by
  rw [transpose_holds, transpose_holds, L.transpose_transpose]

variable {C}

/-- The transpose of a grid satisfying the transposed condition. -/
def Obj.untranspose (L : C.transpose.Obj m P Q) : C.Obj m Q P :=
  ⟨L.1.transpose, L.2⟩

/-- The transpose of a grid satisfying a condition. -/
def Obj.transpose (L : C.Obj m P Q) : C.transpose.Obj m Q P :=
  ⟨L.1.transpose, (C.transpose_transpose_holds L.1).mpr L.2⟩

/-- Transposing an object twice gives it back. -/
theorem Obj.transpose_untranspose (L : C.Obj m P Q) : L.transpose.untranspose = L :=
  Subtype.ext L.1.transpose_transpose

/-- Transposing an object twice gives it back, on the other side. -/
theorem Obj.untranspose_transpose (L : C.transpose.Obj m P Q) : L.untranspose.transpose = L :=
  Subtype.ext L.1.transpose_transpose

/-- Transposition of objects commutes with restriction. -/
theorem Obj.transpose_pullback (L : C.Obj m P Q) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) : (L.pullback φ f e).transpose = L.transpose.pullback φ e f :=
  Subtype.ext (L.1.transpose_pullback φ f e)

variable (C)

/-- Transposition of strings, to the transposed condition. -/
def transposeStrings : C.StringCat m P Q R ⥤ C.transpose.StringCat m Q P R :=
  CategoryTheory.Sigma.desc fun V ↦
    GridString.transposeFunctor ⋙ C.transpose.stringIncl fun β ↦ (V β).transpose

/-- Transposition of strings, from the transposed condition. -/
def untransposeStrings : C.transpose.StringCat m Q P R ⥤ C.StringCat m P Q R :=
  CategoryTheory.Sigma.desc fun V ↦
    GridString.transposeFunctor ⋙ C.stringIncl fun β ↦ (V β).untranspose

/-- Transposition of the strings on given vertices. -/
theorem stringIncl_transposeStrings (V : R → C.Obj m P Q) :
    C.stringIncl V ⋙ C.transposeStrings =
      GridString.transposeFunctor ⋙ C.transpose.stringIncl fun β ↦ (V β).transpose :=
  sigma_incl_desc (D := fun W : R → C.Obj m P Q ↦ C.StringsWith W) _ V

/-- Transposition of the strings on given vertices, from the transposed condition. -/
theorem stringIncl_untransposeStrings (V : R → C.transpose.Obj m P Q) :
    C.transpose.stringIncl V ⋙ C.untransposeStrings =
      GridString.transposeFunctor ⋙ C.stringIncl fun β ↦ (V β).untranspose :=
  sigma_incl_desc (D := fun W : R → C.transpose.Obj m P Q ↦ C.transpose.StringsWith W) _ V

/-- Restriction of the strings on given vertices. -/
theorem stringIncl_restrictStrings (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) (V : R → C.Obj m P Q) :
    C.stringIncl V ⋙ restrictStrings (C := C) φ f e r =
      GridString.pullbackFunctor φ f e r ⋙ C.stringIncl fun β ↦ (V (r β)).pullback φ f e :=
  sigma_incl_desc (D := fun W : R → C.Obj m P Q ↦ C.StringsWith W) _ V

/-- Composites of functors into the strings on equal vertices give equal functors to all
strings. -/
theorem comp_comp_stringIncl_eq {X Y Y' : Type (u + 1)} [Category.{u + 1} X]
    [Category.{u + 1} Y] [Category.{u + 1} Y'] {V V' : R → C.Obj m P Q} (hV : V = V') {F : X ⥤ Y}
    {F' : Y ⥤ C.StringsWith V} {G : X ⥤ Y'} {G' : Y' ⥤ C.StringsWith V'}
    (h : HEq (F ⋙ F') (G ⋙ G')) : F ⋙ F' ⋙ C.stringIncl V = G ⋙ G' ⋙ C.stringIncl V' := by
  subst hV
  rw [← Functor.assoc, ← Functor.assoc, eq_of_heq h]

/-- Transposing strings twice changes nothing. -/
theorem transposeStrings_untransposeStrings :
    C.transposeStrings (m := m) (P := P) (Q := Q) (R := R) ⋙ C.untransposeStrings = 𝟭 _ := by
  refine stringCat_functor_ext fun V ↦ ?_
  refine (comp_eq_of_eq (C.stringIncl_transposeStrings V)
    (C.stringIncl_untransposeStrings _)).trans ?_
  exact (C.comp_comp_stringIncl_eq (G := 𝟭 (C.StringsWith V)) (G' := 𝟭 (C.StringsWith V))
    (funext fun β ↦ (V β).transpose_untranspose)
    ((GridString.heq_transposeFunctor_comp_transposeFunctor fun β ↦ (V β).1).trans
      (heq_of_eq (Functor.id_comp _).symm))).trans
    ((Functor.id_comp _).trans ((Functor.id_comp _).trans (Functor.comp_id _).symm))

/-- Transposing strings twice changes nothing, on the other side. -/
theorem untransposeStrings_transposeStrings :
    C.untransposeStrings (m := m) (P := P) (Q := Q) (R := R) ⋙ C.transposeStrings = 𝟭 _ := by
  refine stringCat_functor_ext fun V ↦ ?_
  refine (comp_eq_of_eq (C.stringIncl_untransposeStrings V)
    (C.stringIncl_transposeStrings _)).trans ?_
  exact (C.transpose.comp_comp_stringIncl_eq (G := 𝟭 (C.transpose.StringsWith V))
    (G' := 𝟭 (C.transpose.StringsWith V)) (funext fun β ↦ (V β).untranspose_transpose)
    ((GridString.heq_transposeFunctor_comp_transposeFunctor fun β ↦ (V β).1).trans
      (heq_of_eq (Functor.id_comp _).symm))).trans
    ((Functor.id_comp _).trans ((Functor.id_comp _).trans (Functor.comp_id _).symm))

/-- Transposition of strings commutes with restriction. -/
theorem restrictStrings_transposeStrings (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) :
    restrictStrings (C := C) φ f e r ⋙ C.transposeStrings =
      C.transposeStrings ⋙ restrictStrings (C := C.transpose) φ e f r := by
  refine stringCat_functor_ext fun V ↦ ?_
  refine (comp_eq_of_eq (C.stringIncl_restrictStrings φ f e r V)
    (C.stringIncl_transposeStrings _)).trans (Eq.trans ?_ (comp_eq_of_eq
      (C.stringIncl_transposeStrings V) (C.transpose.stringIncl_restrictStrings φ e f r _)).symm)
  exact C.transpose.comp_comp_stringIncl_eq (funext fun β ↦ (V (r β)).transpose_pullback φ f e)
    (GridString.heq_pullbackFunctor_comp_transposeFunctor (fun β ↦ (V β).1) φ f e r)

/-- The categories of strings of a condition and of its transpose are isomorphic. -/
def transposeCatIso :
    Cat.of (C.StringCat m P Q R) ≅ Cat.of (C.transpose.StringCat m Q P R) where
  hom := C.transposeStrings.toCatHom
  inv := C.untransposeStrings.toCatHom
  hom_inv_id := Cat.Hom.ext C.transposeStrings_untransposeStrings
  inv_hom_id := Cat.Hom.ext C.untransposeStrings_transposeStrings

/-- The diagram of strings with the first index fixed is that of the transposed condition with the
second index fixed. -/
def atFirstIso (a : SimplexCategory) :
    C.stringDiagram.atFirst a ≅ C.transpose.stringDiagram.atSecond a :=
  NatIso.ofComponents (fun _ ↦ C.transposeCatIso) fun u ↦
    Cat.Hom.ext (C.restrictStrings_transposeStrings (colourMap u.1) OrderHom.id
      u.2.1.unop.toOrderHom u.2.2.unop.toOrderHom)

/-- A condition kept by transposition is its own transpose. -/
theorem transpose_eq_self
    (h : ∀ {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] (L : GridData k m P Q),
      C.holds L.transpose ↔ C.holds L) : C.transpose = C := by
  obtain ⟨H, hH⟩ := C
  unfold transpose
  congr 1
  funext m P Q _ _ L
  exact propext (h L)

end GridCondition

end BraidedDualizability.BrTensModel

end
