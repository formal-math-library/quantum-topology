import Canon.PrTensor.Presentation.Proofs.Model.LevelHomExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneHomProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData

/-!
# Comparisons of the products of two grids

A family of morphisms between the planes of two grids may respect the product along a splitting up
to a comparison, which is one on every row and on every column. The conditions on such comparisons
are checked box by box, so the lemmas on level diagrams apply to the rows; those which produce a
comparison are applied to rows and columns and the results agree by uniqueness on a box.

## Main definitions

* `BraidedDualizability.BrTensModel.GridComparison`: comparisons along a splitting.

## Main results

* `BraidedDualizability.BrTensModel.GridComparison.exists_respectsUnit`: with an empty colour.
* `BraidedDualizability.BrTensModel.GridComparison.exists_respectsAssoc`: the fourth comparison of
  an associativity square.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' : GridData k m P Q} {hom : ∀ S : Fin m → Bool, PlaneHom (L.plane S) (L'.plane S)}
  {E S T U V TU UV W : Fin m → Bool}

variable (hom) in
/-- A comparison of the products of a splitting under a family of morphisms of planes. -/
abbrev GridComparison (s : IsColourSum T U W) :=
  PlaneProductHom (L.prod s) (L'.prod s) (hom T) (hom U) (hom W)

namespace GridComparison

variable (hom) in
/-- The morphisms of the rows over two points of `Q`. -/
abbrev rowHom (p q : Q) (g : p ≤ q) (S : Fin m → Bool) :
    CollageHom ((L.level p q g).collage S) ((L'.level p q g).collage S) :=
  (hom S).row p q g

variable (hom) in
/-- The morphisms of the columns over two points of `P`. -/
abbrev colHom (i j : P) (h : i ≤ j) (S : Fin m → Bool) :
    CollageHom ((L.colLevel i j h).collage S) ((L'.colLevel i j h).collage S) :=
  (hom S).col i j h

/-- A comparison on a row. -/
abbrev rowView {s : IsColourSum T U W} (e : GridComparison hom s) (p q : Q) (g : p ≤ q) :
    LevelHom.Comparison (L := L.level p q g) (L' := L'.level p q g) (rowHom hom p q g) s :=
  e.row p q g

/-- A comparison on a column. -/
abbrev colView {s : IsColourSum T U W} (e : GridComparison hom s) (i j : P) (h : i ≤ j) :
    LevelHom.Comparison (L := L.colLevel i j h) (L' := L'.colLevel i j h) (colHom hom i j h) s :=
  e.col i j h

/-- Two comparisons respect the symmetry. -/
def RespectsSymm {s₁ : IsColourSum T U W} {s₂ : IsColourSum U T W} (e₁ : GridComparison hom s₁)
    (e₂ : GridComparison hom s₂) : Prop :=
  ∀ p q g, LevelHom.Comparison.RespectsSymm (e₁.rowView p q g) (e₂.rowView p q g)

/-- Four comparisons respect associativity. -/
def RespectsAssoc {h₁ : IsColourSum T U TU} {h₂ : IsColourSum TU V W} {h₃ : IsColourSum U V UV}
    {h₄ : IsColourSum T UV W} (e₁ : GridComparison hom h₁) (e₂ : GridComparison hom h₂)
    (e₃ : GridComparison hom h₃) (e₄ : GridComparison hom h₄) : Prop :=
  ∀ p q g, LevelHom.Comparison.RespectsAssoc (e₁.rowView p q g) (e₂.rowView p q g)
    (e₃.rowView p q g) (e₄.rowView p q g)

variable {hE : IsColourEmpty E}

/-- A comparison with an empty colour respects the unit isomorphisms. -/
def RespectsUnit (o : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
      (L'.one hE).cell i j h p q g ≅ ((hom E).box g h).obj ((L.one hE).cell i j h p q g))
    {s : IsColourSum E S S} (e : GridComparison hom s) : Prop :=
  ∀ p q g, LevelHom.Comparison.RespectsUnit (hE := hE) (o := fun {_ _} h ↦ o g h)
    (e.rowView p q g)

/-- A comparison carried along the symmetry. -/
def symm {s₁ : IsColourSum T U W} (e : GridComparison hom s₁) (s₂ : IsColourSum U T W) :
    GridComparison hom s₂ where
  row p q g := (e.rowView p q g).symm s₂
  iso_vcomp {_ _ _} g g' {i j} h X Y X' Y' :=
    ((e.colView i j h).symm s₂).iso_comp g g' X Y X' Y'
  iso_vunit p {i j} h := ((e.colView i j h).symm s₂).iso_unit p

/-- A comparison and the one carried along the symmetry respect the symmetry. -/
theorem respectsSymm_symm {s₁ : IsColourSum T U W} (e : GridComparison hom s₁)
    (s₂ : IsColourSum U T W) : RespectsSymm e (e.symm s₂) :=
  fun p q g _ _ h X Y ↦ LevelHom.Comparison.respectsSymm_symm (e.rowView p q g) s₂ h X Y

/-- Respecting the symmetry is symmetric. -/
theorem RespectsSymm.swap {s₁ : IsColourSum T U W} {s₂ : IsColourSum U T W}
    {e₁ : GridComparison hom s₁} {e₂ : GridComparison hom s₂} (he : RespectsSymm e₁ e₂) :
    RespectsSymm e₂ e₁ :=
  fun p q g ↦ (he p q g).swap

/-- In a pentagon four respected instances of associativity give the fifth. -/
theorem respectsAssoc_of_pentagon {R VR TUV UVR : Fin m → Bool} {a : IsColourSum T U TU}
    {b : IsColourSum TU V TUV} {c : IsColourSum TUV R W} {d : IsColourSum U V UV}
    {e : IsColourSum T UV TUV} {f : IsColourSum UV R UVR} {f' : IsColourSum T UVR W}
    {a' : IsColourSum V R VR} {b' : IsColourSum U VR UVR} {c' : IsColourSum TU VR W}
    {ea : GridComparison hom a} {eb : GridComparison hom b} {ec : GridComparison hom c}
    {ed : GridComparison hom d} {ee : GridComparison hom e} {ef : GridComparison hom f}
    {eg : GridComparison hom f'} {ep : GridComparison hom a'} {eq : GridComparison hom b'}
    {er : GridComparison hom c'} (hL : L.IsMorita)
    (h₁ : RespectsAssoc ea eb ed ee) (h₂ : RespectsAssoc ee ec ef eg)
    (h₃ : RespectsAssoc ed ef ep eq) (h₄ : RespectsAssoc ea er eq eg) :
    RespectsAssoc eb ec ep er :=
  fun p q g ↦ LevelHom.Comparison.respectsAssoc_of_pentagon ((hL.level p q g).isBase_pairs a)
    (h₁ p q g) (h₂ p q g) (h₃ p q g) (h₄ p q g)

variable {o : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    (L'.one hE).cell i j h p q g ≅ ((hom E).box g h).obj ((L.one hE).cell i j h p q g)}

/-- Comparisons with an empty colour which respect the unit isomorphisms are equal. -/
theorem RespectsUnit.iso_eq (hL : L.IsMorita) {s : IsColourSum E S S}
    {e e' : GridComparison hom s} (he : RespectsUnit (o := o) e) (he' : RespectsUnit (o := o) e')
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane E).Cell i j h p q g)
    (Y : (L.plane S).Cell i j h p q g) :
    ((e.row p q g).iso h X Y).hom = ((e'.row p q g).iso h X Y).hom :=
  (he p q g).iso_eq (hL.level p q g).isUnitCollage (he' p q g) h X Y

/-- In a hexagon two respected instances of associativity give the first. -/
theorem respectsAssoc_of_hexagon {TV : Fin m → Bool} {a : IsColourSum T U TU}
    {b : IsColourSum TU V W} {c : IsColourSum U V UV} {d : IsColourSum T UV W}
    {e : IsColourSum UV T W} {f : IsColourSum U T TU} {a' : IsColourSum T V TV}
    {b' : IsColourSum U TV W} {c' : IsColourSum V T TV}
    {ea : GridComparison hom a} {eb : GridComparison hom b} {ec : GridComparison hom c}
    {ed : GridComparison hom d} {ee : GridComparison hom e} {ef : GridComparison hom f}
    {ea' : GridComparison hom a'} {eb' : GridComparison hom b'} {ec' : GridComparison hom c'}
    (σ₁ : RespectsSymm ea ef) (σ₂ : RespectsSymm ed ee) (σ₃ : RespectsSymm ea' ec')
    (h₂ : RespectsAssoc ec ee ec' eb') (h₃ : RespectsAssoc ef eb ea' eb') :
    RespectsAssoc ea eb ec ed :=
  fun p q g ↦ LevelHom.Comparison.respectsAssoc_of_hexagon (σ₁ p q g) (σ₂ p q g) (σ₃ p q g)
    (h₂ p q g) (h₃ p q g)

/-- In a hexagon two respected instances of associativity give the second. -/
theorem respectsAssoc_of_hexagon' {TV : Fin m → Bool} {a : IsColourSum T U TU}
    {b : IsColourSum TU V W} {c : IsColourSum U V UV} {d : IsColourSum T UV W}
    {e : IsColourSum UV T W} {f : IsColourSum U T TU} {a' : IsColourSum T V TV}
    {b' : IsColourSum U TV W} {c' : IsColourSum V T TV}
    {ea : GridComparison hom a} {eb : GridComparison hom b} {ec : GridComparison hom c}
    {ed : GridComparison hom d} {ee : GridComparison hom e} {ef : GridComparison hom f}
    {ea' : GridComparison hom a'} {eb' : GridComparison hom b'} {ec' : GridComparison hom c'}
    (σ₁ : RespectsSymm ea ef) (σ₂ : RespectsSymm ed ee) (σ₃ : RespectsSymm ea' ec')
    (h₁ : RespectsAssoc ea eb ec ed) (h₃ : RespectsAssoc ef eb ea' eb') :
    RespectsAssoc ec ee ec' eb' :=
  fun p q g ↦ LevelHom.Comparison.respectsAssoc_of_hexagon' (σ₁ p q g) (σ₂ p q g) (σ₃ p q g)
    (h₁ p q g) (h₃ p q g)

/-- Comparisons which respect the unit isomorphisms respect associativity with the empty colour
last. -/
theorem respectsAssoc_of_unit_right (hL : L.IsMorita) {s : IsColourSum T U W}
    (e : GridComparison hom s) {tE : IsColourSum E T T} {uE : IsColourSum E U U}
    {wE : IsColourSum E W W} {uT : GridComparison hom tE} {uU : GridComparison hom uE}
    {uW : GridComparison hom wE} (hT : RespectsUnit (o := o) uT) (hU : RespectsUnit (o := o) uU)
    (hW : RespectsUnit (o := o) uW) :
    RespectsAssoc e (uW.symm wE.symm) (uU.symm uE.symm) e :=
  fun p q g ↦ LevelHom.Comparison.respectsAssoc_of_unit_right (hL.level p q g).isUnitCollage
    (e.rowView p q g) (hT p q g) (hU p q g) (hW p q g)

/-- In an associativity square the outer comparison is unique given the other three. -/
theorem iso_eq_of_respectsAssoc (hL : L.IsMorita) {h₁ : IsColourSum T U TU}
    {h₂ : IsColourSum TU V W} {h₃ : IsColourSum U V UV} {h₄ : IsColourSum T UV W}
    {e₁ : GridComparison hom h₁} {e e' : GridComparison hom h₂}
    {e₃ e₃' : GridComparison hom h₃} {e₄ : GridComparison hom h₄}
    (h : RespectsAssoc e₁ e e₃ e₄) (h' : RespectsAssoc e₁ e' e₃' e₄)
    (w₃ : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (Y : (L.plane U).Cell i j h p q g)
      (Z : (L.plane V).Cell i j h p q g),
      ((e₃.row p q g).iso h Y Z).hom = ((e₃'.row p q g).iso h Y Z).hom)
    {p q : Q} (g : p ≤ q) {i j : P} (hij : i ≤ j) (X : (L.plane TU).Cell i j hij p q g)
    (Z : (L.plane V).Cell i j hij p q g) :
    ((e.row p q g).iso hij X Z).hom = ((e'.row p q g).iso hij X Z).hom :=
  LevelHom.Comparison.iso_eq_of_respectsAssoc ((hL.level p q g).isBase_pairs h₁) (h p q g)
    (h' p q g) (fun {_ _} h Y Z ↦ w₃ g h Y Z) hij X Z

/-- A comparison of unit cells extends to the comparison of products with an empty colour. -/
theorem exists_respectsUnit (hL : L.IsMorita) (s : IsColourSum E S S)
    (o_comp : ∀ {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (((L'.one hE).row p q g).compIso h h').hom ≫ (o g (h.trans h')).hom =
        ((L'.plane E).row p q g).mulHom h h' (o g h).hom (o g h').hom ≫
          (((hom E).row p q g).μ h h' _ _).hom ≫
            ((hom E).box g (h.trans h')).map (((L.one hE).row p q g).compIso h h').hom)
    (o_unit : ∀ {p q : Q} (g : p ≤ q) (i : P),
      (((L'.one hE).row p q g).unitIso i).hom ≫ (o g le_rfl).hom =
        (((hom E).row p q g).ε i).hom ≫
          ((hom E).box g le_rfl).map (((L.one hE).row p q g).unitIso i).hom)
    (o_vcomp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      ((L'.one hE).vcompIso g g' h).hom ≫ (o (g.trans g') h).hom =
        ((L'.plane E).vprod g g').map h (o g h).hom (o g' h).hom ≫
          ((hom E).vμ g g' h _ _).hom ≫
            ((hom E).box (g.trans g') h).map ((L.one hE).vcompIso g g' h).hom)
    (o_vunit : ∀ (p : Q) {i j : P} (h : i ≤ j),
      ((L'.one hE).vunitIso p h).hom ≫ (o le_rfl h).hom =
        ((hom E).vε p h).hom ≫ ((hom E).box le_rfl h).map ((L.one hE).vunitIso p h).hom) :
    ∃ e : GridComparison hom s, RespectsUnit (o := o) e := by
  choose r hr using fun p q g ↦
    LevelHom.Comparison.exists_respectsUnit (L := L.level p q g) (L' := L'.level p q g)
      (hom := rowHom hom p q g) (o := fun {i j} h ↦ o g h) s (hL.level p q g).isUnitCollage
      (fun h h' ↦ o_comp g h h') (fun i ↦ o_unit g i)
  choose c hc using fun i j h ↦
    LevelHom.Comparison.exists_respectsUnit (L := L.colLevel i j h) (L' := L'.colLevel i j h)
      (hom := colHom hom i j h) (o := fun {p q} g ↦ o g h) s (hL.colLevel i j h).isUnitCollage
      (fun g g' ↦ o_vcomp g g' h) (fun p ↦ o_vunit p h)
  have key : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane E).Cell i j h p q g)
      (Y : (L.plane S).Cell i j h p q g), (r p q g).iso h X Y = (c i j h).iso g X Y := by
    intro p q g i j h X Y
    refine Iso.ext (LevelData.IsUnitCollage.app_eq (hL.level p q g).isUnitCollage hE h
      (((hom E).row p q g |>.cocontinuous i j h).comp
        (((L'.prod s).row p q g).cocontinuous_right i j h (((hom S).box g h).obj Y)))
      ((((L.prod s).row p q g).cocontinuous_right i j h Y).comp
        ((hom S).row p q g |>.cocontinuous i j h))
      (fun X ↦ ((r p q g).iso h X Y).hom) (fun X ↦ ((c i j h).iso g X Y).hom)
      (fun {X X'} f ↦ ?_) (fun {X X'} f ↦ ?_) ?_ X)
    · change (((L'.prod s).row p q g).functor i j h |>.map _).app _ ≫ _ =
        _ ≫ ((hom S).box g h).map ((((L.prod s).row p q g).functor i j h |>.map f).app Y)
      erw [CollageProduct.map_app, CollageProduct.map_app]
      exact (r p q g).iso_naturality_left h f Y
    · change (((L'.prod s).row p q g).functor i j h |>.map _).app _ ≫ _ =
        _ ≫ ((hom S).box g h).map ((((L.prod s).row p q g).functor i j h |>.map f).app Y)
      erw [CollageProduct.map_app, CollageProduct.map_app]
      exact (c i j h).iso_naturality_left g f Y
    exact ((hr p q g).iso_one h Y).trans ((hc i j h).iso_one g Y).symm
  refine ⟨{ row := r
            iso_vcomp := fun {p q r'} g g' {i j} h X Y X' Y' ↦ ?_
            iso_vunit := fun p {i j} h ↦ ?_ }, hr⟩
  · rw [key g h X Y, key g' h X' Y', key (g.trans g') h]
    exact (c i j h).iso_comp g g' X Y X' Y'
  · rw [key le_rfl h]
    exact (c i j h).iso_unit p

/-- Three comparisons around an instance of associativity determine a fourth one. -/
theorem exists_respectsAssoc (hL : L.IsMorita) {h₁ : IsColourSum T U TU}
    {h₂ : IsColourSum TU V W} {h₃ : IsColourSum U V UV} {h₄ : IsColourSum T UV W}
    (e₁ : GridComparison hom h₁) (e₃ : GridComparison hom h₃) (e₄ : GridComparison hom h₄) :
    ∃ e₂ : GridComparison hom h₂, RespectsAssoc e₁ e₂ e₃ e₄ := by
  choose r hr using fun p q g ↦
    LevelHom.Comparison.exists_respectsAssoc (h₂ := h₂) ((hL.level p q g).isBase_pairs h₁)
      (e₁.rowView p q g) (e₃.rowView p q g) (e₄.rowView p q g)
  choose c hc using fun i j h ↦
    LevelHom.Comparison.exists_respectsAssoc (h₂ := h₂) ((hL.colLevel i j h).isBase_pairs h₁)
      (e₁.colView i j h) (e₃.colView i j h) (e₄.colView i j h)
  have key : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane TU).Cell i j h p q g)
      (Z : (L.plane V).Cell i j h p q g), (r p q g).iso h X Z = (c i j h).iso g X Z := by
    intro p q g i j h X Z
    refine Iso.ext (((hL.level p q g).isBase_pairs h₁ i j h).app_eq
      (((hom TU).row p q g |>.cocontinuous i j h).comp
        (((L'.prod h₂).row p q g).cocontinuous_right i j h (((hom V).box g h).obj Z)))
      ((((L.prod h₂).row p q g).cocontinuous_right i j h Z).comp
        ((hom W).row p q g |>.cocontinuous i j h))
      (fun X ↦ ((r p q g).iso h X Z).hom) (fun X ↦ ((c i j h).iso g X Z).hom)
      (fun {X X'} f ↦ ?_) (fun {X X'} f ↦ ?_) (fun x ↦ ?_) X)
    · change (((L'.prod h₂).row p q g).functor i j h |>.map _).app _ ≫ _ =
        _ ≫ ((hom W).box g h).map ((((L.prod h₂).row p q g).functor i j h |>.map f).app Z)
      erw [CollageProduct.map_app, CollageProduct.map_app]
      exact (r p q g).iso_naturality_left h f Z
    · change (((L'.prod h₂).row p q g).functor i j h |>.map _).app _ ≫ _ =
        _ ≫ ((hom W).box g h).map ((((L.prod h₂).row p q g).functor i j h |>.map f).app Z)
      erw [CollageProduct.map_app, CollageProduct.map_app]
      exact (c i j h).iso_naturality_left g f Z
    obtain ⟨A, B⟩ := x
    have : IsIso (((L'.level p q g).prod h₂).map h ((e₁.rowView p q g).iso h A B).hom
        (𝟙 (((rowHom hom p q g V).app i j h).obj Z))) :=
      (((L'.level p q g).prod h₂).mapIso h ((e₁.rowView p q g).iso h A B) (Iso.refl _)).isIso_hom
    change ((r p q g).iso h ((L.level p q g).times h₁ h A B) Z).hom =
      ((c i j h).iso g ((L.level p q g).times h₁ h A B) Z).hom
    refine (cancel_epi (((L'.level p q g).prod h₂).map h ((e₁.rowView p q g).iso h A B).hom
      (𝟙 (((rowHom hom p q g V).app i j h).obj Z)))).1
        ((cancel_mono (((rowHom hom p q g W).app i j h).map
          ((L.level p q g).α h₁ h₂ h₃ h₄ h A B Z).hom)).1 ?_)
    exact (Category.assoc _ _ _).trans (((hr p q g h A B Z).trans (hc i j h g A B Z).symm).trans
      (Category.assoc _ _ _).symm)
  refine ⟨{ row := r
            iso_vcomp := fun {p q r'} g g' {i j} h X Y X' Y' ↦ ?_
            iso_vunit := fun p {i j} h ↦ ?_ }, hr⟩
  · rw [key g h X Y, key g' h X' Y', key (g.trans g') h]
    exact (c i j h).iso_comp g g' X Y X' Y'
  · rw [key le_rfl h]
    exact (c i j h).iso_unit p

end GridComparison

end BraidedDualizability.BrTensModel

end
