import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Composition
import Mathlib.Algebra.Module.GradedModule
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The diagrammatic Bott–Samelson category

For a balanced, Demazure surjective realization `P` of a Coxeter system with finitely many simple
reflections over a domain `k`, the category `D_BS` has an object `B_w(n)` for each colour sequence
`w` and integer `n`; a morphism `B_w(a) ⟶ B_v(b)` is a linear combination of Soergel graphs from
`w` to `v` of degree `b - a`, modulo the relations of the Soergel calculus.

## Main definitions

* `CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory`: the category, with its `k`-linear
  monoidal structure.
* `CoxeterMatrix.Realization.diagrammaticHeckeCategory`: all of the structure in one value.
* `DiagrammaticBottSamelsonCategory.bottSamelson`: the object `B_w`.
* `DiagrammaticBottSamelsonCategory.gradingShift`: the autoequivalences `(n)`.
* `DiagrammaticBottSamelsonCategory.leftGmodule`, `rightGmodule`: the two actions of
  `R = Sym(𝔥^*)` on `⨁ n, Hom(X, Y(n))` by boxes at the left and at the right.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]

/-- The objects of the diagrammatic Bott–Samelson category: `B_w(n)` is an expression `w` with an
integer `n`. -/
def DiagrammaticBottSamelsonCategory (P : M.Realization k h) [Finite B] [IsDomain k]
    {W : Type*} [Group W] (_cs : CoxeterSystem M W) (_hb : P.IsBalanced)
    (_hd : P.IsDemazureSurjective) : Type _ :=
  List B × ℤ

namespace DiagrammaticBottSamelsonCategory

variable [Finite B] [IsDomain k] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

/-- The object `B_w(n)`. -/
def mk (w : List B) (n : ℤ) : DiagrammaticBottSamelsonCategory P cs hb hd := (w, n)

/-- The colour sequence `w` of the object `B_w(n)`. -/
def word (X : DiagrammaticBottSamelsonCategory P cs hb hd) : List B := X.1

/-- The shift `n` of the object `B_w(n)`. -/
def shift (X : DiagrammaticBottSamelsonCategory P cs hb hd) : ℤ := X.2

@[simp] theorem word_mk (w : List B) (n : ℤ) :
    (mk w n : DiagrammaticBottSamelsonCategory P cs hb hd).word = w := rfl

@[simp] theorem shift_mk (w : List B) (n : ℤ) :
    (mk w n : DiagrammaticBottSamelsonCategory P cs hb hd).shift = n := rfl

@[simp] theorem mk_word_shift (X : DiagrammaticBottSamelsonCategory P cs hb hd) :
    mk X.word X.shift = X := rfl

/-- The category on the objects `B_w(n)`: the morphisms from `B_w(a)` to `B_v(b)` are the classes
of combinations of graphs from `w` to `v` of degree `b - a` modulo the relations, and composition
is stacking.

See more: elias-williamson-soergel-calculus p.38 ; amrw-koszul-tilting p.8
Convention: objects carry their shift, so morphisms are the homogeneous ones of degree the difference of shifts; the monoidal and linear structures on this category are the instances that follow it. -/
instance category : Category (DiagrammaticBottSamelsonCategory P cs hb hd) where
  Hom X Y := P.GraphSpace cs X.word Y.word (Y.shift - X.shift)
  id X := GraphSpace.mk cs 1 (by rw [sub_self]; exact one_mem_graphCombinations X.word)
  comp f g := GraphSpace.comp (by ring) f g
  id_comp f := by
    obtain ⟨c, hc, rfl⟩ := GraphSpace.exists_mk f
    exact GraphSpace.mk_congr (one_mul c)
  comp_id f := by
    obtain ⟨c, hc, rfl⟩ := GraphSpace.exists_mk f
    exact GraphSpace.mk_congr (mul_one c)
  assoc f g j := by
    obtain ⟨c, hc, rfl⟩ := GraphSpace.exists_mk f
    obtain ⟨d, hd, rfl⟩ := GraphSpace.exists_mk g
    obtain ⟨e, he, rfl⟩ := GraphSpace.exists_mk j
    exact GraphSpace.mk_congr (mul_assoc c d e)

/-- The morphism given by a linear combination of graphs. -/
def homMk (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)) : X ⟶ Y :=
  GraphSpace.mk cs c hc

theorem exists_homMk {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} (f : X ⟶ Y) : ∃ c hc,
    homMk X Y c hc = f :=
  GraphSpace.exists_mk f

theorem homMk_eq_homMk_iff {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} {c d :
    P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)}
    {hd : d ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)} :
    homMk X Y c hc = homMk X Y d hd ↔
      c - d ∈ P.relationCombinations cs X.word Y.word (Y.shift - X.shift) :=
  GraphSpace.mk_eq_mk_iff

theorem homMk_congr {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} {c d : P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)}
    {hd : d ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)} (h : c = d) :
    homMk X Y c hc = homMk X Y d hd :=
  GraphSpace.mk_congr h

theorem id_eq (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    𝟙 X = homMk X X 1 (by rw [sub_self]; exact one_mem_graphCombinations X.word) :=
  rfl

theorem homMk_comp {X Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)} (c d : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift))
    (hd : d ∈ P.graphCombinations Y.word Z.word (Z.shift - Y.shift)) :
    homMk X Y c hc ≫ homMk Y Z d hd =
      homMk X Z (c * d) (mul_mem_graphCombinations hc hd (by ring)) :=
  rfl

theorem eqToHom_eq {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} (e : X = Y) :
    eqToHom e = homMk X Y 1 (by subst e; rw [sub_self]; exact one_mem_graphCombinations X.word) :=
        by
  subst e; rfl

/-- Changing the degree of a class along an equality of integers. -/
def degreeCast {x y : List B} {m n : ℤ} (e : m = n) :
    P.GraphSpace cs x y m →ₗ[k] P.GraphSpace cs x y n :=
  GraphSpace.comp (show (0 : ℤ) + m = n by omega)
    (GraphSpace.mk cs 1 (one_mem_graphCombinations x))

instance homAddCommGroup (X Y : DiagrammaticBottSamelsonCategory P cs hb hd) :
    AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (P.GraphSpace cs X.word Y.word (Y.shift - X.shift)))

instance homModule (X Y : DiagrammaticBottSamelsonCategory P cs hb hd) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (P.GraphSpace cs X.word Y.word (Y.shift - X.shift)))

instance preadditive : Preadditive (DiagrammaticBottSamelsonCategory P cs hb hd) where
  add_comp _ _ _ f f' g := LinearMap.map_add₂ _ f f' g
  comp_add _ _ _ f g g' := map_add (GraphSpace.comp _ f) g g'

theorem smul_comp_eq {X Y Z : DiagrammaticBottSamelsonCategory P cs hb hd} (t : k) (f : X ⟶ Y)
    (g : Y ⟶ Z) : (t • f) ≫ g = t • (f ≫ g) :=
  LinearMap.map_smul₂ _ t f g

theorem comp_smul_eq {X Y Z : DiagrammaticBottSamelsonCategory P cs hb hd} (f : X ⟶ Y) (t : k)
    (g : Y ⟶ Z) : f ≫ (t • g) = t • (f ≫ g) :=
  map_smul (GraphSpace.comp _ f) t g

set_option maxHeartbeats 800000 in
instance linear : Linear k (DiagrammaticBottSamelsonCategory P cs hb hd) where
  smul_comp _ _ _ t f g := smul_comp_eq t f g
  comp_smul _ _ _ f t g := comp_smul_eq f t g

instance monoidalCategoryStruct : MonoidalCategoryStruct (DiagrammaticBottSamelsonCategory P cs hb
    hd) where
  tensorObj X Y := mk (X.word ++ Y.word) (X.shift + Y.shift)
  tensorUnit := mk [] 0
  whiskerLeft X _ _ f := degreeCast (by dsimp; ring) (GraphSpace.whiskerLeft X.word f)
  whiskerRight f Z := degreeCast (by dsimp; ring) (GraphSpace.whiskerRight Z.word f)
  associator _ _ _ := eqToIso (by simp [List.append_assoc, add_assoc])
  leftUnitor _ := eqToIso (by simp)
  rightUnitor _ := eqToIso (by simp)

theorem tensor_word (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) : (X ⊗ Y).word = X.word
    ++ Y.word := rfl

theorem tensor_shift (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) : (X ⊗ Y).shift =
    X.shift + Y.shift := rfl

theorem tensorUnit_eq : 𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd) = mk [] 0 := rfl

theorem whiskerLeft_mem (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) {Y Z :
    (DiagrammaticBottSamelsonCategory P cs hb hd)} {c : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations Y.word Z.word (Z.shift - Y.shift)) :
    whisker X.word [] c ∈ P.graphCombinations (X ⊗ Y).word (X ⊗ Z).word
      ((X ⊗ Z).shift - (X ⊗ Y).shift) := by
  simp only [tensor_word, tensor_shift, add_sub_add_left_eq_sub]
  simpa using whisker_mem_graphCombinations X.word [] hc

theorem whiskerRight_mem {Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)} (X :
    (DiagrammaticBottSamelsonCategory P cs hb hd)) {c : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations Y.word Z.word (Z.shift - Y.shift)) :
    whisker [] X.word c ∈ P.graphCombinations (Y ⊗ X).word (Z ⊗ X).word
      ((Z ⊗ X).shift - (Y ⊗ X).shift) := by
  simp only [tensor_word, tensor_shift, add_sub_add_right_eq_sub]
  exact whisker_mem_graphCombinations [] X.word hc

theorem whiskerLeft_homMk (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) {Y Z :
    (DiagrammaticBottSamelsonCategory P cs hb hd)} (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations Y.word Z.word (Z.shift - Y.shift)) :
    X ◁ homMk Y Z c hc = homMk (X ⊗ Y) (X ⊗ Z) (whisker X.word [] c) (whiskerLeft_mem X hc) :=
  GraphSpace.mk_congr (one_mul _)

theorem homMk_whiskerRight {Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)} (X :
    (DiagrammaticBottSamelsonCategory P cs hb hd)) (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations Y.word Z.word (Z.shift - Y.shift)) :
    homMk Y Z c hc ▷ X = homMk (Y ⊗ X) (Z ⊗ X) (whisker [] X.word c) (whiskerRight_mem X hc) :=
  GraphSpace.mk_congr (one_mul _)

theorem associator_hom (X Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (α_ X Y Z).hom = homMk ((X ⊗ Y) ⊗ Z) (X ⊗ Y ⊗ Z) 1
      (by simpa [tensor_word, tensor_shift, add_assoc] using
        one_mem_graphCombinations (P := P) (X.word ++ (Y.word ++ Z.word))) :=
  eqToHom_eq
    (congrArg₂ DiagrammaticBottSamelsonCategory.mk (List.append_assoc ..) (add_assoc ..))

theorem leftUnitor_hom (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (λ_ X).hom = homMk (𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd) ⊗ X) X 1
      (by simpa [tensor_word, tensor_shift, tensorUnit_eq] using
        one_mem_graphCombinations (P := P) X.word) :=
  eqToHom_eq
    (congrArg₂ DiagrammaticBottSamelsonCategory.mk (List.nil_append _) (zero_add _))

theorem rightUnitor_hom (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (ρ_ X).hom = homMk (X ⊗ 𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd)) X 1
      (by simpa [tensor_word, tensor_shift, tensorUnit_eq] using
        one_mem_graphCombinations (P := P) X.word) :=
  eqToHom_eq
    (congrArg₂ DiagrammaticBottSamelsonCategory.mk (List.append_nil _) (add_zero _))

theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : (DiagrammaticBottSamelsonCategory P cs hb hd)} (f : X₁ ⟶ Y₁) (g
    : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g :=
  rfl

/-- The interchange law: tensor products of composites are composites of tensor products. -/
theorem tensorHom_comp_eq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : DiagrammaticBottSamelsonCategory P cs hb hd}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨a, ha, rfl⟩ := exists_homMk f₁
  obtain ⟨b, hb, rfl⟩ := exists_homMk f₂
  obtain ⟨c, hc, rfl⟩ := exists_homMk g₁
  obtain ⟨d, hd, rfl⟩ := exists_homMk g₂
  simp only [tensorHom_eq, homMk_whiskerRight, whiskerLeft_homMk, homMk_comp]
  rw [homMk_eq_homMk_iff]
  have key := interchange_mem_relationCombinations (cs := cs) hc hb rfl
  have h₁ := mul_mem_relationCombinations_left (whiskerRight_mem X₂ ha)
    (mul_mem_relationCombinations_right key (whiskerLeft_mem Z₁ hd) rfl)
    (p := (Z₁ ⊗ Z₂).shift - (X₁ ⊗ X₂).shift) (by simp only [tensor_shift]; ring)
  have e : whisker [] X₂.word a * whisker Y₁.word [] b *
        (whisker [] Y₂.word c * whisker Z₁.word [] d) -
      whisker [] X₂.word (a * c) * whisker Z₁.word [] (b * d) =
      -(whisker [] X₂.word a * ((whisker [] X₂.word c * whisker Z₁.word [] b -
        whisker Y₁.word [] b * whisker [] Y₂.word c) * whisker Z₁.word [] d)) := by
    simp only [map_mul, mul_sub, sub_mul, neg_sub, mul_assoc]
  rw [e]
  exact neg_mem h₁

/-- The strict monoidal structure: the tensor product juxtaposes colour sequences and graphs and
adds shifts, and the associator and unitors are identities of objects.

See more: elias-williamson-soergel-calculus p.38 ; amrw-koszul-tilting p.8 -/
instance monoidalCategory : MonoidalCategory (DiagrammaticBottSamelsonCategory P cs hb hd) where
  tensorHom_def f g := tensorHom_eq f g
  id_tensorHom_id X Y := by
    simp only [tensorHom_eq, id_eq, homMk_whiskerRight, whiskerLeft_homMk, homMk_comp]
    exact homMk_congr (by simp)
  tensorHom_comp_tensorHom := tensorHom_comp_eq
  whiskerLeft_id X Y := by
    simp only [id_eq, whiskerLeft_homMk]
    exact homMk_congr (by simp)
  id_whiskerRight X Y := by
    simp only [id_eq, homMk_whiskerRight]
    exact homMk_congr (by simp)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    obtain ⟨a, ha, rfl⟩ := exists_homMk f₁
    obtain ⟨b, hb, rfl⟩ := exists_homMk f₂
    obtain ⟨c, hc, rfl⟩ := exists_homMk f₃
    simp only [tensorHom_eq, homMk_whiskerRight, whiskerLeft_homMk, homMk_comp,
      associator_hom]
    exact homMk_congr (by simp [whisker_whisker, tensor_word, mul_assoc])
  leftUnitor_naturality {X Y} f := by
    obtain ⟨a, ha, rfl⟩ := exists_homMk f
    simp only [whiskerLeft_homMk, leftUnitor_hom, homMk_comp]
    exact homMk_congr (by simp [tensorUnit_eq])
  rightUnitor_naturality {X Y} f := by
    obtain ⟨a, ha, rfl⟩ := exists_homMk f
    simp only [homMk_whiskerRight, rightUnitor_hom, homMk_comp]
    exact homMk_congr (by simp [tensorUnit_eq])
  pentagon X₁ X₂ X₃ X₄ := by
    simp only [associator_hom, homMk_whiskerRight, whiskerLeft_homMk, homMk_comp]
    exact homMk_congr (by simp)
  triangle X Y := by
    simp only [associator_hom,
      leftUnitor_hom,
      rightUnitor_hom, homMk_whiskerRight, whiskerLeft_homMk, homMk_comp]
    exact homMk_congr (by simp)

instance monoidalPreadditive : MonoidalPreadditive (DiagrammaticBottSamelsonCategory P cs hb hd)
    where
  whiskerLeft_zero {X Y Z} := by
    show degreeCast _ (GraphSpace.whiskerLeft X.word 0) = 0
    rw [map_zero, map_zero]
  zero_whiskerRight {X Y Z} := by
    show degreeCast _ (GraphSpace.whiskerRight X.word 0) = 0
    rw [map_zero, map_zero]
  whiskerLeft_add {X Y Z} f g := by
    show degreeCast _ (GraphSpace.whiskerLeft X.word (f + g)) = _
    rw [map_add, map_add]; rfl
  add_whiskerRight {X Y Z} f g := by
    show degreeCast _ (GraphSpace.whiskerRight X.word (f + g)) = _
    rw [map_add, map_add]; rfl

instance monoidalLinear : MonoidalLinear k (DiagrammaticBottSamelsonCategory P cs hb hd) where
  whiskerLeft_smul X _ _ t f := by
    show degreeCast _ (GraphSpace.whiskerLeft X.word (t • f)) = _
    rw [map_smul, map_smul]; rfl
  smul_whiskerRight t {_ _} f X := by
    show degreeCast _ (GraphSpace.whiskerRight X.word (t • f)) = _
    rw [map_smul, map_smul]; rfl

/-! ### Bott–Samelson objects and the grading shift -/

variable (cs hb hd) in
/-- The Bott–Samelson object `B_w` of an expression `w`. -/
def bottSamelson (w : List B) : (DiagrammaticBottSamelsonCategory P cs hb hd) := mk w 0

/-- The shift `X ↦ X(n)` of objects and morphisms. -/
def shiftFunctor (n : ℤ) : (DiagrammaticBottSamelsonCategory P cs hb hd) ⥤
    (DiagrammaticBottSamelsonCategory P cs hb hd) where
  obj X := mk X.word (X.shift + n)
  map f := degreeCast (by dsimp; ring) f
  map_id X := GraphSpace.mk_congr (one_mul _)
  map_comp {X Y Z} f g := by
    obtain ⟨c, hc, rfl⟩ := GraphSpace.exists_mk f
    obtain ⟨d, hd, rfl⟩ := GraphSpace.exists_mk g
    exact GraphSpace.mk_congr (by simp)

theorem shiftFunctor_map_homMk (n : ℤ) {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} (c :
    P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)) :
    (shiftFunctor n).map (homMk X Y c hc) =
      homMk ((shiftFunctor n).obj X) ((shiftFunctor n).obj Y) c
        (by simpa [shiftFunctor] using hc) :=
  GraphSpace.mk_congr (one_mul c)

/-- The autoequivalence `X ↦ X(n)`; its inverse is `X ↦ X(-n)`. -/
def gradingShift (n : ℤ) : (DiagrammaticBottSamelsonCategory P cs hb hd) ≌
    (DiagrammaticBottSamelsonCategory P cs hb hd) :=
  CategoryTheory.Equivalence.mk (shiftFunctor n) (shiftFunctor (-n))
    (NatIso.ofComponents (fun X => eqToIso (by simp [shiftFunctor])) fun {X Y} f => by
      obtain ⟨c, hc, rfl⟩ := exists_homMk f
      simp only [eqToIso.hom, eqToHom_eq, Functor.id_map, Functor.comp_map,
        shiftFunctor_map_homMk]
      exact homMk_congr (by simp))
    (NatIso.ofComponents (fun X => eqToIso (by simp [shiftFunctor])) fun {X Y} f => by
      obtain ⟨c, hc, rfl⟩ := exists_homMk f
      simp only [eqToIso.hom, eqToHom_eq, Functor.id_map, Functor.comp_map,
        shiftFunctor_map_homMk]
      exact homMk_congr (by simp))

/-! ### Polynomial boxes at the sides -/

/-- Placing a box of degree `i` at the place between the strands `l` and `r` above a morphism
into `Y(j)`. -/
def boxAction (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) (l r : List B) (hlr : l ++ r =
    Y.word) {i j : ℤ} :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) →ₗ[k] (X ⟶ (shiftFunctor j).obj Y) →ₗ[k]
        (X ⟶ (shiftFunctor (i + j)).obj Y) :=
  GraphSpace.addBox hlr
    (show Y.shift + j - X.shift + i = Y.shift + (i + j) - X.shift by ring)

theorem boxAction_homMk (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) (l r : List B) (hlr :
    l ++ r = Y.word) {i j : ℤ} (a : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i))
    (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations X.word ((shiftFunctor j).obj Y).word
      (((shiftFunctor j).obj Y).shift - X.shift)) :
    boxAction X Y l r hlr a (homMk X ((shiftFunctor j).obj Y) c hc) =
      homMk X ((shiftFunctor (i + j)).obj Y) (c * Realization.word [⟨l, .box i a, r⟩])
        (mul_mem_graphCombinations (y := Y.word) hc (GraphSpace.boxWord_mem a hlr)
          (by dsimp [shiftFunctor]; ring)) :=
  rfl

/-- The two actions are natural in the source. -/
theorem comp_boxAction {X' X : (DiagrammaticBottSamelsonCategory P cs hb hd)} (Y :
    (DiagrammaticBottSamelsonCategory P cs hb hd)) (l r : List B) (hlr : l ++ r = Y.word) {i j : ℤ}
    (g : X' ⟶ X) (a : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (f : X ⟶ (shiftFunctor
        j).obj Y) :
    g ≫ boxAction X Y l r hlr a f = boxAction X' Y l r hlr a (g ≫ f) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  obtain ⟨d, hd, rfl⟩ := exists_homMk g
  exact homMk_congr (mul_assoc _ _ _).symm

/-- The action on the left is natural in the target. -/
theorem boxAction_left_comp (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) {Y Y' :
    (DiagrammaticBottSamelsonCategory P cs hb hd)} {i j : ℤ} (a :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i))
    (f : X ⟶ (shiftFunctor j).obj Y) (g : Y ⟶ Y') :
    boxAction X Y [] Y.word rfl a f ≫ (shiftFunctor (i + j)).map g =
      boxAction X Y' [] Y'.word rfl a (f ≫ (shiftFunctor j).map g) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  obtain ⟨d, hd, rfl⟩ := exists_homMk g
  rw [boxAction_homMk, shiftFunctor_map_homMk, shiftFunctor_map_homMk, homMk_comp, homMk_comp,
    boxAction_homMk]
  refine homMk_eq_homMk_iff.2 ?_
  have key := interchange_mem_relationCombinations (cs := cs) (P := P)
    (word_mem (IsGraph.single (⟨[], .box i a, []⟩ : P.Layer))) hd rfl
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, List.nil_append,
    List.append_nil, whisker_word, List.map_cons, List.map_nil, Layer.whisker,
    whisker_nil_nil] at key
  have hr := mul_mem_relationCombinations_left hc key
    (p := Y'.shift + (i + j) - X.shift)
    (by simp [shiftFunctor, Generator.degree]; ring)
  simp only [mul_sub] at hr
  simp only [mul_assoc]
  exact hr

/-- The action on the right is natural in the target. -/
theorem boxAction_right_comp (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) {Y Y' :
    (DiagrammaticBottSamelsonCategory P cs hb hd)} {i j : ℤ} (a :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i))
    (f : X ⟶ (shiftFunctor j).obj Y) (g : Y ⟶ Y') :
    boxAction X Y Y.word [] (List.append_nil _) a f ≫ (shiftFunctor (i + j)).map g =
      boxAction X Y' Y'.word [] (List.append_nil _) a (f ≫ (shiftFunctor j).map g) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  obtain ⟨d, hd, rfl⟩ := exists_homMk g
  rw [boxAction_homMk, shiftFunctor_map_homMk, shiftFunctor_map_homMk, homMk_comp, homMk_comp,
    boxAction_homMk]
  refine homMk_eq_homMk_iff.2 ?_
  have key := interchange_mem_relationCombinations (cs := cs) (P := P)
    hd (word_mem (IsGraph.single (⟨[], .box i a, []⟩ : P.Layer))) rfl
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top,
    List.append_nil, whisker_word, List.map_cons, List.map_nil, Layer.whisker,
    whisker_nil_nil] at key
  have hr := neg_mem (mul_mem_relationCombinations_left hc key
    (p := Y'.shift + (i + j) - X.shift) (by simp [shiftFunctor, Generator.degree]; ring))
  simp only [mul_sub, neg_sub] at hr
  simp only [mul_assoc]
  exact hr

/-- The actions on the left and on the right commute. -/
theorem boxAction_left_right_comm (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) {i i' j :
    ℤ} (a : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (b :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) (i')))
    (f : X ⟶ (shiftFunctor j).obj Y) :
    boxAction X Y [] Y.word rfl a (boxAction X Y Y.word [] (List.append_nil _) b f) =
      boxAction X Y Y.word [] (List.append_nil _) b (boxAction X Y [] Y.word rfl a f) ≫
        eqToHom (by rw [add_left_comm]) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  rw [boxAction_homMk, boxAction_homMk, boxAction_homMk, boxAction_homMk, eqToHom_eq, homMk_comp]
  refine homMk_eq_homMk_iff.2 ?_
  have key := interchange_mem_relationCombinations (cs := cs) (P := P)
    (word_mem (IsGraph.single (⟨[], .box i a, []⟩ : P.Layer)))
    (word_mem ((IsGraph.single (⟨[], .box i' b, []⟩ : P.Layer)).whisker Y.word [])) rfl
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, List.nil_append,
    List.append_nil, whisker_word, List.map_cons, List.map_nil, Layer.whisker
    ] at key
  have hr := neg_mem (mul_mem_relationCombinations_left hc key
    (p := Y.shift + (i + (i' + j)) - X.shift)
    (by simp [shiftFunctor, Generator.degree]; ring))
  simp only [mul_sub, neg_sub] at hr
  simp only [mul_assoc, mul_one]
  exact hr

theorem homMk_gradedMonoid_eq {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} {i j : ℤ} {c d
    : P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word ((shiftFunctor i).obj Y).word
      (((shiftFunctor i).obj Y).shift - X.shift)}
    {hd : d ∈ P.graphCombinations X.word ((shiftFunctor j).obj Y).word
      (((shiftFunctor j).obj Y).shift - X.shift)}
    (hij : i = j) (hcd : c - d ∈ P.relationCombinations cs X.word Y.word (Y.shift + j - X.shift)) :
    GradedMonoid.mk (A := fun n => X ⟶ (shiftFunctor n).obj Y) i (homMk _ _ c hc) =
      GradedMonoid.mk j (homMk _ _ d hd) := by
  subst hij
  exact congrArg (GradedMonoid.mk i) (homMk_eq_homMk_iff.2 hcd)

omit [Finite B] [IsDomain k] in
theorem boxLayer_congr (l r : List B) {i j : ℤ} {a : ((SymmetricAlgebra.doubledIntGrading k (Dual k
    h)) i)} {b : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) j)} (hij : i = j)
    (hab : (a : SymmetricAlgebra k (Dual k h)) = b) :
    (⟨l, .box i a, r⟩ : P.Layer) = ⟨l, .box j b, r⟩ := by
  subst hij
  rw [Subtype.ext hab]

/-- The action of `R` on `⨁ n, Hom(X, Y(n))` by boxes at one place between the strands of `Y`. -/
@[instance_reducible]
def boxGmodule (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) (l r : List B) (hlr : l ++ r =
    Y.word) :
    DirectSum.Gmodule (fun i : ℤ => (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) (fun n : ℤ
        => X ⟶ (shiftFunctor n).obj Y) where
  smul {i j} a f := boxAction X Y l r hlr a f
  one_smul := by
    rintro ⟨j, f⟩
    obtain ⟨c, hc, rfl⟩ := exists_homMk f
    refine homMk_gradedMonoid_eq (zero_add j) ?_
    have hr := whisker_mem_relationCombinations l r
      (relation_mem_relationCombinations (cs := cs) (IsDefiningRelation.boxOne (P := P)))
    have hr' := mul_mem_relationCombinations_left hc (by
      simpa [hlr, whisker_word, Layer.whisker] using hr : _ ∈ P.relationCombinations cs Y.word
          Y.word 0) (add_zero _)
    simp only [mul_sub, mul_one] at hr'
    show c * Realization.word [⟨l, .box 0 ⟨1, SetLike.one_mem_graded _⟩, r⟩] - c ∈ _
    exact hr'
  mul_smul := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨n, f⟩
    obtain ⟨c, hc, rfl⟩ := exists_homMk f
    refine homMk_gradedMonoid_eq (add_assoc i j n) ?_
    have hrel := IsDefiningRelation.boxMul (cs := cs) (P := P) j i b a
    have hr := whisker_mem_relationCombinations l r (relation_mem_relationCombinations hrel)
    have hr' := mul_mem_relationCombinations_left hc (by
      simpa [hlr, whisker_word, Layer.whisker] using hr : _ ∈ P.relationCombinations cs Y.word
          Y.word (j + i))
      (p := Y.shift + (i + (j + n)) - X.shift) (by simp [shiftFunctor]; ring)
    simp only [mul_sub] at hr'
    show c * Realization.word [⟨l, .box (i + j) ⟨(a : SymmetricAlgebra k (Dual k h)) * (b :
        SymmetricAlgebra k (Dual k h)),
        SetLike.mul_mem_graded a.2 b.2⟩, r⟩] -
      c * Realization.word [⟨l, .box j b, r⟩] * Realization.word [⟨l, .box i a, r⟩] ∈ _
    rw [mul_assoc, ← word_append, boxLayer_congr (b := ⟨(b : SymmetricAlgebra k (Dual k h)) *
        (a : SymmetricAlgebra k (Dual k h)), SetLike.mul_mem_graded b.2 a.2⟩) l r (add_comm i j)
      (mul_comm (a : SymmetricAlgebra k (Dual k h)) (b : SymmetricAlgebra k (Dual k h)))]
    exact hr'
  smul_add a f g := map_add (boxAction X Y l r hlr a) f g
  smul_zero a := map_zero (boxAction X Y l r hlr a)
  add_smul a b f := LinearMap.map_add₂ (boxAction X Y l r hlr) a b f
  zero_smul f := LinearMap.map_zero₂ (boxAction X Y l r hlr) f

/-- The action of `R` on `⨁ n, Hom(X, Y(n))` by boxes left of all strands. -/
abbrev leftGmodule (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    DirectSum.Gmodule (fun i : ℤ => (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) (fun n : ℤ
        => X ⟶ (shiftFunctor n).obj Y) :=
  boxGmodule X Y [] Y.word rfl

/-- The action of `R` on `⨁ n, Hom(X, Y(n))` by boxes right of all strands. -/
abbrev rightGmodule (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    DirectSum.Gmodule (fun i : ℤ => (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) (fun n : ℤ
        => X ⟶ (shiftFunctor n).obj Y) :=
  boxGmodule X Y Y.word [] (List.append_nil _)

end DiagrammaticBottSamelsonCategory

open DiagrammaticBottSamelsonCategory in
/-- The graded `R`-bimodules `⨁ n, Hom(X, Y(n))`: the actions by boxes left and right of all
strands, which commute and are natural in `X` and in `Y`.

See more: amrw-koszul-tilting p.8 ; elias-williamson-soergel-calculus p.40 -/
def boxBimodule [Finite B] [IsDomain k] (P : M.Realization k h) {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (hb : P.IsBalanced) (hd : P.IsDemazureSurjective) :
    {act : ∀ X Y : DiagrammaticBottSamelsonCategory P cs hb hd,
        DirectSum.Gmodule (fun i : ℤ => SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
            (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) ×
          DirectSum.Gmodule (fun i : ℤ => SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
            (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) //
      (∀ (X Y : DiagrammaticBottSamelsonCategory P cs hb hd) (i i' j : ℤ)
          (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
          (b : SymmetricAlgebra.doubledIntGrading k (Dual k h) i')
          (f : X ⟶ (shiftFunctor j).obj Y),
        (act X Y).1.smul a ((act X Y).2.smul b f) = (act X Y).2.smul b ((act X Y).1.smul a f) ≫
          eqToHom (congrArg (fun m : ℤ => (shiftFunctor m).obj Y) (add_left_comm i' i j))) ∧
        ∀ (X' X Y Y' : DiagrammaticBottSamelsonCategory P cs hb hd) (i j : ℤ)
          (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (g : X' ⟶ X)
          (f : X ⟶ (shiftFunctor j).obj Y) (g' : Y ⟶ Y'),
          g ≫ (act X Y).1.smul a f ≫ (shiftFunctor (i + j)).map g' =
              (act X' Y').1.smul a (g ≫ f ≫ (shiftFunctor j).map g') ∧
            g ≫ (act X Y).2.smul a f ≫ (shiftFunctor (i + j)).map g' =
              (act X' Y').2.smul a (g ≫ f ≫ (shiftFunctor j).map g')} :=
  ⟨fun X Y => (leftGmodule X Y, rightGmodule X Y),
    fun X Y _ _ _ a b f => boxAction_left_right_comm X Y a b f,
    fun _ X _ _ _ _ a g f g' =>
      ⟨(congrArg (g ≫ ·) (boxAction_left_comp X a f g')).trans (comp_boxAction _ _ _ _ g a _),
        (congrArg (g ≫ ·) (boxAction_right_comp X a f g')).trans (comp_boxAction _ _ _ _ g a _)⟩⟩

open DiagrammaticBottSamelsonCategory in
/-- The Elias–Williamson diagrammatic Hecke category `D_BS(𝔥, W)` of a balanced, Demazure
surjective realization of `(W, S)`, `S` finite, over a domain `k`, as the tuple of its strict
monoidal structure, its `k`-linear structure, the objects `B_w`, the autoequivalences `(n)` and
the graded `R`-bimodules `⨁ n, Hom(X, Y(n))`. Every object is `B_w(n)` for a colour sequence `w`
and an integer `n`; the morphisms from `B_w(a)` to `B_v(b)` are the combinations of graphs from
`w` to `v` of degree `b - a` on dots, trivalent vertices, `2m`-valent vertices and boxes, modulo
the relations; composition stacks graphs and the tensor product juxtaposes them.

See more: amrw-koszul-tilting p.8; amrw-koszul-tilting p.8 ; elias-williamson-soergel-calculus p.38
Convention: Relations in two and three colours are the combinations of graphs in the colours of a finitary set of two or three colours with zero localization matrix, as Elias–Williamson define those of type H₃; graphs are taken up to sliding, isotopy following from the relations. -/
def diagrammaticHeckeCategory [Finite B] [IsDomain k] (P : M.Realization k h) {W : Type*}
    [Group W] (cs : CoxeterSystem M W) (hb : P.IsBalanced) (hd : P.IsDemazureSurjective) :=
  ((monoidalCategory : MonoidalCategory (DiagrammaticBottSamelsonCategory P cs hb hd)),
    (linear : Linear k (DiagrammaticBottSamelsonCategory P cs hb hd)),
    DiagrammaticBottSamelsonCategory.bottSamelson cs hb hd,
    (DiagrammaticBottSamelsonCategory.gradingShift :
      ℤ → (DiagrammaticBottSamelsonCategory P cs hb hd ≌
        DiagrammaticBottSamelsonCategory P cs hb hd)),
    boxBimodule P cs hb hd)

end CoxeterMatrix.Realization
