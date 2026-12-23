/-
Disk-like A∞ categories of dimension one.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Swap
import Canon.StatementNotions.CoherentAction
import Canon.StatementNotions.OneBall
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Disk-like A∞ `1`-categories

A disk-like A∞ `1`-category has a chain complex of morphisms for every oriented interval with
labelled ends, on which increasing homeomorphisms of intervals act; morphisms on adjacent intervals
are composed, strictly associatively, and every label has a product morphism on every interval.
Moreover the chains on the families of embeddings of the unit interval in itself act, coherently
associatively up to homotopy and compatibly with composition up to homotopy.  A single embedding
acts by moving a morphism to the image and filling the interval up with product morphisms; this
comprises the actions of homeomorphisms and of collar maps.

## Main definitions

* `PLBlob.AInfinityCategory hom`: the structures of an A∞ `1`-category on the complexes `hom x y J`.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w v u

noncomputable section

namespace PLBlob

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps that glue the values of `F` and `G` on adjacent intervals to a value of `H`. -/
abbrev GluingMap (F G H : OneBall ⥤ C) : Type _ :=
  ∀ ⦃a b c : ℝ⦄ (hab : a < b) (hbc : b < c),
    F.obj (.mk hab) ⊗ G.obj (.mk hbc) ⟶ H.obj (.mk (hab.trans hbc))

/-- Gluing maps are natural if they commute with every homeomorphism `h` that restricts to
homeomorphisms `f` and `g` of the adjacent intervals. -/
def GluingMap.IsNatural {F G H : OneBall ⥤ C} (m : GluingMap F G H) : Prop :=
  ∀ {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    (f : OneBall.mk hab ⟶ .mk hab') (g : OneBall.mk hbc ⟶ .mk hbc')
    (h : OneBall.mk (hab.trans hbc) ⟶ .mk (hab'.trans hbc')),
    (∀ (x : Icc a b) (y : Icc a c), (x : ℝ) = y → (f.1 x : ℝ) = h.1 y) →
    (∀ (x : Icc b c) (y : Icc a c), (x : ℝ) = y → (g.1 x : ℝ) = h.1 y) →
      m hab hbc ≫ H.map h = (F.map f ⊗ₘ G.map g) ≫ m hab' hbc'

variable {F G : OneBall ⥤ C}

/-- Gluing the element `u` of `G` on above, unless `b = c`. -/
def GluingMap.padAbove (m : GluingMap F G F) (u : ∀ J, 𝟙_ C ⟶ G.obj J) {a b c : ℝ} (hab : a < b)
    (hbc : b ≤ c) : F.obj (.mk hab) ⟶ F.obj (.mk (hab.trans_le hbc)) :=
  if h : b < c then (ρ_ _).inv ≫ _ ◁ u (.mk h) ≫ m hab h
  else F.map (eqToHom (by obtain rfl := hbc.antisymm (not_lt.1 h); rfl))

/-- Gluing the element `u` of `G` on below, unless `a = b`. -/
def GluingMap.padBelow (m : GluingMap G F F) (u : ∀ J, 𝟙_ C ⟶ G.obj J) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b < c) : F.obj (.mk hbc) ⟶ F.obj (.mk (hab.trans_lt hbc)) :=
  if h : a < b then (λ_ _).inv ≫ u (.mk h) ▷ _ ≫ m h hbc
  else F.map (eqToHom (by obtain rfl := hab.antisymm (not_lt.1 h); rfl))

end Gluing

section Families

variable {K : Type w} [CommRing K]

variable (K) in
/-- The chains on the families of embeddings of the unit interval that fix the points of `T`. -/
abbrev embeddingChains (T : Set (Icc (0 : ℝ) 1)) : Mon (ChainComplex (ModuleCat.{w} K) ℕ) :=
  (chainAlgebra K).obj (embeddings T)

variable (K) in
/-- The chain of a single embedding. -/
def vertexChain {T : Set (Icc (0 : ℝ) 1)} (φ : (embeddings T) _⦋0⦌) :
    𝟙_ _ ⟶ (embeddingChains K T).X :=
  unitHom (simplexChain K (K := simplices.obj (embeddings T)) (n := 0) (ULift.up φ))

/-- Let `f` be a homeomorphism of the unit interval to a part `J` of it, and let `g` glue `X` to
`P`.  The families `i` of embeddings act on `X` by `e`, the families `j` on the result `Z` by `e'`.
These actions are compatible if `g` commutes with them up to homotopy whenever `j` extends `i`: it
is `i`, carried over by `f`, on `J` and the identity outside `J`. -/
def ActsOnPart {J : OneBall} (f : OneBall.unit ⟶ J) {T T' : Set (Icc (0 : ℝ) 1)}
    {X P Z : ChainComplex (ModuleCat.{w} K) ℕ} (e : (embeddingChains K T).X ⊗ X ⟶ X)
    (e' : (embeddingChains K T').X ⊗ Z ⟶ Z) (g : X ⊗ P ⟶ Z) : Prop :=
  ∀ (S : SimplicialObject MonCat.{0}) (i : S ⟶ embeddings T) (j : S ⟶ embeddings T'),
    (∀ (n : ℕ) (s : S _⦋n⦌) (p : stdSimplex ℝ (Fin (n + 1))) (y : Icc (0 : ℝ) 1),
      (∀ x : Icc (0 : ℝ) 1, (y : ℝ) = f.1 x →
        (((j.app _ s).1 p y : Icc (0 : ℝ) 1) : ℝ) = f.1 ((i.app _ s).1 p x)) ∧
      ((y : ℝ) ∉ J.carrier → (j.app _ s).1 p y = y)) →
    Nonempty (Homotopy ((((chainAlgebra K).map j).hom ⊗ₘ g) ≫ e')
      ((α_ _ _ _).inv ≫ (((chainAlgebra K).map i).hom ▷ X ≫ e) ▷ P ≫ g))

end Families

/-- A **disk-like A∞ `1`-category** with the complexes `hom x y J` as morphisms on the interval `J`
with first end `x` and second end `y`.  Families of homeomorphisms and of collar maps act on the
unit interval here; every such structure is the restriction of one in which they act on all
intervals, with homeomorphisms between any two, and this one is unique up to homotopy of the actions
(`PLBlob.AInfinityCategory.exists_intervalCategory`).  Composition is strictly associative and
commutes with homeomorphisms of intervals; product morphisms are carried to each other by
homeomorphisms and by composition.  The chains on the families of embeddings of the unit interval in
itself act on `hom x y [0, 1]`, associatively up to coherent homotopy; an embedding `φ` with image
`[a, b]` moves a morphism to `[a, b]` and glues the product morphisms on `[0, a]` and `[b, 1]` to
it; and families that are the identity on one side of a point `t` act up to homotopy as on the part
at the other side.

See more: morrison-walker-blob-complex p.62 ; morrison-walker-blob-complex p.63 ; morrison-walker-blob-complex p.65
Convention: dimension one and oriented balls; a homeomorphism is an embedding that is onto, a collar map one that is not; families act on the unit interval and thus, through homeomorphisms, on every interval. -/
structure AInfinityCategory {K : Type w} [CommRing K] {Obj : Type}
    (hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The composition of morphisms on adjacent intervals. -/
  comp (x y z : Obj) : GluingMap (hom x y) (hom y z) (hom x z)
  comp_natural (x y z : Obj) : GluingMap.IsNatural (comp x y z)
  comp_assoc (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd)
  /-- The product morphisms. -/
  product (x : Obj) (J : OneBall) : 𝟙_ _ ⟶ (hom x x).obj J
  product_map (x : Obj) {J J' : OneBall} (f : J ⟶ J') :
    product x J ≫ (hom x x).map f = product x J'
  product_comp (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _
  /-- The action of the families of embeddings. -/
  families (x y : Obj) : (embeddingChains K ∅).X ⊗ (hom x y).obj .unit ⟶ (hom x y).obj .unit
  families_coherent (x y : Obj) : IsCoherentAction (families x y)
  families_vertex (x y : Obj) (φ : (embeddings ∅) _⦋0⦌) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab)
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ families x y =
      (λ_ _).hom ≫ (hom x y).map f ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
        GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb)
  families_below (x y z : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h) :
    ActsOnPart f (families x y) (families x z) ((hom x y).map f ▷ _ ≫ comp x y z h h')
  families_above (x y z : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h') :
    ActsOnPart f (families y z) (families x z)
      ((hom y z).map f ▷ _ ≫ swap _ _ ≫ comp x y z h h')

end PLBlob

end
