/-
The rigidification of homotopy coherent diagrams of simplicial sets, after Cordier and Porter.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Hom.Order

/-!
# The rigidification of homotopy coherent diagrams

A homotopy coherent diagram `F` of simplicial sets on a small category `J` respects the composition
of `J` up to given homotopies of all orders. It can be replaced by a strict diagram, whose value at
`j` is the coherent limit of the values of `F` at the objects under `j`.

A sequence of composable morphisms from `x` to `z` is a Mathlib `Quiver.Path x z`.

## Main definitions

* `Published5.CoherentDiagram J`: the homotopy coherent diagrams of simplicial sets on `J`.
* `Published5.CoherentDiagram.coherentLimit F`: the coherent limit of `F`, also over the elements of
  a functor from `J` to sets.
* `Published5.CoherentDiagram.rigidify F`: the rigidification of `F`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace Published5

/-- The cube `Δ[1]ⁿ`. -/
def cube (n : ℕ) : SSet.{u} where
  obj q := Fin n → (Δ[1] : SSet.{u}).obj q
  map θ := ↾fun t i => (Δ[1] : SSet.{u}).map θ (t i)

/-- The sequence `t` without its term of index `i`. -/
def skip {α : Type*} (i : ℕ) (t : ℕ → α) (j : ℕ) : α :=
  if j < i then t j else t (j + 1)

/-- The sequence `t` with the terms of indices `i` and `i + 1` replaced by their maximum. -/
def merge {q : SimplexCategoryᵒᵖ} (i : ℕ) (t : ℕ → (Δ[1] : SSet.{u}).obj q) (j : ℕ) :
    (Δ[1] : SSet.{u}).obj q :=
  if j < i then t j
  else if j = i then
    stdSimplex.objMk (stdSimplex.asOrderHom (t i) ⊔ stdSimplex.asOrderHom (t (i + 1)))
  else t (j + 1)

/-- The value of a map out of `Δ[1]ⁿ × A` at the simplices `t 0, …, t (n - 1)` and `a`. -/
def value {n : ℕ} {A B : SSet.{u}} (φ : cube n ⊗ A ⟶ B) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) : B.obj q :=
  φ.app q (fun i => t i, a)

variable {J : Type u} [SmallCategory J]

/-- Maps `Δ[1]ⁿ × A ⟶ X z`, one for every element `w` of `W x` and every sequence of `n` composable
morphisms `f₁, …, fₙ` from `x` to `z`. The `i`-th coordinate in the cube belongs to the object where
`fᵢ` starts. -/
abbrev ChainFamily (W : J ⥤ Type u) (A : SSet.{u}) (X : J → SSet.{u}) : Type u :=
  ∀ ⦃x z : J⦄, W.obj x → ∀ p : Quiver.Path x z, cube p.length ⊗ A ⟶ X z

/-- The maps `φ` are *coherent* with the maps `F` of a diagram:

* where the first coordinate is `0`, the first morphism may be left out if `w` is replaced by its
  image under it;
* where a later coordinate is `0`, the morphisms before and after it may be composed;
* an identity may be left out if the coordinates before and after it are replaced by their maximum;
* where a coordinate is `1`, the map is the composite of the map `φ` of the morphisms before it and
  the map `F` of those after it. -/
def ChainFamily.IsCoherent {W : J ⥤ Type u} {A : SSet.{u}} {X : J → SSet.{u}}
    (φ : ChainFamily W A X) (F : ∀ x, ChainFamily (coyoneda.obj (op x)) (X x) X) : Prop :=
  ∀ ⦃q : SimplexCategoryᵒᵖ⦄ (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) ⦃x : J⦄ (w : W.obj x),
    (∀ ⦃y z : J⦄ (f : x ⟶ y) (p : Quiver.Path y z), t 0 = stdSimplex.const 1 0 q →
      value (φ w (f.toPath.comp p)) t a = value (φ (W.map f w) p) (skip 0 t) a) ∧
    (∀ ⦃y y' y'' z : J⦄ (p : Quiver.Path x y) (f : y ⟶ y') (g : y' ⟶ y'') (p' : Quiver.Path y'' z),
      t (p.cons f).length = stdSimplex.const 1 0 q →
      value (φ w (((p.cons f).cons g).comp p')) t a =
        value (φ w ((p.cons (f ≫ g)).comp p')) (skip (p.cons f).length t) a) ∧
    (∀ ⦃y z : J⦄ (p : Quiver.Path x y) (p' : Quiver.Path y z),
      value (φ w ((p.cons (𝟙 y)).comp p')) t a = value (φ w (p.comp p')) (merge p.length t) a) ∧
    ∀ ⦃y y' z : J⦄ (p : Quiver.Path x y) (f : y ⟶ y') (p' : Quiver.Path y' z),
      t p.length = stdSimplex.const 1 1 q →
      value (φ w ((p.cons f).comp p')) t a =
        value (F y f p') (fun i => t ((p.cons f).length + i)) (value (φ w p) t a)

variable (J) in
/-- A *homotopy coherent diagram* of simplicial sets on `J`. To composable morphisms
`f, f₁, …, fₙ` from `x` to `z` it gives a map `Δ[1]ⁿ × F x ⟶ F z`. Where a coordinate is `0`, the
morphisms before and after it may be composed in `J`. Where it is `1`, the map is the composite of
the maps of the morphisms before it and of those after it. Identities may be left out, and an
identity alone gives the identity map.

Original citation: Riehl (2014), Categorical homotopy theory, p.241.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Definitions I.2.6 and I.3.1; Riehl,
Homotopical categories, arXiv:1904.00886; Riehl, Verity, Recognizing quasi-categorical limits and
colimits, arXiv:1808.09834
See more: lawson-lipshitz-sarkar-burnside p.29
Convention: an explicit form of the simplicial functors on the resolution of `J`, without base points. As there, the edges of a cube run from a morphism (`0`) to its factorisation (`1`), so next to an identity the maximum of the coordinates is taken; Vogt has the coordinates reversed and takes their product. -/
structure CoherentDiagram where
  /-- The simplicial sets. -/
  obj : J → SSet.{u}
  /-- The maps, for a first morphism `f` and a sequence of further ones. -/
  map (x : J) : ChainFamily (coyoneda.obj (op x)) (obj x) obj
  /-- The identity alone gives the identity map. -/
  map_id (x : J) {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (obj x).obj q) :
    value (map x (𝟙 x) .nil) t a = a
  /-- An identity in first place may be left out, with the first coordinate. -/
  map_id_comp {x y z : J} (f : x ⟶ y) (p : Quiver.Path y z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (obj x).obj q) :
    value (map x (𝟙 x) (f.toPath.comp p)) t a = value (map x f p) (skip 0 t) a
  /-- The maps are coherent. -/
  isCoherent (x : J) : (map x).IsCoherent map

namespace CoherentDiagram

/-- The *coherent limit* of `F`: its `q`-simplices are the coherent families of maps
`Δ[1]ⁿ × Δ[q] ⟶ F z`, one for every sequence of `n` composable morphisms from `x` to `z`. This is
the case that `W` has one element everywhere. For any functor `W` from `J` to sets, there is one map
for every element `w` of `W x` and every sequence. If `W` consists of the morphisms out of `j`, the
result is the coherent limit of the restriction of `F` to the objects under `j`. The values of `F`
need not be Kan complexes.

See more: Riehl, Verity, On the construction of limits and colimits in ∞-categories, arXiv:1808.09835
(after Vogt, 1973) -/
def coherentLimit (F : CoherentDiagram J) : (J ⥤ Type u)ᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj q := {φ : ChainFamily W.unop (stdSimplex.obj q.unop) F.obj // φ.IsCoherent F.map}
      map θ := ↾fun φ => ⟨fun _ _ w p => cube p.length ◁ stdSimplex.map θ.unop ≫ φ.1 w p,
        fun q t a => φ.2 t ((stdSimplex.map θ.unop).app q a)⟩
      map_id q := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| by
        funext x z w p
        exact (congrArg (cube p.length ◁ · ≫ φ.1 w p)
          (CategoryTheory.Functor.map_id stdSimplex q.unop)).trans
            ((congrArg (· ≫ φ.1 w p) (whiskerLeft_id _ _)).trans (Category.id_comp _))
      map_comp _ _ := rfl }
  map α :=
    { app q := ↾fun φ => ⟨fun _ _ w p => φ.1 (α.unop.app _ w) p, fun q t a x w =>
        ⟨fun y z f p h => ((φ.2 t a _).1 f p h).trans (by rw [← NatTrans.naturality_apply]),
          (φ.2 t a _).2⟩⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The *rigidification* of a homotopy coherent diagram `F`: the strict diagram whose value at `j`
is the coherent limit of the restriction of `F` to the objects under `j`.

See more: J.-M. Cordier and T. Porter, Homotopy coherent category theory -/
def rigidify (F : CoherentDiagram J) : J ⥤ SSet.{u} :=
  coyoneda.rightOp ⋙ F.coherentLimit

end CoherentDiagram

end Published5
