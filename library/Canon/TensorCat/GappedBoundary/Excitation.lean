import Canon.TensorCat.ModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Excitations on a gapped boundary of a Levin–Wen model

An excitation on the boundary defined by a `C`-module category `M` is cut out of the boundary by
an edge `j` of the bulk between two boundary edges `a` and `b`, and it is acted on by the strip
of the lattice around it: a morphism `a' ⟶ x ⊙ a` and a morphism `x ⊙ b ⟶ b'`, joined by a bulk
string `x`. A representation of the algebra of these strips is the same as a family of spaces
`E a b`, contravariant in `a` and covariant in `b`, with maps `E a b → E (x ⊙ a) (x ⊙ b)` that
pull the string `x` around the excitation. Two excitations fuse by summing over the boundary
label between them.

## Main definitions

* `TensorCat.BoundaryExcitation`: the boundary excitations, a category.
* `TensorCat.BoundaryExcitation.vacuum`: the vacuum.
* `TensorCat.BoundaryExcitation.Fusion`: a pairing that exhibits one excitation as the fusion of
  two others.
* `TensorCat.BoundaryExcitation.FusionEquivalence`: a monoidal equivalence onto the boundary
  excitations with their fusion.
-/

universe w v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- A boundary excitation of the Levin–Wen model of `C` with boundary `M`: finite-dimensional
spaces `E a b` for the boundary labels `a` before and `b` after the excitation, contravariant in
`a` and covariant in `b`, both linearly, and for every bulk string `x` a strip operator
`E a b → E (x ⊙ a) (x ⊙ b)`, natural in `a` and `b`, sliding morphisms of `x` from one side to
the other, and compatible with the module associativity and unit constraints. The strip made of
`u : a' ⟶ x ⊙ a` and `v : x ⊙ b ⟶ b'` acts on it by applying `x` and then `u` and `v`, so this is
a finite-dimensional module over the algebra of boundary strips.

See more: kitaev-kong-models-gapped-boundaries p.12; kitaev-kong-models-gapped-boundaries p.13
Convention: the module over the source's algebra is written over all labels rather than the chosen simple ones, the strips acting through `mapLeft`, `mapRight` and `strip`; no inner product is part of it. -/
structure BoundaryExcitation (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] where
  /-- The space of states with the label `a` before and `b` after the excitation. -/
  obj : M → M → ModuleCat.{v₂} k
  finite : ∀ a b, Module.Finite k (obj a b)
  /-- The change of the label before the excitation. -/
  mapLeft {a a' : M} (b : M) : (a' ⟶ a) →ₗ[k] (obj a b →ₗ[k] obj a' b)
  /-- The change of the label after the excitation. -/
  mapRight (a : M) {b b' : M} : (b ⟶ b') →ₗ[k] (obj a b →ₗ[k] obj a b')
  /-- The bulk string `x` pulled around the excitation. -/
  strip (x : C) (a b : M) : obj a b →ₗ[k] obj (x ⊙ₗ a) (x ⊙ₗ b)
  mapLeft_id (a b : M) (e : obj a b) : mapLeft b (𝟙 a) e = e
  mapLeft_comp {a a' a'' : M} (b : M) (f : a'' ⟶ a') (g : a' ⟶ a) (e : obj a b) :
    mapLeft b (f ≫ g) e = mapLeft b f (mapLeft b g e)
  mapRight_id (a b : M) (e : obj a b) : mapRight a (𝟙 b) e = e
  mapRight_comp (a : M) {b b' b'' : M} (f : b ⟶ b') (g : b' ⟶ b'') (e : obj a b) :
    mapRight a (f ≫ g) e = mapRight a g (mapRight a f e)
  mapRight_mapLeft {a a' b b' : M} (f : a' ⟶ a) (g : b ⟶ b') (e : obj a b) :
    mapRight a' g (mapLeft b f e) = mapLeft b' f (mapRight a g e)
  strip_mapLeft (x : C) {a a' : M} (b : M) (f : a' ⟶ a) (e : obj a b) :
    strip x a' b (mapLeft b f e) = mapLeft (x ⊙ₗ b) (x ⊴ₗ f) (strip x a b e)
  strip_mapRight (x : C) (a : M) {b b' : M} (f : b ⟶ b') (e : obj a b) :
    strip x a b' (mapRight a f e) = mapRight (x ⊙ₗ a) (x ⊴ₗ f) (strip x a b e)
  strip_slide {x y : C} (g : x ⟶ y) (a b : M) (e : obj a b) :
    mapRight (x ⊙ₗ a) (g ⊵ₗ b) (strip x a b e) = mapLeft (y ⊙ₗ b) (g ⊵ₗ a) (strip y a b e)
  strip_tensor (x y : C) (a b : M) (e : obj a b) :
    strip (x ⊗ y) a b e =
      mapLeft ((x ⊗ y) ⊙ₗ b) (αₗ x y a).hom
        (mapRight (x ⊙ₗ y ⊙ₗ a) (αₗ x y b).inv (strip x _ _ (strip y a b e)))
  strip_unit (a b : M) (e : obj a b) :
    strip (𝟙_ C) a b e = mapLeft (𝟙_ C ⊙ₗ b) (λₗ a).hom (mapRight a (λₗ b).inv e)

namespace BoundaryExcitation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- A morphism of boundary excitations: linear maps of the spaces that commute with the changes
of labels and with the strips. -/
@[ext]
structure Hom (E E' : BoundaryExcitation k C M) where
  /-- The map on the states with given labels. -/
  app (a b : M) : E.obj a b →ₗ[k] E'.obj a b
  mapLeft_app {a a' : M} (b : M) (f : a' ⟶ a) (e : E.obj a b) :
    app a' b (E.mapLeft b f e) = E'.mapLeft b f (app a b e)
  mapRight_app (a : M) {b b' : M} (f : b ⟶ b') (e : E.obj a b) :
    app a b' (E.mapRight a f e) = E'.mapRight a f (app a b e)
  strip_app (x : C) (a b : M) (e : E.obj a b) :
    app (x ⊙ₗ a) (x ⊙ₗ b) (E.strip x a b e) = E'.strip x a b (app a b e)

/-- The category of boundary excitations. -/
instance category : Category (BoundaryExcitation k C M) where
  Hom := Hom
  id E := ⟨fun _ _ => LinearMap.id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  comp {E E' E''} f g :=
    { app := fun a b => g.app a b ∘ₗ f.app a b
      mapLeft_app := fun b h e => by simp [f.mapLeft_app, g.mapLeft_app]
      mapRight_app := fun a b b' h e => by simp [f.mapRight_app, g.mapRight_app]
      strip_app := fun x a b e => by simp [f.strip_app, g.strip_app] }

/-- When the action is bilinear, every object of `C` acts linearly on morphisms of `M`. -/
instance isLinearMap_actionHomRight [Preadditive C] [Linear k C] [ActionLinear k C M] :
    Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e) :=
  ⟨fun x _ _ => ⟨ActionLinear.actionHomRight_add (k := k) x,
    fun r e => ActionLinear.actionHomRight_smul r x e⟩⟩

variable (k C M) in
/-- The vacuum of the boundary: the states with labels `a` before and `b` after it are the
morphisms `a ⟶ b`, and a string `x` passes it as `x ⊴ₗ -`.

See more: kitaev-kong-models-gapped-boundaries p.12; kitaev-kong-models-gapped-boundaries p.14
Convention: the morphisms are those of `M`, finite-dimensional when `M` is locally finite, which is assumed. Only linearity of the action in the morphisms of `M` is needed, so that the two-sided action of `C` on itself is covered. -/
def vacuum [h : Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)]
    [IsLocallyFinite k M] :
    BoundaryExcitation k C M where
  obj a b := ModuleCat.of k (a ⟶ b)
  finite a b := IsLocallyFinite.finite_hom a b
  mapLeft {a a'} b :=
    LinearMap.mk₂ k (fun (f : a' ⟶ a) (e : a ⟶ b) => f ≫ e) (by simp) (by simp) (by simp)
      (by simp)
  mapRight a {b b'} :=
    LinearMap.mk₂ k (fun (f : b ⟶ b') (e : a ⟶ b) => e ≫ f) (by simp) (by simp) (by simp)
      (by simp)
  strip x a b := (h.out x a b).mk' _
  mapLeft_id _ _ e := Category.id_comp e
  mapLeft_comp _ f g e := Category.assoc f g e
  mapRight_id _ _ e := Category.comp_id e
  mapRight_comp _ {_ _ _} f g e := (Category.assoc e f g).symm
  mapRight_mapLeft f g e := Category.assoc f e g
  strip_mapLeft x _ _ _ f e := actionHomRight_comp x f e
  strip_mapRight x _ _ _ f e := actionHomRight_comp x e f
  strip_slide g a b e := action_exchange g e
  strip_tensor x y a b e := by
    show (x ⊗ y) ⊴ₗ e = (αₗ x y a).hom ≫ (x ⊴ₗ y ⊴ₗ e ≫ (αₗ x y b).inv)
    simp
  strip_unit a b e := by
    show 𝟙_ C ⊴ₗ e = (λₗ a).hom ≫ (e ≫ (λₗ b).inv)
    simp

/-- A pairing that exhibits `E''` as the fusion of the excitations `E` and `E'`, in this order:
`E'` is met first along the boundary and `E` after it. It consists of bilinear maps
`E b c × E' a b → E'' a c` that commute with the changes of the outer labels, are balanced in the
middle label, commute with the strips, and are universal among balanced maps: `E'' a c` is the sum
over the middle label of `E b c ⊗ E' a b`.

See more: kitaev-kong-models-gapped-boundaries p.12; kitaev-kong-models-gapped-boundaries p.14
Convention: the coproduct of the source's algebra is expressed by the joint action of the strips on both factors; the order is that of p. 14, where the first factor is next to the label that follows, as in `(c ⊗ Φ) ⊗ Ψ`; the fused excitation is determined up to a unique isomorphism. -/
structure Fusion (E E' E'' : BoundaryExcitation k C M) where
  /-- Two neighbouring states joined along their common label. -/
  pairing (a b c : M) : E.obj b c →ₗ[k] E'.obj a b →ₗ[k] E''.obj a c
  pairing_mapLeft {a a' : M} (b c : M) (f : a' ⟶ a) (e : E.obj b c) (e' : E'.obj a b) :
    pairing a' b c e (E'.mapLeft b f e') = E''.mapLeft c f (pairing a b c e e')
  pairing_mapRight (a b : M) {c c' : M} (f : c ⟶ c') (e : E.obj b c) (e' : E'.obj a b) :
    pairing a b c' (E.mapRight b f e) e' = E''.mapRight a f (pairing a b c e e')
  balanced (a : M) {b b' : M} (c : M) (f : b ⟶ b') (e : E.obj b' c) (e' : E'.obj a b) :
    pairing a b' c e (E'.mapRight a f e') = pairing a b c (E.mapLeft c f e) e'
  pairing_strip (x : C) (a b c : M) (e : E.obj b c) (e' : E'.obj a b) :
    pairing _ _ _ (E.strip x b c e) (E'.strip x a b e') = E''.strip x a c (pairing a b c e e')
  universal (a c : M) (N : ModuleCat.{v₂} k) (ν : ∀ b, E.obj b c →ₗ[k] E'.obj a b →ₗ[k] N) :
    (∀ ⦃b b' : M⦄ (f : b ⟶ b') (e : E.obj b' c) (e' : E'.obj a b),
        ν b' e (E'.mapRight a f e') = ν b (E.mapLeft c f e) e') →
      ∃! h : E''.obj a c →ₗ[k] N, ∀ b e e', h (pairing a b c e e') = ν b e e'

/-- A linear monoidal equivalence from the linear monoidal category `D` to the boundary excitations
of `M` with fusion as tensor product and the vacuum as unit: a linear equivalence of categories
`Φ` together with natural isomorphisms from the fusion of `Φ F` with `Φ G`, in this order, to
`Φ (F ⊗ G)` and from the vacuum to `Φ (𝟙_ D)`, compatible with the associativity and unit
constraints. A fusion is determined up to a unique isomorphism by its universal pairing, so
such an isomorphism is given by a universal pairing into the image of the product, and the
constraints of the excitations are regrouping and joining with the vacuum.  The category of
module endofunctors of Kitaev and Kong is no part of this notion: it is the `D` of the statement
that such an equivalence exists.

See more: egno-tensor-categories p.47; kitaev-kong-models-gapped-boundaries p.12
Convention: the monoidal equivalence of EGNO 2.4.1, its isomorphisms `J` from `Φ F ⊗ Φ G` to `Φ (F ⊗ G)`, for one target, the excitations with the fusion of Kitaev–Kong, whose product is given by universal pairings rather than chosen; linear, with the unit laws; `D` is any linear monoidal category. -/
structure FusionEquivalence [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)]
    [IsLocallyFinite k M] (D : Type*) [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] where
  /-- The equivalence. -/
  equiv : D ≌ BoundaryExcitation k C M
  /-- The pairings that exhibit the image of `F ⊗ G` as the fusion of those of `F` and `G`. -/
  fusion (F G : D) :
    Fusion (equiv.functor.obj F) (equiv.functor.obj G) (equiv.functor.obj (F ⊗ G))
  /-- The image of the unit is the vacuum. -/
  unitIso : equiv.functor.obj (𝟙_ D) ≅ vacuum k C M
  map_add_smul {F G : D} (f g : F ⟶ G) (r : k) (a b : M) (x : (equiv.functor.obj F).obj a b) :
    (equiv.functor.map (r • f + g)).app a b x =
      r • (equiv.functor.map f).app a b x + (equiv.functor.map g).app a b x
  fusion_natural {F F' G G' : D} (f : F ⟶ F') (g : G ⟶ G') (a b c : M)
    (x : (equiv.functor.obj F).obj b c) (y : (equiv.functor.obj G).obj a b) :
    (equiv.functor.map (f ⊗ₘ g)).app a c ((fusion F G).pairing a b c x y) =
      (fusion F' G').pairing a b c ((equiv.functor.map f).app b c x)
        ((equiv.functor.map g).app a b y)
  fusion_assoc (F G H : D) (a b c d : M) (x : (equiv.functor.obj F).obj c d)
    (y : (equiv.functor.obj G).obj b c) (z : (equiv.functor.obj H).obj a b) :
    (equiv.functor.map (α_ F G H).hom).app a d
        ((fusion (F ⊗ G) H).pairing a b d ((fusion F G).pairing b c d x y) z) =
      (fusion F (G ⊗ H)).pairing a c d x ((fusion G H).pairing a b c y z)
  unit_fusion (G : D) (a b c : M) (x : (equiv.functor.obj (𝟙_ D)).obj b c)
    (y : (equiv.functor.obj G).obj a b) :
    (equiv.functor.map (λ_ G).hom).app a c ((fusion (𝟙_ D) G).pairing a b c x y) =
      (equiv.functor.obj G).mapRight a (unitIso.hom.app b c x) y
  fusion_unit (F : D) (a b c : M) (x : (equiv.functor.obj F).obj b c)
    (y : (equiv.functor.obj (𝟙_ D)).obj a b) :
    (equiv.functor.map (ρ_ F).hom).app a c ((fusion F (𝟙_ D)).pairing a b c x y) =
      (equiv.functor.obj F).mapLeft c (unitIso.hom.app a b y) x

end BoundaryExcitation

end TensorCat
