/-
Modular functors extended by a category of boundary labels.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.TensorCat.Modular
import Canon.TensorCat.TensorWord
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Modular functors extended by a category

For a category `C` of boundary labels a modular functor gives a finite-dimensional complex vector
space to each extended surface with a labelling of its boundary circles by objects of `C`,
functorially in the morphisms of surfaces and in the labels, with isomorphisms for disjoint
unions, gluings and spheres with holes.

## Main definitions

* `TensorCat.HasRibbonData`: on spheres twists, braidings and fusions act by the twist, the
  braiding and the associativity data of `C`.
* `TensorCat.ExtendedModularFunctor C θ hθ hC`: the modular functors of a semisimple category
  `C` with finitely many simples and a ribbon structure `θ`.
* `TensorCat.ExtendedModularFunctor.HasModularData τ r`: twists, braidings, fusions and
  S-moves act by the twist, the braiding, the associativity data and the S-matrix of `C`.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismB.ParametrizedSurface

variable {C : Type u} [Category.{v} C]

/-- The labels on the circles of a disjoint union. -/
def Union.labels {S T U : ParametrizedSurface} (P : Union S T U) (l : S.index → C)
    (m : T.index → C) : U.index → C :=
  fun k => Sum.elim l m (P.indexEquiv k)

/-- Morphisms between labels of the two parts give one between labels of the disjoint union. -/
def Union.labelsMap {S T U : ParametrizedSurface} (P : Union S T U) {l l' : S.index → C}
    {m m' : T.index → C} (η : l ⟶ l') (ξ : m ⟶ m') : P.labels l m ⟶ P.labels l' m' :=
  fun k => Sum.rec (motive := fun s => Sum.elim l m s ⟶ Sum.elim l' m' s) η ξ (P.indexEquiv k)

open Classical in
/-- The label at a circle of a surface which is to be glued, as a functor of the labels of the
glued surface: `X` and `Y` at the two glued circles, the given labels elsewhere. -/
def Gluing.labelsAt {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (X Y : C)
    (j : S.index) : (T.index → C) ⥤ C :=
  if h : ∃ k, G.keep k = j then Pi.eval (fun _ => C) h.choose
  else if j = a then (Functor.const _).obj X else (Functor.const _).obj Y

/-- The labels of a surface to be glued: `X`, `Y` at the two glued circles, `l` elsewhere. -/
def Gluing.labels {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (X Y : C)
    (l : T.index → C) : S.index → C :=
  fun j => (G.labelsAt X Y j).obj l

/-- Morphisms of labels of the glued surface act on the labels of the surface to be glued. -/
def Gluing.labelsMap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (X Y : C)
    {l l' : T.index → C} (η : l ⟶ l') : G.labels X Y l ⟶ G.labels X Y l' :=
  fun j => (G.labelsAt X Y j).map η

/-- The homeomorphism `h` is the full turn of the collar `1/2 ≤ |z - 2k| ≤ 3/5` about the `k`-th
hole of a standard sphere. -/
def StandardSphere.IsTurnAt {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (k : ℕ)
    (h : S.surface.carrier ≃ₜ S.surface.carrier) : Prop :=
  ∀ z : ℂ, h (P.model z) =
    P.model (Surface.Planar.turn (2 * k) (2 * Real.pi) (1 / 2) (3 / 5) z : ℂ)

/-- The homeomorphism `h` is the half twist about the midpoint `2k + 1` of the holes `k` and
`k + 1`, from one standard sphere to another. -/
def StandardSphere.IsHalfTwistAt {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (Q : StandardSphere T n) (k : ℕ) (h : S.surface.carrier ≃ₜ T.surface.carrier) : Prop :=
  ∀ z : ℂ, h (P.model z) = Q.model (2 * k + 1 + Surface.Planar.halfTwist (z - (2 * k + 1)) : ℂ)

end BordismB.ParametrizedSurface

namespace TensorCat

open BordismB.ParametrizedSurface

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- **The moves of genus zero are given by the data of `C`**, for spaces, maps and isomorphisms of
disjoint unions, gluings and standard spheres as in a modular functor.

* Twist: the Dehn twist about the `k`-th hole of a standard sphere acts as the twist on the
  `k`-th letter.
* Braiding: the half twist of two neighbouring holes acts as the braiding of their letters.
* Fusion: when two standard spheres, glued at the last hole of the first and the first hole of the
  second, form a standard sphere with halves going to halves, the summand of `i` is included by
  composing with the evaluation of `i`, through the associators.

See more: standard textbooks
Convention: an anticlockwise Dehn twist or half twist, read from inside, goes to the twist and the braiding rather than to their inverses; the laws of spaces and maps are those of `ExtendedModularFunctor`. -/
structure HasRibbonData (θ : 𝟭 C ≅ 𝟭 C)
    (space : ∀ S : ParametrizedSurface, (S.index → C) ⥤ FGModuleCat.{0} ℂ)
    (map : ∀ {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C),
      (space S).obj (fun i => l (f.perm i)) ≃ₗ[ℂ] (space T).obj l)
    (unionIso : ∀ {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
      (m : T.index → C), (space X).obj (P.labels l m) ≃ₗ[ℂ] (space S).obj l ⊗[ℂ] (space T).obj m)
    (glueIso : ∀ {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
      (l : T.index → C),
      (space T).obj l ≃ₗ[ℂ] ⨁ i : SimpleClass C, (space S).obj (G.labels i.out (i.out)ᘁ l))
    (sphereIso : ∀ {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C),
      (space S).obj l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k)))) : Prop where
  /-- The twist move. -/
  twist {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (V : C)
    (B : List C) (f : Morphism S S) (h : S.surface.carrier ≃ₜ S.surface.carrier)
    (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsTurnAt A.length h)
    (l : S.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B)
    (ht : A ++ V :: B = List.ofFn fun k => l (P.order k))
    (x : (space S).obj fun i => l (f.perm i)) :
    sphereIso P l (map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht)
  /-- The braiding move. -/
  braiding {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsHalfTwistAt Q A.length h)
    (l : T.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: W :: B)
    (ht : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (x : (space S).obj fun i => l (f.perm i)) :
    sphereIso Q l (map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      braidAt A V W B ≫ eqToHom (congrArg tensorWord ht)
  /-- The fusion move. -/
  fusion {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i : SimpleClass C) (A B : List C)
    (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : A ++ [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [(i.out)ᘁ])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    open Classical in
    sphereIso Q l ((glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (space X).obj (G.labels i.out (i.out)ᘁ l)) i
          ((space X).map (eqToHom hl) ((unionIso U lS lS').symm
            ((sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
              (sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS'))))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A i.out B ≫ eqToHom (congrArg tensorWord hT)

variable (C)

/-- A **modular functor extended by `C`**, for a semisimple `ℂ`-linear category `C` with finitely
many simples and a ribbon structure `θ`.  For a fusion category `C` these are the modular functors
of Bakalov and Kirillov with labels in `C` which induce the ribbon structure `θ`, by
`ExtendedModularFunctor.exists_equivalence_ribbonFunctor`.

* (a) Surfaces with labelled circles give finite-dimensional spaces, functorial in the labels
  (`space`), linear in each (`space_update_add`, `space_update_smul`) and functorial along
  morphisms (`map`), a unit of weight acting by one nonzero scalar (`anomaly`).
* (b) The empty surface gives `ℂ` and disjoint union the tensor product, compatibly with
  morphisms, associativity, symmetry and unit.
* (c) A gluing gives an isomorphism onto the sum over simples `i` of the spaces with `i` and its
  dual on the glued circles, natural in labels and compatible with morphisms, interchange of the
  circles, iterated gluings and disjoint unions.
* (d) The sphere with `n` holes labelled `V₁, …, Vₙ` gives `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`, naturally.
  There twists, half twists and gluings act by the twist, the braiding and the composition of `C`.

The S-move is not an axiom but `ExtendedModularFunctor.HasModularData.sMove`.

See more: standard textbooks
Convention: (a)–(d) alone are axioms (fusion, twist, braiding by C: also in `HasModularData`, the S-move only there); `hC`, `hθ`: `C` semisimple, finitely many simples (abelian, simple `𝟙` not asked), `θ` ribbon; `i` a chosen simple, `iᘁ` its dual; words bracket right; integer-`0` maps act as `1` on `τ(∅)`. -/
structure ExtendedModularFunctor (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ)
    (hC : IsSemisimple C ∧ Finite (SimpleClass C)) where
  /-- The space of a surface as a functor of the labels. -/
  space (S : ParametrizedSurface) : (S.index → C) ⥤ FGModuleCat.{0} ℂ
  /-- The action of a morphism of surfaces. -/
  map {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C) :
    (space S).obj (fun i => l (f.perm i)) ≃ₗ[ℂ] (space T).obj l
  /-- Morphisms of surfaces act naturally in the labels. -/
  map_natural {S T : ParametrizedSurface} (f : Morphism S T) {l l' : T.index → C} (η : l ⟶ l')
    (x : (space S).obj fun i => l (f.perm i)) :
    map f l' ((space S).map (fun i => η (f.perm i)) x) = (space T).map η (map f l x)
  /-- The identity acts as the identity. -/
  map_id (S : ParametrizedSurface) (l : S.index → C) (x : (space S).obj l) :
    map (Morphism.id S) l x = x
  /-- Composites act as composites. -/
  map_comp {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T) (l : U.index → C)
    (x : (space S).obj fun i => l (g.perm (f.perm i))) :
    map (g.comp f) l x = map g l (map f (fun j => l (g.perm j)) x)
  /-- The space is additive in the label of each circle, the others fixed. -/
  space_update_add (S : ParametrizedSurface) {l l' : S.index → C} (η : l ⟶ l') (j : S.index)
    (f g : l j ⟶ l' j) (x : (space S).obj l) :
    open Classical in
    (space S).map (Function.update η j (f + g) : l ⟶ l') x =
      (space S).map (Function.update η j f : l ⟶ l') x +
        (space S).map (Function.update η j g : l ⟶ l') x
  /-- It is homogeneous in the label of each circle. -/
  space_update_smul (S : ParametrizedSurface) {l l' : S.index → C} (η : l ⟶ l') (j : S.index)
    (z : ℂ) (f : l j ⟶ l' j) (x : (space S).obj l) :
    open Classical in
    (space S).map (Function.update η j (z • f) : l ⟶ l') x =
      z • (space S).map (Function.update η j f : l ⟶ l') x
  /-- The scalar of a unit of weight: the anomaly given by the central charge. -/
  anomaly : ℂˣ
  /-- Raising the weight of a morphism by one multiplies its action by this scalar. -/
  map_addWeight {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C)
    (x : (space S).obj fun i => l (f.perm i)) :
    map { f with weight := f.weight + 1 } l x = (anomaly : ℂ) • map f l x
  /-- The empty surface gives the ground field. -/
  emptyIso (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C) :
    (space E).obj l ≃ₗ[ℂ] ℂ
  /-- Morphisms of integer zero and morphisms of labels respect this. -/
  emptyIso_map {E F : ParametrizedSurface} [IsEmpty E.surface.carrier] [IsEmpty F.surface.carrier]
    (f : Morphism E F) (hf : f.weight = 0) {l l' : F.index → C} (η : l ⟶ l')
    (x : (space E).obj fun i => l (f.perm i)) :
    emptyIso F l' ((space F).map η (map f l x)) = emptyIso E _ x
  /-- A disjoint union gives the tensor product. -/
  unionIso {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C) (m : T.index → C) :
    (space X).obj (P.labels l m) ≃ₗ[ℂ] (space S).obj l ⊗[ℂ] (space T).obj m
  /-- It does so naturally in the labels. -/
  unionIso_natural {S T X : ParametrizedSurface} (P : Union S T X) {l l' : S.index → C}
    {m m' : T.index → C} (η : l ⟶ l') (ξ : m ⟶ m') (x : (space X).obj (P.labels l m)) :
    unionIso P l' m' ((space X).map (P.labelsMap η ξ) x) =
      TensorProduct.map ((space S).map η).hom.hom ((space T).map ξ).hom.hom (unionIso P l m x)
  /-- A disjoint union of morphisms acts as the tensor product. -/
  unionIso_map {S T X S' T' X' : ParametrizedSurface} (P : Union S T X) (P' : Union S' T' X')
    (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (hk : X.surface.carrier ≃ₜ X'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg) (_ : k.IsRepresentedBy hk)
    (_ : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (_ : ∀ i, P'.indexEquiv (k.perm i) = Sum.map f.perm g.perm (P.indexEquiv i))
    (_ : k.weight = f.weight + g.weight) (l : S'.index → C) (m : T'.index → C)
    (hl : P.labels (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => P'.labels l m (k.perm i))
    (x : (space X).obj (P.labels (fun i => l (f.perm i)) fun i => m (g.perm i))) :
    unionIso P' l m (map k _ ((space X).map (eqToHom hl) x)) =
      TensorProduct.map (map f l).toLinearMap (map g m).toLinearMap (unionIso P _ _ x)
  /-- The isomorphisms of disjoint unions are associative. -/
  unionIso_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X) (PXD : Union X D Z)
    (PY : Union B D Y) (PAY : Union A Y Z)
    (_ : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (_ : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → C) (m : B.index → C) (n : D.index → C)
    (hl : PXD.labels (PX.labels l m) n = PAY.labels l (PY.labels m n))
    (x : (space Z).obj (PXD.labels (PX.labels l m) n)) :
    TensorProduct.assoc ℂ ((space A).obj l) ((space B).obj m) ((space D).obj n)
        (TensorProduct.map (unionIso PX l m).toLinearMap LinearMap.id (unionIso PXD _ n x)) =
      TensorProduct.map LinearMap.id (unionIso PY m n).toLinearMap
        (unionIso PAY l _ ((space Z).map (eqToHom hl) x))
  /-- The isomorphisms of disjoint unions are symmetric. -/
  unionIso_comm {S T X : ParametrizedSurface} (P : Union S T X) (P' : Union T S X)
    (_ : ∀ x, P'.homeo x = (P.homeo x).swap) (_ : ∀ i, P'.indexEquiv i = (P.indexEquiv i).swap)
    (l : S.index → C) (m : T.index → C) (hl : P.labels l m = P'.labels m l)
    (x : (space X).obj (P.labels l m)) :
    unionIso P' m l ((space X).map (eqToHom hl) x) =
      TensorProduct.comm ℂ ((space S).obj l) ((space T).obj m) (unionIso P l m x)
  /-- The empty surface is the unit. -/
  unionIso_empty {S E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (_ : ∀ x, P.homeo x = Sum.inl x) (_ : ∀ i, P.indexEquiv i = Sum.inl i)
    (l : S.index → C) (m : E.index → C) (hl : l = P.labels l m) (x : (space S).obj l) :
    unionIso P l m ((space S).map (eqToHom hl) x) = x ⊗ₜ[ℂ] (emptyIso E m).symm 1
  /-- A gluing gives the sum over the simple objects. -/
  glueIso {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C) :
    (space T).obj l ≃ₗ[ℂ] ⨁ i : SimpleClass C, (space S).obj (G.labels i.out (i.out)ᘁ l)
  /-- It does so naturally in the labels. -/
  glueIso_natural {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    {l l' : T.index → C} (η : l ⟶ l') (x : (space T).obj l) (i : SimpleClass C) :
    glueIso G l' ((space T).map η x) i =
      (space S).map (G.labelsMap i.out (i.out)ᘁ η) (glueIso G l x i)
  /-- A morphism glued from another one acts summand by summand. -/
  glueIso_map {S T S' T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
    (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg)
    (_ : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (_ : f.perm a = a') (_ : f.perm b = b') (_ : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (_ : g.weight = f.weight) (l : T'.index → C) (i : SimpleClass C)
    (hl : G.labels i.out (i.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels i.out (i.out)ᘁ l (f.perm j))
    (x : (space T).obj fun j => l (g.perm j)) :
    glueIso G' l (map g l x) i = map f _ ((space S).map (eqToHom hl) (glueIso G _ x i))
  /-- The order of the glued circles does not matter. -/
  glueIso_swap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (G' : Gluing S b a T) (_ : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (_ : G'.keep = G.keep)
    (l : T.index → C) (i j : SimpleClass C) (s : (i.out)ᘁ ≅ j.out) (t : i.out ≅ (j.out)ᘁ)
    (_ : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ)
    (η : G.labels i.out (i.out)ᘁ l ⟶ G'.labels j.out (j.out)ᘁ l)
    (ha : G.labels i.out (i.out)ᘁ l a = i.out) (ha' : (j.out)ᘁ = G'.labels j.out (j.out)ᘁ l a)
    (hb : G.labels i.out (i.out)ᘁ l b = (i.out)ᘁ) (hb' : j.out = G'.labels j.out (j.out)ᘁ l b)
    (hk : ∀ k, G.labels i.out (i.out)ᘁ l (G.keep k) = G'.labels j.out (j.out)ᘁ l (G.keep k))
    (_ : η a = eqToHom ha ≫ t.hom ≫ eqToHom ha') (_ : η b = eqToHom hb ≫ s.hom ≫ eqToHom hb')
    (_ : ∀ k, η (G.keep k) = eqToHom (hk k)) (x : (space T).obj l) :
    glueIso G' l x j = (space S).map η (glueIso G l x i)
  /-- Two gluings at disjoint pairs of circles may be made in either order. -/
  glueIso_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (_ : G₁.keep c₁ = c) (_ : G₁.keep d₁ = d) (_ : G₂.keep a₂ = a)
    (_ : G₂.keep b₂ = b) (_ : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (_ : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (x : (space T).obj l) :
    (space S).map (eqToHom hl) (glueIso G₁ _ (glueIso G₁₂ l x j) i) =
      glueIso G₂ _ (glueIso G₂₁ l x i) j
  /-- Gluing commutes with disjoint union. -/
  glueIso_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (_ : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (_ : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (hl : G'.labels i.out (i.out)ᘁ (P'.labels l m) = P.labels (G.labels i.out (i.out)ᘁ l) m)
    (x : (space X').obj (P'.labels l m)) :
    unionIso P _ m ((space X).map (eqToHom hl) (glueIso G' _ x i)) =
      TensorProduct.map
        (DirectSum.component ℂ (SimpleClass C)
            (fun i => (space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (glueIso G l).toLinearMap)
        LinearMap.id (unionIso P' l m x)
  /-- The standard sphere with `n` holes gives `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`. -/
  sphereIso {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C) :
    (space S).obj l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k)))
  /-- It does so naturally in the labels. -/
  sphereIso_natural {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    {l l' : S.index → C} (η : l ⟶ l') (x : (space S).obj l) :
    sphereIso P l' ((space S).map η x) = sphereIso P l x ≫ tensorWordMap fun k => η (P.order k)
  /-- The identifications do not depend on the model of the standard sphere. -/
  sphereIso_map {S S' : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (P' : StandardSphere S' n) (f : Morphism S S')
    (h : S.surface.carrier ≃ₜ S'.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : ∀ z, h (P.model z) = P'.model z) (_ : ∀ k, f.perm (P.order k) = P'.order k)
    (l : S'.index → C)
    (hl : (List.ofFn fun k => l (f.perm (P.order k))) = List.ofFn fun k => l (P'.order k))
    (x : (space S).obj fun i => l (f.perm i)) :
    sphereIso P' l (map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hl)
  /-- On standard spheres the twist, braiding and fusion moves are given by the data of `C`. -/
  ribbonData : HasRibbonData θ space map unionIso glueIso sphereIso

variable {C} {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}

/-- The modular functor is **given on the moves by the data of `C`**, with `r` a square root of
the dimension.

* Twist: the Dehn twist about the `k`-th hole of a standard sphere acts as the twist on the
  `k`-th letter.
* Braiding: the half twist of two neighbouring holes acts as the braiding of their letters.
* Fusion: when two standard spheres, glued at the last hole of the first and the first hole of the
  second, form a standard sphere with halves going to halves, the summand of `i` is included by
  composing with the evaluation of `i`, through the associators.
* S-move: on a one-holed torus glued from the standard sphere with three holes, with `a` the seam
  and `b` the longitude, the morphism `t_a t_b t_a` of integer `0` has from the summand of `i` to
  that of `j` the entry `dim j / r` times the strand `i` linked once around `j`; with no label on
  the hole this is the entry `s_{ij} / r` of the S-matrix.

See more: standard textbooks
Convention: an anticlockwise Dehn twist or half twist, read from inside, goes to the twist and the braiding rather than to their inverses; `r` is an argument, nonzero by `ne_zero`; by `sq_eq` it is one of the two square roots of the dimension, whichever the S-move of `τ` has. -/
structure ExtendedModularFunctor.HasModularData (τ : ExtendedModularFunctor C θ hθ hC) (r : ℂ) :
    Prop where
  /-- The square root of the dimension is not zero. -/
  ne_zero : r ≠ 0
  /-- Its square is the dimension, the sum of the squares of the dimensions of the simples. -/
  sq_eq : r ^ 2 = ∑ᶠ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2
  /-- The twist move. -/
  twist {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (V : C)
    (B : List C) (f : Morphism S S) (h : S.surface.carrier ≃ₜ S.surface.carrier)
    (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsTurnAt A.length h)
    (l : S.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B)
    (ht : A ++ V :: B = List.ofFn fun k => l (P.order k))
    (x : (τ.space S).obj fun i => l (f.perm i)) :
    τ.sphereIso P l (τ.map f l x) = τ.sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht)
  /-- The braiding move. -/
  braiding {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsHalfTwistAt Q A.length h)
    (l : T.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: W :: B)
    (ht : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (x : (τ.space S).obj fun i => l (f.perm i)) :
    τ.sphereIso Q l (τ.map f l x) = τ.sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      braidAt A V W B ≫ eqToHom (congrArg tensorWord ht)
  /-- The fusion move. -/
  fusion {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i : SimpleClass C) (A B : List C)
    (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : A ++ [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [(i.out)ᘁ])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    open Classical in
    τ.sphereIso Q l ((τ.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ.space X).obj (G.labels i.out (i.out)ᘁ l)) i
          ((τ.space X).map (eqToHom hl) ((τ.unionIso U lS lS').symm
            ((τ.sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
              (τ.sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS'))))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A i.out B ≫ eqToHom (congrArg tensorWord hT)
  /-- The S-move. -/
  sMove {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (_ : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (_ : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (_ : f.IsRepresentedBy ((ta.trans tb).trans ta)) (_ : f.weight = 0)
    (l : T.index → C) (V : C) (i j : SimpleClass C)
    (hs : [V, i.out, (i.out)ᘁ] = List.ofFn fun k =>
      G.labels i.out (i.out)ᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [V, j.out, (j.out)ᘁ] = List.ofFn fun k => G.labels j.out (j.out)ᘁ l (P.order k))
    (u : 𝟙_ C ⟶ tensorWord [V, i.out, (i.out)ᘁ]) :
    open Classical in
    τ.sphereIso P _ (τ.glueIso G l (τ.map f l ((τ.glueIso G _).symm
        (DirectSum.lof ℂ _
          (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ fun c => l (f.perm c))) i
          ((τ.sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))))) j) =
      (ribbonScalarDim ℂ θ j.out / r) •
        (u ≫ loopWord θ V i.out j.out ≫ eqToHom (congrArg tensorWord ht))

end TensorCat
