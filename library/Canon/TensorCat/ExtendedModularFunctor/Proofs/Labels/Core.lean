/-
Modular functors on surfaces whose circles have simple labels.
-/
import Canon.TensorCat.ExtendedModularFunctor
import Canon.TensorCat.GaussSum

/-!
# Modular functors on simple labels

A modular functor extended by a semisimple category is determined by its values on simple labels.
This file records what is needed there: spaces for labellings of the circles by classes of simple
objects, the action of morphisms, disjoint unions, a gluing map for each morphism
`Y ⊗ X ⟶ 𝟙` of the two simple objects at the glued circles, spheres and the four moves.

## Main definitions

* `BordismPresentation.ModularFunctor.LabelCore θ r`: a modular functor on simple labels with
  the moves given by the category.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The labels of the circles of a disjoint union from those of the two parts, without a category
of labels. -/
def unionLab {β : Type*} {S T X : ParametrizedSurface} (P : Union S T X) (a : S.index → β)
    (b : T.index → β) : X.index → β :=
  Sum.elim a b ∘ P.indexEquiv

open Classical in
/-- The labels of a surface to be glued from those of the glued surface and `x`, `y` at the two
glued circles, without a category of labels. -/
def glueLab {β : Type*} {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (x y : β) (lab : T.index → β) (j : S.index) : β :=
  if h : ∃ k, G.keep k = j then lab h.choose else if j = a then x else y

/-- The identification of two members of a family of spaces with equal indices. -/
def congrLab {α : Type*} (M : α → FGModuleCat.{0} ℂ) {a a' : α} (h : a = a') : M a ≃ₗ[ℂ] M a' :=
  h ▸ LinearEquiv.refl ℂ (M a)

/-- It is the identity for an index and itself. -/
@[simp]
theorem congrLab_refl {α : Type*} (M : α → FGModuleCat.{0} ℂ) (a : α) :
    congrLab M (rfl : a = a) = LinearEquiv.refl ℂ (M a) :=
  rfl

/-- Identifications compose. -/
theorem congrLab_trans {α : Type*} (M : α → FGModuleCat.{0} ℂ) {a b c : α} (h : a = b) (h' : b = c)
    (x : M a) : congrLab M h' (congrLab M h x) = congrLab M (h.trans h') x := by
  subst h h'
  rfl

variable {C : Type u} [Category.{v} C]

section Monoidal

variable [MonoidalCategory C]

/-- The contraction `(A Y) ⊗ (X B) ⟶ A B` by a morphism `Y ⊗ X ⟶ 𝟙`. -/
def contractPair (A : List C) {X Y : C} (c : Y ⊗ X ⟶ 𝟙_ C) (B : List C) :
    tensorWord (A ++ [Y]) ⊗ tensorWord (X :: B) ⟶ tensorWord (A ++ B) :=
  match A with
  | [] => (ρ_ Y).hom ▷ (X ⊗ tensorWord B) ≫ (α_ Y X (tensorWord B)).inv ≫
      c ▷ tensorWord B ≫ (λ_ (tensorWord B)).hom
  | U :: A => (α_ U (tensorWord (A ++ [Y])) (tensorWord (X :: B))).hom ≫
      U ◁ contractPair A c B

/-- Contraction by the evaluation is the contraction of a dual pair. -/
theorem contractPair_eval [RightRigidCategory C] (A : List C) (X : C) (B : List C) :
    contractPair A (ε_ X Xᘁ) B = contractWord A X B := by
  induction A with
  | nil => rfl
  | cons U A ih =>
    show _ ≫ U ◁ _ = _ ≫ U ◁ _
    rw [ih]

end Monoidal

variable [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- A modular functor on surfaces with simple labels in `C`: spaces, the action of morphisms with
the anomaly `r / τ⁻` of the weight, disjoint unions, a linear family of gluing maps indexed by
the morphisms `Y ⊗ X ⟶ 𝟙` of the labels `X`, `Y` of the glued circles, spheres, and the twist,
braiding, fusion and S-moves given by `C`, `θ` and the square root `r`. -/
structure LabelCore (θ : 𝟭 C ≅ 𝟭 C) (r : ℂ) where
  /-- The space of a surface with simple labels. -/
  space (S : ParametrizedSurface) : (S.index → SimpleClass C) → FGModuleCat.{0} ℂ
  /-- The action of a morphism of surfaces. -/
  map {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → SimpleClass C) :
    space S (fun i => l (f.perm i)) ≃ₗ[ℂ] space T l
  /-- The identity acts as the identity. -/
  map_id (S : ParametrizedSurface) (l : S.index → SimpleClass C) (x : space S l) :
    map (Morphism.id S) l x = x
  /-- Composites act as composites. -/
  map_comp {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T)
    (l : U.index → SimpleClass C) (x : space S fun i => l (g.perm (f.perm i))) :
    map (g.comp f) l x = map g l (map f (fun j => l (g.perm j)) x)
  /-- Raising the weight by one multiplies by `r / τ⁻`, the anomaly. -/
  map_addWeight {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → SimpleClass C)
    (x : space S fun i => l (f.perm i)) :
    map { f with weight := f.weight + 1 } l x = (r / gaussSum ℂ θ (-1)) • map f l x
  /-- The empty surface gives the scalars. -/
  emptyIso (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    (l : E.index → SimpleClass C) : space E l ≃ₗ[ℂ] ℂ
  /-- Morphisms of integer zero respect this. -/
  emptyIso_map {E F : ParametrizedSurface} [IsEmpty E.surface.carrier] [IsEmpty F.surface.carrier]
    (f : Morphism E F) (_ : f.weight = 0) (l : F.index → SimpleClass C)
    (x : space E fun i => l (f.perm i)) :
    emptyIso F l (map f l x) = emptyIso E _ x
  /-- A disjoint union gives the tensor product. -/
  unionIso {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → SimpleClass C)
    (m : T.index → SimpleClass C) : space X (unionLab P l m) ≃ₗ[ℂ] space S l ⊗[ℂ] space T m
  /-- A disjoint union of morphisms acts as the tensor product. -/
  unionIso_map {S T X S' T' X' : ParametrizedSurface} (P : Union S T X) (P' : Union S' T' X')
    (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (hk : X.surface.carrier ≃ₜ X'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg) (_ : k.IsRepresentedBy hk)
    (_ : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (_ : ∀ i, P'.indexEquiv (k.perm i) = Sum.map f.perm g.perm (P.indexEquiv i))
    (_ : k.weight = f.weight + g.weight) (l : S'.index → SimpleClass C)
    (m : T'.index → SimpleClass C)
    (hl : unionLab P (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => unionLab P' l m (k.perm i))
    (x : space X (unionLab P (fun i => l (f.perm i)) fun i => m (g.perm i))) :
    unionIso P' l m (map k _ (congrLab (space X) hl x)) =
      TensorProduct.map (map f l).toLinearMap (map g m).toLinearMap (unionIso P _ _ x)
  /-- The isomorphisms of disjoint unions are associative. -/
  unionIso_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X) (PXD : Union X D Z)
    (PY : Union B D Y) (PAY : Union A Y Z)
    (_ : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (_ : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → SimpleClass C) (m : B.index → SimpleClass C) (n : D.index → SimpleClass C)
    (hl : unionLab PXD (unionLab PX l m) n = unionLab PAY l (unionLab PY m n))
    (x : space Z (unionLab PXD (unionLab PX l m) n)) :
    TensorProduct.assoc ℂ (space A l) (space B m) (space D n)
        (TensorProduct.map (unionIso PX l m).toLinearMap LinearMap.id (unionIso PXD _ n x)) =
      TensorProduct.map LinearMap.id (unionIso PY m n).toLinearMap
        (unionIso PAY l _ (congrLab (space Z) hl x))
  /-- The isomorphisms of disjoint unions are symmetric. -/
  unionIso_comm {S T X : ParametrizedSurface} (P : Union S T X) (P' : Union T S X)
    (_ : ∀ x, P'.homeo x = (P.homeo x).swap) (_ : ∀ i, P'.indexEquiv i = (P.indexEquiv i).swap)
    (l : S.index → SimpleClass C) (m : T.index → SimpleClass C)
    (hl : unionLab P l m = unionLab P' m l) (x : space X (unionLab P l m)) :
    unionIso P' m l (congrLab (space X) hl x) =
      TensorProduct.comm ℂ (space S l) (space T m) (unionIso P l m x)
  /-- The empty surface is the unit. -/
  unionIso_empty {S E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (_ : ∀ x, P.homeo x = Sum.inl x) (_ : ∀ i, P.indexEquiv i = Sum.inl i)
    (l : S.index → SimpleClass C) (m : E.index → SimpleClass C) (hl : l = unionLab P l m)
    (x : space S l) :
    unionIso P l m (congrLab (space S) hl x) = x ⊗ₜ[ℂ] (emptyIso E m).symm 1
  /-- The gluing map of a morphism of the labels of the two glued circles. -/
  glue {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → SimpleClass C) (p q : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C) :
    space S (glueLab G p q l) →ₗ[ℂ] space T l
  /-- It is linear in that morphism. -/
  glue_smul {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → SimpleClass C) (p q : SimpleClass C) (z : ℂ) (c : q.out ⊗ p.out ⟶ 𝟙_ C) :
    glue G l p q (z • c) = z • glue G l p q c
  /-- The non-zero pairings of the simple objects give together an isomorphism. -/
  glue_bijective {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → SimpleClass C) (σ : SimpleClass C → SimpleClass C)
    (c : ∀ p, (σ p).out ⊗ p.out ⟶ 𝟙_ C) (_ : ∀ p, c p ≠ 0) :
    open Classical in
    Function.Bijective
      (DirectSum.toModule ℂ (SimpleClass C) (space T l) fun p => glue G l p (σ p) (c p))
  /-- A morphism glued from another one commutes with gluing. -/
  glue_map {S T S' T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
    (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg)
    (_ : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (_ : f.perm a = a') (_ : f.perm b = b') (_ : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (_ : g.weight = f.weight) (l : T'.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : glueLab G p q (fun j => l (g.perm j)) = fun j => glueLab G' p q l (f.perm j))
    (x : space S (glueLab G p q fun j => l (g.perm j))) :
    map g l (glue G _ p q c x) = glue G' l p q c (map f _ (congrLab (space S) hl x))
  /-- With the circles in the other order the morphism is turned round by the braiding and the
  twist. -/
  glue_swap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (G' : Gluing S b a T) (_ : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (_ : G'.keep = G.keep)
    (l : T.index → SimpleClass C) (p q : SimpleClass C) (c : p.out ⊗ q.out ⟶ 𝟙_ C)
    (hl : glueLab G p q l = glueLab G' q p l) (x : space S (glueLab G p q l)) :
    glue G' l q p c (congrLab (space S) hl x) =
      glue G l p q (θ.hom.app q.out ▷ p.out ≫ (β_ q.out p.out).hom ≫ c) x
  /-- Two gluings at disjoint pairs of circles may be made in either order. -/
  glue_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (_ : G₁.keep c₁ = c) (_ : G₁.keep d₁ = d) (_ : G₂.keep a₂ = a)
    (_ : G₂.keep b₂ = b) (_ : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (_ : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → SimpleClass C) (p q p' q' : SimpleClass C) (e : q.out ⊗ p.out ⟶ 𝟙_ C)
    (e' : q'.out ⊗ p'.out ⟶ 𝟙_ C)
    (hl : glueLab G₁ p q (glueLab G₁₂ p' q' l) = glueLab G₂ p' q' (glueLab G₂₁ p q l))
    (x : space S (glueLab G₁ p q (glueLab G₁₂ p' q' l))) :
    glue G₁₂ l p' q' e' (glue G₁ _ p q e x) =
      glue G₂₁ l p q e (glue G₂ _ p' q' e' (congrLab (space S) hl x))
  /-- Gluing commutes with disjoint union. -/
  glue_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (_ : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (_ : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → SimpleClass C) (m : T.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : glueLab G' p q (unionLab P' l m) = unionLab P (glueLab G p q l) m)
    (x : space X (glueLab G' p q (unionLab P' l m))) :
    unionIso P' l m (glue G' _ p q c x) =
      TensorProduct.map (glue G l p q c) LinearMap.id (unionIso P _ m (congrLab (space X) hl x))
  /-- The standard sphere gives the morphisms from the unit to the product of the labels. -/
  sphereIso {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (l : S.index → SimpleClass C) :
    space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out))
  /-- These do not depend on the model of the sphere. -/
  sphereIso_map {S S' : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (P' : StandardSphere S' n) (f : Morphism S S')
    (h : S.surface.carrier ≃ₜ S'.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : ∀ z, h (P.model z) = P'.model z) (_ : ∀ k, f.perm (P.order k) = P'.order k)
    (l : S'.index → SimpleClass C)
    (hl : (List.ofFn fun k => (l (f.perm (P.order k))).out) =
      List.ofFn fun k => (l (P'.order k)).out)
    (x : space S fun i => l (f.perm i)) :
    sphereIso P' l (map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hl)
  /-- The twist move. -/
  twist {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (V : C)
    (B : List C) (f : Morphism S S) (h : S.surface.carrier ≃ₜ S.surface.carrier)
    (_ : f.IsRepresentedBy h) (_ : f.weight = 0) (_ : P.IsTurnAt A.length h)
    (l : S.index → SimpleClass C)
    (hs : (List.ofFn fun k => (l (f.perm (P.order k))).out) = A ++ V :: B)
    (ht : A ++ V :: B = List.ofFn fun k => (l (P.order k)).out)
    (x : space S fun i => l (f.perm i)) :
    sphereIso P l (map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht)
  /-- The braiding move. -/
  braiding {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsHalfTwistAt Q A.length h) (l : T.index → SimpleClass C)
    (hs : (List.ofFn fun k => (l (f.perm (P.order k))).out) = A ++ V :: W :: B)
    (ht : A ++ W :: V :: B = List.ofFn fun k => (l (Q.order k)).out)
    (x : space S fun i => l (f.perm i)) :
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
    (l : T.index → SimpleClass C) (lS : S.index → SimpleClass C) (lS' : S'.index → SimpleClass C)
    (p q : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C) (A B : List C)
    (hl : unionLab U lS lS' = glueLab G p q l)
    (hS : A ++ [q.out] = List.ofFn fun k => (lS (P.order k)).out)
    (hS' : p.out :: B = List.ofFn fun k => (lS' (P'.order k)).out)
    (hT : A ++ B = List.ofFn fun k => (l (Q.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord (A ++ [q.out])) (v : 𝟙_ C ⟶ tensorWord (p.out :: B)) :
    sphereIso Q l (glue G l p q c (congrLab (space X) hl ((unionIso U lS lS').symm
        ((sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
          (sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair A c B ≫ eqToHom (congrArg tensorWord hT)
  /-- The S-move, with `d` an identification of the duals with simple objects of the classes
  `σ`. -/
  sMove {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (_ : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (_ : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (_ : f.IsRepresentedBy ((ta.trans tb).trans ta)) (_ : f.weight = 0)
    (σ : SimpleClass C → SimpleClass C) (d : ∀ p : SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    [Fintype (SimpleClass C)] (l : T.index → SimpleClass C) (V p : SimpleClass C)
    (hs : [V.out, p.out, (σ p).out] = List.ofFn fun k =>
      (glueLab G p (σ p) (fun c => l (f.perm c)) (P.order k)).out)
    (ht : ∀ q, [V.out, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord [V.out, p.out, (σ p).out]) :
    map f l (glue G _ p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : SimpleClass C, glue G l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ)
        ((sphereIso P _).symm ((ribbonScalarDim ℂ θ q.out / r) •
          (u ≫ V.out ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫ loopWord θ V.out p.out q.out ≫
            V.out ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q)))))

end BordismPresentation.ModularFunctor

end
