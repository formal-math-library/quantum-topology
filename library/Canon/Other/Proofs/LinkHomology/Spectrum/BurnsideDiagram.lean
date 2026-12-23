import Mathlib.CategoryTheory.EqToHom
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finite.Defs
import Mathlib.Tactic.Common

/-!
# Diagrams in the Burnside category on a small category

A diagram on a category `C` is a lax functor, strict on identities, to the bicategory of finite
sets, finite spans and bijections of spans, bundled as `BurnsideFunctor`. We also fix what it
means for the composable chains of non-identity morphisms of `C` to have bounded length.
-/

universe v u

namespace Canon

namespace LinkHomology

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A morphism is an identity: its endpoints are equal and it is the identity between them. -/
def IsIdentityMorphism {x y : C} (f : x ⟶ y) : Prop :=
  ∃ h : x = y, f = eqToHom h

variable (C) in
/-- A composite of two non-identity morphisms of `C` is never an identity. For such a category
homotopy coherent diagrams are given by their values on chains of non-identity morphisms. -/
def HasNoIdentityComposites : Prop :=
  ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
    ¬ IsIdentityMorphism f → ¬ IsIdentityMorphism g → ¬ IsIdentityMorphism (f ≫ g)

variable (C) in
/-- Every chain of composable non-identity morphisms of `C` has length at most `m`.

-/
def HasChainsOfLengthAtMost (m : ℕ) : Prop :=
  ∀ (l : ℕ) (x : Fin (l + 1) → C) (f : ∀ i : Fin l, x i.castSucc ⟶ x i.succ),
    (∀ i, ¬ IsIdentityMorphism (f i)) → l ≤ m

/-- An endomorphism other than the identity could be repeated without end, so a bound on chains
leaves only identities as endomorphisms. -/
theorem HasChainsOfLengthAtMost.isIdentityMorphism {m : ℕ} (hC : HasChainsOfLengthAtMost C m)
    {x : C} (f : x ⟶ x) : IsIdentityMorphism f := by
  by_contra h
  have := hC (m + 1) (fun _ => x) (fun _ => f) fun _ => h
  omega

/-- With bounded chains a composite of non-identity morphisms is no identity, as otherwise the
two factors could be alternated without end. -/
theorem HasChainsOfLengthAtMost.hasNoIdentityComposites {m : ℕ}
    (hC : HasChainsOfLengthAtMost C m) : HasNoIdentityComposites C := by
  rintro x y z f g hf hg ⟨rfl, -⟩
  let p : ℕ → C := fun i => if Even i then x else y
  have key : ∀ i : ℕ, ∃ e : p i ⟶ p (i + 1), ¬ IsIdentityMorphism e := by
    intro i
    by_cases hi : Even i
    · rw [show p i = x from if_pos hi, show p (i + 1) = y from
        if_neg (Nat.even_add_one.not.2 (by simpa using hi))]
      exact ⟨f, hf⟩
    · rw [show p i = y from if_neg hi, show p (i + 1) = x from if_pos (Nat.even_add_one.2 hi)]
      exact ⟨g, hg⟩
  choose e he using key
  have := hC (m + 1) (fun i => p i) (fun i => e i) fun i => he i
  omega

/-- A lax 2-functor from the category `C` to the Burnside 2-category that is strict on
identities: a finite set for each object, a finite span for each morphism, the identity span for
an identity, and for each composable pair a bijection of spans from the fibre product onto the
span of the composite, unital and associative.



-/
structure BurnsideFunctor (C : Type u) [Category.{v} C] where
  /-- The finite set at an object. -/
  obj : C → Type
  /-- The underlying finite set of the span of a morphism. -/
  hom : ∀ {x y : C}, (x ⟶ y) → Type
  finite_obj : ∀ x, Finite (obj x)
  finite_hom : ∀ {x y : C} (f : x ⟶ y), Finite (hom f)
  /-- The source leg of a span. -/
  src : ∀ {x y : C} {f : x ⟶ y}, hom f → obj x
  /-- The target leg of a span. -/
  tgt : ∀ {x y : C} {f : x ⟶ y}, hom f → obj y
  /-- The span of an identity is the identity span. -/
  idEquiv : ∀ x : C, obj x ≃ hom (𝟙 x)
  src_idEquiv : ∀ (x : C) (a : obj x), src (idEquiv x a) = a
  tgt_idEquiv : ∀ (x : C) (a : obj x), tgt (idEquiv x a) = a
  /-- The comparison bijection from a composite of spans to the span of the composite. -/
  comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}, f ≫ g = h →
    {p : hom g × hom f // src p.1 = tgt p.2} ≃ hom h
  src_comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g = h) (p),
    src (comp e p) = src p.1.2
  tgt_comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g = h) (p),
    tgt (comp e p) = tgt p.1.1
  comp_idEquiv_right : ∀ {x y : C} {f : x ⟶ y} (a : hom f),
    comp (Category.id_comp f) ⟨(a, idEquiv x (src a)), (tgt_idEquiv x (src a)).symm⟩ = a
  comp_idEquiv_left : ∀ {x y : C} {f : x ⟶ y} (a : hom f),
    comp (Category.comp_id f) ⟨(idEquiv y (tgt a), a), src_idEquiv y (tgt a)⟩ = a
  comp_assoc : ∀ {x y z w : C} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ w} {fg : x ⟶ z}
      {gh : y ⟶ w} {fgh : x ⟶ w} (e₁ : f ≫ g = fg) (e₂ : g ≫ h = gh) (e₃ : f ≫ gh = fgh)
      (e₄ : fg ≫ h = fgh) (a : hom f) (b : hom g) (c : hom h) (hab : src b = tgt a)
      (hbc : src c = tgt b),
    comp e₃ ⟨(comp e₂ ⟨(c, b), hbc⟩, a), (src_comp e₂ ⟨(c, b), hbc⟩).trans hab⟩ =
      comp e₄ ⟨(c, comp e₁ ⟨(b, a), hab⟩), hbc.trans (tgt_comp e₁ ⟨(b, a), hab⟩).symm⟩

instance BurnsideFunctor.instFiniteObj (F : BurnsideFunctor C) (x : C) : Finite (F.obj x) :=
  F.finite_obj x

instance BurnsideFunctor.instFiniteHom (F : BurnsideFunctor C) {x y : C} (f : x ⟶ y) :
    Finite (F.hom f) :=
  F.finite_hom f

end LinkHomology

end Canon
