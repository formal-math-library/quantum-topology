/-
Tests of the tricategory of a 3-fold Segal space.
-/
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.SuspensionDiscrete
import Canon.Lemmas.StatementNotions.HomotopyBicategory.NerveSimplices
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic
import Canon.Lemmas.StatementNotions.Trifunctor.SegalSpace
import Canon.StatementNotions.HomotopyBicategoryMap.Sanity
import Canon.StatementNotions.HomotopyTricategory

/-!
# Tests of the tricategory of a 3-fold Segal space

Between two objects there is the homotopy 2-category of their mapping object. The strings of arrows
satisfy the Segal condition: they are the families of arrows, up to equivalence. So the diagram is a
tricategory: it is equivalent to one in algebraic form. In the nerve of a category the strings are
the chains of morphisms, restricted to composites and extended by identities. In the suspension of a
2-fold Segal space the arrows from `0` to `1` are the objects of that space, with its 1- and
2-morphisms.
-/

namespace StatementNotions.HomotopyTricategoryTests

universe u v w

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie

section Segal

/-- Pseudofunctors from a bicategory to several others are together an equivalence with their
product: they are so on the categories of 1-morphisms, and every family of objects is equivalent to
the images of an object. -/
def IsProduct {ι : Type} {A : Bicat.{u, u, u}} {B : ι → Bicat.{u, u, u}} (F : ∀ i, A ⟶ B i) :
    Prop :=
  (∀ a b : A, (Functor.pi' fun i => (F i).mapFunctor a b).IsEquivalence) ∧
    ∀ b : ∀ i, B i, ∃ a, ∀ i, Bicategory.Equivalent _ ((F i).obj a) (b i)

theorem isProduct_of {ι : Type} {A : Type u} [Bicategory.{u, u} A] {B : ι → Type u}
    [∀ i, Bicategory.{u, u} (B i)] (F : ∀ i, A ⥤ᵖ B i)
    (h : ∀ a b, (Functor.pi' fun i => (F i).mapFunctor a b).IsEquivalence)
    (h' : ∀ b : ∀ i, B i, ∃ a, ∀ i, Bicategory.Equivalent _ ((F i).obj a) (b i)) :
    IsProduct (A := .of A) (B := fun i => .of (B i)) F :=
  ⟨h, h'⟩

/-- Maps of 2-fold Segal spaces that are together a weak equivalence with the product are so on
homotopy 2-categories. -/
theorem isProduct_homotopyBicategories {J : Type w} [Category.{v} J]
    {T : J ⥤ NUpleSimplicialSpace.{u} 2} {hT : ∀ j, IsNFoldSegal (T.obj j)} {j : J} {ι : Type}
    [Finite ι] {k : ι → J} (f : ∀ i, j ⟶ k i)
    (h : ∀ K, IsWeakEquivalence (Limits.Pi.lift fun i => (T.map (f i)).app K)) :
    IsProduct fun i => (homotopyBicategories (n := 0) T hT).map (f i) :=
  isProduct_of _ (isEquivalence_pi'_mapFunctor (n := 0) _ h) (exists_equivalent_obj _ h)

variable {V : NUpleSimplicialSpace.{u} 3} (hV : IsNFoldSegal V)

/-- Between two objects there is the homotopy 2-category of their mapping object. -/
theorem obj_pair (a b : V.Obj) :
    (homotopyTricategory hV).obj (op (.pair a b)) =
      .of (HomotopyBicategory (n := 0) (homSpace (n := 2) V a b) (hV.homSpace a b)) :=
  rfl

/-- The edge from the vertex `i` of a simplex to the next one. -/
def shortEdge {n : ℕ} (i : Fin n) : Fin 2 ↪o Fin (n + 1) :=
  .ofStrictMono ![i.castSucc, i.succ] (Fin.strictMono_iff_lt_succ.2 fun
    | 0 => i.castSucc_lt_succ)

/-- The face of a labelled simplex on an edge. -/
def face (s : LabelledSimplex V.Obj) (e : Fin 2 ↪o Fin (s.len + 1)) :
    (⟨1, s.vert ∘ e⟩ : LabelledSimplex V.Obj) ⟶ s :=
  ⟨SimplexCategory.mkHom e.toOrderHom, fun _ => rfl⟩

/-- **The Segal condition**: the strings of arrows between given objects are the families of arrows
from each object to the next, up to equivalence. For one object there is one string. -/
theorem isProduct_shortEdge (s : LabelledSimplex V.Obj) :
    IsProduct fun i => (homotopyTricategory hV).map (face s (shortEdge i)).op :=
  isProduct_homotopyBicategories _
    (isWeakEquivalence_pi_lift_simplexMap (n := 2) hV s.vert shortEdge fun _ => ⟨rfl, rfl⟩)

/-- **The diagram is a tricategory**: it is equivalent to a tricategory in algebraic form with the
same objects, with a composition, identities, an associator, unitors and all their coherence. -/
theorem exists_isTriequivalence : ∃ (𝒯 : AlgebraicTricategory.{u, u, u, u})
    (E : Trifunctor (homotopyTricategory hV) 𝒯), Function.Bijective E.obj ∧ E.IsTriequivalence :=
  SegalTricategory.exists_isTriequivalence (Trifunctor.isSegal_homotopyTricategory hV)

end Segal

section CategoryNerve

variable {C : Type u} [SmallCategory C]

/-- The nerve of a category in the first of three directions. -/
abbrev nerveThree (C : Type u) [SmallCategory C] : NUpleSimplicialSpace.{u} 3 :=
  (discreteSpace.obj (nerve C)).extension.extension

variable {hV : IsNFoldSegal (nerveThree C)} {s t : LabelledSimplex (nerveThree C).Obj}

/-- The chain of morphisms of a string of arrows in the nerve of a category. -/
noncomputable def chain (τ : (homotopyTricategory hV).obj (op s)) : ComposableArrows C s.len :=
  objMap (hoPullbackFunctor.fst _ _ : simplexSpace (n := 2) (nerveThree C) s.vert ⟶ _)
    (show HomotopyBicategory (n := 0) (simplexSpace (n := 2) (nerveThree C) s.vert) _ from τ).obj

/-- In the nerve of a category the strings of arrows are the chains of morphisms through their
vertices, each once. -/
theorem existsUnique_chain (C : Type u) [SmallCategory C] : ∃ hV : IsNFoldSegal (nerveThree C),
    ∀ s : LabelledSimplex (nerveThree C).Obj,
      (∀ (τ : (homotopyTricategory hV).obj (op s)) i,
        (chain τ).obj i = nerveEquiv (C := C) (s.vert i)) ∧
        ∀ σ : ComposableArrows C s.len, (∀ i, σ.obj i = nerveEquiv (C := C) (s.vert i)) →
          ∃! τ : (homotopyTricategory hV).obj (op s), chain τ = σ := by
  refine ⟨isNFoldSegal_nerve_extension C, fun s =>
    ⟨fun τ => obj_nerve_simplex _, fun σ h => ?_⟩⟩
  obtain ⟨u, hu, h'⟩ := existsUnique_nerve_simplex σ h
  exact ⟨⟨u⟩, hu, fun τ hτ => congrArg HomotopyBicategory.mk (h' _ hτ)⟩

/-- In the nerve of a category a map of labelled simplices restricts chains to composites and
extends them by identities. -/
theorem chain_map (f : s ⟶ t) (τ : (homotopyTricategory hV).obj (op t)) :
    chain (((homotopyTricategory hV).map f.op).obj τ) = (nerve C).map f.1.op (chain τ) :=
  nerve_simplexMap f _

/-- In the nerve of a category the composite of a string of two morphisms `f` and `g` is `f ≫ g`. -/
theorem chain_composite {x y z : (nerveThree C).Obj} {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (τ : (homotopyTricategory hV).obj (op (.triple x y z))) (h : chain τ = .mk₂ f g) :
    chain (((homotopyTricategory hV).map (edge₀₂ x y z).op).obj τ) = .mk₁ (f ≫ g) := by
  have e : (edge₀₂ x y z).1 = SimplexCategory.δ 1 := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => match i with | 0 => rfl | 1 => rfl))
  rw [chain_map, h, e]
  exact nerve.δ₁_mk₂_eq f g

/-- In the nerve of a category the identity of an object is its identity. -/
theorem chain_identity {x : (nerveThree C).Obj} {a : C}
    (τ : (homotopyTricategory hV).obj (op (.point x))) (h : chain τ = .mk₀ a) :
    chain (((homotopyTricategory hV).map (LabelledSimplex.degen x).op).obj τ) = .mk₁ (𝟙 a) := by
  have e : (LabelledSimplex.degen x).1 = SimplexCategory.σ 0 := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => match i with | 0 => rfl | 1 => rfl))
  rw [chain_map, h, e]
  exact nerve.σ₀_mk₀_eq a

/-- Along the order `0 < 1` there is an arrow from `0` to `1` and none from `1` to `0`. -/
theorem nonempty_order : ∃ hV : IsNFoldSegal (nerveThree (Fin 2)),
    Nonempty ((homotopyTricategory hV).obj
      (op (.pair (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2))))) ∧
    IsEmpty ((homotopyTricategory hV).obj
      (op (.pair (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2))))) := by
  obtain ⟨hV, h⟩ := existsUnique_chain (Fin 2)
  refine ⟨hV, ?_, ⟨fun τ => ?_⟩⟩
  · obtain ⟨τ, -⟩ := (h (.pair (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2)))).2
      (.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    exact ⟨τ⟩
  · have h' := leOfHom ((chain τ).map (homOfLE (Fin.zero_le (1 : Fin 2))))
    rw [(h _).1 τ 0, (h _).1 τ 1] at h'
    exact absurd (show (1 : Fin 2) ≤ 0 from h') (by decide)

end CategoryNerve

section Suspension

/-- A pseudofunctor is an isomorphism on objects and an equivalence on the categories of
1-morphisms. -/
def IsBijectiveOnObjects {A B : Bicat.{u, u, u}} (F : A ⟶ B) : Prop :=
  Function.Bijective F.obj ∧ ∀ a b, (F.mapFunctor a b).IsEquivalence

theorem isBijectiveOnObjects_of {A B : Type u} [Bicategory.{u, u} A] [Bicategory.{u, u} B]
    (F : A ⥤ᵖ B) (h : Function.Bijective F.obj) (h' : ∀ a b, (F.mapFunctor a b).IsEquivalence) :
    IsBijectiveOnObjects (A := .of A) (B := .of B) F :=
  ⟨h, h'⟩

/-- The arrows from `0` to `1` in the suspension of a 2-fold Segal space of sets are the objects of
that space, with its 1- and 2-morphisms. -/
theorem suspension_equivalence (W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)
    (hW : IsNFoldSegal (n := 2) (W ⋙ discrete)) :
    ∃ (hV : IsNFoldSegal (n := 3) (suspension.obj (W ⋙ discrete)))
      (F : Bicat.of (HomotopyBicategory (n := 0) (W ⋙ discrete) hW) ⟶
        (homotopyTricategory hV).obj (op (.pair (suspensionPt _ 0) (suspensionPt _ 1)))),
      IsBijectiveOnObjects F := by
  let Z : NUpleSimplicialSpace.{u} 2 := W ⋙ discrete
  have := isIso_suspensionToHom Z
  have hφ : Function.Bijective (objMap (suspensionToHom Z)) := (isIso_iff_bijective
    (((suspensionToHom Z).app (op (zeroIndex 2))).app (op (SimplexCategory.mk 0)))).1 inferInstance
  have hV := isNFoldSegal_suspension_comp_discrete W hW
  exact ⟨hV, homotopyBicategoryMap (n := 0) (suspensionToHom Z), isBijectiveOnObjects_of
    (B := HomotopyBicategory (n := 0) (homSpace (n := 2) _ _ _) (hV.homSpace _ _)) _
    ⟨fun a b h => congrArg HomotopyBicategory.mk (hφ.1 (congrArg HomotopyBicategory.obj h)),
      fun τ => (hφ.2 τ.obj).imp' HomotopyBicategory.mk fun _ h => congrArg HomotopyBicategory.mk h⟩
    (HomotopyBicategoryMapTests.isEquivalence_mapFunctor _ fun k =>
      @isWeakEquivalence_of_isIso _ _ _ (NatIso.isIso_app_of_isIso (suspensionToHom Z) k))⟩

end Suspension

end StatementNotions.HomotopyTricategoryTests
