/-
Presentations of the 3-category of finite tensor categories along maps of functors out of `Γ`.
-/
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowMaps
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.PrTensor.Presentation.Proofs.Transport.TensorFamilies
import Canon.TensorCat.TC.Presentation

/-!
# Clauses of a presentation of finite tensor categories along maps

The clauses of a presentation as the 3-category of finite tensor categories that speak of
composition and of the monoidal product go along maps of functors out of `Γ` to named images of
the labels, and levelwise trivial fibrations reflect them.

Spaces of cells are written as in `TensorCat.TCPresentation`, through `TensorCat.oneHom` and
`TensorCat.twoHom`: two spellings of one space make definitional checks unfold it.

## Main results

* `FusionFieldTheory.Transport.isNaturalCompositeAt_objMap`,
  `FusionFieldTheory.Transport.exists_isNaturalCompositeAt_of_objMap`: natural composition.
* `FusionFieldTheory.Transport.IsImage`: labels that are the images of given ones.
* `FusionFieldTheory.Transport.IsImage.composition`, `FusionFieldTheory.Transport.IsImage.hcomp`,
  `FusionFieldTheory.Transport.IsImage.product` and their `_of_image` twins.
-/

universe w v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Bicategory
open TensorCat (oneHom twoHom IsCompositeArrow IsDeligneMonoidal FinTensorCat FinBimodCat
  SubThreeCat TCPresentation)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap IsNaturalCompositeAt
  IsDeligneSymmetric IsDeligneProductTwo IsDeligneProductThree)
open BraidedDualizability.Transport (IsLevelTrivialFibration exists_compSpace_map
  objMap_comm_named objMap_objMap_of_comm objMap_homSpaceMapOfEq_comm_named
  exists_naturalArrows_objMap exists_naturalArrows_of_objMap isSymmetricTensorFamily_objMap
  isSymmetricTensorFamily_of_objMap isUnitObj_objMap isUnitObj_of_objMap
  IsSymmetricMonoidalComplete.compArrowsFunctor)

noncomputable section

namespace FusionFieldTheory.Transport

section Witnesses

variable {m : ℕ} {P A B C P' A' B' C' : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A}
  {β : P ⟶ B} {γ : P ⟶ C} {α' : P' ⟶ A'} {β' : P' ⟶ B'} {γ' : P' ⟶ C'} (rP : P ⟶ P')
  {rA : A ⟶ A'} {rB : B ⟶ B'} {rC : C ⟶ C'}
  (hα : α ≫ rA = rP ≫ α') (hβ : β ≫ rB = rP ≫ β') (hγ : γ ≫ rC = rP ≫ γ')
  {T : Type*} {S : T → T → Type*} {fA : T → A.Obj} {fB : T → B.Obj} {fC : T → C.Obj}
  {gA : T → A'.Obj} {gB : T → B'.Obj} {gC : T → C'.Obj}
  {mA : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (fA τ) (fA τ')).Obj}
  {mB : ∀ {τ τ' : T}, S τ τ' → (B.homSpace (fB τ) (fB τ')).Obj}
  {mC : ∀ {τ τ' : T}, S τ τ' → (C.homSpace (fC τ) (fC τ')).Obj}
  {nA : ∀ {τ τ' : T}, S τ τ' → (A'.homSpace (gA τ) (gA τ')).Obj}
  {nB : ∀ {τ τ' : T}, S τ τ' → (B'.homSpace (gB τ) (gB τ')).Obj}
  {nC : ∀ {τ τ' : T}, S τ τ' → (C'.homSpace (gC τ) (gC τ')).Obj}
  (eA : ∀ τ, objMap rA (fA τ) = gA τ) (eB : ∀ τ, objMap rB (fB τ) = gB τ)
  (eC : ∀ τ, objMap rC (fC τ) = gC τ)
  (dA : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rA (eA τ) (eA τ')) (mA s) = nA s)
  (dB : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rB (eB τ) (eB τ')) (mB s) = nB s)
  (dC : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rC (eC τ) (eC τ')) (mC s) = nC s)

include hα hβ hγ dA dB dC

/-- Natural composition with given witnesses goes along commuting maps. -/
theorem isNaturalCompositeAt_objMap {t : T → P.Obj}
    (h : IsNaturalCompositeAt α β γ fA fB fC mA mB mC t) :
    IsNaturalCompositeAt α' β' γ' gA gB gC nA nB nC (fun τ => objMap rP (t τ)) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  choose u hu using @hnat
  obtain ⟨a', ia, na⟩ := exists_naturalArrows_objMap rP hα eA dA (u := fun s => u s)
    ⟨a, fun τ => (hinv τ).1, fun s => (hu s).1⟩
  obtain ⟨b', ib, nb⟩ := exists_naturalArrows_objMap rP hβ eB dB (u := fun s => u s)
    ⟨b, fun τ => (hinv τ).2.1, fun s => (hu s).2.1⟩
  obtain ⟨c', ic, nc⟩ := exists_naturalArrows_objMap rP hγ eC dC (u := fun s => u s)
    ⟨c, fun τ => (hinv τ).2.2, fun s => (hu s).2.2⟩
  exact ⟨a', b', c', fun τ => ⟨ia τ, ib τ, ic τ⟩, fun s => ⟨_, na s, nb s, nc s⟩⟩

/-- Levelwise trivial fibrations reflect natural composition, with witnesses over the given
ones. -/
theorem exists_isNaturalCompositeAt_of_objMap (tP : IsLevelTrivialFibration rP)
    (tA : IsLevelTrivialFibration rA) (tB : IsLevelTrivialFibration rB)
    (tC : IsLevelTrivialFibration rC) {t : T → P'.Obj}
    (h : IsNaturalCompositeAt α' β' γ' gA gB gC nA nB nC t) :
    ∃ t₀ : T → P.Obj, (∀ τ, objMap rP (t₀ τ) = t τ) ∧
      IsNaturalCompositeAt α β γ fA fB fC mA mB mC t₀ := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  choose u' hu using @hnat
  choose t₀ ht using fun τ => tP.exists_objMap_eq (t τ)
  obtain rfl : t = fun τ => objMap rP (t₀ τ) := funext fun τ => (ht τ).symm
  choose u hu' using fun (τ τ' : T) (s : S τ τ') =>
    (tP.homSpaceMap (t₀ τ) (t₀ τ')).exists_objMap_eq (u' s)
  obtain rfl : @u' = fun τ τ' s => objMap (homSpaceMap rP (t₀ τ) (t₀ τ')) (u τ τ' s) :=
    funext fun τ => funext fun τ' => funext fun s => (hu' τ τ' s).symm
  obtain ⟨a', ia, na⟩ := exists_naturalArrows_of_objMap rP hα eA dA (u := fun s => u _ _ s) tA
    ⟨a, fun τ => (hinv τ).1, fun s => (hu s).1⟩
  obtain ⟨b', ib, nb⟩ := exists_naturalArrows_of_objMap rP hβ eB dB (u := fun s => u _ _ s) tB
    ⟨b, fun τ => (hinv τ).2.1, fun s => (hu s).2.1⟩
  obtain ⟨c', ic, nc⟩ := exists_naturalArrows_of_objMap rP hγ eC dC (u := fun s => u _ _ s) tC
    ⟨c, fun τ => (hinv τ).2.2, fun s => (hu s).2.2⟩
  exact ⟨t₀, fun _ => rfl, a', b', c', fun τ => ⟨ia τ, ib τ, ic τ⟩,
    fun s => ⟨_, na s, nb s, nc s⟩⟩

end Witnesses

section Maps

variable {X Y : NUpleSimplicialSpace.{v} 3} (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
  (hx : objMap f x = x') (hy : objMap f y = y')

/-- The map that `f` induces on 1-morphisms, with the images of their ends given names. -/
def oneMap : oneHom X x y ⟶ oneHom Y x' y' :=
  homSpaceMapOfEq f hx hy

variable {F G : (oneHom X x y).Obj} {F' G' : (oneHom Y x' y').Obj}
  (hF : objMap (oneMap f hx hy) F = F') (hG : objMap (oneMap f hx hy) G = G')

/-- The map that `f` induces on 2-morphisms, with the images of their ends given names. -/
def twoMap : twoHom X F G ⟶ twoHom Y F' G' :=
  homSpaceMapOfEq (oneMap f hx hy) hF hG

variable {u v : (twoHom X F G).Obj} {u' v' : (twoHom Y F' G').Obj}
  (hu : objMap (twoMap f hx hy hF hG) u = u') (hv : objMap (twoMap f hx hy hF hG) v = v')

/-- The map that `f` induces on 3-morphisms, with the images of their ends given names. -/
def threeMap : (twoHom X F G).homSpace u v ⟶ (twoHom Y F' G').homSpace u' v' :=
  homSpaceMapOfEq (twoMap f hx hy hF hG) hu hv

/-- The square of the projections to the space of all 2-morphisms. -/
theorem twoArrow_square : homSpaceArrow (oneHom X x y) F G ≫
      (curryMap (oneMap f hx hy)).app (op ⦋1⦌) =
    twoMap f hx hy hF hG ≫ homSpaceArrow (oneHom Y x' y') F' G' :=
  (BraidedDualizability.BrTensModel.homSpaceMapOfEq_homSpaceArrow _ _ _).symm

/-- The square of the projections of 1-morphisms to the space of all of them. -/
theorem arrow_square : homSpaceArrow X x y ≫ (arrowsFunctor 2).map f =
    oneMap f hx hy ≫ homSpaceArrow Y x' y' :=
  (BraidedDualizability.BrTensModel.homSpaceMapOfEq_homSpaceArrow _ _ _).symm

/-- The square of the projections of 2-morphisms to the space of all of them. -/
theorem doubleArrow_square : doubleArrowMap X F G ≫ (arrowsFunctor 2 ⋙ arrowsFunctor 1).map f =
    twoMap f hx hy hF hG ≫ doubleArrowMap Y F' G' :=
  BraidedDualizability.BrTensModel.arrowsMap_square (arrow_square f hx hy) hF hG

variable {f hx hy}

/-- Images of 1-morphisms in the space of all of them. -/
theorem objMap_homSpaceArrow (hF : objMap (oneMap f hx hy) F = F') :
    objMap ((arrowsFunctor 2).map f) (objMap (homSpaceArrow X x y) F) =
      objMap (homSpaceArrow Y x' y') F' :=
  hF ▸ objMap_objMap_of_comm (arrow_square f hx hy) F

/-- Images of 2-morphisms between 1-morphisms in the space of all of these. -/
theorem objMap_homSpaceMap_homSpaceArrow {hF : objMap (oneMap f hx hy) F = F'}
    {hG : objMap (oneMap f hx hy) G = G'} (hu : objMap (twoMap f hx hy hF hG) u = u') :
    objMap (homSpaceMapOfEq ((arrowsFunctor 2).map f) (objMap_homSpaceArrow hF)
        (objMap_homSpaceArrow hG)) (objMap (homSpaceMap (homSpaceArrow X x y) F G) u) =
      objMap (homSpaceMap (homSpaceArrow Y x' y') F' G') u' :=
  objMap_homSpaceMapOfEq_comm_named (arrow_square f hx hy) hF hG hu

/-- Images of 2-morphisms in the space of all of them. -/
theorem objMap_doubleArrowMap {hF : objMap (oneMap f hx hy) F = F'}
    {hG : objMap (oneMap f hx hy) G = G'} (hu : objMap (twoMap f hx hy hF hG) u = u') :
    objMap ((arrowsFunctor 2 ⋙ arrowsFunctor 1).map f) (objMap (doubleArrowMap X F G) u) =
      objMap (doubleArrowMap Y F' G') u' :=
  hu ▸ objMap_objMap_of_comm (doubleArrow_square f hx hy hF hG) u

/-- Images of 3-morphisms between 2-morphisms in the space of all of these. -/
theorem objMap_homSpaceMap_doubleArrowMap {hF : objMap (oneMap f hx hy) F = F'}
    {hG : objMap (oneMap f hx hy) G = G'} {hu : objMap (twoMap f hx hy hF hG) u = u'}
    {hv : objMap (twoMap f hx hy hF hG) v = v'} {η : ((twoHom X F G).homSpace u v).Obj}
    {η' : ((twoHom Y F' G').homSpace u' v').Obj}
    (hη : objMap (threeMap f hx hy hF hG hu hv) η = η') :
    objMap (homSpaceMapOfEq ((arrowsFunctor 2 ⋙ arrowsFunctor 1).map f) (objMap_doubleArrowMap hu)
        (objMap_doubleArrowMap hv)) (objMap (homSpaceMap (doubleArrowMap X F G) u v) η) =
      objMap (homSpaceMap (doubleArrowMap Y F' G') u' v') η' :=
  objMap_homSpaceMapOfEq_comm_named (doubleArrow_square f hx hy hF hG) hu hv hη

end Maps

section Products

variable {n : ℕ} {k : Type w} [Field k] {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
  {ψ : B ⟶ B'}

section Symmetric

variable {obj : FinTensorCat.{w, w, w + 1} k → (B.obj (1 : ℕ)).Obj}
  {one : ∀ {C D}, FinBimodCat k C D → ((B.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj}
  {obj' : FinTensorCat.{w, w, w + 1} k → (B'.obj (1 : ℕ)).Obj}
  {one' : ∀ {C D}, FinBimodCat k C D → ((B'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).Obj}

/-- Images of labelled products of objects and 1-morphisms are labelled products. -/
theorem isDeligneSymmetric_objMap (hB' : IsSymmetricMonoidal B')
    (h : IsDeligneSymmetric B obj @one)
    (h₀ : ∀ C, objMap (ψ.app (1 : ℕ)) (obj C) = obj' C)
    (h₁ : ∀ {C D} (M : FinBimodCat k C D),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₀ C) (h₀ D)) (one M) = one' M) :
    IsDeligneSymmetric B' obj' @one' :=
  isSymmetricTensorFamily_objMap ψ (fun τ => h₀ τ.1) (fun τ => h₀ τ.2.1) (fun τ => h₀ τ.2.2.1)
    (fun s => h₁ s.1) (fun s => h₁ s.2.1) (fun s => h₁ s.2.2.1)
    (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
    (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hB' h

/-- A levelwise trivial fibration reflects labelled products of objects and 1-morphisms. -/
theorem isDeligneSymmetric_of_objMap (hψ : ∀ m, IsLevelTrivialFibration (ψ.app m))
    (hB : IsSymmetricMonoidalComplete B) (hB' : IsSymmetricMonoidalComplete B')
    (h : IsDeligneSymmetric B' obj' @one')
    (h₀ : ∀ C, objMap (ψ.app (1 : ℕ)) (obj C) = obj' C)
    (h₁ : ∀ {C D} (M : FinBimodCat k C D),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₀ C) (h₀ D)) (one M) = one' M) :
    IsDeligneSymmetric B obj @one :=
  isSymmetricTensorFamily_of_objMap ψ (fun τ => h₀ τ.1) (fun τ => h₀ τ.2.1) (fun τ => h₀ τ.2.2.1)
    (fun s => h₁ s.1) (fun s => h₁ s.2.1) (fun s => h₁ s.2.2.1)
    (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
    (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hB.1 (hψ _) (hψ _) (hB.2 _) (hB.2 _) (hB'.2 _)
    (hB'.2 _) h

end Symmetric

variable [PerfectField k]

section Two

variable {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → (B.obj (1 : ℕ)).Obj}
  {two : ∀ {C D} {M N : FinBimodCat k C D},
    (M ⟶ N) → ((B.obj (1 : ℕ)).homSpace (one M) (one N)).Obj}
  {one' : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → (B'.obj (1 : ℕ)).Obj}
  {two' : ∀ {C D} {M N : FinBimodCat k C D},
    (M ⟶ N) → ((B'.obj (1 : ℕ)).homSpace (one' M) (one' N)).Obj}

/-- Images of labelled products of bimodule categories and functors are labelled products. -/
theorem isDeligneProductTwo_objMap (hB' : IsSymmetricMonoidal B')
    (h : IsDeligneProductTwo B @one @two)
    (h₁ : ∀ {C D} (M : FinBimodCat k C D), objMap (ψ.app (1 : ℕ)) (one M) = one' M)
    (h₂ : ∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₁ M) (h₁ N)) (two f) = two' f) :
    IsDeligneProductTwo B' @one' @two' := fun TC TD =>
  isSymmetricTensorFamily_objMap ψ (fun τ => h₁ τ.1) (fun τ => h₁ τ.2.1) (fun τ => h₁ τ.2.2.1)
    (fun s => h₂ s.1.1) (fun s => h₂ s.1.2.1) (fun s => h₂ s.1.2.2) (fun β => β.elim)
    (fun β => β.elim) (fun β => β.elim) hB' (h TC TD)

/-- A levelwise trivial fibration reflects labelled products of bimodule categories and
functors. -/
theorem isDeligneProductTwo_of_objMap (hψ : ∀ m, IsLevelTrivialFibration (ψ.app m))
    (hB : IsSymmetricMonoidalComplete B) (hB' : IsSymmetricMonoidalComplete B')
    (h : IsDeligneProductTwo B' @one' @two')
    (h₁ : ∀ {C D} (M : FinBimodCat k C D), objMap (ψ.app (1 : ℕ)) (one M) = one' M)
    (h₂ : ∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₁ M) (h₁ N)) (two f) = two' f) :
    IsDeligneProductTwo B @one @two := fun TC TD =>
  isSymmetricTensorFamily_of_objMap ψ (fun τ => h₁ τ.1) (fun τ => h₁ τ.2.1) (fun τ => h₁ τ.2.2.1)
    (fun s => h₂ s.1.1) (fun s => h₂ s.1.2.1) (fun s => h₂ s.1.2.2) (fun β => β.elim)
    (fun β => β.elim) (fun β => β.elim) hB.1 (hψ _) (hψ _) (hB.2 _) (hB.2 _) (hB'.2 _)
    (hB'.2 _) (h TC TD)

end Two

section Three

variable {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
    (M ⟶ N) → (B.obj (1 : ℕ)).Obj}
  {three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → ((B.obj (1 : ℕ)).homSpace (two f) (two g)).Obj}
  {two' : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
    (M ⟶ N) → (B'.obj (1 : ℕ)).Obj}
  {three' : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → ((B'.obj (1 : ℕ)).homSpace (two' f) (two' g)).Obj}

/-- Images of labelled products of bimodule functors and transformations are labelled products. -/
theorem isDeligneProductThree_objMap (hB' : IsSymmetricMonoidal B')
    (h : IsDeligneProductThree B @two @three)
    (h₂ : ∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N), objMap (ψ.app (1 : ℕ)) (two f) = two' f)
    (h₃ : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₂ f) (h₂ g)) (three η) = three' η) :
    IsDeligneProductThree B' @two' @three' := fun E E' =>
  isSymmetricTensorFamily_objMap ψ (fun τ => h₂ τ.1) (fun τ => h₂ τ.2.1) (fun τ => h₂ τ.2.2.1)
    (fun s => h₃ s.1.1) (fun s => h₃ s.1.2.1) (fun s => h₃ s.1.2.2) (fun β => β.elim)
    (fun β => β.elim) (fun β => β.elim) hB' (h E E')

/-- A levelwise trivial fibration reflects labelled products of bimodule functors and
transformations. -/
theorem isDeligneProductThree_of_objMap (hψ : ∀ m, IsLevelTrivialFibration (ψ.app m))
    (hB : IsSymmetricMonoidalComplete B) (hB' : IsSymmetricMonoidalComplete B')
    (h : IsDeligneProductThree B' @two' @three')
    (h₂ : ∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N), objMap (ψ.app (1 : ℕ)) (two f) = two' f)
    (h₃ : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g),
      objMap (homSpaceMapOfEq (ψ.app (1 : ℕ)) (h₂ f) (h₂ g)) (three η) = three' η) :
    IsDeligneProductThree B @two @three := fun E E' =>
  isSymmetricTensorFamily_of_objMap ψ (fun τ => h₂ τ.1) (fun τ => h₂ τ.2.1) (fun τ => h₂ τ.2.2.1)
    (fun s => h₃ s.1.1) (fun s => h₃ s.1.2.1) (fun s => h₃ s.1.2.2) (fun β => β.elim)
    (fun β => β.elim) (fun β => β.elim) hB.1 (hψ _) (hψ _) (hB.2 _) (hB.2 _) (hB'.2 _)
    (hB'.2 _) (h E E')

end Three

end Products

variable {k : Type w} [Field k]

section Clauses

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj}
  (one : ∀ {C D}, FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
  (two : ∀ {C D} {M N : FinBimodCat k C D},
    (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
  (three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj)

/-- Composition along objects is the relative Deligne tensor product, for given labels. -/
def IsComposition (B C D : FinTensorCat.{w, w, w + 1} k) : Prop :=
  ∃ t : (Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
      FinBimodCat.Composite M N P) → ((A.obj (1 : ℕ)).compSpace (obj B) (obj C) (obj D)).Obj,
    IsNaturalCompositeAt ((A.obj (1 : ℕ)).compFirst (obj B) (obj C) (obj D))
        ((A.obj (1 : ℕ)).compSecond (obj B) (obj C) (obj D))
        ((A.obj (1 : ℕ)).compComposite (obj B) (obj C) (obj D))
        (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
        (fun τ => one τ.1) (fun τ => one τ.2.1) (fun τ => one τ.2.2.1)
        (fun s => two s.1.1) (fun s => two s.1.2.1) (fun s => two s.1.2.2) t ∧
      ∀ {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
        {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
        {J : Type (w + 1)} [Category.{w + 1} J]
        {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')},
        SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
          ∃ t', IsNaturalCompositeAt
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap ((A.obj (1 : ℕ)).compFirst (obj B) (obj C) (obj D))).app (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap ((A.obj (1 : ℕ)).compSecond (obj B) (obj C) (obj D))).app (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap ((A.obj (1 : ℕ)).compComposite (obj B) (obj C) (obj D))).app (op ⦋1⦌))
            (T := J) (S := fun i j => i ⟶ j)
            (fun j => objMap (homSpaceArrow _ (one M) (one M')) (two (Φ₁.obj j)))
            (fun j => objMap (homSpaceArrow _ (one N) (one N')) (two (Φ₂.obj j)))
            (fun j => objMap (homSpaceArrow _ (one P) (one P')) (two (Φ₃.obj j)))
            (fun s => objMap (homSpaceMap (homSpaceArrow _ (one M) (one M')) _ _)
              (three (Φ₁.map s)))
            (fun s => objMap (homSpaceMap (homSpaceArrow _ (one N) (one N')) _ _)
              (three (Φ₂.map s)))
            (fun s => objMap (homSpaceMap (homSpaceArrow _ (one P) (one P')) _ _)
              (three (Φ₃.map s))) t'

/-- Composition of 2-morphisms is composition of bimodule functors, for given labels. -/
def IsHComposition {C D : FinTensorCat.{w, w, w + 1} k} (M N Q : FinBimodCat k C D) : Prop :=
  ∃ t, IsNaturalCompositeAt
    ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compFirst (one M) (one N) (one Q))
    ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compSecond (one M) (one N) (one Q))
    ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compComposite (one M) (one N) (one Q))
    (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    (fun p => two p.1) (fun p => two p.2) (fun p => two (p.1 ≫ p.2))
    (fun s => three s.1) (fun s => three s.2)
    (fun {p q} s => three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))) t

end Clauses

/-- The labels `obj'`, `one'`, `two'` and `three'` of the cells of `A'⟨1⟩` are the images along `φ`
of the labels `obj`, `one`, `two` and `three` of the cells of `A⟨1⟩`. -/
structure IsImage {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (φ : A ⟶ A')
    (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D}, FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
    (two : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
    (three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj)
    (obj' : FinTensorCat.{w, w, w + 1} k → (A'.obj (1 : ℕ)).Obj)
    (one' : ∀ {C D}, FinBimodCat k C D → (oneHom (A'.obj (1 : ℕ)) (obj' C) (obj' D)).Obj)
    (two' : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).Obj)
    (three' : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).homSpace (two' f) (two' g)).Obj) :
    Prop where
  obj (C) : objMap (φ.app (1 : ℕ)) (obj C) = obj' C
  one {C D} (M : FinBimodCat k C D) :
    objMap (oneMap (φ.app (1 : ℕ)) (obj C) (obj D)) (one M) = one' M
  two {C D} {M N : FinBimodCat k C D} (f : M ⟶ N) :
    objMap (twoMap (φ.app (1 : ℕ)) (obj C) (obj D) (one M) (one N)) (two f) = two' f
  three {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g) :
    objMap (threeMap (φ.app (1 : ℕ)) (obj C) (obj D) (one M) (one N) (two f) (two g)) (three η) =
      three' η

namespace IsImage

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {φ : A ⟶ A'}
  {obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj}
  {one : ∀ {C D}, FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj}
  {two : ∀ {C D} {M N : FinBimodCat k C D},
    (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj}
  {three : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj}
  {obj' : FinTensorCat.{w, w, w + 1} k → (A'.obj (1 : ℕ)).Obj}
  {one' : ∀ {C D}, FinBimodCat k C D → (oneHom (A'.obj (1 : ℕ)) (obj' C) (obj' D)).Obj}
  {two' : ∀ {C D} {M N : FinBimodCat k C D},
    (M ⟶ N) → (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).Obj}
  {three' : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → ((twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).homSpace (two' f) (two' g)).Obj}
  (L : IsImage φ obj @one @two @three obj' @one' @two' @three')
  (B C D : FinTensorCat.{w, w, w + 1} k)
include L

omit L in
/-- Labels have images, over any names of the images of the labels of objects and 1-morphisms. -/
theorem exists_of_one (h₀ : ∀ C, objMap (φ.app (1 : ℕ)) (obj C) = obj' C)
    (h₁ : ∀ {C D} (M : FinBimodCat k C D),
      objMap (oneMap (φ.app (1 : ℕ)) (h₀ C) (h₀ D)) (one M) = one' M) :
    ∃ (two' : ∀ {C D} {M N : FinBimodCat k C D},
        (M ⟶ N) → (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).Obj)
      (three' : ∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
        (f ⟶ g) → ((twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).homSpace (two' f) (two' g)).Obj),
      IsImage φ obj @one @two @three obj' @one' @two' @three' := by
  obtain ⟨two', h₂⟩ : ∃ o : ∀ {C D} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)).Obj,
      ∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N),
      objMap (twoMap (φ.app (1 : ℕ)) (h₀ C) (h₀ D) (h₁ M) (h₁ N)) (two f) = o f :=
    ⟨_, fun _ => rfl⟩
  exact ⟨two', _, h₀, h₁, h₂, fun _ => rfl⟩

/-- Named images of labels that compose as the relative tensor product do so. -/
theorem composition (h : IsComposition @one @two @three B C D) :
    IsComposition @one' @two' @three' B C D := by
  obtain ⟨t, ht, hJ⟩ := h
  obtain ⟨r, e₁, e₂, e₃, -⟩ :=
    exists_compSpace_map (φ.app (1 : ℕ)) (L.obj B) (L.obj C) (L.obj D)
  refine ⟨fun τ => objMap r (t τ), ?_, ?_⟩
  · have key := isNaturalCompositeAt_objMap r e₁ e₂ e₃
      (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
        FinBimodCat.Composite M N P)
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
      (fun τ => L.one τ.1) (fun τ => L.one τ.2.1)
      (fun τ => L.one τ.2.2.1) (fun s => L.two s.1.1) (fun s => L.two s.1.2.1)
      (fun s => L.two s.1.2.2) (t := t)
    with_reducible exact key ht
  intro M M' N N' P P' c c' J _ Φ₁ Φ₂ Φ₃ hΦ
  obtain ⟨t', ht'⟩ := hJ hΦ
  have q := fun X Y (F G : FinBimodCat k X Y) =>
    twoArrow_square (φ.app (1 : ℕ)) (L.obj X) (L.obj Y) (L.one F) (L.one G)
  have key := isNaturalCompositeAt_objMap
    (homSpaceMap r (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩))
    (BraidedDualizability.BrTensModel.arrowsMap_square e₁ rfl rfl)
    (BraidedDualizability.BrTensModel.arrowsMap_square e₂ rfl rfl)
    (BraidedDualizability.BrTensModel.arrowsMap_square e₃ rfl rfl)
    (T := J) (S := fun i j => i ⟶ j)
    (fun j => objMap_comm_named (q _ _ M M') (L.two (Φ₁.obj j)))
    (fun j => objMap_comm_named (q _ _ N N') (L.two (Φ₂.obj j)))
    (fun j => objMap_comm_named (q _ _ P P') (L.two (Φ₃.obj j)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ M M') _ _
      (L.three (Φ₁.map s)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ N N') _ _
      (L.three (Φ₂.map s)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ P P') _ _
      (L.three (Φ₃.map s))) (t := t')
  exact ⟨_, key ht'⟩

/-- A levelwise trivial fibration reflects composition as the relative tensor product. -/
theorem composition_of_image (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (h : IsComposition @one' @two' @three' B C D) :
    IsComposition @one @two @three B C D := by
  obtain ⟨t, ht, hJ⟩ := h
  obtain ⟨r, e₁, e₂, e₃, er⟩ :=
    exists_compSpace_map (φ.app (1 : ℕ)) (L.obj B) (L.obj C) (L.obj D)
  have t₁ := fun X Y => hr.homSpaceMapOfEq (L.obj X) (L.obj Y)
  obtain ⟨t₀, ht₀, h₀⟩ := exists_isNaturalCompositeAt_of_objMap r e₁ e₂ e₃
      (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
        FinBimodCat.Composite M N P)
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
    (fun τ => L.one τ.1) (fun τ => L.one τ.2.1) (fun τ => L.one τ.2.2.1)
    (fun s => L.two s.1.1) (fun s => L.two s.1.2.1) (fun s => L.two s.1.2.2)
    (er hr) (t₁ B C) (t₁ C D) (t₁ B D) ht
  obtain rfl : t = fun τ => objMap r (t₀ τ) := funext fun τ => (ht₀ τ).symm
  refine ⟨t₀, h₀, ?_⟩
  intro M M' N N' P P' c c' J _ Φ₁ Φ₂ Φ₃ hΦ
  obtain ⟨t', ht'⟩ := hJ hΦ
  have q := fun X Y (F G : FinBimodCat k X Y) =>
    twoArrow_square (φ.app (1 : ℕ)) (L.obj X) (L.obj Y) (L.one F) (L.one G)
  obtain ⟨t₁', -, h₁⟩ := exists_isNaturalCompositeAt_of_objMap
    (homSpaceMap r (t₀ ⟨M, N, P, c⟩) (t₀ ⟨M', N', P', c'⟩))
    (BraidedDualizability.BrTensModel.arrowsMap_square e₁ rfl rfl)
    (BraidedDualizability.BrTensModel.arrowsMap_square e₂ rfl rfl)
    (BraidedDualizability.BrTensModel.arrowsMap_square e₃ rfl rfl)
    (T := J) (S := fun i j => i ⟶ j)
    (fun j => objMap_comm_named (q _ _ M M') (L.two (Φ₁.obj j)))
    (fun j => objMap_comm_named (q _ _ N N') (L.two (Φ₂.obj j)))
    (fun j => objMap_comm_named (q _ _ P P') (L.two (Φ₃.obj j)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ M M') _ _
      (L.three (Φ₁.map s)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ N N') _ _
      (L.three (Φ₂.map s)))
    (fun s => objMap_homSpaceMapOfEq_comm_named (q _ _ P P') _ _
      (L.three (Φ₃.map s)))
    ((er hr).homSpaceMap _ _) ((t₁ B C).curryMap_app _) ((t₁ C D).curryMap_app _)
    ((t₁ B D).curryMap_app _) ht'
  exact ⟨t₁', h₁⟩

/-- Named images of labels that compose as bimodule functors do so. -/
theorem hcomp {X Y : FinTensorCat.{w, w, w + 1} k} (M N Q : FinBimodCat k X Y)
    (h : IsHComposition @one @two @three M N Q) : IsHComposition @one' @two' @three' M N Q := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map
    (oneMap (φ.app (1 : ℕ)) (L.obj X) (L.obj Y)) (L.one M) (L.one N)
    (L.one Q)
  exact ⟨_, isNaturalCompositeAt_objMap r e₁ e₂ e₃
    (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    (fun p => L.two p.1)
    (fun p => L.two p.2) (fun p => L.two (p.1 ≫ p.2)) (fun s => L.three s.1)
    (fun s => L.three s.2) (fun {p q} s => L.three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))) ht⟩

/-- A levelwise trivial fibration reflects composition as bimodule functors. -/
theorem hcomp_of_image (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    {X Y : FinTensorCat.{w, w, w + 1} k} (M N Q : FinBimodCat k X Y)
    (h : IsHComposition @one' @two' @three' M N Q) : IsHComposition @one @two @three M N Q := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map
    (oneMap (φ.app (1 : ℕ)) (L.obj X) (L.obj Y)) (L.one M) (L.one N)
    (L.one Q)
  have t₁ := hr.homSpaceMapOfEq (L.obj X) (L.obj Y)
  obtain ⟨t₀, -, h₀⟩ := exists_isNaturalCompositeAt_of_objMap r e₁ e₂ e₃
    (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    (fun p => L.two p.1) (fun p => L.two p.2) (fun p => L.two (p.1 ≫ p.2))
    (fun s => L.three s.1) (fun s => L.three s.2)
    (fun {p q} s => L.three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))) (er t₁)
    (t₁.homSpaceMapOfEq _ _) (t₁.homSpaceMapOfEq _ _) (t₁.homSpaceMapOfEq _ _) ht
  exact ⟨t₀, h₀⟩

/-- Named images of composable labels of transformations compose. -/
theorem comp {X Y : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k X Y} {f g h : M ⟶ N}
    (η : f ⟶ g) (θ : g ⟶ h)
    (e : IsCompositeArrow (twoHom (A.obj (1 : ℕ)) (one M) (one N)) (three η) (three θ)
      (three (η ≫ θ))) :
    IsCompositeArrow (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)) (three' η) (three' θ)
      (three' (η ≫ θ)) := by
  rw [← L.three, ← L.three, ← L.three]
  exact BraidedDualizability.Transport.isCompositeArrow_objMapOfEq _ (L.two f) (L.two g) (L.two h) e

/-- A levelwise trivial fibration reflects composition of labels of transformations. -/
theorem comp_of_image (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    {X Y : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k X Y} {f g h : M ⟶ N} (η : f ⟶ g)
    (θ : g ⟶ h) (e : IsCompositeArrow (twoHom (A'.obj (1 : ℕ)) (one' M) (one' N)) (three' η)
      (three' θ) (three' (η ≫ θ))) :
    IsCompositeArrow (twoHom (A.obj (1 : ℕ)) (one M) (one N)) (three η) (three θ)
      (three (η ≫ θ)) := by
  rw [← L.three, ← L.three, ← L.three] at e
  have t : IsLevelTrivialFibration
      (twoMap (φ.app (1 : ℕ)) (L.obj X) (L.obj Y) (L.one M) (L.one N)) :=
    (hr.homSpaceMapOfEq _ _).homSpaceMapOfEq _ _
  exact BraidedDualizability.Transport.isCompositeArrow_of_mapOfEq t (L.two f) (L.two g) (L.two h) e

variable [PerfectField k]

/-- Named images of labels whose product is the Deligne tensor product have this product. -/
theorem product (hA' : IsSymmetricMonoidal A') (h : IsDeligneMonoidal A obj @one @two @three) :
    IsDeligneMonoidal A' obj' @one' @two' @three' :=
  ⟨hA', L.obj _ ▸ isUnitObj_objMap φ hA' h.2.1,
    isDeligneSymmetric_objMap hA' h.2.2.1 L.obj L.one,
    isDeligneProductTwo_objMap (ψ := Functor.whiskerRight φ (arrowsFunctor 2))
      hA'.comp_arrowsFunctor h.2.2.2.1 (fun M => objMap_homSpaceArrow (L.one M))
      fun f => objMap_homSpaceMap_homSpaceArrow (L.two f),
    isDeligneProductThree_objMap
      (ψ := Functor.whiskerRight φ (arrowsFunctor 2 ⋙ arrowsFunctor 1))
      hA'.comp_arrowsFunctor.comp_arrowsFunctor h.2.2.2.2 (fun f => objMap_doubleArrowMap (L.two f))
      fun η => objMap_homSpaceMap_doubleArrowMap (L.three η)⟩

/-- A levelwise trivial fibration reflects that the product is the Deligne tensor product. -/
theorem product_of_image (hφ : ∀ m, IsLevelTrivialFibration (φ.app m))
    (hA : IsSymmetricMonoidalComplete A) (hA' : IsSymmetricMonoidalComplete A')
    (h : IsDeligneMonoidal A' obj' @one' @two' @three') :
    IsDeligneMonoidal A obj @one @two @three := by
  have a := IsSymmetricMonoidalComplete.compArrowsFunctor hA
  have a' := IsSymmetricMonoidalComplete.compArrowsFunctor hA'
  exact ⟨hA.1, isUnitObj_of_objMap φ hφ hA.1 ((L.obj _).symm ▸ h.2.1),
    isDeligneSymmetric_of_objMap hφ hA hA' h.2.2.1 L.obj L.one,
    isDeligneProductTwo_of_objMap (ψ := Functor.whiskerRight φ (arrowsFunctor 2))
      (fun _ => (hφ _).curryMap_app _) a a' h.2.2.2.1 (fun M => objMap_homSpaceArrow (L.one M))
      fun f => objMap_homSpaceMap_homSpaceArrow (L.two f),
    isDeligneProductThree_of_objMap
      (ψ := Functor.whiskerRight φ (arrowsFunctor 2 ⋙ arrowsFunctor 1))
      (fun _ => ((hφ _).curryMap_app _).curryMap_app _)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a') h.2.2.2.2
      (fun f => objMap_doubleArrowMap (L.two f))
      fun η => objMap_homSpaceMap_doubleArrowMap (L.three η)⟩

end IsImage

end FusionFieldTheory.Transport

end
