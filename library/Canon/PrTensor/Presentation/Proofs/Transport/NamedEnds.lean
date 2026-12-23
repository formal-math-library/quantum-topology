import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.PrTensor.Presentation.Proofs.Transport.TrivialFibration

/-!
# Images of arrows with named ends

The image of an arrow under a map of n-uple simplicial spaces, read as an arrow between objects
that are only equal to the images of its ends.  Composites, invertible arrows and commuting squares
go along maps, and levelwise trivial fibrations reflect them.

## Main results

* `objMap_homSpaceMapOfEq_comm`, `objMap_homSpaceMapOfEq_comm_named`: images along the two sides of
  a commuting square agree.
* `isCompositeArrow_objMapOfEq`, `isInvertibleArrow_objMapOfEq`, `isCommutingSquare_objMapOfEq`.
* `exists_compSpace_map`: the map of spaces of composition witnesses.
* `exists_naturalArrows_objMap`, `exists_naturalArrows_of_objMap`: natural families of invertible
  arrows from images of cells.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

namespace BraidedDualizability.Transport

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)}

/-- Images of arrows along the two sides of a commuting square of maps agree. -/
theorem objMap_homSpaceMapOfEq_comm {Y' Z : NUpleSimplicialSpace.{v} (n + 1)} {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') {x₀ x₁ : X.Obj}
    {y₀ y₁ : Y.Obj} {y₀' y₁' : Y'.Obj} {z₀ z₁ : Z.Obj} (h₀ : objMap f x₀ = y₀)
    (h₁ : objMap f x₁ = y₁) (k₀ : objMap g y₀ = z₀) (k₁ : objMap g y₁ = z₁)
    (h₀' : objMap f' x₀ = y₀') (h₁' : objMap f' x₁ = y₁') (k₀' : objMap g' y₀' = z₀)
    (k₁' : objMap g' y₁' = z₁) (a : (X.homSpace x₀ x₁).Obj) :
    objMap (homSpaceMapOfEq g k₀ k₁) (objMap (homSpaceMapOfEq f h₀ h₁) a) =
      objMap (homSpaceMapOfEq g' k₀' k₁') (objMap (homSpaceMapOfEq f' h₀' h₁') a) := by
  subst h₀ h₁ k₀ h₀' h₁' k₁
  have e : homSpaceMap f x₀ x₁ ≫ homSpaceMap g _ _ =
      homSpaceMap f' x₀ x₁ ≫ homSpaceMapOfEq g' k₀' k₁' :=
    ((homSpaceMapOfEq_comp f g rfl rfl rfl rfl rfl rfl).symm.trans
      (homSpaceMapOfEq_congr h rfl rfl k₀' k₁')).trans
      (homSpaceMapOfEq_comp f' g' rfl rfl k₀' k₁' k₀' k₁')
  exact congrArg (fun φ => objMap φ a) e

/-- Maps preserve invertibility, with named ends. -/
theorem isInvertibleArrow_objMapOfEq (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') {a : (X.homSpace x y).Obj}
    (h : IsInvertibleArrow X a) : IsInvertibleArrow Y (objMap (homSpaceMapOfEq f hx hy) a) := by
  subst hx hy
  exact isInvertibleArrow_objMap f h

/-- Maps preserve composites, with named ends. -/
theorem isCompositeArrow_objMapOfEq (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z')
    {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (h : IsCompositeArrow X a b c) :
    IsCompositeArrow Y (objMap (homSpaceMapOfEq f hx hy) a) (objMap (homSpaceMapOfEq f hy hz) b)
      (objMap (homSpaceMapOfEq f hx hz) c) := by
  subst hx hy hz
  exact isCompositeArrow_objMap f h

/-- Maps preserve commuting squares, with named ends. -/
theorem isCommutingSquare_objMapOfEq (f : X ⟶ Y) {a b c d : X.Obj} {a' b' c' d' : Y.Obj}
    (ha : objMap f a = a') (hb : objMap f b = b') (hc : objMap f c = c') (hd : objMap f d = d')
    {p : (X.homSpace a b).Obj} {q : (X.homSpace b d).Obj} {p' : (X.homSpace a c).Obj}
    {q' : (X.homSpace c d).Obj} (h : IsCommutingSquare X p q p' q') :
    IsCommutingSquare Y (objMap (homSpaceMapOfEq f ha hb) p) (objMap (homSpaceMapOfEq f hb hd) q)
      (objMap (homSpaceMapOfEq f ha hc) p') (objMap (homSpaceMapOfEq f hc hd) q') := by
  subst ha hb hc hd
  exact isCommutingSquare_objMap f h

namespace IsLevelTrivialFibration

variable {f : X ⟶ Y} (hf : IsLevelTrivialFibration f)
include hf

/-- A levelwise trivial fibration reflects invertibility, with named ends. -/
theorem isInvertibleArrow_of_mapOfEq {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') {a : (X.homSpace x y).Obj}
    (h : IsInvertibleArrow Y (objMap (NUpleSimplicialSpace.homSpaceMapOfEq f hx hy) a)) :
    IsInvertibleArrow X a := by
  subst hx hy
  exact hf.isInvertibleArrow_of_map h

/-- A levelwise trivial fibration reflects commuting squares, with named ends. -/
theorem isCommutingSquare_of_mapOfEq {a b c d : X.Obj} {a' b' c' d' : Y.Obj}
    (ha : objMap f a = a') (hb : objMap f b = b') (hc : objMap f c = c') (hd : objMap f d = d')
    {p : (X.homSpace a b).Obj} {q : (X.homSpace b d).Obj} {p' : (X.homSpace a c).Obj}
    {q' : (X.homSpace c d).Obj}
    (h : IsCommutingSquare Y (objMap (NUpleSimplicialSpace.homSpaceMapOfEq f ha hb) p)
      (objMap (NUpleSimplicialSpace.homSpaceMapOfEq f hb hd) q)
      (objMap (NUpleSimplicialSpace.homSpaceMapOfEq f ha hc) p')
      (objMap (NUpleSimplicialSpace.homSpaceMapOfEq f hc hd) q')) :
    IsCommutingSquare X p q p' q' := by
  subst ha hb hc hd
  exact hf.isCommutingSquare_of_map h

end IsLevelTrivialFibration

section Squares

/-- The images of an object along the two sides of a commuting square agree. -/
theorem objMap_objMap_of_comm {n : ℕ} {P P' A A' : NUpleSimplicialSpace.{v} n} {α : P ⟶ A}
    {α' : P' ⟶ A'} {rP : P ⟶ P'} {rA : A ⟶ A'} (h : α ≫ rA = rP ≫ α') (x : P.Obj) :
    objMap rA (objMap α x) = objMap α' (objMap rP x) :=
  congrArg (fun χ => objMap χ x) h

/-- The images of an arrow along the two sides of a commuting square agree. -/
theorem objMap_homSpaceMapOfEq_of_comm {n : ℕ} {P P' A A' : NUpleSimplicialSpace.{v} (n + 1)}
    {α : P ⟶ A} {α' : P' ⟶ A'} {rP : P ⟶ P'} {rA : A ⟶ A'} (h : α ≫ rA = rP ≫ α') {x y : P.Obj}
    (a : (P.homSpace x y).Obj) :
    objMap (homSpaceMapOfEq rA (objMap_objMap_of_comm h x) (objMap_objMap_of_comm h y))
        (objMap (homSpaceMap α x y) a) =
      objMap (homSpaceMap α' (objMap rP x) (objMap rP y)) (objMap (homSpaceMap rP x y) a) :=
  objMap_homSpaceMapOfEq_comm h rfl rfl _ _ rfl rfl rfl rfl a

variable {I X I' X' : NUpleSimplicialSpace.{v} (n + 1)} {ι : I ⟶ X} {ι' : I' ⟶ X'}
  {r : X ⟶ X'} {q : I ⟶ I'}

/-- Along a commuting square named images go to named images. -/
theorem objMap_comm_named (h : ι ≫ r = q ≫ ι') {a : I.Obj} {a' : I'.Obj} (e : objMap q a = a') :
    objMap r (objMap ι a) = objMap ι' a' := by
  subst e
  exact objMap_objMap_of_comm h a

/-- Along a commuting square named images of arrows go to named images. -/
theorem objMap_homSpaceMapOfEq_comm_named (h : ι ≫ r = q ≫ ι') {a b : I.Obj} {a' b' : I'.Obj}
    (ea : objMap q a = a') (eb : objMap q b = b') {m : (I.homSpace a b).Obj}
    {m' : (I'.homSpace a' b').Obj} (em : objMap (homSpaceMapOfEq q ea eb) m = m') :
    objMap (homSpaceMapOfEq r (objMap_comm_named h ea) (objMap_comm_named h eb))
        (objMap (homSpaceMap ι a b) m) = objMap (homSpaceMap ι' a' b') m' := by
  subst ea eb em
  exact objMap_homSpaceMapOfEq_of_comm h m

end Squares

/-- A map induces one of spaces of composition witnesses, with named ends, over the maps of
spaces of arrows; that of a levelwise trivial fibration is one. -/
theorem exists_compSpace_map {X Y : NUpleSimplicialSpace.{v} (n + 1)} (f : X ⟶ Y)
    {x y z : X.Obj} {x' y' z' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (hz : objMap f z = z') :
    ∃ r : X.compSpace x y z ⟶ Y.compSpace x' y' z',
      X.compFirst x y z ≫ homSpaceMapOfEq f hx hy = r ≫ Y.compFirst x' y' z' ∧
      X.compSecond x y z ≫ homSpaceMapOfEq f hy hz = r ≫ Y.compSecond x' y' z' ∧
      X.compComposite x y z ≫ homSpaceMapOfEq f hx hz = r ≫ Y.compComposite x' y' z' ∧
      (IsLevelTrivialFibration f → IsLevelTrivialFibration r) := by
  subst hx hy hz
  exact ⟨compSpaceMap f x y z, (compSpaceMap_comp_compFirst f x y z).symm,
    (compSpaceMap_comp_compSecond f x y z).symm, (compSpaceMap_comp_compComposite f x y z).symm,
    fun hf => hf.compSpaceMap x y z⟩

/-- A levelwise trivial fibration reflects composites, with named ends. -/
theorem isCompositeArrow_of_mapOfEq {X Y : NUpleSimplicialSpace.{v} (n + 1)} {f : X ⟶ Y}
    (hf : IsLevelTrivialFibration f) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z')
    {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (h : IsCompositeArrow Y (objMap (homSpaceMapOfEq f hx hy) a)
      (objMap (homSpaceMapOfEq f hy hz) b)
      (objMap (homSpaceMapOfEq f hx hz) c)) :
    IsCompositeArrow X a b c := by
  subst hx hy hz
  exact hf.isCompositeArrow_of_map h

section Comparison

variable {m : ℕ} {P A P' A' : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A} {α' : P' ⟶ A'}
  (rP : P ⟶ P') {rA : A ⟶ A'} (hα : α ≫ rA = rP ≫ α') {T : Type*} {S : T → T → Type*}
  {f : T → A.Obj} {g : T → A'.Obj} {a : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (f τ) (f τ')).Obj}
  {b : ∀ {τ τ' : T}, S τ τ' → (A'.homSpace (g τ) (g τ')).Obj} (e : ∀ τ, objMap rA (f τ) = g τ)
  (d : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rA (e τ) (e τ')) (a s) = b s)
  {t : T → P.Obj} {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}

include hα d

/-- A natural family of invertible arrows from the images of cells to given cells goes along
commuting maps. -/
theorem exists_naturalArrows_objMap
    (h : ∃ c : ∀ τ, (A.homSpace (objMap α (t τ)) (f τ)).Obj,
      (∀ τ, IsInvertibleArrow A (c τ)) ∧ ∀ {τ τ' : T} (s : S τ τ'),
        IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (c τ') (c τ) (a s)) :
    ∃ c : ∀ τ, (A'.homSpace (objMap α' (objMap rP (t τ))) (g τ)).Obj,
      (∀ τ, IsInvertibleArrow A' (c τ)) ∧ ∀ {τ τ' : T} (s : S τ τ'),
        IsCommutingSquare A' (objMap (homSpaceMap α' (objMap rP (t τ)) (objMap rP (t τ')))
          (objMap (homSpaceMap rP (t τ) (t τ')) (u s))) (c τ') (c τ) (b s) := by
  obtain ⟨c, hc, hs⟩ := h
  have k := fun τ => objMap_objMap_of_comm hα (t τ)
  refine ⟨fun τ => objMap (homSpaceMapOfEq rA (k τ) (e τ)) (c τ),
    fun τ => isInvertibleArrow_objMapOfEq _ _ _ (hc τ), fun {τ τ'} s => ?_⟩
  have := isCommutingSquare_objMapOfEq rA (k τ) (k τ') (e τ) (e τ') (hs s)
  rw [d s] at this
  refine Eq.mp (congrArg (fun p => IsCommutingSquare A' p _ _ _) ?_) this
  exact objMap_homSpaceMapOfEq_comm hα rfl rfl _ _ rfl rfl rfl rfl (u s)

/-- Levelwise trivial fibrations reflect such families. -/
theorem exists_naturalArrows_of_objMap (tA : IsLevelTrivialFibration rA)
    (h : ∃ c : ∀ τ, (A'.homSpace (objMap α' (objMap rP (t τ))) (g τ)).Obj,
      (∀ τ, IsInvertibleArrow A' (c τ)) ∧ ∀ {τ τ' : T} (s : S τ τ'),
        IsCommutingSquare A' (objMap (homSpaceMap α' (objMap rP (t τ)) (objMap rP (t τ')))
          (objMap (homSpaceMap rP (t τ) (t τ')) (u s))) (c τ') (c τ) (b s)) :
    ∃ c : ∀ τ, (A.homSpace (objMap α (t τ)) (f τ)).Obj,
      (∀ τ, IsInvertibleArrow A (c τ)) ∧ ∀ {τ τ' : T} (s : S τ τ'),
        IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (c τ') (c τ) (a s) := by
  obtain ⟨c', hc, hs⟩ := h
  have k := fun τ => objMap_objMap_of_comm hα (t τ)
  choose c h using fun τ => (tA.homSpaceMapOfEq (k τ) (e τ)).exists_objMap_eq (c' τ)
  refine ⟨c, fun τ => tA.isInvertibleArrow_of_mapOfEq (k τ) (e τ) ?_, fun {τ τ'} s =>
    tA.isCommutingSquare_of_mapOfEq (k τ) (k τ') (e τ) (e τ') ?_⟩
  · rw [h]
    exact hc τ
  · rw [h, h, d s]
    refine Eq.mp (congrArg (fun p => IsCommutingSquare A' p _ _ _) ?_) (hs s)
    exact (objMap_homSpaceMapOfEq_comm hα rfl rfl _ _ rfl rfl rfl rfl (u s)).symm

end Comparison

end BraidedDualizability.Transport
