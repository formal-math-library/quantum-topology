/-
Morphisms from families of locally presentable linear categories to two-member families, and
isomorphisms between functors of several variables.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Canon.PrTensor.OperadCells

/-!
# Morphisms to two-member families

In the (2,1)-category `PrTensor.PrOp.Fam k` of finite families of locally presentable
`k`-linear categories, the structure of an algebra or of a module is carried by morphisms to
two-member families that apply an operation to some of the members and keep the others, and
by isomorphisms between morphisms to one-member families.  This file builds them from
functors and natural isomorphisms.

## Main definitions

* `PrOp.Fam.Hom.pairOfLeft T`, `PrOp.Fam.Hom.pairOfRight T`: the morphisms
  `(A, B, C) ⟶ (D, C)` and `(A, B, C) ⟶ (A, D)` that apply a functor of two variables to two
  neighbouring members of a family of three and keep the third.
* `PrOp.Fam.Hom.pairInl d`, `PrOp.Fam.Hom.pairInr d`: the morphisms `(A) ⟶ (A, B)` and
  `(B) ⟶ (A, B)` that add an object as a new member.
* `PrOp.Fam.Hom.swap A B`: the exchange `(A, B) ⟶ (B, A)`.
* `PrOp.Fam.Hom.multiIso`, `PrOp.Fam.Hom.homOfMultiIso`: isomorphisms between morphisms to a
  one-member family are natural isomorphisms between their functors of several variables.
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

/-! ### Coordinates of a morphism of families -/

/-- A coordinate of the functor of a morphism of families may be a functor of one variable:
if `i₀` is the only index that `α` sends to `j`, the projection to the `i₀`-th category
followed by a cocontinuous linear functor is a functor of the variables over `j`, cocontinuous
and linear in each. -/
theorem exists_multilinear_of_eval {X Y : PrOp.Fam.{w} k}
    (α : Option (Fin X.1) → Option (Fin Y.1)) (Φ : X.total ⥤ Y.total) (j : Fin Y.1)
    (i₀ : Fin X.1) (h₀ : α (some i₀) = some j) (huniq : ∀ i, α (some i) = some j → i = i₀)
    (P : X.cat i₀ ⥤ Y.cat j) (hP : P.Additive ∧ P.Linear k ∧ PreservesColimitsOfSize.{w, w} P)
    (hΦ : Φ ⋙ Pi.eval _ j = Pi.eval (fun i => X.cat i) i₀ ⋙ P) :
    ∃ G : (∀ i : {i : Fin X.1 // α (some i) = some j}, X.cat i.1) ⥤ Y.cat j,
      IsCocontinuousMultilinear k G ∧
        Φ ⋙ Pi.eval _ j = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
  refine ⟨Pi.eval (fun i : {i : Fin X.1 // α (some i) = some j} => X.cat i.1) ⟨i₀, h₀⟩ ⋙ P,
    fun i x => ?_, hΦ⟩
  obtain rfl : i = ⟨i₀, h₀⟩ := Subtype.ext (huniq i.1 i.2)
  obtain ⟨h₁, h₂, h₃⟩ := hP
  rw [← Functor.assoc, single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A coordinate of the functor of a morphism of families may be constant: if `α` sends no
index to `j`, the constant functor at an object is a functor of the variables over `j`, of
which there are none. -/
theorem exists_multilinear_of_const {X Y : PrOp.Fam.{w} k}
    (α : Option (Fin X.1) → Option (Fin Y.1)) (Φ : X.total ⥤ Y.total) (j : Fin Y.1)
    (hempty : ∀ i, α (some i) ≠ some j) (d : Y.cat j)
    (hΦ : Φ ⋙ Pi.eval _ j = (Functor.const _).obj d) :
    ∃ G : (∀ i : {i : Fin X.1 // α (some i) = some j}, X.cat i.1) ⥤ Y.cat j,
      IsCocontinuousMultilinear k G ∧
        Φ ⋙ Pi.eval _ j = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G :=
  ⟨(Functor.const _).obj d, fun i => absurd i.2 (hempty i.1), hΦ⟩

/-- A coordinate of the functor of a morphism of families may be a functor of two variables:
if `i₁ ≠ i₂` are the only indices that `α` sends to `j`, the projections to the `i₁`-th and
`i₂`-th categories followed by a functor of two variables that is cocontinuous and linear in
each variable is a functor of the variables over `j`, cocontinuous and linear in each. -/
theorem exists_multilinear_of_bifunctor {X Y : PrOp.Fam.{w} k}
    (α : Option (Fin X.1) → Option (Fin Y.1)) (Φ : X.total ⥤ Y.total) (j : Fin Y.1)
    (i₁ i₂ : Fin X.1) (h₁ : α (some i₁) = some j) (h₂ : α (some i₂) = some j) (hne : i₁ ≠ i₂)
    (huniq : ∀ i, α (some i) = some j → i = i₁ ∨ i = i₂)
    (T : X.cat i₁ ⥤ X.cat i₂ ⥤ Y.cat j)
    (hT₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (hT₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a))
    (hΦ : Φ ⋙ Pi.eval _ j = Functor.prod' (Pi.eval (fun i => X.cat i) i₁)
      (Pi.eval (fun i => X.cat i) i₂) ⋙ Functor.uncurry.obj T) :
    ∃ G : (∀ i : {i : Fin X.1 // α (some i) = some j}, X.cat i.1) ⥤ Y.cat j,
      IsCocontinuousMultilinear k G ∧
        Φ ⋙ Pi.eval _ j = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
  let C' : {i : Fin X.1 // α (some i) = some j} → Type (w + 1) := fun i => X.cat i.1
  let a₁ : {i : Fin X.1 // α (some i) = some j} := ⟨i₁, h₁⟩
  let a₂ : {i : Fin X.1 // α (some i) = some j} := ⟨i₂, h₂⟩
  have ha : a₁ ≠ a₂ := fun h => hne (congrArg Subtype.val h)
  refine ⟨Functor.prod' (Pi.eval C' a₁) (Pi.eval C' a₂) ⋙ Functor.uncurry.obj T, ?_, hΦ⟩
  refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
  have key : PrTensor.single x i ⋙ (Functor.prod' (Pi.eval C' a₁) (Pi.eval C' a₂) ⋙
      Functor.uncurry.obj T) = Functor.prod' (PrTensor.single x i ⋙ Pi.eval C' a₁)
        (PrTensor.single x i ⋙ Pi.eval C' a₂) ⋙ Functor.uncurry.obj T := rfl
  rcases huniq i.1 i.2 with h | h
  · obtain rfl : i = a₁ := Subtype.ext h
    obtain ⟨h, h', h''⟩ := hT₁ (x a₂)
    refine ⟨T.flip.obj (x a₂), h, h', h'', ⟨?_⟩⟩
    rw [key, single_comp_eval_self, single_comp_eval_of_ne x ha]
    exact NatIso.ofComponents (fun a => Iso.refl _) fun f => by simp
  · obtain rfl : i = a₂ := Subtype.ext h
    obtain ⟨h, h', h''⟩ := hT₂ (x a₁)
    refine ⟨T.obj (x a₁), h, h', h'', ⟨?_⟩⟩
    rw [key, single_comp_eval_self, single_comp_eval_of_ne x ha.symm]
    exact NatIso.ofComponents (fun a => Iso.refl _) fun f => by simp

/-! ### Morphisms that apply an operation to some members of a family -/

theorem id_additive_linear_preservesColimits (C : Pr.{w, w, w+1} k) :
    (𝟭 C.carrier).Additive ∧ (𝟭 C.carrier).Linear k ∧
      PreservesColimitsOfSize.{w, w} (𝟭 C.carrier) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A locally presentable category has an object. -/
theorem _root_.PrTensor.nonempty_carrier (C : Pr.{w, w, w+1} k) : Nonempty C.carrier := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{w} C.carrier
  have h₀ : HasColimitsOfShape (Discrete PEmpty.{w + 1}) C.carrier := inferInstance
  have : HasInitial C.carrier := hasInitialChangeUniverse C.carrier
  exact ⟨⊥_ C.carrier⟩

/-- A functor of one variable that is isomorphic to the functor of the `i`-th variable of a
functor of several variables, cocontinuous and linear in each, is additive, linear and
cocontinuous. -/
theorem _root_.PrTensor.IsCocontinuousMultilinear.of_single_iso {I : Type} [DecidableEq I]
    {C : I → Type (w + 1)} [∀ i, Category.{w} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
    {F : (∀ i, C i) ⥤ E} (hF : IsCocontinuousMultilinear k F) (i : I) (x : ∀ j, C j)
    {H : C i ⥤ E} (e : H ≅ PrTensor.single x i ⋙ F) :
    H.Additive ∧ H.Linear k ∧ PreservesColimitsOfSize.{w, w} H := by
  obtain ⟨h, h', h''⟩ := hF i x
  exact ⟨Functor.additive_of_iso e.symm, Functor.linear_of_iso k e.symm,
    preservesColimits_of_natIso e.symm⟩

variable {A B C D : Pr.{w, w, w+1} k}

/-- A functor of two variables that is cocontinuous and linear in each variable, as a functor
on the product of a family of two categories, is additive, linear and cocontinuous in the
first variable, for every object of the second category. -/
theorem flip_obj_of_isCocontinuousMultilinear (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (hT : IsCocontinuousMultilinear k (uncurry₂ T)) (b : B.carrier) :
    (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b) := by
  obtain ⟨a₀⟩ := nonempty_carrier A
  exact hT.of_single_iso 0 ((pairFunctor A B).obj (a₀, b))
    (NatIso.ofComponents (fun a => Iso.refl _) fun f => bifunctor_map_fst T f b)

/-- A functor of two variables that is cocontinuous and linear in each variable, as a functor
on the product of a family of two categories, is additive, linear and cocontinuous in the
second variable, for every object of the first category. -/
theorem obj_of_isCocontinuousMultilinear (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (hT : IsCocontinuousMultilinear k (uncurry₂ T)) (a : A.carrier) :
    (T.obj a).Additive ∧ (T.obj a).Linear k ∧ PreservesColimitsOfSize.{w, w} (T.obj a) := by
  obtain ⟨b₀⟩ := nonempty_carrier B
  exact hT.of_single_iso 1 ((pairFunctor A B).obj (a, b₀))
    (NatIso.ofComponents (fun b => Iso.refl _) fun f => bifunctor_map_snd T a f)

/-- The index map of `Hom.pairOfLeft`: the first two of three indices go to the first of two,
the third to the second. -/
def pairOfLeftIndex : Option (Fin 3) → Option (Fin 2) :=
  fun o => o.bind ![some 0, some 0, some 1]

/-- The functor `(a, b, c) ↦ (T a b, c)` between the products of the families `(A, B, C)` and
`(D, C)`. -/
def pairOfLeftFunctor (T : A.carrier ⥤ B.carrier ⥤ D.carrier) :
    (triple A B C).total ⥤ (pair D C).total :=
  Functor.pi' fun j => match j with
    | 0 => Functor.prod'
        (Pi.eval (fun i => (triple A B C).cat i) (0 : Fin 3) : (triple A B C).total ⥤ A.carrier)
        (Pi.eval (fun i => (triple A B C).cat i) (1 : Fin 3) : (triple A B C).total ⥤ B.carrier) ⋙
          Functor.uncurry.obj T
    | 1 => (Pi.eval (fun i => (triple A B C).cat i) (2 : Fin 3) :
        (triple A B C).total ⥤ C.carrier)

/-- The morphism from the family `(A, B, C)` to the family `(D, C)` that applies a functor
`T` of two variables, cocontinuous and linear in each, to the first two members and keeps the
third: its functor is `(a, b, c) ↦ (T a b, c)`, and its index map sends the first two indices
to the first and the third to the second. -/
def Hom.pairOfLeft (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (hT : IsCocontinuousMultilinear k (uncurry₂ T)) : triple A B C ⟶ pair D C :=
  ⟨(pairOfLeftIndex, pairOfLeftFunctor T), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_bifunctor (X := triple A B C) (Y := pair D C) pairOfLeftIndex
        _ 0 0 1 rfl rfl (by decide : (0 : Fin 3) ≠ 1)
        (by decide : ∀ i : Fin 3, pairOfLeftIndex (some i) = some 0 → i = 0 ∨ i = 1) T
        (flip_obj_of_isCocontinuousMultilinear T hT) (obj_of_isCocontinuousMultilinear T hT) rfl
    · exact exists_multilinear_of_eval (X := triple A B C) (Y := pair D C) pairOfLeftIndex
        _ 1 2 rfl (by decide : ∀ i : Fin 3, pairOfLeftIndex (some i) = some 1 → i = 2)
        (𝟭 C.carrier) (id_additive_linear_preservesColimits C) rfl⟩

/-- The index map of `Hom.pairOfRight`: the first of three indices goes to the first of two,
the last two to the second. -/
def pairOfRightIndex : Option (Fin 3) → Option (Fin 2) :=
  fun o => o.bind ![some 0, some 1, some 1]

/-- The functor `(a, b, c) ↦ (a, T b c)` between the products of the families `(A, B, C)` and
`(A, D)`. -/
def pairOfRightFunctor (T : B.carrier ⥤ C.carrier ⥤ D.carrier) :
    (triple A B C).total ⥤ (pair A D).total :=
  Functor.pi' fun j => match j with
    | 0 => (Pi.eval (fun i => (triple A B C).cat i) (0 : Fin 3) :
        (triple A B C).total ⥤ A.carrier)
    | 1 => Functor.prod'
        (Pi.eval (fun i => (triple A B C).cat i) (1 : Fin 3) : (triple A B C).total ⥤ B.carrier)
        (Pi.eval (fun i => (triple A B C).cat i) (2 : Fin 3) : (triple A B C).total ⥤ C.carrier) ⋙
          Functor.uncurry.obj T

/-- The morphism from the family `(A, B, C)` to the family `(A, D)` that keeps the first
member and applies a functor `T` of two variables, cocontinuous and linear in each, to the
last two: its functor is `(a, b, c) ↦ (a, T b c)`, and its index map sends the first index to
the first and the last two to the second. -/
def Hom.pairOfRight (T : B.carrier ⥤ C.carrier ⥤ D.carrier)
    (hT : IsCocontinuousMultilinear k (uncurry₂ T)) : triple A B C ⟶ pair A D :=
  ⟨(pairOfRightIndex, pairOfRightFunctor T), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_eval (X := triple A B C) (Y := pair A D) pairOfRightIndex
        _ 0 0 rfl (by decide : ∀ i : Fin 3, pairOfRightIndex (some i) = some 0 → i = 0)
        (𝟭 A.carrier) (id_additive_linear_preservesColimits A) rfl
    · exact exists_multilinear_of_bifunctor (X := triple A B C) (Y := pair A D) pairOfRightIndex
        _ 1 1 2 rfl rfl (by decide : (1 : Fin 3) ≠ 2)
        (by decide : ∀ i : Fin 3, pairOfRightIndex (some i) = some 1 → i = 1 ∨ i = 2) T
        (flip_obj_of_isCocontinuousMultilinear T hT) (obj_of_isCocontinuousMultilinear T hT) rfl⟩

/-- The index map of `Hom.pairInl`: the only index goes to the first of two. -/
def pairInlIndex : Option (Fin 1) → Option (Fin 2) :=
  fun o => o.bind ![some 0]

/-- The functor `a ↦ (a, d)` from the product of the family `(A)` to that of `(A, B)`. -/
def pairInlFunctor (d : B.carrier) : (single A).total ⥤ (pair A B).total :=
  Functor.pi' fun j => match j with
    | 0 => (Pi.eval (fun i => (single A).cat i) (0 : Fin 1) : (single A).total ⥤ A.carrier)
    | 1 => (Functor.const (single A).total).obj d

/-- The morphism from the one-member family `(A)` to the family `(A, B)` that keeps `A` and
adds the object `d` of `B` as second member: its functor is `a ↦ (a, d)`, and no index goes
to the second index. -/
def Hom.pairInl (d : B.carrier) : single A ⟶ pair A B :=
  ⟨(pairInlIndex, pairInlFunctor d), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_eval (X := single A) (Y := pair A B) pairInlIndex
        _ 0 0 rfl (by decide : ∀ i : Fin 1, pairInlIndex (some i) = some 0 → i = 0)
        (𝟭 A.carrier) (id_additive_linear_preservesColimits A) rfl
    · exact exists_multilinear_of_const (X := single A) (Y := pair A B) pairInlIndex
        _ 1 (by decide : ∀ i : Fin 1, pairInlIndex (some i) ≠ some 1) d rfl⟩

/-- The index map of `Hom.pairInr`: the only index goes to the second of two. -/
def pairInrIndex : Option (Fin 1) → Option (Fin 2) :=
  fun o => o.bind ![some 1]

/-- The functor `b ↦ (d, b)` from the product of the family `(B)` to that of `(A, B)`. -/
def pairInrFunctor (d : A.carrier) : (single B).total ⥤ (pair A B).total :=
  Functor.pi' fun j => match j with
    | 0 => (Functor.const (single B).total).obj d
    | 1 => (Pi.eval (fun i => (single B).cat i) (0 : Fin 1) : (single B).total ⥤ B.carrier)

/-- The morphism from the one-member family `(B)` to the family `(A, B)` that keeps `B` and
adds the object `d` of `A` as first member: its functor is `b ↦ (d, b)`, and no index goes to
the first index. -/
def Hom.pairInr (d : A.carrier) : single B ⟶ pair A B :=
  ⟨(pairInrIndex, pairInrFunctor d), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_const (X := single B) (Y := pair A B) pairInrIndex
        _ 0 (by decide : ∀ i : Fin 1, pairInrIndex (some i) ≠ some 0) d rfl
    · exact exists_multilinear_of_eval (X := single B) (Y := pair A B) pairInrIndex
        _ 1 0 rfl (by decide : ∀ i : Fin 1, pairInrIndex (some i) = some 1 → i = 0)
        (𝟭 B.carrier) (id_additive_linear_preservesColimits B) rfl⟩

/-- The index map of `Hom.swap`: the two indices are exchanged. -/
def swapIndex : Option (Fin 2) → Option (Fin 2) :=
  fun o => o.bind ![some 1, some 0]

/-- The functor `(a, b) ↦ (b, a)` between the products of the families `(A, B)` and
`(B, A)`. -/
def swapFunctor (A B : Pr.{w, w, w+1} k) : (pair A B).total ⥤ (pair B A).total :=
  Functor.pi' fun j => match j with
    | 0 => (Pi.eval (fun i => (pair A B).cat i) (1 : Fin 2) : (pair A B).total ⥤ B.carrier)
    | 1 => (Pi.eval (fun i => (pair A B).cat i) (0 : Fin 2) : (pair A B).total ⥤ A.carrier)

/-- The exchange of the two members of a family: the morphism from `(A, B)` to `(B, A)` whose
functor is `(a, b) ↦ (b, a)` and whose index map exchanges the two indices. -/
def Hom.swap (A B : Pr.{w, w, w+1} k) : pair A B ⟶ pair B A :=
  ⟨(swapIndex, swapFunctor A B), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_eval (X := pair A B) (Y := pair B A) swapIndex
        _ 0 1 rfl (by decide : ∀ i : Fin 2, swapIndex (some i) = some 0 → i = 1)
        (𝟭 B.carrier) (id_additive_linear_preservesColimits B) rfl
    · exact exists_multilinear_of_eval (X := pair A B) (Y := pair B A) swapIndex
        _ 1 0 rfl (by decide : ∀ i : Fin 2, swapIndex (some i) = some 1 → i = 0)
        (𝟭 A.carrier) (id_additive_linear_preservesColimits A) rfl⟩

/-! ### Coordinates of the product of a family -/

/-- The projection from the product of the one-member family `(A)` to `A`. -/
abbrev singleVal (A : Pr.{w, w, w+1} k) : (single A).total ⥤ A.carrier :=
  Pi.eval (fun i => (single A).cat i) (0 : Fin 1)

/-- The first projection from the product of the family `(A, B)`. -/
abbrev pairFst (A B : Pr.{w, w, w+1} k) : (pair A B).total ⥤ A.carrier :=
  Pi.eval (fun i => (pair A B).cat i) (0 : Fin 2)

/-- The second projection from the product of the family `(A, B)`. -/
abbrev pairSnd (A B : Pr.{w, w, w+1} k) : (pair A B).total ⥤ B.carrier :=
  Pi.eval (fun i => (pair A B).cat i) (1 : Fin 2)

/-- The first projection from the product of the family `(A, B, C)`. -/
abbrev tripleFst (A B C : Pr.{w, w, w+1} k) : (triple A B C).total ⥤ A.carrier :=
  Pi.eval (fun i => (triple A B C).cat i) (0 : Fin 3)

/-- The second projection from the product of the family `(A, B, C)`. -/
abbrev tripleSnd (A B C : Pr.{w, w, w+1} k) : (triple A B C).total ⥤ B.carrier :=
  Pi.eval (fun i => (triple A B C).cat i) (1 : Fin 3)

/-- The third projection from the product of the family `(A, B, C)`. -/
abbrev tripleThd (A B C : Pr.{w, w, w+1} k) : (triple A B C).total ⥤ C.carrier :=
  Pi.eval (fun i => (triple A B C).cat i) (2 : Fin 3)

/-! ### Isomorphisms between morphisms to a one-member family -/

/-- The natural isomorphism between the functors of several variables of two isomorphic
morphisms to a one-member family. -/
def Hom.multiIso {X : PrOp.Fam.{w} k} {f g : X ⟶ single D} (a : f ⟶ g) :
    Hom.multi f ≅ Hom.multi g :=
  Functor.isoWhiskerRight a.1 (Pi.eval (fun _ : Fin 1 => D.carrier) 0)

/-- The isomorphism between two morphisms to a one-member family with the same index map
defined by a natural isomorphism between their functors of several variables. -/
def Hom.homOfMultiIso {X : PrOp.Fam.{w} k} {f g : X ⟶ single D} (h : f.1.1 = g.1.1)
    (e : Hom.multi f ≅ Hom.multi g) : f ⟶ g :=
  Hom.homMk h (NatIso.pi' (Fin.cases e fun j => j.elim0))

@[simp]
theorem Hom.multiIso_homOfMultiIso {X : PrOp.Fam.{w} k} {f g : X ⟶ single D}
    (h : f.1.1 = g.1.1) (e : Hom.multi f ≅ Hom.multi g) :
    Hom.multiIso (Hom.homOfMultiIso h e) = e := by
  ext x
  rfl

theorem Hom.multiIso_injective {X : PrOp.Fam.{w} k} {f g : X ⟶ single D} :
    Function.Injective (Hom.multiIso : (f ⟶ g) → (Hom.multi f ≅ Hom.multi g)) := by
  intro a b h
  refine hom₂_ext (NatTrans.ext (funext fun x => funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact congrArg (fun e : Hom.multi f ≅ Hom.multi g => e.hom.app x) h

end PrOp.Fam

end PrTensor
