import Canon.CategoryTheory.Bicategory.Linear.Semisimple
import Canon.CategoryTheory.Bicategory.StrictHigher
import Canon.CategoryTheory.Groupoid.Basic
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.Examples
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Topology.Homotopy.HomotopyGroup

universe w v u u₁ v₁ w₁

open CategoryTheory
open scoped Topology

def IsNTruncated (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ i : ℕ, n < i → ∀ x : X, Subsingleton (π_ i X x)

structure IsKFoldMonoidalNGroup (k n : ℕ) (X : Type u) [TopologicalSpace X] : Prop where
  isNTruncated : IsNTruncated (n + k - 1) X
  subsingleton_zerothHomotopy : n + k = 0 → Subsingleton (ZerothHomotopy X)
  pathConnectedSpace : 0 < k → PathConnectedSpace X
  subsingleton_homotopyGroup (i : ℕ) (x : X) : 0 < i → i < k → Subsingleton (π_ i X x)

abbrev IsNGroup (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  IsKFoldMonoidalNGroup 1 n X

namespace CategoryTheory.Bicategory

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

theorem IsTwoGroupoid.exists_inverse {B : Type u₁} [Bicategory.{w₁, v₁} B] (h : IsTwoGroupoid B)
    {a b : B} (f : a ⟶ b) :
    ∃ g : b ⟶ a, Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  h.exists_weakInverse f

end CategoryTheory.Bicategory

namespace CategoryTheory

variable (K : Type w) [Field K]

abbrev GroupoidRep (G : Type u₁) [Groupoid.{v₁} G] : Type _ :=
  G ⥤ FGModuleCat.{w} K

abbrev GradedVect (S : Type u₁) : Type _ :=
  GroupoidRep K (Discrete S)

abbrev TwoGroupoidRep (B : Type u₁) [Bicategory.{w₁, v₁} B] [Bicategory.IsTwoGroupoid B] :
    Type _ :=
  SemisimpleTwoRep.{w, v} K B

end CategoryTheory
