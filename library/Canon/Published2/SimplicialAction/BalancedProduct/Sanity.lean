import Canon.Lemmas.Links2.SimplicialAction.BalancedProduct
import Canon.Published2.SimplicialAction.BalancedProduct
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Tests for the balanced product

Two pairs give the same simplex exactly if a simplex of the group carries the one to the other.  The
balanced product with the group itself is the simplicial set, and invariant maps out of the product
are the maps out of the balanced product.  For a discrete group acting on two sets the simplices are
Mathlib's orbits of pairs.
-/

namespace Published2.SimplicialAction.BalancedProductTest

open CategoryTheory HigherCat MonoidalCategory Published2.SimplicialAction

universe u

section

variable (G P : SSet.{u}) [GrpObj G] [ModObj G P] (X : Mod SSet.{u} G)

/-- Two pairs are equal in the balanced product exactly if they are in the same orbit. -/
theorem mk_eq_mk_iff {n : SimplexCategoryᵒᵖ} (x y : X.X.obj n) (p q : P.obj n) :
    balancedProduct.mk G P X x p = balancedProduct.mk G P X y q ↔
      ∃ g : G.obj n, smulApp G X.X g x = y ∧ smulApp G P g p = q :=
  balancedProduct_mk_eq_mk_iff G P X x y p q

/-- The balanced product with the group, acting on itself by multiplication, is the simplicial
set: every simplex has exactly one representative whose second entry is the unit. -/
theorem bijective_mk_one (n : SimplexCategoryᵒᵖ) : Function.Bijective fun x : X.X.obj n =>
    balancedProduct.mk G (Mod.regular G).X X x (oneApp G n) := by
  refine ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨g, h₁, h₂⟩ := (mk_eq_mk_iff G (Mod.regular G).X X _ _ _ _).1 h
    have h₃ : g = oneApp G n := (mulApp_oneApp G g).symm.trans h₂
    rw [← h₁, h₃]
    exact (oneApp_smulApp G X.X x).symm
  · rintro ⟨x, g⟩
    refine ⟨smulApp G X.X (invApp G g) x, (mk_eq_mk_iff G (Mod.regular G).X X _ _ _ _).2
      ⟨g, ?_, mulApp_oneApp G g⟩⟩
    exact (mulApp_smulApp G X.X g (invApp G g) x).symm.trans
      ((congrArg (smulApp G X.X · x) (mulApp_invApp G g)).trans (oneApp_smulApp G X.X x))

/-- Maps out of the balanced product are the maps out of the product that are constant on
orbits. -/
theorem existsUnique_desc {Y : SSet.{u}} (f : X.X ⊗ P ⟶ Y)
    (hf : ∀ n (g : G.obj n) (x : X.X.obj n) (p : P.obj n),
      f.app n (smulApp G X.X g x, smulApp G P g p) = f.app n (x, p)) :
    ∃! h : (balancedProduct G P).obj X ⟶ Y, ∀ n (x : X.X.obj n) (p : P.obj n),
      h.app n (balancedProduct.mk G P X x p) = f.app n (x, p) := by
  refine ⟨{ app n := TypeCat.ofHom (Quot.lift (f.app n) ?_), naturality n m θ := ?_ }, ?_, ?_⟩
  · rintro x _ ⟨g, rfl⟩
    exact (hf n g x.1 x.2).symm
  · ext ⟨x⟩
    exact f.naturality_apply θ x
  · exact fun n x p => rfl
  · intro h hh
    ext n ⟨x⟩
    exact hh n x.1 x.2

end

/-- For a discrete group acting on two sets the simplices are Mathlib's orbits of the action on
pairs. -/
theorem discrete (Γ S T : Type u) [Group Γ] [MulAction Γ S] [MulAction Γ T] (n : SimplexCategoryᵒᵖ)
    (x y : S × T) :
    balancedProduct.mk (discreteSSet Γ) (discreteSSet T) { X := discreteSSet S } (n := n) x.1 x.2 =
        balancedProduct.mk (discreteSSet Γ) (discreteSSet T) { X := discreteSSet S } y.1 y.2 ↔
      y ∈ MulAction.orbit Γ x :=
  (mk_eq_mk_iff _ _ _ _ _ _ _).trans (exists_congr fun _ => Prod.mk_inj.symm)

end Published2.SimplicialAction.BalancedProductTest
