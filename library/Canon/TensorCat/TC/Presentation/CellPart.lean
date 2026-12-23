/-
The part of a functor from Segal's category to multiple simplicial spaces on given objects and
1-morphisms.
-/
import Canon.HigherCat.Adjoints
import Canon.HigherCat.Gamma
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The part on given objects and 1-morphisms

Let `A` be a functor from Segal's category `Γ` to n-uple simplicial spaces.  A class of objects and
a class of 1-morphisms of `A⟨1⟩` cut out of `A` the simplices all of whose objects and 1-morphisms
belong to the two classes, with all the higher morphisms between these.

## Main definitions

* `ComparisonTheorems.TCPresentation.cellPart A P₀ P₁`: the part of `A` on the objects with the property
  `P₀` and the 1-morphisms with the property `P₁`.
* `ComparisonTheorems.TCPresentation.cellPart.inclusion A P₀ P₁`: its inclusion into `A`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace ComparisonTheorems.TCPresentation

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  (P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop)
  (P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop)

/-- The part of the level `m` of `A⟨k⟩` that is kept: the simplices all of whose objects have
the property `P₀` and all of whose 1-morphisms have the property `P₁`.  These are cut out of a
simplex by a morphism `⟨k⟩ ⟶ ⟨1⟩` of `Γ`, a vertex of the simplex and a morphism to `m` from the
multi-index `(0, …, 0)`, for an object, or `(1, 0, …, 0)`, for a 1-morphism. -/
def cellPart.level (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    ((A.obj k).obj m).Subcomplex where
  obj Δ := {s | ∀ (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (v : ⦋0⦌ ⟶ Δ.unop),
    (∀ g : zeroIndex n ⟶ m.unop, P₀ (((A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
      (((A.obj k).obj m).map v.op s))) ∧
    ∀ g : (cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌) ⟶ m.unop,
      P₁ (((A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
        (((A.obj k).obj m).map v.op s))}
  map f s hs φ v := by
    have h : ((A.obj k).obj m).map v.op (((A.obj k).obj m).map f s) =
        ((A.obj k).obj m).map (v ≫ f.unop).op s := by
      rw [op_comp, Functor.map_comp]
      rfl
    rw [h]
    exact hs φ (v ≫ f.unop)

/-- The maps of `A⟨k⟩` between its levels send kept simplices to kept simplices. -/
theorem cellPart.range_index_le (k : SegalGamma) {m m' : (Fin n → SimplexCategory)ᵒᵖ} (h : m ⟶ m') :
    SSet.Subcomplex.range ((cellPart.level A P₀ P₁ k m).ι ≫ (A.obj k).map h) ≤
      cellPart.level A P₀ P₁ k m' := by
  rintro Δ _ ⟨s, rfl⟩ φ v
  have e {i : Fin n → SimplexCategory} (g : i ⟶ m'.unop) :
      ((A.map φ).app m' ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (((A.obj k).obj m').map v.op (((A.obj k).map h).app Δ s.1)) =
        ((A.map φ).app m ≫ (A.obj (1 : ℕ)).map (g ≫ h.unop).op).app (op ⦋0⦌)
          (((A.obj k).obj m).map v.op s.1) := by
    have h' : (A.obj k).map h ≫ (A.map φ).app m' ≫ (A.obj (1 : ℕ)).map g.op =
        (A.map φ).app m ≫ (A.obj (1 : ℕ)).map (g ≫ h.unop).op := by
      rw [op_comp, Functor.map_comp, (A.map φ).naturality_assoc]
      rfl
    rw [← h', ← NatTrans.naturality_apply]
    rfl
  exact ⟨fun g => (congrArg P₀ (e g)).mpr ((s.2 φ v).1 (g ≫ h.unop)),
    fun g => (congrArg P₁ (e g)).mpr ((s.2 φ v).2 (g ≫ h.unop))⟩

/-- The maps that `A` assigns to the morphisms of `Γ` send kept simplices to kept simplices. -/
theorem cellPart.range_gamma_le {k k' : SegalGamma} (ψ : k ⟶ k')
    (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((cellPart.level A P₀ P₁ k m).ι ≫ (A.map ψ).app m) ≤
      cellPart.level A P₀ P₁ k' m := by
  rintro Δ _ ⟨s, rfl⟩ φ v
  have e {i : Fin n → SimplexCategory} (g : i ⟶ m.unop) :
      ((A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (((A.obj k').obj m).map v.op (((A.map ψ).app m).app Δ s.1)) =
        ((A.map (ψ ≫ φ)).app m ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (((A.obj k).obj m).map v.op s.1) := by
    rw [A.map_comp, ← NatTrans.naturality_apply]
    rfl
  exact ⟨fun g => (congrArg P₀ (e g)).mpr ((s.2 (ψ ≫ φ) v).1 g),
    fun g => (congrArg P₁ (e g)).mpr ((s.2 (ψ ≫ φ) v).2 g)⟩

/-- The *part of `A` on the objects with the property `P₀` and the 1-morphisms with the property
`P₁`*: the functor from `Γ` to n-uple simplicial spaces whose value at `⟨k⟩` has, at each
multi-index, the simplices of `A⟨k⟩` all of whose objects have the property `P₀` and all of whose
1-morphisms have the property `P₁`, with the maps of `A`.  The objects and the 1-morphisms of a
simplex of `A⟨k⟩` are read in `A⟨1⟩` through all the morphisms `⟨k⟩ ⟶ ⟨1⟩` of `Γ`. -/
def cellPart : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj k :=
    { obj := fun m => (cellPart.level A P₀ P₁ k m : SSet.{u})
      map := fun h => SSet.Subcomplex.lift _ (cellPart.range_index_le A P₀ P₁ k h)
      map_id := fun m => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((A.obj k).map_id m))
      map_comp := fun h h' => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((A.obj k).map_comp h h')) }
  map ψ :=
    { app := fun m => SSet.Subcomplex.lift _ (cellPart.range_gamma_le A P₀ P₁ ψ m)
      naturality := fun m m' h => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((A.map ψ).naturality h)) }
  map_id k := by
    ext m Δ s
    exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s.1) (A.map_id k))
  map_comp ψ ψ' := by
    ext m Δ s
    exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s.1) (A.map_comp ψ ψ'))

/-- The inclusion of the part of `A` on given objects and 1-morphisms into `A`. -/
def cellPart.inclusion : cellPart A P₀ P₁ ⟶ A where
  app k :=
    { app := fun m => (cellPart.level A P₀ P₁ k m).ι
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end ComparisonTheorems.TCPresentation
