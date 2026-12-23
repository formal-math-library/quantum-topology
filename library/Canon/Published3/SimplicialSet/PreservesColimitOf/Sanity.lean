/-
Tests for the preservation of the colimit of a diagram.
-/
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.Links3.InfinityCat.FilteredColimits
import Canon.Published3.SimplicialSet.PreservesColimitOf

/-!
# Tests for `Published3.PreservesColimitOf`

* A map preserves the colimits of a shape exactly when it preserves the colimit of every diagram of
  this shape.
* The identity preserves the colimit of every diagram, and a composite preserves the colimit of `p`
  if the first map does and the second preserves the colimit of the image of `p`.
* The map of nerves of a monotone map `g` preserves the colimit of `p` exactly when `g` preserves
  the least upper bound of the vertices of `p`.
* Example: the map that tells whether a set of truth values is everything preserves the union of a
  pair of sets exactly when this union is not everything, or one of the two sets is; so it depends
  on the diagram, not only on its shape.
* A functor of quasicategories preserves small filtered colimits exactly when it preserves the
  colimits of all diagrams of small filtered shape.
-/

namespace Published3.PreservesColimitOfSanity

universe w u

open CategoryTheory MonoidalCategory Simplicial SSet Opposite InfinityCat

variable {K C D E : SSet.{u}} {P Q : Type u} [Preorder P] [Preorder Q]

/-- A map preserves the colimits of a shape exactly when it preserves the colimit of every diagram
of this shape. -/
theorem preservesColimitsOfShape_iff (F : C ⟶ D) :
    PreservesColimitsOfShape K F ↔ ∀ p : K ⟶ C, PreservesColimitOf p F :=
  ⟨fun H _ h x _ hh ↦ H h x hh, fun H h x hh ↦ H _ h x rfl hh⟩

/-- The identity preserves the colimit of every diagram. -/
theorem preservesColimitOf_id (p : K ⟶ C) : PreservesColimitOf p (𝟙 C) := fun h x _ hh ↦ by
  simpa using hh

/-- A composite preserves the colimit of `p` if the first map does and the second preserves the
colimit of the image of `p`. -/
theorem preservesColimitOf_comp {p : K ⟶ C} {F : C ⟶ D} {G : D ⟶ E} (hF : PreservesColimitOf p F)
    (hG : PreservesColimitOf (p ≫ F) G) : PreservesColimitOf p (F ≫ G) := by
  rintro h x rfl hh
  simpa using hG _ _ (Category.assoc _ _ _).symm (hF h x rfl hh)

/-- The map of nerves of a monotone map `g` preserves the colimit of `p` exactly when `g` preserves
the least upper bound of the vertices of `p`. -/
theorem preservesColimitOf_nerveMap_iff {g : P → Q} (hg : Monotone g) (p : K ⟶ nerve P) :
    PreservesColimitOf p (nerveMap hg.functor) ↔
      ∀ x, IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x →
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ g (nerveEquiv (p.app _ k))) (g x) := by
  have hF (x : P) : (nerveMap hg.functor).app (op ⦋0⦌) (nerveEquiv.symm x) =
    nerveEquiv.symm (g x) := nerveMap_app_mk₀ hg.functor x
  constructor
  · intro H x hx
    obtain ⟨h, rfl, hh⟩ := exists_isColimitCocone_nerve p x hx
    have := H h _ rfl hh
    rw [hF, isColimitCocone_nerve_iff] at this
    exact this.2
  · rintro H h x rfl hh
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    rw [isColimitCocone_nerve_iff] at hh
    rw [hF, isColimitCocone_nerve_iff]
    refine ⟨?_, H x hh.2⟩
    rw [← Category.assoc, hh.1]
    exact (const_comp _ _).trans (congrArg const (hF x))

/-- The diagram of shape two points given by a pair of elements of a preorder. -/
def pair {P : Type} [Preorder P] (f : Bool → P) :
    (Functor.const SimplexCategoryᵒᵖ).obj Bool ⟶ nerve P :=
  nerveHomMk f fun _ ↦ le_rfl

/-- The map that tells whether a set of truth values is everything preserves the union of a pair of
sets exactly when this union is not everything, or one of the two sets is. -/
theorem preservesColimitOf_pair_iff (hg : Monotone fun s : Finset Bool ↦ decide (s = Finset.univ))
    (f : Bool → Finset Bool) :
    PreservesColimitOf (pair f) (nerveMap hg.functor) ↔
      (f false ∪ f true = Finset.univ → f false = Finset.univ ∨ f true = Finset.univ) := by
  have hp (k : Bool) : nerveEquiv ((pair f).app (op ⦋0⦌) k) = f k :=
    (congrArg nerveEquiv (nerveHomMk_app_zero _ _ _)).trans (nerveEquiv.apply_symm_apply _)
  have hr {Q : Type} [SemilatticeSup Q] (u : Bool → Q) (x : Q) :
      IsLUB (Set.range u) x ↔ u false ⊔ u true = x := by
    rw [← Set.image_univ, Bool.univ_eq, Set.image_pair]
    exact ⟨fun h ↦ isLUB_pair.unique h, fun h ↦ h ▸ isLUB_pair⟩
  refine (preservesColimitOf_nerveMap_iff hg _).trans ?_
  have e : ∀ x, (IsLUB (Set.range f) x → IsLUB (Set.range fun k ↦ decide (f k = Finset.univ))
      (decide (x = Finset.univ))) ↔ (f false ∪ f true = x → (decide (f false = Finset.univ) ||
        decide (f true = Finset.univ)) = decide (x = Finset.univ)) := fun x ↦
    imp_congr (hr f x) (hr (fun k ↦ decide (f k = Finset.univ)) _)
  refine Iff.trans (forall_congr' fun x ↦ iff_of_eq ?_) ((forall_congr' e).trans ?_)
  · exact congrArg (fun u : Bool → Finset Bool ↦ IsLUB (Set.range u) x →
      IsLUB (Set.range fun k ↦ decide (u k = Finset.univ)) (decide (x = Finset.univ))) (funext hp)
  · refine forall_eq'.trans ?_
    by_cases h₀ : f false = Finset.univ <;> by_cases h₁ : f true = Finset.univ <;>
      simp [h₀, h₁, -Fintype.univ_bool]

/-- A functor of quasicategories preserves small filtered colimits exactly when it preserves the
colimits of all diagrams of small filtered shape. -/
theorem preservesFilteredColimits_iff_forall [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    PreservesFilteredColimits.{w} F ↔ ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → ∀ p : K ⟶ C, PreservesColimitOf p F :=
  preservesFilteredColimits_iff F

end Published3.PreservesColimitOfSanity
