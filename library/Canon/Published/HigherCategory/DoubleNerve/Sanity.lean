/-
First properties of the nerve of a strict 2-category.
-/
import Canon.Published.HigherCategory.DoubleNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Properties of the double nerve of a strict 2-category

The nerve satisfies the Segal condition in the first direction, its part of index `0` in that
direction is constant, and the cells of index `(1, n)` between two objects form the nerve of the
category of 1-morphisms between them. The face maps of index `1` of the two directions are the
horizontal and the vertical composition of 2-morphisms.
-/

namespace Published.HigherCategory

open CategoryTheory Bicategory Opposite Simplicial ComposableArrows

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Strict B]

/-- The cells of index `(0, n)` are the objects of the 2-category. -/
theorem doubleNerve_zero_obj_bijective (n : SimplexCategoryᵒᵖ) : Function.Bijective
    fun x : B => (mk₀ (C := ChainCategory B n.unop) x : ((doubleNerve B).obj (op ⦋0⦌)).obj n) := by
  refine ⟨fun x y h => ?_, fun c => ?_⟩
  · exact congrArg (fun F : ComposableArrows (ChainCategory B n.unop) 0 => F.obj 0) h
  · obtain ⟨x, rfl⟩ := mk₀_surjective (C := ChainCategory B n.unop) c
    exact ⟨x, rfl⟩

/-- The simplicial set in degree `0` of the first direction is constant. -/
theorem doubleNerve_zero_map_bijective (B : Type u) [Bicategory.{w, v} B] [Strict B]
    {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    Function.Bijective (((doubleNerve B).obj (op ⦋0⦌)).map φ) := by
  have h : ((doubleNerve B).obj (op ⦋0⦌)).map φ ∘
      (fun x : B => mk₀ (C := ChainCategory B m.unop) x) =
      fun x : B => mk₀ (C := ChainCategory B n.unop) x :=
    funext fun x => ComposableArrows.ext₀ rfl
  exact (Function.Bijective.of_comp_iff _ (doubleNerve_zero_obj_bijective (B := B) m)).1
    (h ▸ doubleNerve_zero_obj_bijective n)

/-- The nerve satisfies the Segal condition in the first direction. -/
theorem isStrictSegal_doubleNerve_flip (n : SimplexCategoryᵒᵖ) :
    SSet.IsStrictSegal ((doubleNerve B).flip.obj n) :=
  inferInstanceAs (SSet.IsStrictSegal (nerve (ChainCategory B n.unop)))

/-- A chain of 2-morphisms between 1-morphisms from `x` to `y`, as a cell of index `(1, n)`. -/
def chainCell {x y : B} {n : SimplexCategoryᵒᵖ} (F : (nerve (x ⟶ y)).obj n) :
    ((doubleNerve B).obj (op ⦋1⦌)).obj n :=
  mk₁ (C := ChainCategory B n.unop) (X₀ := x) (X₁ := y) F

/-- The simplicial maps of the nerve of the category of 1-morphisms from `x` to `y` are those of the
second direction. -/
theorem map_chainCell {x y : B} {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (F : (nerve (x ⟶ y)).obj m) :
    ((doubleNerve B).obj (op ⦋1⦌)).map φ (chainCell F) = chainCell ((nerve (x ⟶ y)).map φ F) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The cells of index `(1, n)` are the chains of `n` composable 2-morphisms. -/
theorem chainCell_bijective (n : SimplexCategoryᵒᵖ) : Function.Bijective
    fun F : Σ x y : B, (nerve (x ⟶ y)).obj n => chainCell F.2.2 := by
  refine ⟨?_, fun c => ?_⟩
  · rintro ⟨x, y, F⟩ ⟨x', y', F'⟩ h
    have h₀ : x = x' := congrArg (fun F : ComposableArrows (ChainCategory B n.unop) 1 => F.obj 0) h
    have h₁ : y = y' := congrArg (fun F : ComposableArrows (ChainCategory B n.unop) 1 => F.obj 1) h
    subst h₀ h₁
    have h₂ := ((Arrow.mk_eq_mk_iff _ _).1 (DFunLike.congr_arg ComposableArrows.arrowEquiv h)).2.2
    have h₃ : F = F' := h₂.trans ((Category.id_comp _).trans (Category.comp_id _))
    rw [h₃]
  · obtain ⟨x, y, F, rfl⟩ := mk₁_surjective (C := ChainCategory B n.unop) c
    exact ⟨⟨x, y, F⟩, rfl⟩

/-- The face map of index `1` of the first direction is the horizontal composition. -/
theorem δ_one_hcomp {x y z : B} {f g : x ⟶ y} {h k : y ⟶ z} (α : f ⟶ g) (β : h ⟶ k) :
    ((doubleNerve B).δ 1).app (op ⦋1⦌)
      (mk₂ (C := ChainCategory B ⦋1⦌) (X₀ := x) (X₁ := y) (X₂ := z) (mk₁ α) (mk₁ β)) =
    chainCell (n := op ⦋1⦌) (mk₁ (α ▷ h ≫ g ◁ β)) := by
  exact (nerve.δ₁_mk₂_eq (C := ChainCategory B ⦋1⦌) (X₀ := x) (X₁ := y) (X₂ := z) (mk₁ α)
    (mk₁ β)).trans (congrArg (chainCell (n := op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The face map of index `1` of the second direction is the vertical composition. -/
theorem δ_one_vcomp {x y : B} {f g h : x ⟶ y} (α : f ⟶ g) (β : g ⟶ h) :
    ((doubleNerve B).obj (op ⦋1⦌)).δ 1 (chainCell (n := op ⦋2⦌) (mk₂ α β)) =
    chainCell (n := op ⦋1⦌) (mk₁ (α ≫ β)) :=
  (map_chainCell _ _).trans (congrArg (chainCell (n := op ⦋1⦌)) (nerve.δ₁_mk₂_eq α β))

/-- The degeneracy map of a 1-morphism in the second direction is its identity 2-morphism. -/
theorem σ_zero_chainCell {x y : B} (f : x ⟶ y) :
    ((doubleNerve B).obj (op ⦋1⦌)).σ 0 (chainCell (n := op ⦋0⦌) (mk₀ f)) =
    chainCell (n := op ⦋1⦌) (mk₁ (𝟙 f)) :=
  (map_chainCell _ _).trans (congrArg (chainCell (n := op ⦋1⦌)) (nerve.σ₀_mk₀_eq f))

/-- All cells of index `(1, 1)` are degenerate in the second direction exactly if the 2-category has
no 2-morphisms other than identities. -/
theorem σ_zero_surjective_iff :
    Function.Surjective (((doubleNerve B).obj (op ⦋1⦌)).σ (0 : Fin 1)) ↔ IsLocallyDiscrete B := by
  constructor
  · intro h x y
    have key {f g : x ⟶ y} (α : f ⟶ g) : ∃ e : f = g, α = eqToHom e := by
      obtain ⟨c, hc⟩ := h (chainCell (n := op ⦋1⦌) (mk₁ α))
      obtain ⟨⟨x', y', F⟩, rfl⟩ := (chainCell_bijective (op ⦋0⦌)).2 c
      obtain ⟨k, rfl⟩ := mk₀_surjective F
      have h₁ := (chainCell_bijective (op ⦋1⦌)).1 (a₁ := ⟨x', y', mk₁ (𝟙 k)⟩)
        (a₂ := ⟨x, y, mk₁ α⟩) ((σ_zero_chainCell k).symm.trans hc)
      obtain rfl : x' = x := congrArg Sigma.fst h₁
      have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
      obtain rfl : y' = y := congrArg Sigma.fst h₂
      obtain ⟨hf, hg, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1
        (DFunLike.congr_arg ComposableArrows.arrowEquiv (eq_of_heq (Sigma.mk.inj h₂).2))
      change k = f at hf
      change k = g at hg
      subst hf hg
      exact ⟨rfl, (h₃.trans ((Category.id_comp _).trans (Category.comp_id _))).symm⟩
    refine ⟨fun f g => ⟨fun α β => ?_⟩, fun α => (key α).1⟩
    obtain ⟨rfl, rfl⟩ := key α
    exact (key β).2.symm
  · intro h c
    obtain ⟨⟨x, y, F⟩, rfl⟩ := (chainCell_bijective (op ⦋1⦌)).2 c
    obtain ⟨f, g, α, rfl⟩ := mk₁_surjective F
    obtain rfl := obj_ext_of_isDiscrete α
    refine ⟨chainCell (n := op ⦋0⦌) (mk₀ f), (σ_zero_chainCell f).trans ?_⟩
    rw [Subsingleton.elim α (𝟙 f)]

end General

/-- A category, as a 2-category with identity 2-morphisms, has a nerve whose cells of index `(1, 1)`
are all degenerate in the second direction. -/
theorem σ_zero_surjective_locallyDiscrete (C : Type u) [Category.{v} C] :
    Function.Surjective (((doubleNerve (LocallyDiscrete C)).obj (op ⦋1⦌)).σ (0 : Fin 1)) :=
  σ_zero_surjective_iff.2 inferInstance

/-- The nerve of the 2-category of categories has cells of index `(1, 1)` that are not degenerate in
the second direction. -/
theorem not_σ_zero_surjective_cat :
    ¬ Function.Surjective (((doubleNerve Cat.{0, 0}).obj (op ⦋1⦌)).σ (0 : Fin 1)) := fun h => by
  have α : ((Functor.const (Fin 2)).obj (0 : Fin 2)).toCatHom ⟶
      ((Functor.const (Fin 2)).obj (1 : Fin 2)).toCatHom :=
    NatTrans.toCatHom₂ ((Functor.const (Fin 2)).map (homOfLE zero_le_one))
  have e := (σ_zero_surjective_iff.1 h (Cat.of (Fin 2)) (Cat.of (Fin 2))).eq_of_hom α
  have h₀ : (0 : Fin 2) = 1 := congrArg (fun F => F.toFunctor.obj (0 : Fin 2)) e
  exact absurd h₀ (by decide)

end Published.HigherCategory
