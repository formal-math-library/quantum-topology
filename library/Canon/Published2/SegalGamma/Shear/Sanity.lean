import Canon.Published2.SegalGamma.Shear
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.DiscreteBinaryProduct
import Mathlib.Algebra.Group.Int.Defs

/-!
# Tests of the shear map of a Γ-space

* The components of the shear map: the projection onto the first element, and the map induced by
  the one map `⟨2⟩ → ⟨1⟩` that sends only the base point to the base point. The shear map is
  natural in the `Γ`-space.
* On the `Γ`-space of a commutative monoid it is `(a, b) ↦ (a, a + b)`, and it is a weak homotopy
  equivalence exactly when the monoid is a group: so it is for the integers, and not for the
  natural numbers.
* On a constant `Γ`-space it is the diagonal.
-/

namespace Published2.SegalGamma.ShearTest

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat

variable (X Y : HigherCat.SegalGamma ⥤ SSet.{u})

/-- The first component is induced by the map `⟨2⟩ → ⟨1⟩` that singles out the first element. -/
theorem shear_fst : shear X ≫ fst _ _ = X.map (SegalGamma.segalMorphism 2 0) := by
  refine (lift_fst _ _).trans (congrArg X.map ?_)
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  revert j
  decide

/-- The second component is induced by every map `⟨2⟩ → ⟨1⟩` that sends only the base point to
the base point. -/
theorem shear_snd (f : @Quiver.Hom HigherCat.SegalGamma _ (2 : ℕ) (1 : ℕ))
    (h₁ : f.hom.toFun 1 = 1) (h₂ : f.hom.toFun 2 = 1) : shear X ≫ snd _ _ = X.map f := by
  refine (lift_snd _ _).trans (congrArg X.map ?_)
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  have h₀ : f.hom.toFun 0 = 0 := f.hom.map_point
  fin_cases j
  · exact h₀.symm
  · exact h₁.symm
  · exact h₂.symm

/-- The shear map is natural in the `Γ`-space. -/
theorem shear_naturality {X Y : HigherCat.SegalGamma ⥤ SSet.{u}} (φ : X ⟶ Y) :
    φ.app (2 : ℕ) ≫ shear Y = shear X ≫ (φ.app (1 : ℕ) ⊗ₘ φ.app (1 : ℕ)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [shear, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
    exact (φ.naturality _).symm
  · simp only [shear, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    exact (φ.naturality _).symm

/-- On a constant `Γ`-space the shear map is the diagonal. -/
theorem shear_const (K : SSet.{u}) :
    shear ((Functor.const HigherCat.SegalGamma).obj K) = lift (𝟙 K) (𝟙 K) :=
  rfl

/-! ### Commutative monoids -/

/-- Segal's `Γ`-space of a commutative monoid `M`: its value at `⟨m⟩` is the discrete space of the
`m`-tuples of elements of `M`. -/
abbrev monoidSpace (M : Type u) [AddCommMonoid M] : HigherCat.SegalGamma ⥤ SSet.{u} :=
  gammaSet.obj (AddCommMonCat.of M) ⋙ discrete

variable (M : Type u) [AddCommMonoid M]

private theorem push_collapse (a : Fin 2 → M) :
    gammaPush (SegalGamma.collapseLeft 1 1).hom.toFun a = fun _ => a 0 := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Fin.sum_univ_two _).trans ?_
  have h₁ : (SegalGamma.collapseLeft 1 1).hom.toFun (0 : Fin 2).succ = (0 : Fin 1).succ := rfl
  have h₂ : (SegalGamma.collapseLeft 1 1).hom.toFun (1 : Fin 2).succ ≠ (0 : Fin 1).succ := by
    decide
  rw [if_pos h₁, if_neg h₂, add_zero]

private theorem push_fold (a : Fin 2 → M) :
    gammaPush (SegalGamma.foldMorphism 2).hom.toFun a = fun _ => a 0 + a 1 := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Fin.sum_univ_two _).trans ?_
  have h₁ : (SegalGamma.foldMorphism 2).hom.toFun (0 : Fin 2).succ = (0 : Fin 1).succ := rfl
  have h₂ : (SegalGamma.foldMorphism 2).hom.toFun (1 : Fin 2).succ = (0 : Fin 1).succ := rfl
  rw [if_pos h₁, if_pos h₂]

/-- On the `Γ`-space of a commutative monoid the shear map sends a pair `(a, b)` to
`(a, a + b)`. -/
theorem shear_monoidSpace_apply (c : SimplexCategoryᵒᵖ) (a : Fin 2 → M) :
    (shear (monoidSpace M)).app c a = ((fun _ => a 0, fun _ => a 0 + a 1) :
      (Fin 1 → M) × (Fin 1 → M)) :=
  Prod.ext (push_collapse M a) (push_fold M a)

/-- On the `Γ`-space of a commutative monoid the shear map is a weak homotopy equivalence exactly
when every element of the monoid has an inverse. -/
theorem isWeakEquivalence_shear_monoidSpace_iff :
    IsWeakEquivalence (shear (monoidSpace M)) ↔ ∀ a : M, ∃ b, a + b = 0 := by
  refine (isWeakEquivalence_lift_discrete_map_iff (S := Fin 2 → M) (T₁ := Fin 1 → M)
    (T₂ := Fin 1 → M) (gammaPush (SegalGamma.collapseLeft 1 1).hom.toFun)
    (gammaPush (SegalGamma.foldMorphism 2).hom.toFun)).trans ?_
  have e : (fun a : Fin 2 → M => (gammaPush (SegalGamma.collapseLeft 1 1).hom.toFun a,
      gammaPush (SegalGamma.foldMorphism 2).hom.toFun a)) =
      fun a => (fun _ => a 0, fun _ => a 0 + a 1) :=
    funext fun a => Prod.ext (push_collapse M a) (push_fold M a)
  rw [e]
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := h.2 (fun _ => a, fun _ => 0)
    have h₀ : x 0 = a := congrFun (congrArg Prod.fst hx) 0
    have h₁ : x 0 + x 1 = 0 := congrFun (congrArg Prod.snd hx) 0
    exact ⟨x 1, h₀ ▸ h₁⟩
  · intro h
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · have h₀ : x 0 = y 0 := congrFun (congrArg Prod.fst hxy) 0
      have h₁ : x 0 + x 1 = y 0 + y 1 := congrFun (congrArg Prod.snd hxy) 0
      obtain ⟨b, hb⟩ := h (x 0)
      have h₂ : x 1 = y 1 := by
        rw [← h₀] at h₁
        have h₃ := congrArg (b + ·) h₁
        simpa only [← add_assoc, add_comm b (x 0), hb, zero_add] using h₃
      funext i
      fin_cases i
      · exact h₀
      · exact h₂
    · obtain ⟨b, hb⟩ := h (p.1 0)
      refine ⟨![p.1 0, b + p.2 0], Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        change p.1 0 + (b + p.2 0) = p.2 0
        rw [← add_assoc, hb, zero_add]

/-- For the integers the shear map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_shear_int : IsWeakEquivalence (shear (monoidSpace ℤ)) :=
  (isWeakEquivalence_shear_monoidSpace_iff ℤ).2 fun a => ⟨-a, add_neg_cancel a⟩

/-- For the natural numbers, a special `Γ`-space as well, the shear map is no weak homotopy
equivalence. -/
theorem not_isWeakEquivalence_shear_nat : ¬ IsWeakEquivalence (shear (monoidSpace ℕ)) := by
  rw [isWeakEquivalence_shear_monoidSpace_iff]
  intro h
  obtain ⟨b, hb⟩ := h 1
  omega

end Published2.SegalGamma.ShearTest
