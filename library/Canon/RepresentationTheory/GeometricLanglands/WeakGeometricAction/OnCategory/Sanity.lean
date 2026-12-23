import Canon.RepresentationTheory.GeometricLanglands.WeakGeometricAction.OnCategory

universe v u

noncomputable section

namespace WeakGroupActionSanity

open CategoryTheory MonoidalCategory MonoidalOpposite

/-- The endo-functor `x ↦ g • x` of the discrete category on a set `X` with an action of `G`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
def smulFunctor {G X : Type*} [Group G] [MulAction G X] (g : G) : Discrete X ⥤ Discrete X :=
  Discrete.functor fun x => ⟨g • x⟩

/-- The unit of `G` acts on the discrete category on `X` by a functor isomorphic to the identity.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem smulFunctor_one (G X : Type*) [Group G] [MulAction G X] :
    Nonempty (smulFunctor (X := X) (1 : G) ≅ 𝟭 (Discrete X)) :=
  ⟨Discrete.natIso fun x => eqToIso (by cases x; simp [smulFunctor])⟩

/-- `x ↦ (g * h) • x` is `x ↦ g • (h • x)`, the composite `(h • −) ⋙ (g • −)`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem smulFunctor_mul {G X : Type*} [Group G] [MulAction G X] (g h : G) :
    Nonempty (smulFunctor (X := X) (g * h) ≅ smulFunctor h ⋙ smulFunctor g) :=
  ⟨Discrete.natIso fun x => eqToIso (by cases x; simp [smulFunctor, mul_smul])⟩

/-- The weak action of a group `G` on the discrete category on a set `X` with an action of `G`:
`g` acts by `x ↦ g • x`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
def ofMulAction (G X : Type*) [Group G] [MulAction G X] : WeakGroupAction G (Discrete X) :=
  WeakGroupAction.ofFunctors smulFunctor (smulFunctor_one G X) smulFunctor_mul

/-- The chosen functor of `ofMulAction G X` at `g` sends `x` to `g • x`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem ofMulAction_functor_obj {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    ((ofMulAction G X).functor g).obj ⟨x⟩ = ⟨g • x⟩ := by
  obtain ⟨e⟩ := WeakGroupAction.ofFunctors_functor (smulFunctor (G := G) (X := X))
    (smulFunctor_one G X) smulFunctor_mul g
  exact (Discrete.ext (Discrete.eq_of_hom (e.hom.app ⟨x⟩))).symm

/-- At a named input: the transposition `(0 1)` of `S₃` acting weakly on the discrete category on
`Fin 3` sends `0` to `1`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem perm_functor_swap_obj_zero :
    ((ofMulAction (Equiv.Perm (Fin 3)) (Fin 3)).functor (Equiv.swap 0 1)).obj ⟨0⟩ = ⟨1⟩ := by
  rw [ofMulAction_functor_obj]
  rfl

/-- The trivial weak action acts by functors isomorphic to the identity (a degenerate example).
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem one_functor {Γ : Type*} [Group Γ] {C : Type u} [Category.{v} C] (γ : Γ) :
    Nonempty ((1 : WeakGroupAction Γ C).functor γ ≅ 𝟭 C) := by
  rw [← WeakGroupAction.toSkeleton_mop_eq_iff, WeakGroupAction.toSkeleton_functor]
  rfl

/-- The weak action of `S₃` on the discrete category on `Fin 3` is not the trivial one.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem perm_ne_one : ofMulAction (Equiv.Perm (Fin 3)) (Fin 3) ≠ 1 := by
  intro h
  have h₁ := perm_functor_swap_obj_zero
  rw [h] at h₁
  obtain ⟨e⟩ := one_functor (C := Discrete (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
  have h₂ := Discrete.eq_of_hom (e.hom.app ⟨0⟩)
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

/-- The order of composition matters: in Mathlib's `endofunctorMonoidalCategory`, where
`F ⊗ G = F ⋙ G`, the permutation functors of `S₃` on the discrete category on `Fin 3` form no
homomorphism into the classes, though they form a weak action for `F ⊗ G = F ∘ G`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem not_hom_endofunctorMonoidalCategory :
    letI := endofunctorMonoidalCategory (Discrete (Fin 3))
    ¬ ∃ φ : Equiv.Perm (Fin 3) →* Skeleton (Discrete (Fin 3) ⥤ Discrete (Fin 3)),
      ∀ σ, φ σ = toSkeleton (smulFunctor σ) := by
  let _ := endofunctorMonoidalCategory (Discrete (Fin 3))
  rintro ⟨φ, hφ⟩
  have h := map_mul φ (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [hφ, hφ, hφ, ← Skeleton.toSkeleton_tensorObj, toSkeleton_eq_toSkeleton_iff] at h
  obtain ⟨e⟩ := h
  have h₀ : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) • (0 : Fin 3)) =
      Equiv.swap (1 : Fin 3) 2 • (Equiv.swap (0 : Fin 3) 1 • (0 : Fin 3)) :=
    Discrete.eq_of_hom (e.hom.app ⟨0⟩)
  exact absurd h₀ (by decide)

/-- Invertibility of the acting functors, at a named input: a constant functor of the discrete
category on `Bool` (not an equivalence) is isomorphic to no functor of any weak action.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem isEmpty_const_iso_functor {Γ : Type*} [Group Γ]
    (ρ : WeakGroupAction Γ (Discrete Bool)) (γ : Γ) :
    IsEmpty ((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool) ≅ ρ.functor γ) := by
  refine ⟨fun e => ?_⟩
  have := ρ.functor_isEquivalence γ
  have : ((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool)).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  have h : true = false := Discrete.eq_of_hom
    (((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool)).objObjPreimageIso
      ⟨false⟩).hom
  exact Bool.noConfusion h

/-- A weak action is determined by the isomorphism classes of its functors: two weak actions are
equal exactly when their functors are isomorphic element by element.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem eq_iff_nonempty_iso {Γ : Type*} [Group Γ] {C : Type u} [Category.{v} C]
    (ρ ρ' : WeakGroupAction Γ C) :
    ρ = ρ' ↔ ∀ γ, Nonempty (ρ.functor γ ≅ ρ'.functor γ) := by
  constructor
  · rintro rfl γ
    exact ⟨Iso.refl _⟩
  · intro h
    refine MonoidHom.ext fun γ => Units.ext ?_
    rw [← WeakGroupAction.toSkeleton_functor, ← WeakGroupAction.toSkeleton_functor,
      WeakGroupAction.toSkeleton_mop_eq_iff]
    exact h γ

/-- The shift by `0` is isomorphic to the identity.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem shift_one (C : Type u) [Category.{v} C] [HasShift C ℤ] :
    Nonempty (shiftFunctor C (Multiplicative.toAdd (1 : Multiplicative ℤ)) ≅ 𝟭 C) :=
  ⟨shiftFunctorZero' C (Multiplicative.toAdd 1) toAdd_one⟩

/-- The shift by `a + b` is the shift by `b` followed by the shift by `a`, up to isomorphism.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem shift_mul (C : Type u) [Category.{v} C] [HasShift C ℤ] (a b : Multiplicative ℤ) :
    Nonempty (shiftFunctor C (a * b).toAdd ≅
      shiftFunctor C b.toAdd ⋙ shiftFunctor C a.toAdd) :=
  ⟨shiftFunctorAdd' C b.toAdd a.toAdd (a * b).toAdd (by rw [toAdd_mul, add_comm])⟩

/-- A shift of `C` by `ℤ` gives a weak action of `ℤ`, written multiplicatively: `n` acts by the
shift functor `[n]`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
def ofShift (C : Type u) [Category.{v} C] [HasShift C ℤ] :
    WeakGroupAction (Multiplicative ℤ) C :=
  WeakGroupAction.ofFunctors (fun n => shiftFunctor C n.toAdd) (shift_one C) (shift_mul C)

/-- The shift weak action acts by the shift functors: `(ofShift C).functor n ≅ [n]`.
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem ofShift_functor (C : Type u) [Category.{v} C] [HasShift C ℤ] (n : Multiplicative ℤ) :
    Nonempty ((ofShift C).functor n ≅ shiftFunctor C n.toAdd) := by
  obtain ⟨e⟩ := WeakGroupAction.ofFunctors_functor (fun n : Multiplicative ℤ =>
    shiftFunctor C n.toAdd) (shift_one C) (shift_mul C) n
  exact ⟨e.symm⟩

end WeakGroupActionSanity
