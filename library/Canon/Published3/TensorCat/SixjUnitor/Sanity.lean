import Canon.Published3.TensorCat.SixjUnitor
import Canon.Published3.TensorCat.SixjAssociator.Sanity

/-!
# Tests for the unit object of a system of 6j-symbols

* `Values`: the unit object has dimension one at the vacuum label and zero elsewhere; the unit
  isomorphisms on pure tensors.
* `Laws`: the unit isomorphisms are natural isomorphisms and satisfy the triangle equation.
-/

namespace Published3.SixjUnitorSanity

universe u w

open CategoryTheory TensorProduct SixjSymbols SixjProductMapSanity SixjAssociatorSanity

noncomputable section

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

section Values

variable (D) in
/-- The vector `1` of the unit object at the vacuum label. -/
def vacuum : (tensorUnit D).space D.one :=
  fun _ => 1

/-- The unit object is a line at the vacuum label and zero elsewhere. -/
theorem finrank_tensorUnit (a : M) :
    Module.finrank k ((tensorUnit D).space a) = if a = D.one then 1 else 0 := by
  change Module.finrank k (ULift.{w} (PLift (a = D.one)) → k) = _
  split_ifs with h
  · have : Unique (ULift.{w} (PLift (a = D.one))) := ⟨⟨⟨⟨h⟩⟩⟩, fun _ => rfl⟩
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  · have : IsEmpty (ULift.{w} (PLift (a = D.one))) := ⟨fun x => h x.down.down⟩
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]

/-- Every vector of the unit object at the vacuum label is a multiple of the vector `1`. -/
theorem eq_smul_vacuum (s : (tensorUnit D).space D.one) : s = vacuumCoord D s • vacuum D :=
  funext fun _ => (mul_one _).symm

/-- The unit object is zero at the other labels. -/
theorem eq_zero_of_ne {a : M} (h : a ≠ D.one) (s : (tensorUnit D).space a) : s = 0 :=
  funext fun h' => absurd h'.down.down h

/-- The left unit isomorphism sends `1 ⊗ x` to `x`. -/
theorem leftUnitorHom_split (A : D.Cat) {c : M} (x : A.space c) :
    leftUnitorHom A c (split (D.unitR c) (vacuum D ⊗ₜ x)) = x := by
  change TensorProduct.lift _ (DirectSum.component k (Σ a b, D.V a b c) _ ⟨D.one, c, D.unitR c⟩
    (DirectSum.lof k (Σ a b, D.V a b c)
      (fun p => (tensorUnit D).space p.1 ⊗[k] A.space p.2.1)
      ⟨D.one, c, D.unitR c⟩ (vacuum D ⊗ₜ x))) = x
  rw [DirectSum.component.lof_self, TensorProduct.lift.tmul]
  change (1 : k) • x = x
  exact one_smul k x

/-- The right unit isomorphism sends `x ⊗ 1` to `x`. -/
theorem rightUnitorHom_split (A : D.Cat) {c : M} (x : A.space c) :
    rightUnitorHom A c (split (D.unitL c) (x ⊗ₜ vacuum D)) = x := by
  change TensorProduct.lift _ (DirectSum.component k (Σ a b, D.V a b c) _ ⟨c, D.one, D.unitL c⟩
    (DirectSum.lof k (Σ a b, D.V a b c)
      (fun p => A.space p.1 ⊗[k] (tensorUnit D).space p.2.1)
      ⟨c, D.one, D.unitL c⟩ (x ⊗ₜ vacuum D))) = x
  rw [DirectSum.component.lof_self, TensorProduct.lift.tmul]
  change (1 : k) • x = x
  exact one_smul k x

theorem unit_split_ext {A : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj (tensorUnit D) A).space c →ₗ[k] N}
    (h : ∀ x : A.space c, f (split (D.unitR c) (vacuum D ⊗ₜ x)) =
      g (split (D.unitR c) (vacuum D ⊗ₜ x))) : f = g := by
  refine split_ext fun a b ξ s x => ?_
  by_cases ha : a = D.one
  · subst ha
    obtain rfl := D.vacuum_left b c ξ
    rw [D.unitR_unique b ξ, eq_smul_vacuum s, ← TensorProduct.smul_tmul', map_smul, map_smul,
      map_smul, h]
  · rw [eq_zero_of_ne ha s, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

theorem split_unit_ext {A : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj A (tensorUnit D)).space c →ₗ[k] N}
    (h : ∀ x : A.space c, f (split (D.unitL c) (x ⊗ₜ vacuum D)) =
      g (split (D.unitL c) (x ⊗ₜ vacuum D))) : f = g := by
  refine split_ext fun a b ξ x s => ?_
  by_cases hb : b = D.one
  · subst hb
    obtain rfl := D.vacuum_right a c ξ
    rw [D.unitL_unique a ξ, eq_smul_vacuum s, TensorProduct.tmul_smul, map_smul, map_smul,
      map_smul, h]
  · rw [eq_zero_of_ne hb s, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

end Values

section Laws

/-- The two maps between `𝟙 ⊗ A` and `A` are inverse to each other. -/
theorem leftUnitor_inverse (A : D.Cat) :
    leftUnitorHom A ≫ leftUnitorInv A = 𝟙 _ ∧ leftUnitorInv A ≫ leftUnitorHom A = 𝟙 _ :=
  ⟨funext fun c => unit_split_ext fun x => congrArg (leftUnitorInv A c) (leftUnitorHom_split A x),
    funext fun _ => LinearMap.ext fun x => leftUnitorHom_split A x⟩

/-- The two maps between `A ⊗ 𝟙` and `A` are inverse to each other. -/
theorem rightUnitor_inverse (A : D.Cat) :
    rightUnitorHom A ≫ rightUnitorInv A = 𝟙 _ ∧ rightUnitorInv A ≫ rightUnitorHom A = 𝟙 _ :=
  ⟨funext fun c => split_unit_ext fun x => congrArg (rightUnitorInv A c) (rightUnitorHom_split A x),
    funext fun _ => LinearMap.ext fun x => rightUnitorHom_split A x⟩

theorem leftUnitorHom_naturality {A B : D.Cat} (f : A ⟶ B) :
    tensorHom (𝟙 (tensorUnit D)) f ≫ leftUnitorHom B = leftUnitorHom A ≫ f :=
  funext fun c => unit_split_ext fun x => by
    rw [SixjAssociatorSanity.comp_apply, SixjAssociatorSanity.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, tensorHom_split, leftUnitorHom_split A]
    exact leftUnitorHom_split B _

theorem rightUnitorHom_naturality {A B : D.Cat} (f : A ⟶ B) :
    tensorHom f (𝟙 (tensorUnit D)) ≫ rightUnitorHom B = rightUnitorHom A ≫ f :=
  funext fun c => split_unit_ext fun x => by
    rw [SixjAssociatorSanity.comp_apply, SixjAssociatorSanity.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, tensorHom_split, rightUnitorHom_split A]
    exact rightUnitorHom_split B _

/-- The triangle equation of the associativity and unit isomorphisms. -/
theorem associatorHom_triangle (A B : D.Cat) :
    associatorHom A (tensorUnit D) B ≫ tensorHom (𝟙 A) (leftUnitorHom B) =
      tensorHom (rightUnitorHom A) (𝟙 B) := by
  refine funext fun u => split_ext fun e c η t y => ?_
  have key : (TensorProduct.curry ((associatorHom A (tensorUnit D) B ≫
        tensorHom (𝟙 A) (leftUnitorHom B)) u ∘ₗ split η)).flip y =
      (TensorProduct.curry (tensorHom (rightUnitorHom A) (𝟙 B) u ∘ₗ split η)).flip y := by
    refine split_unit_ext fun x => ?_
    change tensorHom (𝟙 A) (leftUnitorHom B) u (associatorHom A (tensorUnit D) B u
      (split η (split (D.unitL e) (x ⊗ₜ vacuum D) ⊗ₜ y))) =
      tensorHom (rightUnitorHom A) (𝟙 B) u (split η (split (D.unitL e) (x ⊗ₜ vacuum D) ⊗ₜ y))
    rw [associatorHom_split, tensorHom_split, rightUnitorHom_split, map_sum, Fintype.sum_sigma,
      Finset.sum_eq_single c]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single η]
      · rw [Finset.sum_eq_single (D.unitR c) (fun ζ _ h => absurd (D.unitR_unique c ζ) h)
          (fun h => absurd (Finset.mem_univ _) h), D.triangle, if_pos rfl, one_smul,
          tensorHom_split, leftUnitorHom_split]
        rfl
      · intro ψ _ hψ
        refine Finset.sum_eq_zero fun ζ _ => ?_
        rw [D.unitR_unique c ζ, D.triangle, if_neg (Ne.symm hψ), zero_smul, map_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun f _ hf => Finset.sum_eq_zero fun r _ => absurd (D.vacuum_left c f r.2).symm hf
    · exact fun h => absurd (Finset.mem_univ _) h
  exact LinearMap.congr_fun key t

end Laws

end

end Published3.SixjUnitorSanity
