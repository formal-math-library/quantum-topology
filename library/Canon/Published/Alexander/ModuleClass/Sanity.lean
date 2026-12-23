import Canon.Published.Alexander.ModuleClass
import Canon.Published.Alexander.Witnesses.TrefoilGroup

/-!
# Tests for the classes in the Alexander module
-/

namespace Published.Alexander.Module.Sanity

open LaurentPolynomial

variable {G : Type*} [Group G]

/-- Every element of the Alexander module is the class of an element of the kernel. -/
theorem surjective_mk (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    Function.Surjective (mk φ hφ) :=
  QuotientGroup.mk_surjective (s := commutator φ.ker)

/-- The class of an element of the kernel is zero exactly when the element is a product of
commutators of elements of the kernel. -/
theorem mk_eq_zero_iff (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (k : φ.ker) :
    mk φ hφ (.ofMul k) = 0 ↔ k ∈ commutator φ.ker :=
  QuotientGroup.eq_one_iff k

/-- The homomorphism that a homomorphism `f` from the kernel to a commutative group induces on the
abelianised kernel sends the class of `k` to `f k`. -/
theorem abelianizationLift_mk (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) {A : Type*}
    [CommGroup A] (f : φ.ker →* A) (k : φ.ker) :
    Abelianization.lift f (Additive.toMul (α := Abelianization φ.ker) (mk φ hφ (.ofMul k))) = f k :=
  rfl

/-- The power `T ^ φ g` sends the class of an element `k` of the kernel to the class of
`g * k * g⁻¹`. -/
theorem smul_mk (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (g : G) (k : φ.ker) :
    (T (φ g).toAdd : ℤ[T;T⁻¹]) • mk φ hφ (.ofMul k) =
      mk φ hφ (.ofMul ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩) := by
  change AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization φ.ker))) ℤ
    (Alexander.deckAction φ hφ) (T (φ g).toAdd) (Additive.ofMul (Abelianization.of k)) = _
  have h : (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ g) = QuotientGroup.mk g :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [T, AddMonoidAlgebra.lift_single, one_smul, ofAdd_toAdd, Alexander.deckAction,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, h]
  rfl

/-- In the Alexander module of the group `⟨x, y | x y x = y x y⟩` of the trefoil, the polynomial
`T ^ 2 - T + 1` kills the class of `x y⁻¹`. -/
theorem smul_mk_trefoil :
    (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) •
      mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient) = 0 := by
  have h1 := smul_mk Trefoil.degree Trefoil.degree_surjective (.of 1) Trefoil.quotient
  have h2 := smul_mk Trefoil.degree Trefoil.degree_surjective (.of 1 ^ 2) Trefoil.quotient
  rw [map_pow, Trefoil.degree_of, ← ofAdd_nsmul] at h2
  rw [Trefoil.degree_of] at h1
  rw [add_smul, sub_smul, one_smul]
  refine (congrArg₂ (· - · + _) h2 h1).trans ?_
  rw [← map_sub, ← map_add]
  refine (congrArg (mk _ _) ?_).trans (map_zero _)
  exact (congrArg (· * _) (div_eq_mul_inv (G := Trefoil.degree.ker) _ _)).trans
    Trefoil.conj_quotient

/-- In the Alexander module of the group of the trefoil, the class of `x y⁻¹` is not zero. -/
theorem mk_trefoil_ne_zero :
    mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient) ≠ 0 := by
  intro h
  let _ : Module ℤ[T;T⁻¹] (ZMod 3) :=
    Module.compHom (ZMod 3) (eval₂ (Int.castRingHom (ZMod 3)) (-1))
  obtain ⟨ρ, hρ, h1⟩ := Trefoil.exists_semidirectProduct (m := (1 : ZMod 3)) (by
    change eval₂ (Int.castRingHom (ZMod 3)) (-1) (T 2 - T 1 + 1) * 1 = 0
    simp
    decide)
  have h2 := abelianizationLift_mk Trefoil.degree Trefoil.degree_surjective
    (Trefoil.kerLeft ρ hρ) Trefoil.quotient
  rw [h] at h2
  have h3 : (1 : Multiplicative (ZMod 3)) = .ofAdd 1 := (map_one _).symm.trans (h2.trans h1)
  exact absurd h3 (by decide)

end Published.Alexander.Module.Sanity
