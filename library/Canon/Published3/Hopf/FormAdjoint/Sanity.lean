/-
Tests for the adjoints for sesquilinear forms.
-/
import Canon.Published3.Hopf.FormAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Tests for the adjoints for sesquilinear forms

* The adjoint of a linear map has the stated property, which determines it.  For the inner products
  of finite-dimensional Hilbert spaces and for a bilinear form on one space it is Mathlib's adjoint.
* For forms that are hermitian up to a twist it is the adjoint for the exchanged arguments,
  conjugated by the twists.
* The adjoints of homomorphisms are a dagger: they respect identities, reverse composites, are
  antilinear, and `f†† = f` for forms that are hermitian up to a natural twist.
-/

namespace Published3.FormAdjointSanity

open CategoryTheory

section Linear

variable {k V W : Type*} [Field k] {I : k →+* k} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] {G : V →ₛₗ[I] V →ₗ[k] k}
  {hG : G.Nondegenerate} {K : W →ₛₗ[I] W →ₗ[k] k} {f : V →ₗ[k] W}

/-- `⟨x, f†(y)⟩ = ⟨f(x), y⟩`. -/
theorem form_formAdjoint (x : V) (y : W) : G x (formAdjoint hG K f y) = K (f x) y :=
  (FormAdjoint.existsUnique_adjoint hG K f).choose_spec.1 x y

/-- The adjoint is the only linear map with this property. -/
theorem eq_formAdjoint {g : W →ₗ[k] V} (h : ∀ x y, G x (g y) = K (f x) y) :
    g = formAdjoint hG K f :=
  (FormAdjoint.existsUnique_adjoint hG K f).choose_spec.2 g h

/-- If the forms are hermitian up to the twists `θ` and `η`, then `f† = θ⁻¹ f* η` for the linear map
`f*` with `⟨f*(y), x⟩ = ⟨y, f(x)⟩`. -/
theorem formAdjoint_eq_twist {θ : V ≃ₗ[k] V} {η : W ≃ₗ[k] W}
    (hθ : ∀ x y, I (G y x) = G x (θ.symm y)) (hη : ∀ x y, I (K y x) = K x (η.symm y))
    {g : W →ₗ[k] V} (hg : ∀ x y, G (g y) x = K y (f x)) :
    formAdjoint hG K f = θ.symm.toLinearMap ∘ₗ g ∘ₗ η.toLinearMap := by
  refine (eq_formAdjoint fun x y => ?_).symm
  change G x (θ.symm (g (η y))) = _
  rw [← hθ, hg, hη, η.symm_apply_apply]

/-- For a bilinear form on one space the adjoint is Mathlib's left adjoint for the form with the
arguments exchanged. -/
theorem formAdjoint_eq_leftAdjoint {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate)
    (hB' : B.flip.Nondegenerate) (f : V →ₗ[k] V) :
    formAdjoint hB B f = LinearMap.BilinForm.leftAdjointOfNondegenerate B.flip hB' f :=
  (LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate B.flip hB' _ f).1 fun y x =>
    form_formAdjoint (hG := hB) x y

end Linear

section Inner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- An inner product is non-degenerate. -/
theorem nondegenerate_innerₛₗ : (innerₛₗ ℂ (E := E)).Nondegenerate :=
  ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩

/-- For the inner products of finite-dimensional Hilbert spaces the adjoint is Mathlib's adjoint. -/
theorem formAdjoint_innerₛₗ [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hE : (innerₛₗ ℂ (E := E)).Nondegenerate) (f : E →ₗ[ℂ] F) :
    formAdjoint hE (innerₛₗ ℂ) f = LinearMap.adjoint f :=
  (eq_formAdjoint fun x y => LinearMap.adjoint_inner_right f x y).symm

end Inner

section Rep

variable {k A : Type*} [Field k] {I : k →+* k} [Ring A] [Algebra k A] {τ : A → A}
  {hτ : Function.Surjective τ} {X Y Z : Hopf.FDRep k A} {G : X.V →ₛₗ[I] X.V →ₗ[k] k}
  {K : Y.V →ₛₗ[I] Y.V →ₗ[k] k} {L : Z.V →ₛₗ[I] Z.V →ₗ[k] k} {hG : G.Nondegenerate}
  {hK : K.Nondegenerate} {hX : IsContravariant τ X.ρ X.ρ G} {hY : IsContravariant τ Y.ρ Y.ρ K}
  {hZ : IsContravariant τ Z.ρ Z.ρ L}

/-- `⟨x, f†(y)⟩ = ⟨f(x), y⟩` for the adjoint of a homomorphism of representations. -/
theorem form_repAdjoint (f : X ⟶ Y) (x : X.V) (y : Y.V) :
    G x ((repAdjoint hτ hG hX hY f).1 y) = K (f.1 x) y :=
  form_formAdjoint (hG := hG) x y

/-- The adjoint is the only homomorphism with this property. -/
theorem eq_repAdjoint {f : X ⟶ Y} {g : Y ⟶ X} (h : ∀ x y, G x (g.1 y) = K (f.1 x) y) :
    g = repAdjoint hτ hG hX hY f :=
  Subtype.ext (eq_formAdjoint (hG := hG) h)

/-- `1† = 1` and `(f g)† = g† f†`. -/
theorem repAdjoint_id_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    repAdjoint hτ hG hX hX (𝟙 X) = 𝟙 X ∧
      repAdjoint hτ hG hX hZ (f ≫ g) = repAdjoint hτ hK hY hZ g ≫ repAdjoint hτ hG hX hY f := by
  refine ⟨(eq_repAdjoint fun _ _ => rfl).symm, (eq_repAdjoint fun x z => ?_).symm⟩
  exact (form_repAdjoint f x ((repAdjoint hτ hK hY hZ g).1 z)).trans (form_repAdjoint g (f.1 x) z)

/-- The adjoint is antilinear: `(f + c g)† = f† + conj(c) g†`. -/
theorem repAdjoint_add_smul (f g : X ⟶ Y) (c : k) :
    repAdjoint hτ hG hX hY (f + c • g) =
      repAdjoint hτ hG hX hY f + I c • repAdjoint hτ hG hX hY g := by
  refine (eq_repAdjoint fun x y => ?_).symm
  rw [Hopf.FDRep.add_val, Hopf.FDRep.smul_val, Hopf.FDRep.add_val, Hopf.FDRep.smul_val,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, form_repAdjoint,
    form_repAdjoint, LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.map_smulₛₗ]
  rfl

/-- `f†† = f` for forms that are hermitian up to a twist with which `f` commutes. -/
theorem repAdjoint_repAdjoint {θ : X ≅ X} {η : Y ≅ Y} (hI : ∀ c, I (I c) = c)
    (hθ : ∀ x y, I (G y x) = G x (θ.inv.1 y)) (hη : ∀ x y, I (K y x) = K x (η.inv.1 y))
    {f : X ⟶ Y} (hf : θ.hom ≫ f = f ≫ η.hom) :
    repAdjoint hτ hK hY hX (repAdjoint hτ hG hX hY f) = f := by
  have key {M : Hopf.FDRep k A} {B : M.V →ₛₗ[I] M.V →ₗ[k] k} {α : M ≅ M}
      (h : ∀ x y, I (B y x) = B x (α.inv.1 y)) (x y : M.V) :
      B (α.hom.1 x) y = B x (α.inv.1 y) := by
    have e : α.inv.1 (α.hom.1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val α.hom_inv_id) x
    rw [← hI (B (α.hom.1 x) y), h, e, h]
  refine (eq_repAdjoint fun y x => ?_).symm
  have e : η.hom.1 (f.1 x) = f.1 (θ.hom.1 x) :=
    (LinearMap.congr_fun (congrArg Subtype.val hf) x).symm
  rw [← hI (K y (f.1 x)), hη, ← key hη, e, ← form_repAdjoint (hτ := hτ) (hG := hG) (hX := hX)
    (hY := hY) f, key hθ, ← hθ, hI]

end Rep

end Published3.FormAdjointSanity
