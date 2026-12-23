/-
Adjoints of linear maps and of homomorphisms of representations for sesquilinear forms.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.Links3.Hopf.FormAdjoint

/-!
# Adjoints for sesquilinear forms

In Wenzl's unitary structure on the category of a quantum group the objects are representations with
forms for which the star of the quantum group gives the adjoints, and the adjoint of a morphism is
taken with respect to these forms.

## Main definitions

* `Published3.formAdjoint hG K f`: the adjoint of a linear map.
* `Published3.repAdjoint hτ hG hX hY f`: the adjoint of a homomorphism of representations.
-/

namespace Published3

variable {k : Type*} [Field k] {I : k →+* k}

/-- The **adjoint** `f† : W → V` of a linear map `f : V → W` with respect to a non-degenerate form
on the finite-dimensional space `V` and a form on `W`: the linear map with `⟨x, f†(y)⟩ = ⟨f(x), y⟩`
for all `x` and `y`, which determines it.

If the forms are hermitian up to the twists `θ` of a ribbon category, `conj ⟨y, x⟩ = ⟨x, θ⁻¹ y⟩`,
then `f† = θ⁻¹ f* θ` for the linear map `f*` with `⟨f*(y), x⟩ = ⟨y, f(x)⟩`.

See more: standard notion (Wenzl, C* tensor categories from quantum groups)
Convention: any field and any forms that are semilinear in the first variable; the source has the complex numbers. -/
noncomputable def formAdjoint {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] {G : V →ₛₗ[I] V →ₗ[k] k} (hG : G.Nondegenerate)
    (K : W →ₛₗ[I] W →ₗ[k] k) (f : V →ₗ[k] W) : W →ₗ[k] V :=
  have h : ∃! g : W →ₗ[k] V, ∀ x y, G x (g y) = K (f x) y :=
    FormAdjoint.existsUnique_adjoint hG K f
  h.choose

/-- The **adjoint** `f† : Y → X` of a homomorphism `f : X → Y` of finite-dimensional representations
with respect to contravariant forms, that is, forms for which `τ(a)` is adjoint to `a`, where `τ` is
the star of the algebra: the adjoint linear map, which is a homomorphism again.  If the forms are
hermitian up to the twist of a ribbon category, then `f†† = f`, so that the representations with
such forms are a category with a dagger.

See more: standard notion (Wenzl, C* tensor categories from quantum groups)
Convention: any algebra over a field with a surjective map `τ`; the source has a quantum group at a root of unity. -/
noncomputable def repAdjoint {A : Type*} [Ring A] [Algebra k A] {τ : A → A}
    (hτ : Function.Surjective τ) {X Y : Hopf.FDRep k A} {G : X.V →ₛₗ[I] X.V →ₗ[k] k}
    {K : Y.V →ₛₗ[I] Y.V →ₗ[k] k} (hG : G.Nondegenerate) (hX : IsContravariant τ X.ρ X.ρ G)
    (hY : IsContravariant τ Y.ρ Y.ρ K) (f : X ⟶ Y) : Y ⟶ X :=
  ⟨formAdjoint hG K f.1, FormAdjoint.isRepHom hτ hG hX hY f.2
    (FormAdjoint.existsUnique_adjoint hG K f.1).choose_spec.1⟩

end Published3
