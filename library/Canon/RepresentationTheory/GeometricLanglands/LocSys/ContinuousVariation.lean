import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti
import Mathlib.Topology.ContinuousMap.Basic

universe w x u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- The continuous maps from a space `T` to the finite-dimensional subspaces of a `k`-module `M`:
the maps `o : T → M` of the form `o(t) = Σᵢ cᵢ(t) wᵢ`, finite sums with `cᵢ : T → k` continuous
and `wᵢ ∈ M`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def finiteContinuousMaps (k T M : Type*) [Field k] [TopologicalSpace k] [TopologicalSpace T]
    [AddCommGroup M] [Module k M] : Submodule k (T → M) :=
  Submodule.span k {o | ∃ (c : C(T, k)) (m : M), o = fun t => c t • m}

/-- A continuous map to a finite-dimensional subspace stays one after a continuous `f : S → T`. -/
lemma finiteContinuousMaps_comp {k S T M : Type*} [Field k] [TopologicalSpace k]
    [TopologicalSpace S] [TopologicalSpace T] [AddCommGroup M] [Module k M] {f : S → T}
    (hf : Continuous f) {o : T → M} (ho : o ∈ finiteContinuousMaps k T M) :
    o ∘ f ∈ finiteContinuousMaps k S M := by
  refine (Submodule.span_le (p := (finiteContinuousMaps k S M).comap (LinearMap.funLeft k M f))).2
    ?_ ho
  rintro _ ⟨c, m, rfl⟩
  exact Submodule.subset_span ⟨c.comp ⟨f, hf⟩, m, rfl⟩

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Γ : Type x}
  [Groupoid.{w} Γ] {R : CommAlgCat.{u} k}

/-- The monodromy of a `Ǧ(R)`-local system `F` on a groupoid `Γ` in a representation `V` of `Ǧ`:
the action of the loops `γ : x ⟶ x` on `R ⊗_k V`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def monodromy (F : Γ ⥤ ActionCategory (G.obj R) PUnit.{u + 1}) {V : Type u} [AddCommGroup V]
    [Module k V] (ρ : AffineGroupScheme.Representation G V) {x : Γ} (γ : x ⟶ x) :
    Module.End R (R ⊗[k] V) :=
  (show LinearMap.GeneralLinearGroup R (R ⊗[k] V) from (ρ.app R).hom (F.map γ).val :
    LinearMap.GeneralLinearGroup R (R ⊗[k] V))

/-- A `Ǧ(R)`-local system `F` on a groupoid `Γ` with topologies on its groups of loops has
*restricted variation* over a topological field `k` when, for every `V ∈ Rep(Ǧ)`, `R ⊗_k V` is a
union of finite-dimensional continuous representations of every group of loops: for every vector
`v`, `γ ↦ γ v` is a continuous map to a finite-dimensional subspace.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def IsContinuousVariation [TopologicalSpace k] [∀ x : Γ, TopologicalSpace (x ⟶ x)] :
    ObjectProperty (Γ ⥤ ActionCategory (G.obj R) PUnit.{u + 1}) := fun F =>
  ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : AffineGroupScheme.Representation G V) (x : Γ) (v : R ⊗[k] V),
    (fun γ : x ⟶ x => monodromy F ρ γ v) ∈ finiteContinuousMaps k (x ⟶ x) (R ⊗[k] V)

variable (G Γ R) in
/-- The groupoid of `R`-points of `LocSys^restr_Ǧ(X)`, for `Γ` the étale fundamental groupoid of
`X` and `k = ℚ̄_ℓ`: the `Ǧ(R)`-local systems of restricted variation, on trivial `Ǧ`-torsors over
`Spec R`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
abbrev RestrictedLocalSystem [TopologicalSpace k] [∀ x : Γ, TopologicalSpace (x ⟶ x)] : Type _ :=
  (IsContinuousVariation (G := G) (Γ := Γ) (R := R)).FullSubcategory

end ComplementaryLemmas
