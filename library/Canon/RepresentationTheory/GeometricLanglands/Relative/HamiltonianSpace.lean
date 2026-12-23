import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Mathlib.RingTheory.Smooth.Basic

noncomputable section

universe u v w w₁

namespace Algebra

section Symplectic

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- A symplectic form on the smooth affine variety `M = Spec A`, read on vector fields: an
`A`-bilinear alternating form `ω(X, Y)` on `Der_k(A)`, closed (`dω = 0` by the Koszul formula) and
nondegenerate (`X ↦ ω(X, -)` is a bijection `Der(A) ≃ Hom_A(Der(A), A)`). As `M` is smooth, its
differential forms are the alternating forms on vector fields.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.14).
Catalogue: rt-def-moment-map. -/
structure SymplecticForm where
  /-- `M = Spec A` is smooth over `k`. -/
  smooth : Algebra.Smooth k A
  /-- The form `ω(X, Y)` on pairs of vector fields. -/
  toFun : Derivation k A A →ₗ[A] Derivation k A A →ₗ[A] A
  /-- `ω` is alternating, `ω(X, X) = 0`. -/
  alternating (X : Derivation k A A) : toFun X X = 0
  /-- `dω(X, Y, Z) = 0`, the Koszul formula for the exterior derivative of a 2-form. -/
  closed (X Y Z : Derivation k A A) : X (toFun Y Z) - Y (toFun X Z) + Z (toFun X Y) -
    toFun ⁅X, Y⁆ Z + toFun ⁅X, Z⁆ Y - toFun ⁅Y, Z⁆ X = 0
  /-- Nondegeneracy: contraction in the first variable is bijective. -/
  nondegenerate : Function.Bijective toFun

namespace SymplecticForm

variable {k A} (ω : SymplecticForm k A)

/-- The Hamiltonian vector field `X_H` of `H`, the vector field with `dH(Y) = ω(X_H, Y)` for every
vector field `Y` (contraction in the first variable).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.14).
Catalogue: rt-def-moment-map. -/
def hamiltonianVectorField (H : A) : Derivation k A A :=
  (LinearEquiv.ofBijective ω.toFun ω.nondegenerate).symm
    { toFun := fun Y => Y H
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

section MomentMap

variable {𝔤 : Type w} [AddCommGroup 𝔤] [Module k 𝔤]

/-- A moment map for the infinitesimal action `ξ ↦ X_ξ` (`act`) of `𝔤` by vector fields on the
symplectic `M = Spec A`: a map `μ : M → 𝔤*`, given by its comorphism `ξ ↦ μ^ξ`, such that
`ω(X_ξ, Y) = dμ^ξ(Y)` for every `ξ` and every vector field `Y`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.14).
Catalogue: rt-def-moment-map. -/
structure MomentMap (act : 𝔤 →ₗ[k] Derivation k A A) where
  /-- The pairing `ξ ↦ μ^ξ = ⟨μ, ξ⟩`. -/
  comoment : 𝔤 →ₗ[k] A
  /-- The moment condition (2.14), `ω(X_ξ, Y) = dμ^ξ(Y)`. -/
  moment (ξ : 𝔤) (Y : Derivation k A A) : ω.toFun (act ξ) Y = Y (comoment ξ)

end MomentMap

variable (c : k) (V : Type w₁) [AddCommGroup V] [Module k V] (B : Set A)

/-- A geometric quantization of the symplectic `M = Spec A` with constant `c = iħ ≠ 0`: a nonzero
state space `V` and a linear quantization `f ↦ Q f` of a space of observables containing `1` and
closed under `{f, g} = X_f g` (a Lie subalgebra, as in Gotay), with `Q 1 = 1` and Dirac's rule
`⁅Q f, Q g⁆ = c • Q {f, g}` for all observables `f, g`, subject to von Neumann's condition: the
basic observables `B`, a datum of the phase
space (for `T*𝔸ⁿ`, the coordinates `xᵢ, pᵢ`) that generates `A` as a `k`-algebra, are quantizable
and act irreducibly on `V`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.2, unnumbered, prose.
Catalogue: rt-def-geometric-quantization-2. -/
structure GeometricQuantization where
  /-- The quantizable observables. -/
  observables : Submodule k A
  /-- The constant function `1` is quantizable. -/
  one_mem : 1 ∈ observables
  /-- The observables are closed under `{f, g} = X_f g`: they form a Lie subalgebra (Gotay). -/
  lie_mem (f g : observables) : ω.hamiltonianVectorField f g ∈ observables
  /-- The quantization map `f ↦ Q f`. -/
  quantize : observables →ₗ[k] Module.End k V
  /-- The constant `1` is quantized to the identity, `Q 1 = 1`. -/
  quantize_one : quantize ⟨1, one_mem⟩ = 1
  /-- Dirac's rule `⁅Q f, Q g⁆ = c • Q {f, g}` for all observables `f, g`. -/
  dirac (f g : observables) : ⁅quantize f, quantize g⁆ = c • quantize ⟨_, lie_mem f g⟩
  /-- The constant `c = iħ` is nonzero (`c = 0` is the classical limit). -/
  ne_zero : c ≠ 0
  /-- The state space is nonzero. -/
  nontrivial : Nontrivial V
  /-- The basic observables are quantizable. -/
  generators_subset : B ⊆ observables
  /-- The basic observables generate `A` as a `k`-algebra. -/
  adjoin_generators : Algebra.adjoin k B = ⊤
  /-- Von Neumann's condition: the basic observables act irreducibly on `V`, every subspace of `V`
  stable under `Q g` for every basic `g` is `0` or `V`. -/
  irreducible (W : Submodule k V)
    (hW : ∀ (g : A) (hg : g ∈ B), ∀ v ∈ W, quantize ⟨g, generators_subset hg⟩ v ∈ W) :
    W = ⊥ ∨ W = ⊤

variable {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- The orbit method for an infinitesimal Hamiltonian action of the Lie algebra `𝔤`: a Lie
algebra map `act : 𝔤 → Der(A)`, a geometric quantization with basic observables `B`, and a
moment map for `act` that is infinitesimally equivariant, `X_{μ^ξ} μ^η = μ^⁅ξ, η⁆`, with
quantizable components `μ^ξ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.2, unnumbered, prose.
Catalogue: rt-def-geometric-quantization-2. -/
structure OrbitMethod (act : 𝔤 →ₗ⁅k⁆ Derivation k A A) extends
    ω.GeometricQuantization c V B where
  /-- The moment map of the action. -/
  moment : ω.MomentMap (act : 𝔤 →ₗ[k] Derivation k A A)
  /-- Infinitesimal equivariance of the moment map, `X_{μ^ξ} μ^η = μ^⁅ξ, η⁆`. -/
  equivariant (ξ η : 𝔤) :
    ω.hamiltonianVectorField (moment.comoment ξ) (moment.comoment η) = moment.comoment ⁅ξ, η⁆
  /-- The components `μ^ξ` of the moment map are quantizable observables. -/
  moment_mem (ξ : 𝔤) : moment.comoment ξ ∈ observables

end SymplecticForm

end Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymplecticForm

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {ω : SymplecticForm k A}
  {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤] {c : k} {V : Type w₁} [AddCommGroup V] [Module k V]
  {B : Set A}

/-- The representation of `𝔤` on the quantization produced by the orbit method, the Lie algebra
map `ξ ↦ c⁻¹ • Q μ^ξ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.2, unnumbered, prose.
Catalogue: rt-def-geometric-quantization-2. -/
def OrbitMethod.representation {act : 𝔤 →ₗ⁅k⁆ Derivation k A A} (O : ω.OrbitMethod c V B act) :
    𝔤 →ₗ⁅k⁆ Module.End k V :=
  { c⁻¹ • O.quantize ∘ₗ O.moment.comoment.codRestrict O.observables O.moment_mem with
    map_lie' := fun {ξ η} => by
      have h := O.dirac ⟨_, O.moment_mem ξ⟩ ⟨_, O.moment_mem η⟩
      have e : (⟨_, O.lie_mem ⟨_, O.moment_mem ξ⟩ ⟨_, O.moment_mem η⟩⟩ : O.observables) =
          ⟨_, O.moment_mem ⁅ξ, η⁆⟩ := Subtype.ext (O.equivariant ξ η)
      rw [e] at h
      have hc : c⁻¹ = c⁻¹ * c⁻¹ * c := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp only [inv_zero, mul_zero]
        · rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      change c⁻¹ • O.quantize ⟨_, O.moment_mem ⁅ξ, η⁆⟩ =
        ⁅c⁻¹ • O.quantize ⟨_, O.moment_mem ξ⟩, c⁻¹ • O.quantize ⟨_, O.moment_mem η⟩⁆
      rw [smul_lie, lie_smul, h, smul_smul, smul_smul, ← hc] }

end SymplecticForm

end Algebra

namespace LieSubalgebra

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] (m : LieSubalgebra k L)

/-- `a ∈ m` is `(G, M)`-regular: the adjoint action of `a` on `g/m`, the action of `m` on the
quotient Lie module `g ⧸ m`, is invertible (condition (i') of Lemma 20.4.3).
See more: agkrrv-restricted-variation, §20.4.4, unnumbered.
Catalogue: rt-def-regular-element-m-open-locus-m. -/
def IsGMRegular (a : m) : Prop :=
  Function.Bijective (LieModule.toEnd k m (L ⧸ m.toLieSubmodule) a)

/-- The `k`-points of the open subscheme `m° ⊆ m` of `(G, M)`-regular elements. For `k`
algebraically closed, as in AGKRRV, they determine `m°`; over other fields they need not (the
diagonal `t ⊆ gl₃` over `𝔽₂` has no regular `𝔽₂`-point, while `m°` is nonempty).
See more: agkrrv-restricted-variation, §20.4.4, unnumbered.
Catalogue: rt-def-regular-element-m-open-locus-m. -/
def gmRegularLocus : Set m := {a | m.IsGMRegular a}

end LieSubalgebra
