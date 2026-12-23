import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.NumberTheory.PAdicHodge.Representation
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open MeasureTheory Pointwise TensorProduct

/-- The trace `tr A` of a finite-rank endomorphism, computed on its range `A V` (`0` when the range
is infinite-dimensional).
See more: getz-hahn, §11.2, unnumbered ('A coefficient of π is...').
Catalogue: nt-def-coefficient-of-a-representation. -/
def LinearMap.rangeTrace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : V →ₗ[K] V) : K :=
  LinearMap.trace K (LinearMap.range A) (A.rangeRestrict ∘ₗ (LinearMap.range A).subtype)

namespace Representation

section RegularSemisimple

variable {R Γ 𝔤 : Type*} [CommRing R] [Group Γ] [AddCommGroup 𝔤] [Module R 𝔤] [Module.Free R 𝔤]
  [Module.Finite R 𝔤]

/-- The regular semisimple locus `G_reg(R) ⊆ G(R)`, for `Γ = G(R)`, `Ad` the adjoint representation
on `𝔤 = Lie(G) ⊗ R` and `r` the absolute rank of `G`. It consists of the `γ` whose Weyl
discriminant, the coefficient of `t^r` in `det(t − (Ad γ − 1))`, is a unit of `R`.
See more: getz-hahn, §11.2, unnumbered (defining G_reg).
Catalogue: nt-def-regular-semisimple-elements. -/
def regularSemisimpleLocus (Ad : Representation R Γ 𝔤) (r : ℕ) : Set Γ :=
  {γ | IsUnit ((LinearMap.charpoly (Ad γ - 1)).coeff r)}

end RegularSemisimple

section Smooth

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

open Classical in
/-- `π(f) = ∫_G f(g) π(g) dg` for the measure `μ`, defined weakly: the operator `A` with
`λ(A v) = ∫ f(g) λ(π(g)v) dμ` for every `v` and every linear form `λ` (`0` if there is none).
See more: getz-hahn, §11.2, unnumbered ('A coefficient of π is...').
Catalogue: nt-def-coefficient-of-a-representation. -/
def convolutionOperator [MeasurableSpace G] (μ : Measure G) (ρ : Representation ℂ G V)
    (f : G → ℂ) : V →ₗ[ℂ] V :=
  if h : ∃ A : V →ₗ[ℂ] V, ∀ (v : V) (l : Module.Dual ℂ V), l (A v) = ∫ g, f g * l (ρ g v) ∂μ
  then h.choose else 0

/-- `π` is quasicuspidal if it is smooth and every matrix coefficient `g ↦ ⟨π(g)v, λ⟩` (with `λ`
in the smooth dual) is compactly supported modulo `Z_G`, i.e. supported in `C · Z_G` for some
compact `C`.
See more: getz-hahn, Definition 11.1.
Catalogue: nt-def-quasicuspidal-representation. -/
def IsQuasicuspidal (ρ : Representation ℂ G V) : Prop :=
  ρ.IsSmooth ∧ ∀ (v : V) (l : ρ.dual.smoothVectors), ∃ C : Set G, IsCompact C ∧
    Function.support (fun g => (l : Module.Dual ℂ V) (ρ g v)) ⊆ C * (Subgroup.center G : Set G)

end Smooth

section EndSmooth

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- `σ(g₁, g₂)φ = π(g₂) ∘ φ ∘ π(g₁)⁻¹`, the `G × G`-action on `End(V)`. Its smooth vectors
`End_sm(π)` carry `smoothEndRep`.
See more: getz-hahn, §11.2, unnumbered (paragraph after Proposition 11.12).
Catalogue: nt-con-the-g-f-g-f-representation-on-smooth-endomorphisms-and-its-i. -/
def endRep : Representation k (G × G) (V →ₗ[k] V) :=
  linHom (ρ.comp (MonoidHom.fst G G)) (ρ.comp (MonoidHom.snd G G))

/-- The representation `σ` of `G × G` on the smooth endomorphisms `End_sm(π)`, which are the
smooth vectors of `endRep`.
See more: getz-hahn, §11.2, unnumbered (paragraph after Proposition 11.12).
Catalogue: nt-con-the-g-f-g-f-representation-on-smooth-endomorphisms-and-its-i. -/
def smoothEndRep [ContinuousMul G] : Representation k (G × G) ρ.endRep.smoothVectors :=
  ρ.endRep.subrepresentation _ fun h f ⟨K, hK, hf⟩ =>
    ⟨K.comap (MulAut.conj h⁻¹).toMonoidHom,
      show IsOpen ((fun g => h⁻¹ * g * h⁻¹⁻¹) ⁻¹' (K : Set (G × G))) from
        hK.preimage (by fun_prop),
      fun g hg => by
        have hg' : h⁻¹ * g * h⁻¹⁻¹ ∈ K := hg
        have e : g * h = h * (h⁻¹ * g * h⁻¹⁻¹) := by group
        rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hf _ hg']⟩

/-- `α : V^∨ ⊗ V → End(V)`, `α(φ^∨ ⊗ φ)(φ₁) = ⟨φ^∨, φ₁⟩ φ`, where `V^∨` is the smooth dual.
See more: getz-hahn, §11.2, unnumbered (paragraph after Proposition 11.12).
Catalogue: nt-con-the-g-f-g-f-representation-on-smooth-endomorphisms-and-its-i. -/
def dualTensorEnd : ρ.dual.smoothVectors ⊗[k] V →ₗ[k] V →ₗ[k] V :=
  dualTensorHom k V V ∘ₗ TensorProduct.map ρ.dual.smoothVectors.subtype LinearMap.id

/-- The matrix coefficient map `β(φ)(g) = tr(π(g) ∘ φ)` from endomorphisms to functions on `G`,
using the trace of a finite-rank operator.
See more: getz-hahn, §11.2, unnumbered.
Catalogue: nt-con-matrix-coefficient-map-from-smooth-endomorphisms-to-smooth-f. -/
def matrixCoeffMap (φ : V →ₗ[k] V) (g : G) : k :=
  (ρ g ∘ₗ φ).rangeTrace

end EndSmooth

end Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- `f` is a coefficient of the irreducible admissible `π` for the Haar measure `μ`. This means
`f ∈ C_c^∞(G)`, the trace of `π(f)` is nonzero, and the trace of `π₁(f)` vanishes for every
irreducible admissible `π₁` with `π₁ ≇ π`. When `Z_G` is not compact, the last condition is
weakened to `π₁ ≇ π ⊗ χ` for every character `χ`; the twist `π ⊗ χ : g ↦ χ(g) π(g)` is
`Representation.twist`.
See more: getz-hahn, §11.2, unnumbered ('A coefficient of π is...').
Catalogue: nt-def-coefficient-of-a-representation. -/
def IrreducibleAdmissibleRep.IsCoefficient (μ : Measure G) (π : IrreducibleAdmissibleRep G ℂ)
    (f : G → ℂ) : Prop :=
  f ∈ smoothCompactSupport G ∧ (π.ρ.convolutionOperator μ f).rangeTrace ≠ 0 ∧
    ∀ π₁ : IrreducibleAdmissibleRep G ℂ, (π₁.ρ.convolutionOperator μ f).rangeTrace ≠ 0 →
      (IsCompact (Subgroup.center G : Set G) → Nonempty (π₁.ρ.Equiv π.ρ)) ∧
      (¬IsCompact (Subgroup.center G : Set G) →
        ∃ χ : G →* ℂˣ, Nonempty (π₁.ρ.Equiv (π.ρ.twist χ)))

/-- `f ∈ C_c^∞(G(F_v))` is `F`-supercuspidal: `∫_{N(F_v)} f(g n h) dn = 0` for all `g, h` and every
`N ∈ 𝒩`, the unipotent radicals of the proper parabolic subgroups `P = MN` of `G` defined over `F`,
with `dn = μ N` a Haar measure. For anisotropic `G` (`𝒩 = ∅`) the condition is empty.
See more: getz-hahn, Definition 12.11.
Catalogue: nt-def-supercuspidal-function. -/
def IsSupercuspidalFunction (𝒩 : Set (Subgroup G)) (μ : ∀ N : Subgroup G, Measure N)
    (f : G → ℂ) : Prop :=
  f ∈ smoothCompactSupport G ∧ ∀ N ∈ 𝒩, ∀ g h : G, ∫ n, f (g * n * h) ∂μ N = 0
