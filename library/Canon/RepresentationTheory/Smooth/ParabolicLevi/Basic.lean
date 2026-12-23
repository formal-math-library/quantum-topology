import Canon.AlgebraicGeometry.Group.Cocharacter
import Canon.LinearAlgebra.RootSystem.Parabolic
import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.RepresentationTheory.Invariants

universe u w

open CategoryTheory

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- `P(M)`: the parabolic subgroups of `G` with Levi component `M`, i.e. the `P_G(λ)` for the
cocharacters `λ` with `Z_G(λ) = M`; `B(A) = P(A)`, the Borel subgroups containing `A`.
See more: clay-harmonic-analysis-trace-formula, §12, unnumbered (introduction to section 12).
Catalogue: nt-not-set-of-parabolic-subgroups-with-a-given-levi-factor. -/
def parabolicsWithLevi (M : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) :
    Set (∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) :=
  {P | ∃ μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G,
    P = cocharacterParabolic μ ∧ M = cocharacterLevi μ}

/-- `Q = P̄` is the parabolic opposite to `P = MU` relative to the Levi `M`: `P, Q ∈ P(M)` and
`P ∩ Q = M` (so `P̄ = MŪ`; for `P = P_G(λ)`, `P̄ = P_G(-λ)`).
See more: clay-harmonic-analysis-trace-formula, §22, unnumbered.
Catalogue: nt-def-opposite-parabolic-subgroup-2. -/
def IsOppositeParabolic (M P Q : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) : Prop :=
  P ∈ parabolicsWithLevi M ∧ Q ∈ parabolicsWithLevi M ∧ ∀ R, P R ⊓ Q R = M R

/-- `M₀ = π⁻¹(M) ≤ G₀` for `π : G₀ → G` (`G₀` the simply connected cover of `G^der`).
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered, end of section.
Catalogue: nt-con-simply-connected-cover-of-the-derived-group. -/
def leviPreimage {G₀ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (π : G₀ ⟶ G)
    (M : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) (R : CommAlgCat.{u} k) : Subgroup (G₀.obj R) :=
  (M R).comap (π.app R).hom

variable {K : Type u} [Field K] (L : Type u) [CommRing L] [Algebra K L]

/-- The canonical `T → S` onto the biggest split quotient of `T = torusOfCharacters L X`:
`S` has character lattice `X^{Gal(L/K)}` (trivial action), and `T(R) → S(R)` restricts characters.
See more: clay-harmonic-analysis-trace-formula, Lemma 18.6, unnumbered construction in the statement.
Catalogue: nt-con-maximal-split-quotient-torus. -/
def toMaximalSplitQuotient (X : Rep.{w} ℤ (L ≃ₐ[K] L)) :
    letI : Module ℤ X := X.hV2
    torusOfCharacters L X ⟶ torusOfCharacters L (Rep.trivial ℤ (L ≃ₐ[K] L) X.ρ.invariants) :=
  letI : Module ℤ X := X.hV2
  { app := fun R => CommGrpCat.ofHom
      { toFun := fun f => ⟨f.1.comp
            (AddMonoidHom.toMultiplicative X.ρ.invariants.subtype.toAddMonoidHom), fun σ a => by
          have h := f.2 σ a
          rw [show X.ρ σ (a : X) = a from a.2 σ] at h
          exact h⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    naturality := fun _ _ _ => rfl }

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The `Ad(M)`-stable decomposition `g = m ⊕ u ⊕ ū` (indices `0, 1, 2`) of `g` with
`ρ = Ad ∘ λ`: `m = g_0`, `u = ⊕_{n > 0} g_n`, `ū = ⊕_{n < 0} g_n`.
See more: clay-harmonic-analysis-trace-formula, §13.11, formula (13.11.1).
Catalogue: nt-con-ad-m-stable-decomposition-g-m-u. -/
def leviDecomposition (ρ : SplitTorusRep k ℤ V) : Fin 3 → Submodule k V :=
  ![ρ.weightSpace 0, ρ.ascendingFiltration (-1), ρ.descendingFiltration 1]

end AlgebraicTorus.SplitTorusRep

namespace LieSubalgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-- The relative discriminant `D^G_M(X) = det(ad X; g/m)` for `X ∈ m`.
See more: clay-harmonic-analysis-trace-formula, §13.11, unnumbered.
Catalogue: nt-def-the-relative-discriminant-d-g-m-x. -/
def relativeDiscriminant (m : LieSubalgebra k L) (X : m) : k :=
  LinearMap.det (m.toSubmodule.mapQ m.toSubmodule (LieAlgebra.ad k L X) fun _ hy =>
    m.lie_mem X.2 hy)

end LieSubalgebra

namespace Subgroup

variable {G Λ : Type*} [Group G] [AddCommGroup Λ]

open Classical in
/-- `H_P : G → Λ_M`: `H_P(g) = H_M(m)` for a decomposition `g = muk` (`m ∈ M`, `u ∈ U`, `k ∈ K`),
`P = MU`, `H_M : M → Λ_M`; `0` off `MUK` (empty for `G = MUK`).
See more: clay-harmonic-analysis-trace-formula, §12.1.
Catalogue: nt-con-harish-chandra-h-p-map. -/
def harishChandraMap (M U K : Subgroup G) (H : M →* Multiplicative Λ) (g : G) : Λ :=
  if h : ∃ m : M, ∃ u ∈ U, ∃ k ∈ K, g = m * u * k then (H h.choose).toAdd else 0

end Subgroup

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

namespace Base

variable {P} (b : P.Base)

/-- `Δ_M = Δ ∩ Ψ ∩ (-Ψ)`: the simple roots lying in `M` (`α, -α ∈ Ψ`), `P ⊇ B` with roots `Ψ`.
See more: clay-harmonic-analysis-trace-formula, §22, unnumbered.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
def leviSimpleRoots (Ψ : Set ι) : Set ι :=
  ↑b.support ∩ P.leviRootSet Ψ

/-- `Δ_U`: the simple roots occurring in `Lie U`, `Δ ∩ R_U` (`R_U = Ψ ∖ (-Ψ)`,
`RootPairing.unipotentRadicalRootSet`).
See more: clay-harmonic-analysis-trace-formula, §22, unnumbered.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
def unipotentSimpleRoots (Ψ : Set ι) : Set ι :=
  ↑b.support ∩ P.unipotentRadicalRootSet Ψ

open Classical in
/-- The fundamental weight `ϖ_α = Σ_β (C⁻¹)_{αβ} β ∈ span(Φ) = (a/a_G)^*`, `C_{βγ} = ⟨β, γ^∨⟩`
(`β, γ ∈ Δ`), so `⟨ϖ_α, β^∨⟩ = δ_{αβ}`.
See more: clay-harmonic-analysis-trace-formula, §11.2 (lead-in to Lemma 11.2), unnumbered.
Catalogue: nt-def-fundamental-weight. -/
def rootSpanFundamentalWeight {𝕜 : Type*} [Field 𝕜] [Module 𝕜 M] [Module 𝕜 N]
    {P : RootPairing ι 𝕜 M N} (b : P.Base) (i : b.support) : M :=
  ∑ j : b.support, (b.cartanMatrixIn 𝕜)⁻¹ i j • P.root j

/-- `A(d)`, `P ⊇ B` with roots `Ψ`: the `a ∈ A(F) = Hom(X^*(A), F^×)` with `⟨α, ν_a⟩ ≥ 0` on `Δ_M`
and `≥ d` on `Δ_U`, `⟨α, ν_a⟩ = ν(a(α))`, `ν` normalised.
See more: clay-harmonic-analysis-trace-formula, §22.1, unnumbered (preceding eq. 22.1.1).
Catalogue: nt-not-the-sets-a-d-of-elements-pushed-far-into-a-parabolic-s-unipo. -/
def parabolicDepthSet {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
    (b : P.Base) (Ψ : Set ι) {F : Type*} [Field F] (ν : Fˣ →* Multiplicative ℤ) (d : ℕ) :
    Set (X →+ Additive Fˣ) :=
  {a | (∀ i ∈ b.leviSimpleRoots Ψ, 0 ≤ (ν (a (P.root i)).toMul).toAdd) ∧
    ∀ i ∈ b.unipotentSimpleRoots Ψ, (d : ℤ) ≤ (ν (a (P.root i)).toMul).toAdd}

end Base

end RootPairing
