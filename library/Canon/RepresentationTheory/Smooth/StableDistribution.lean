import Canon.RepresentationTheory.Smooth.UnramifiedTorus
import Canon.RepresentationTheory.Endoscopy.OrbitalIntegral
import Mathlib.Algebra.Lie.Rank

universe u

open MeasureTheory CategoryTheory

noncomputable section

namespace LieAlgebra

variable (k : Type*) {𝔤 G : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module.Finite k 𝔤]
  [TopologicalSpace 𝔤] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤] {K : Subgroup G}

/-- `D_ann = {f ∈ C_c^∞(𝔤) | μ_X(f) = 0 for every regular semisimple X ∈ 𝔤}`, where
`μ_X(f) = ∫_{G_X \ G} f(Ad(g)⁻¹ X) dg/dt` is the orbital integral for the orbital measure
`meas X` on `G_X \ G`, `G_X` the centraliser of `X`.
See more: clay-harmonic-analysis-trace-formula, Definition 6.1.1.
Catalogue: nt-def-the-space-dann-of-functions-annihilating-orbital-integrals. -/
def annihilatorOrbitalIntegrals
    (meas : ∀ X : 𝔤, MulAction.OrbitalMeasure K (MulAction.stabilizer G X)) :
    Set (smoothCompactSupport 𝔤) :=
  {f | ∀ X : 𝔤, IsRegular k X → (meas X).orbitalIntegral X (f : 𝔤 → ℂ) = 0}

variable {S : 𝔤 → SubMulAction G 𝔤} {J : 𝔤 → Type*} [∀ X, Group (J X)]
  [∀ X, MeasurableSpace (J X)] {dt : ∀ X, Measure (J X)} {A : 𝔤 → Type*} [∀ X, CommGroup (A X)]

/-- `D^st_ann = {f ∈ C_c^∞(𝔤) | Sμ_X(f) = 0 for every regular semisimple X ∈ 𝔤}`, where
`Sμ_X = Σ_{X'} μ_{X'}` is the stable orbital integral: the sum over the `G`-classes `X'` in the
stable class `S X ∋ X` with the compatible measures of `D X`, i.e. the κ-orbital integral at
`κ = 1`.
See more: clay-harmonic-analysis-trace-formula, Definition 6.1.3.
Catalogue: nt-def-the-space-dstann-of-functions-annihilating-stable-orbital-in. -/
def annihilatorStableOrbitalIntegrals (D : ∀ X, Endoscopy.KappaOrbitalData K (S X) (dt X) (A X)) :
    Set (smoothCompactSupport 𝔤) :=
  {f | ∀ X : 𝔤, IsRegular k X → (D X).kappaOrbitalIntegral 1 (f : 𝔤 → ℂ) = 0}

/-- The stably invariant distributions `J^st(𝔤) = {T ∈ C_c^∞(𝔤)^* | res_{D^st_ann} T = 0}`: the
linear forms on `C_c^∞(𝔤)` vanishing on `D^st_ann` (the dual annihilator of its span).
See more: clay-harmonic-analysis-trace-formula, Definition 6.1.4.
Catalogue: nt-def-stably-invariant-distribution. -/
def stablyInvariantDistributions (D : ∀ X, Endoscopy.KappaOrbitalData K (S X) (dt X) (A X)) :
    Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) :=
  (Submodule.span ℂ (annihilatorStableOrbitalIntegrals k D)).dualAnnihilator

end LieAlgebra

/-- A class function `φ` on a finite group `M` of Lie type (constant on the orbits of `act`,
conjugation) is cuspidal: summing it against the unipotent radical `U` of any proper parabolic
`P = LU` (the pairs `(P, U) ∈ par`) gives zero, `Σ_{u ∈ U} φ(g u) = 0` for every `g ∈ P`.
See more: clay-harmonic-analysis-trace-formula, footnote 9, p. 546 (printed).
Catalogue: nt-def-cuspidal-function-finite-group-of-lie-type. -/
@[to_additive IsAddCuspidalClassFunction
/-- A class function `φ` on the Lie algebra `M = L_F(f)` of a finite group of Lie type (constant
on the orbits of `act`, the adjoint action) is cuspidal when, for every proper parabolic `𝔭`
with its nilradical `𝔫` (the pairs `(𝔭, 𝔫) ∈ par`), summing `φ` over the translates by `𝔫`
gives zero: `Σ_{Y ∈ 𝔫} φ(X + Y) = 0` for `X ∈ 𝔭`.
See more: clay-harmonic-analysis-trace-formula, footnote 9, p. 546 (printed).
Catalogue: nt-def-cuspidal-function-finite-group-of-lie-type. -/]
def IsCuspidalClassFunction {H M : Type*} [Group M] [Finite M] (act : H → M → M)
    (par : Set (Subgroup M × Subgroup M)) (φ : M → ℂ) : Prop :=
  (∀ h x, φ (act h x) = φ x) ∧ ∀ PU ∈ par, ∀ g ∈ PU.1, ∑ᶠ u : PU.2, φ (g * u) = 0

namespace LieAlgebra.ReductiveDatum

variable {R H 𝔥 V : Type*} [CommRing R] [Group H] [LieRing 𝔥] [LieAlgebra R 𝔥] [AddCommGroup V]
  [Module R V]

/-- A family of generalized Green functions on the finite `𝔥 = L_F(f)` (Fact 6.3.1): linearly
independent class functions supported on the nilpotent elements which (i) span the class functions
supported on the nilpotent elements, so form a basis of them, whose cuspidal members (for the
proper parabolic pairs `par`) span the cuspidal ones, so form a basis of them (Lusztig's
non-cuspidal members are induced, hence orthogonal to these), and (ii) whose cuspidal members
separate the distinguished nilpotent orbits.
See more: clay-harmonic-analysis-trace-formula, §6.3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, Fact 6.3.1.
Catalogue: nt-def-index-set-of-facet-generalized-green-function-pairs. -/
structure GreenFunctions [Finite 𝔥] (D : ReductiveDatum R H 𝔥 V)
    (par : Set (AddSubgroup 𝔥 × AddSubgroup 𝔥)) where
  /-- The generalized Green functions. -/
  green : Set (𝔥 → ℂ)
  /-- They are linearly independent (with (i), a basis, as Lusztig's are). -/
  linearIndependent : LinearIndependent ℂ (Subtype.val : green → 𝔥 → ℂ)
  /-- They are class functions. -/
  invariant : ∀ φ ∈ green, ∀ h x, φ (D.adjoint h x) = φ x
  /-- They are supported on the nilpotent elements. -/
  nilpotent_of_ne_zero : ∀ φ ∈ green, ∀ x, φ x ≠ 0 → IsNilpotent (D.rep x)
  /-- (i) They span the class functions supported on the nilpotent elements. -/
  mem_span : ∀ φ : 𝔥 → ℂ, (∀ h x, φ (D.adjoint h x) = φ x) →
    (∀ x, φ x ≠ 0 → IsNilpotent (D.rep x)) → φ ∈ Submodule.span ℂ green
  /-- The cuspidal ones span the cuspidal class functions supported on the nilpotent elements. -/
  cuspidal_mem_span : ∀ φ : 𝔥 → ℂ, (∀ h x, φ (D.adjoint h x) = φ x) →
    (∀ x, φ x ≠ 0 → IsNilpotent (D.rep x)) →
    IsAddCuspidalClassFunction (fun h x => D.adjoint h x) par φ →
    φ ∈ Submodule.span ℂ
      {ψ | ψ ∈ green ∧ IsAddCuspidalClassFunction (fun h x => D.adjoint h x) par ψ}
  /-- (ii) The cuspidal ones separate the distinguished nilpotent orbits. -/
  separates : ∀ O ∈ D.distinguishedNilpotentOrbits, ∀ O' ∈ D.distinguishedNilpotentOrbits, O ≠ O' →
    ∃ φ ∈ green, IsAddCuspidalClassFunction (fun h x => D.adjoint h x) par φ ∧
      ∃ x ∈ O, ∃ y ∈ O', φ x ≠ φ y

end LieAlgebra.ReductiveDatum

namespace RootPairing.AffineRootLattices

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {O L : Type*} [CommRing O] [LieRing L] [LieAlgebra O L]
  (A : P.AffineRootLattices O L)

/-- DeBacker's index set `I^G`: the pairs `(F, φ)` of a facet `F` of the apartment and a cuspidal
generalized Green function `φ` on `L_F(f)`, for the reductive data `D F` of the `f`-groups `G_F`,
the proper parabolic pairs `par F` of `L_F(f)` and the generalized Green functions `Q F`.
See more: clay-harmonic-analysis-trace-formula, §6.3, unnumbered.
Catalogue: nt-def-index-set-of-facet-generalized-green-function-pairs. -/
def greenIndexSet {H V : Set N → Type*} [∀ F, Group (H F)] [∀ F, AddCommGroup (V F)]
    [∀ F, Module O (V F)] [∀ F, Finite (A.facetLieAlgebra F)]
    (D : ∀ F, LieAlgebra.ReductiveDatum O (H F) (A.facetLieAlgebra F) (V F))
    (par : ∀ F, Set (AddSubgroup (A.facetLieAlgebra F) × AddSubgroup (A.facetLieAlgebra F)))
    (Q : ∀ F, (D F).GreenFunctions (par F)) : Set (Σ F : Set N, A.facetLieAlgebra F → ℂ) :=
  {p | BruhatTits.IsFacet (Set.range P.root') p.1 ∧ p.2 ∈ (Q p.1).green ∧
    IsAddCuspidalClassFunction (fun h x => (D p.1).adjoint h x) (par p.1) p.2}

/-- The relation `∼` on `I^G`, as on `I^d`: `(F₁, φ₁) ∼ (F₂, φ₂)` iff `F₁, F₂` are facets and some
`n ∈ Nrm` has `A(F₁) = A(ν(n) F₂)` and `φ₂ = φ₁ ∘ ι_n` for `ι_n : L_{F₂}(f) ≅ L_{F₁}(f)`.
See more: clay-harmonic-analysis-trace-formula, §6.3, unnumbered.
Catalogue: nt-def-index-set-of-facet-generalized-green-function-pairs. -/
def GreenIndexRel {Λ : AddSubgroup N} {Nrm : Type*} [Group Nrm]
    (ident : A.FacetIdentification Λ Nrm) (p q : Σ F : Set N, A.facetLieAlgebra F → ℂ) : Prop :=
  ∃ (hp : BruhatTits.IsFacet (Set.range P.root') p.1)
    (hq : BruhatTits.IsFacet (Set.range P.root') q.1) (n : Nrm)
    (h : affineSpan ℝ p.1 =
      affineSpan ℝ (((ident.toWeyl n : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' q.1)),
    q.2 = p.2 ∘ ident.toFun n p.1 q.1 hp hq h

/-- The representatives `X_T` attached to `(F, Q^{G_F}_T) ∈ I^G`: the `X ∈ 𝔤_F` such that the
centraliser in `G_F(f)` of the image `X̄ ∈ L_F(f)` (under `Ad`, from `D`) is `T(f)`, for the
`f`-group `G_F` (here `Gf F`) and a torus `T ≤ G_F`.
See more: clay-harmonic-analysis-trace-formula, §6.4, unnumbered.
Catalogue: nt-con-regular-semisimple-representative-xt-attached-to-a-minisotro. -/
def torusRepresentatives {k : Type u} [Field k] (Gf : Set N → CommAlgCat.{u} k ⥤ GrpCat.{u})
    [∀ F, (Gf F ⋙ forget GrpCat).IsCorepresentable] {V : Type*} [AddCommGroup V] [Module O V]
    (F : Set N)
    (D : LieAlgebra.ReductiveDatum O ((Gf F).obj (CommAlgCat.of k k)) (A.facetLieAlgebra F) V)
    (T : AlgebraicGeometry.AffineGroupScheme.ClosedSubgroup (Gf F)) : Set (A.facetLattice F) :=
  {X | {g | D.adjoint g (LieSubmodule.Quotient.mk X) = LieSubmodule.Quotient.mk X} =
    Set.range (T.ι.app (CommAlgCat.of k k)).hom}

end RootPairing.AffineRootLattices
