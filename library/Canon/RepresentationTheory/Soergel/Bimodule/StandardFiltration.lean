import Canon.RepresentationTheory.Soergel.Bimodule.Standard
import Canon.RepresentationTheory.Soergel.Bimodule.Category
import Canon.RepresentationTheory.Soergel.Diagrammatic.OneColor
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Algebra.Polynomial.Laurent

universe u

open Module TensorProduct CategoryTheory Opposite LaurentPolynomial

namespace LaurentPolynomial

open Classical in
/-- The Laurent polynomial `Σᵢ f(i) Tⁱ ∈ ℕ[T;T⁻¹]` with coefficient function `f` (`0` if `f` has
infinite support).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-standard-filtration-costandard-filtration. -/
noncomputable def multiplicityPoly (f : ℤ → ℕ) : ℕ[T;T⁻¹] :=
  if hf : (Function.support f).Finite then .ofCoeff (Finsupp.ofSupportFinite f hf) else 0

end LaurentPolynomial

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

variable (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))

/-- `G` has a `Δ`-filtration: `G` is finitely generated, supported on `Gr(A)` for a finite
`A ⊆ W`, and for every `x ∈ W`, `Γ_{≥x} G / Γ_{>x} G` is graded-isomorphic to a finite sum of
shifted `R_x`, that is, to `Δ_x^{⊕h}` for some `h ∈ ℕ[T;T⁻¹]` (Bruhat order). Any commutative
`k` and any realization (EW assume a reflection-faithful one; theorems carry that hypothesis).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-standard-filtration-costandard-filtration. -/
def HasStandardFiltration : Prop :=
  Module.Finite (𝓡 ⊗[k] 𝓡) G.commBimod ∧
  (∃ A : Finset W, P.supportSubmodule cs G.commBimod (A : Set W) = ⊤) ∧
  ∀ x : W, P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaGT cs G.commBimod x) (P.gammaGE cs G.commBimod x) {x}

/-- `G` has a `∇`-filtration: `G` is finitely generated, supported on `Gr(A)` for a finite
`A ⊆ W`, and for every `x ∈ W`, `Γ_{≤x} G / Γ_{<x} G` is graded-isomorphic to a finite sum of
shifted `R_x`, that is, to `∇_x^{⊕h}` for some `h ∈ ℕ[T;T⁻¹]` (Bruhat order). Any commutative
`k` and any realization (EW assume a reflection-faithful one; theorems carry that hypothesis).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-standard-filtration-costandard-filtration. -/
def HasCostandardFiltration : Prop :=
  Module.Finite (𝓡 ⊗[k] 𝓡) G.commBimod ∧
  (∃ A : Finset W, P.supportSubmodule cs G.commBimod (A : Set W) = ⊤) ∧
  ∀ x : W, P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaLT cs G.commBimod x) (P.gammaLE cs G.commBimod x) {x}

/-- `h^Δ_x(G) = Σᵢ aᵢ Tⁱ ∈ ℕ[T;T⁻¹]` (`T = v`), `aᵢ` the multiplicity of `Δ_x(i) = R_x(i - ℓ(x))` in
`Γ_{≥x} G / Γ_{>x} G ≅ ⊕ᵢ Δ_x(i)^{⊕aᵢ}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-standard-filtration-costandard-filtration. -/
noncomputable def standardFiltrationPoly (x : W) : ℕ[T;T⁻¹] :=
  multiplicityPoly fun i ↦ P.stdMultiplicity cs (N := G.commBimod)
    (fun d ↦ (G.grading d : Set G.bimod)) (P.gammaGT cs G.commBimod x)
    (P.gammaGE cs G.commBimod x) x (i - cs.length x)

/-- `h^∇_x(G) = Σᵢ aᵢ Tⁱ ∈ ℕ[T;T⁻¹]` (`T = v`), `aᵢ` the multiplicity of `∇_x(i) = R_x(i + ℓ(x))` in
`Γ_{≤x} G / Γ_{<x} G ≅ ⊕ᵢ ∇_x(i)^{⊕aᵢ}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-standard-filtration-costandard-filtration. -/
noncomputable def costandardFiltrationPoly (x : W) : ℕ[T;T⁻¹] :=
  multiplicityPoly fun i ↦ P.stdMultiplicity cs (N := G.commBimod)
    (fun d ↦ (G.grading d : Set G.bimod)) (P.gammaLT cs G.commBimod x)
    (P.gammaLE cs G.commBimod x) x (i + cs.length x)

end CoxeterMatrix.Realization

namespace GradedBimodule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- `Hom^i(B, B')`: the bimodule maps of degree `i`, `f(Bᵈ) ⊆ B'^{d+i}` (maps `B → B'(i)`).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.1.
Catalogue: rt-con-hom-bimodule-hom-graded-r-bimodules. -/
def homPiece (B B' : GradedBimodule.{u, u} 𝒜) (i : ℤ) :
    AddSubgroup (B.commBimod →ₗ[R ⊗[k] R] B'.commBimod) where
  carrier := {f | ∀ (d : ℤ) (m : B.commBimod), m ∈ (B.grading d : Set B.bimod) →
    f m ∈ (B'.grading (d + i) : Set B'.bimod)}
  add_mem' hf hg d m hm := add_mem (hf d m hm) (hg d m hm)
  zero_mem' d _ _ := zero_mem (B'.grading (d + i))
  neg_mem' hf d m hm := neg_mem (hf d m hm)

/-- `Hom(B, B') = Hom_{R⊗R}(B, B')` as a graded `R`-bimodule: the span of the homogeneous maps
(all maps, for `B` finitely generated), with `(r f)(b) = f(r b) = r f(b)` and
`(f r)(b) = f(b r) = f(b) r` (Mathlib's `R ⊗ R`-module structure on `LinearMap`).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.1.
Catalogue: rt-con-hom-bimodule-hom-graded-r-bimodules. -/
noncomputable def gradedHom (B B' : GradedBimodule.{u, u} 𝒜) :
    Submodule (R ⊗[k] R) (B.commBimod →ₗ[R ⊗[k] R] B'.commBimod) :=
  Submodule.span _ (⋃ i, (homPiece B B' i : Set (B.commBimod →ₗ[R ⊗[k] R] B'.commBimod)))

end GradedBimodule

/-- A fan in a real vector space `V`: a nonempty finite set of polyhedral (finitely generated),
strongly convex cones, closed under faces, any two meeting in a common face. Unlike the toric
`Fan`, the cones need not be rational.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
structure PolyhedralFan (V : Type u) [AddCommGroup V] [Module ℝ V] where
  /-- The cones of the fan. -/
  cones : Finset (PointedCone ℝ V)
  nonempty : cones.Nonempty
  fg : ∀ σ ∈ cones, σ.FG
  lineal_eq_bot : ∀ σ ∈ cones, σ.lineal = ⊥
  isFaceOf_mem : ∀ σ ∈ cones, ∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ∈ cones
  inf_isFaceOf : ∀ σ ∈ cones, ∀ τ ∈ cones, (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ

namespace PolyhedralFan

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (Φ : PolyhedralFan V)

local notation "𝓐" => SymmetricAlgebra ℝ (Module.Dual ℝ V)

/-- The poset of cones of `Φ` (inclusion, which on a fan is the face relation); its
Alexandrov-open sets are the subfans.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
abbrev Cone : Type u := {σ : PointedCone ℝ V // σ ∈ Φ.cones}

/-- `I_σ ⊆ A = Sym(V^*)`, generated by the linear forms vanishing on `σ`: `A_σ = A / I_σ` is the
ring of polynomial functions on the span of `σ`; `I_0` is the augmentation ideal.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
def structureIdeal (σ : PointedCone ℝ V) : Ideal 𝓐 :=
  Ideal.span (SymmetricAlgebra.ι ℝ (Module.Dual ℝ V) '' {φ | ∀ v ∈ σ, φ v = 0})

/-- A sheaf of `A`-modules on the fan: `σ ↦ F(σ)` (sections over the subfan `[σ]`) with
restrictions to faces, `F(σ)` an `A_σ`-module.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
structure Sheaf where
  /-- Sections over `[σ]` and restrictions to faces. -/
  presheaf : Φ.Coneᵒᵖ ⥤ ModuleCat.{u} 𝓐
  smul_eq_zero : ∀ (σ : Φ.Cone) (a : 𝓐), a ∈ structureIdeal σ.1 →
    ∀ x : presheaf.obj (op σ), a • x = 0

variable {Φ}

/-- `F(∂σ)`: the compatible families of sections on the proper faces of `σ`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
def boundarySections (F : Φ.Coneᵒᵖ ⥤ ModuleCat.{u} 𝓐) (σ : Φ.Cone) :
    Submodule 𝓐 ((τ : {τ : Φ.Cone // τ < σ}) → F.obj (op τ.1)) :=
  ⨅ (τ₁ : {τ : Φ.Cone // τ < σ}) (τ₂ : {τ : Φ.Cone // τ < σ}) (hle : τ₁.1 ≤ τ₂.1),
    LinearMap.eqLocus ((F.map (homOfLE hle).op).hom ∘ₗ LinearMap.proj τ₂) (LinearMap.proj τ₁)

/-- The restriction `F(σ) → F(∂σ)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
def restrictBoundary (F : Φ.Coneᵒᵖ ⥤ ModuleCat.{u} 𝓐) (σ : Φ.Cone) :
    F.obj (op σ) →ₗ[𝓐] boundarySections F σ :=
  LinearMap.codRestrict _ (LinearMap.pi fun τ ↦ (F.map (homOfLE τ.2.le).op).hom) fun x ↦ by
    simp only [boundarySections, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.pi_apply]
    intro τ₁ τ₂ hle
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl

variable (Φ)

local notation "𝓖" => SymmetricAlgebra.evenGrading ℝ (Module.Dual ℝ V)

/-- A sheaf of graded `A`-modules: `A = Sym(V^*)` graded with `V^*` in degree 2
(`SymmetricAlgebra.evenGrading`), each `F(σ) = ⨁ᵢ F(σ)ⁱ` a graded `A`-module (`Aᵢ F(σ)ʲ ⊆ F(σ)ⁱ⁺ʲ`)
and the restrictions of degree `0`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
structure GradedSheaf extends Φ.Sheaf where
  /-- The graded pieces `F(σ)ⁱ`. -/
  grading : ∀ σ : Φ.Cone, ℤ → AddSubgroup (presheaf.obj (op σ))
  /-- `F(σ)` is the internal direct sum of its pieces. -/
  isInternal : ∀ σ : Φ.Cone, DirectSum.IsInternal (grading σ)
  /-- The action of `A` has degree `0`: `Aᵢ F(σ)ʲ ⊆ F(σ)ⁱ⁺ʲ`. -/
  smul_mem : ∀ (σ : Φ.Cone) {i j : ℤ} {a : 𝓐} {m : presheaf.obj (op σ)}, a ∈ 𝓖 i →
    m ∈ grading σ j → a • m ∈ grading σ (i + j)
  /-- The restrictions have degree `0`. -/
  map_mem : ∀ {σ τ : Φ.Cone} (hτσ : τ ≤ σ) {d : ℤ} {m : presheaf.obj (op σ)},
    m ∈ grading σ d → (presheaf.map (homOfLE hτσ).op).hom m ∈ grading τ d

/-- The equivariant intersection cohomology sheaf (minimal extension sheaf) `L` of the fan, a
sheaf of graded `A`-modules: `L(0) ≅ A_0 = ℝ`, in degree `0`; each `L(σ)` is a graded free
`A_σ`-module of finite rank (a homogeneous basis); for `σ ≠ 0` the degree-`0` restriction
`L(σ) → L(∂σ)` is surjective with kernel in `𝔪 L(σ)`, `𝔪 = I_0 = A⁺` the graded maximal ideal, so
that `L(σ)/𝔪 ≅ L(∂σ)/𝔪` as graded vector spaces (a graded projective cover).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.8, unnumbered, p. 78, prose (Bressler–Lunts [26]).
Catalogue: rt-con-bressler-lunts-intersection-cohomology-complex-poset-polytop. -/
structure EquivariantICSheaf extends Φ.GradedSheaf where
  free : ∀ σ : Φ.Cone, ∃ (n : ℕ) (e : (Fin n → 𝓐 ⧸ structureIdeal σ.1) ≃ₗ[𝓐]
    presheaf.obj (op σ)) (ν : Fin n → ℤ), ∀ j, e (Pi.single j 1) ∈ grading σ (ν j)
  unit : ∀ σ : Φ.Cone, σ.1 = ⊥ →
    Nonempty (presheaf.obj (op σ) ≃ₗ[𝓐] 𝓐 ⧸ structureIdeal σ.1) ∧ grading σ 0 = ⊤
  minimal : ∀ σ : Φ.Cone, σ.1 ≠ ⊥ → Function.Surjective (restrictBoundary presheaf σ) ∧
    LinearMap.ker (restrictBoundary presheaf σ) ≤ structureIdeal (⊥ : PointedCone ℝ V) • ⊤

end PolyhedralFan
