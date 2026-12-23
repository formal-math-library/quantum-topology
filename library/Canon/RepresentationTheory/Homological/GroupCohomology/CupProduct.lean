import Canon.FieldTheory.Galois.Cohomology
import Canon.RepresentationTheory.Homological.GroupCohomology.Tate
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

universe u

open CategoryTheory MonoidalCategory

namespace TateCohomology

variable (R G : Type u) [CommRing R] [Group G] [Fintype G]

/-- A system of cup products in Tate cohomology of the finite group `G`: for every `G`-equivariant
bilinear pairing `φ : M ⊗ N ⟶ P`, bilinear maps `x ∪ y : Ĥʳ(G,M) × Ĥˢ(G,N) → Ĥᵗ(G,P)`
(`r + s = t`), natural in `(M, N, P, φ)`, induced by `φ` on `Ĥ⁰ = M^G / N_G M` in degree `(0,0)`,
and satisfying `δ(x) ∪ y = δ(x ∪ y)` and `x ∪ δ(y) = (-1)^r δ(x ∪ y)` (0.1.1)–(0.1.2). Such a
system exists and is unique; it is *the* cup product: this is asserted, not proved, here. The
cited page states only the existence; the uniqueness is taken from the reference named in the
module header.
Original citation: Shimura, On modular forms of half integral weight.
See more: Sharifi, Group and Galois Cohomology, Theorem 1.9.12; Sharifi, Algebraic Number Theory
(after Shimura, 1973).
Catalogue: nt-con-cup-product. -/
structure CupProduct where
  /-- The cup product `x ∪ y ∈ Ĥᵗ(G,P)` of `x ∈ Ĥʳ(G,M)`, `y ∈ Ĥˢ(G,N)` for the pairing `φ`. -/
  cup : ∀ {M N P : Rep.{u} R G} (_ : M ⊗ N ⟶ P) (r s t : ℤ) (_ : r + s = t),
    tateCohomology M r →ₗ[R] tateCohomology N s →ₗ[R] tateCohomology P t
  /-- Naturality: `f_* x ∪' g_* y = h_* (x ∪ y)` when `φ ≫ h = (f ⊗ g) ≫ φ'`. -/
  cup_naturality : ∀ {M N P M' N' P' : Rep.{u} R G} (φ : M ⊗ N ⟶ P) (φ' : M' ⊗ N' ⟶ P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'), φ ≫ h = (f ⊗ₘ g) ≫ φ' →
    ∀ (r s t : ℤ) (hrs : r + s = t) (x : tateCohomology M r) (y : tateCohomology N s),
      cup φ' r s t hrs (((tateCohomologyFunctor r).map f).hom x)
        (((tateCohomologyFunctor s).map g).hom y) =
        ((tateCohomologyFunctor t).map h).hom (cup φ r s t hrs x y)
  /-- Degree `(0,0)`: the class of an invariant `m` cupped with that of `n` is that of
  `φ(m ⊗ n)`. -/
  cup_zero : ∀ {M N P : Rep.{u} R G} (φ : M ⊗ N ⟶ P) (x : (tateComplex M).cycles 0)
    (y : (tateComplex N).cycles 0) (z : (tateComplex P).cycles 0),
    (∀ v : Fin 0 → G, ((tateComplex P).iCycles 0).hom z v =
      φ.hom (((tateComplex M).iCycles 0).hom x v ⊗ₜ[R] ((tateComplex N).iCycles 0).hom y v)) →
    cup φ 0 0 0 (add_zero 0) (((tateComplex M).homologyπ 0).hom x)
      (((tateComplex N).homologyπ 0).hom y) = ((tateComplex P).homologyπ 0).hom z
  /-- (0.1.1): `δ x ∪ y = δ (x ∪ y)` for pairings `φᵢ : Sᵢ ⊗ N ⟶ Tᵢ` compatible with `S` and `T`. -/
  cup_δ_left : ∀ {S T : ShortComplex (Rep.{u} R G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {N : Rep.{u} R G} (φ₁ : S.X₁ ⊗ N ⟶ T.X₁) (φ₂ : S.X₂ ⊗ N ⟶ T.X₂) (φ₃ : S.X₃ ⊗ N ⟶ T.X₃),
    φ₁ ≫ T.f = (S.f ▷ N) ≫ φ₂ → φ₂ ≫ T.g = (S.g ▷ N) ≫ φ₃ →
    ∀ (r s t : ℤ) (h : r + s = t) (x : tateCohomology S.X₃ r) (y : tateCohomology N s),
      cup φ₁ (r + 1) s (t + 1) (by omega) ((δ hS r).hom x) y = (δ hT t).hom (cup φ₃ r s t h x y)
  /-- (0.1.2): `x ∪ δ y = (-1)^r δ (x ∪ y)` for pairings `φᵢ : M ⊗ Sᵢ ⟶ Tᵢ` compatible with
  `S` and `T`. -/
  cup_δ_right : ∀ {S T : ShortComplex (Rep.{u} R G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {M : Rep.{u} R G} (φ₁ : M ⊗ S.X₁ ⟶ T.X₁) (φ₂ : M ⊗ S.X₂ ⟶ T.X₂) (φ₃ : M ⊗ S.X₃ ⟶ T.X₃),
    φ₁ ≫ T.f = (M ◁ S.f) ≫ φ₂ → φ₂ ≫ T.g = (M ◁ S.g) ≫ φ₃ →
    ∀ (r s t : ℤ) (h : r + s = t) (x : tateCohomology M r) (y : tateCohomology S.X₃ s),
      cup φ₁ r (s + 1) (t + 1) (by omega) x ((δ hS s).hom y) =
        ((r.negOnePow : ℤˣ) : ℤ) • (δ hT t).hom (cup φ₃ r s t h x y)

end TateCohomology

namespace ProfiniteGrp

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The diagram `U ↦ G/U` of finite quotients of `G` by its open normal subgroups of finite index.
See more: Milne, *Arithmetic duality theorems*, §2, unnumbered, prose, p. 26.
Catalogue: nt-not-completion-n-relative-to-finite-index-subgroups. -/
def openCompletionDiagram [IsTopologicalGroup G] :
    {U : FiniteIndexNormalSubgroup (GrpCat.of G) // IsOpen (U : Set G)} ⥤ ProfiniteGrp.{u} :=
  (Subtype.mono_coe _).functor ⋙ ProfiniteCompletion.diagram (GrpCat.of G)

/-- The completion `G^ = lim G/U` of a topological group `G` for the topology whose basic
neighbourhoods of `1` are the open normal subgroups of finite index (every open subgroup of finite
index contains one, the intersection of its finitely many conjugates, open as conjugation is
continuous).
With the discrete topology this is the profinite completion of the abstract group `G`.
See more: Milne, *Arithmetic duality theorems*, §2, unnumbered, prose, p. 26.
Catalogue: nt-not-completion-n-relative-to-finite-index-subgroups. -/
def openCompletion [IsTopologicalGroup G] : ProfiniteGrp.{u} :=
  limit (openCompletionDiagram G)

/-- The canonical homomorphism `G → G^`, `g ↦ (g U)_U`.
See more: Milne, *Arithmetic duality theorems*, §2, unnumbered, prose, p. 26.
Catalogue: nt-not-completion-n-relative-to-finite-index-subgroups. -/
def openCompletion.eta [IsTopologicalGroup G] : G →* openCompletion G where
  toFun x := ⟨fun _ => QuotientGroup.mk x, fun _ _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end ProfiniteGrp

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

/-- The *locally trivial* classes of `Hⁿ_cts(G, M)` for a family of subgroups `(D v)_v`: those whose
restriction to `Hⁿ_cts(D v, M)` vanishes for every `v`. For `G = W_K` the Weil group of a global
field `K`, `D v` the image of `W_{K_v}` and `n = 1`, these are the locally trivial classes.
See more: Milne, *Arithmetic duality theorems*, §8, p. 113, prose, before Theorem 8.13.
Catalogue: nt-def-locally-trivial-cohomology-class. -/
noncomputable def locallyTrivial {V : Type*} (D : V → Subgroup G) (n : ℕ) :
    Submodule k (inhomogeneousCohomology A hA n) :=
  ⨅ v, LinearMap.ker (restriction A hA (D v) n).hom

end ContinuousCohomology
