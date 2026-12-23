import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Algebra.Support

universe u v

/-- `C_c^∞(G) = C_c^∞(G, Ω)`: the `Ω`-valued functions on the topological group `G` that have
compact support and are smooth, i.e. fixed by right translation by some open subgroup. When
compact open subgroups form a basis at `1` (the source's standing hypothesis) ⸢open⸣ may be read
⸢compact open⸣, and smooth compactly supported functions are exactly the locally constant
compactly supported ones (the source's reading for `Ω = Q̄_ℓ`).
See more: caraiani-scholze-generic-part, p. 71, prose.
Catalogue: nt-def-hecke-algebra-space-of-smooth-compactly-supported-functions. -/
def compactlySupportedSmooth (G : Type*) [Group G] [TopologicalSpace G] (Ω : Type*) [CommRing Ω] :
    Submodule Ω (G → Ω) where
  carrier := {f | HasCompactSupport f ∧
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g}
  zero_mem' := ⟨HasCompactSupport.zero, ⊤, by rw [Subgroup.coe_top]; exact isOpen_univ,
    fun _ _ _ => rfl⟩
  add_mem' := fun ⟨hf, K, hK, hfK⟩ ⟨hg, K', hK', hgK'⟩ =>
    ⟨hf.add hg, K ⊓ K', by rw [Subgroup.coe_inf]; exact hK.inter hK', fun g k hk => by
      simp only [Pi.add_apply, hfK g k (Subgroup.mem_inf.mp hk).1,
        hgK' g k (Subgroup.mem_inf.mp hk).2]⟩
  smul_mem' c _ := fun ⟨hf, K, hK, hfK⟩ =>
    ⟨hf.smul_left, K, hK, fun g k hk => by simp only [Pi.smul_apply, hfK g k hk]⟩

namespace Subgroup

variable {G : Type u} [Group G] [TopologicalSpace G] (K : Subgroup G)

/-- The spherical Hecke algebra `Hur(G(F)) = C_c^∞(G(F)//K)`: the functions in `C_c^∞(G)` that
are invariant under left and under right translation by `K`. Its product is
`Subgroup.sphericalConvolution K`.
See more: caraiani-scholze-generic-part, p. 71, prose.
See more: getz-hahn, §9.1, unnumbered.
See more: getz-hahn, §4.2, unnumbered (p. 21, prose).
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
Catalogue: nt-def-spherical-hecke-algebra. -/
def sphericalHeckeAlgebra (Ω : Type*) [CommRing Ω] : Submodule Ω (G → Ω) where
  carrier := {f | f ∈ compactlySupportedSmooth G Ω ∧ (∀ k ∈ K, ∀ g, f (k * g) = f g) ∧
    ∀ k ∈ K, ∀ g, f (g * k) = f g}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨hf, hfl, hfr⟩ ⟨hg, hgl, hgr⟩ =>
    ⟨add_mem hf hg, fun k hk x => by simp only [Pi.add_apply, hfl k hk x, hgl k hk x],
      fun k hk x => by simp only [Pi.add_apply, hfr k hk x, hgr k hk x]⟩
  smul_mem' c _ := fun ⟨hf, hfl, hfr⟩ =>
    ⟨Submodule.smul_mem _ c hf, fun k hk x => by simp only [Pi.smul_apply, hfl k hk x],
      fun k hk x => by simp only [Pi.smul_apply, hfr k hk x]⟩

/-- Convolution on `Hur(G(F))`, `(f * g)(x) = ∫_G f(y) g(y⁻¹ x) dy` for the Haar measure with
`vol(K) = 1`. For `f` right- and `g` left-`K`-invariant the integrand is constant on each coset
`yK`, so the integral is the sum `Σ_{yK ∈ G/K} f(y) g(y⁻¹ x)` (each coset represented by
`Quotient.out`); for `K` compact open and `f` compactly supported the sum is finite.
See more: caraiani-scholze-generic-part, p. 71, prose.
See more: getz-hahn, §9.1, unnumbered.
See more: getz-hahn, §4.2, unnumbered (p. 21, prose).
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
Catalogue: nt-def-spherical-hecke-algebra. -/
noncomputable def sphericalConvolution {Ω : Type*} [CommRing Ω] (f g : G → Ω) (x : G) : Ω :=
  ∑ᶠ y : G ⧸ K, f y.out * g (y.out⁻¹ * x)

end Subgroup

/-- An irreducible admissible representation of `G` over the field `Ω`: a representation `ρ` on
an `Ω`-vector space `V` that is smooth (every vector is fixed by some open subgroup), admissible
(`V^K` is finite-dimensional for every compact open subgroup `K`) and irreducible.
See more: caraiani-scholze-generic-part, p. 71.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
structure IrreducibleAdmissibleRep (G : Type u) [Group G] [TopologicalSpace G] (Ω : Type v)
    [Field Ω] where
  /-- The underlying vector space. -/
  V : Type v
  /-- The additive group of `V`. -/
  [addCommGroup : AddCommGroup V]
  /-- The `Ω`-vector space structure of `V`. -/
  [module : Module Ω V]
  /-- The action of `G`. -/
  ρ : Representation Ω G V
  /-- Smoothness: every vector of `V` is fixed by some open subgroup of `G`. -/
  smooth : ∀ w : V, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K, ρ k w = w
  /-- Admissibility: `V^K` is finite-dimensional for every compact open subgroup `K`. -/
  admissible : ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
    FiniteDimensional Ω (Representation.invariants (ρ.comp K.subtype))
  /-- Irreducibility: `V ≠ 0` and `V` has no proper nonzero subrepresentation. -/
  irreducible : ρ.IsIrreducible

attribute [instance] IrreducibleAdmissibleRep.addCommGroup IrreducibleAdmissibleRep.module

variable (G : Type u) [Group G] [TopologicalSpace G] (Ω : Type v) [Field Ω]

/-- Isomorphism of irreducible admissible representations: a `G`-equivariant linear isomorphism.
See more: caraiani-scholze-generic-part, p. 71, prose.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
def IrreducibleAdmissibleRep.isoSetoid : Setoid (IrreducibleAdmissibleRep G Ω) where
  r π σ := Nonempty (π.ρ.Equiv σ.ρ)
  iseqv := ⟨fun π => ⟨.refl π.ρ⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- `Irr(G)`: the isomorphism classes of irreducible admissible representations of `G`
over `Ω`.
See more: caraiani-scholze-generic-part, p. 71.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
def AdmissibleIrr : Type (max u (v + 1)) := Quotient (IrreducibleAdmissibleRep.isoSetoid G Ω)

/-- `Groth(G)`: the virtual representations, i.e. the formal, possibly infinite, `ℤ`-linear
combinations `Σ n_π π` over `Irr(G)` that are locally finite: for every compact open subgroup
`K` only finitely many `π` with `n_π ≠ 0` have `π^K ≠ 0`. The finite combinations (the free
abelian group on `Irr(G)`) are the finitely supported elements.
See more: caraiani-scholze-generic-part, p. 71.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
def AdmissibleGroth : AddSubgroup (AdmissibleIrr G Ω → ℤ) where
  carrier := {c | ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
    {x | c x ≠ 0 ∧ ∃ π : IrreducibleAdmissibleRep G Ω,
      Quotient.mk _ π = x ∧ Representation.invariants (π.ρ.comp K.subtype) ≠ ⊥}.Finite}
  zero_mem' _ _ _ := by simp
  add_mem' {c d} hc hd K hK hK' := ((hc K hK hK').union (hd K hK hK')).subset
    fun x ⟨hx, hπ⟩ => by
      by_cases h : c x = 0
      · exact Or.inr ⟨fun h' => hx (by simp [h, h']), hπ⟩
      · exact Or.inl ⟨h, hπ⟩
  neg_mem' {c} hc K hK hK' := (hc K hK hK').subset fun x ⟨hx, hπ⟩ =>
    ⟨fun h => hx (by simp [h]), hπ⟩

/-- Shin's `ν_b`-acceptable elements: `δ = (δ_i)` acting on the isoclinic pieces `N_i` (slopes
`λ_i`, finite free over `L`, e.g. `L = Q̆_p`) is acceptable if `v(e) < v(e')` for every eigenvalue
`e` of `δ_i` and `e'` of `δ_j` whenever `λ_i > λ_j`. Eigenvalues are the roots of the
characteristic polynomials in an algebraically closed extension `E` with valuation `v` (`v_p`).
See more: caraiani-scholze-generic-part, p. 72, prose, recalling Definitions 6.1–6.2 of [Shi09].
Catalogue: nt-def-acceptable-function-and-b-acceptable-element. -/
def IsNuAcceptable {L E : Type*} [Field L] [Field E] [IsAlgClosed E] [Algebra L E]
    (v : AddValuation E (WithTop ℚ)) {r : ℕ} (slope : Fin r → ℚ) {N : Fin r → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module L (N i)] [∀ i, Module.Free L (N i)]
    [∀ i, Module.Finite L (N i)] (δ : ∀ i, Module.End L (N i)) : Prop :=
  ∀ i j, slope j < slope i → ∀ e ∈ (LinearMap.charpoly (δ i)).aroots E,
    ∀ e' ∈ (LinearMap.charpoly (δ j)).aroots E, v e < v e'

/-- Acceptable functions on `H × J` (`H = G(𝔸_f^p)`, `J = J_b(ℚ_p)` acting on the isoclinic
pieces `N_i` through `ρ`): the `Ω`-linear combinations of products `φ^p(h) φ_p(δ)` with
`φ^p ∈ C_c^∞(H)`, `φ_p ∈ C_c^∞(J)` and `φ_p` supported on `ν_b`-acceptable elements.
See more: caraiani-scholze-generic-part, p. 72, prose, recalling Definitions 6.1–6.2 of [Shi09].
Catalogue: nt-def-acceptable-function-and-b-acceptable-element. -/
def acceptableFunctions (H J : Type*) [Group H] [TopologicalSpace H] [Group J]
    [TopologicalSpace J] (Ω : Type*) [CommRing Ω] {L E : Type*} [Field L] [Field E] [IsAlgClosed E]
    [Algebra L E] (v : AddValuation E (WithTop ℚ)) {r : ℕ} (slope : Fin r → ℚ) {N : Fin r → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module L (N i)] [∀ i, Module.Free L (N i)]
    [∀ i, Module.Finite L (N i)] (ρ : ∀ i, Representation L J (N i)) :
    Submodule Ω (H × J → Ω) :=
  Submodule.span Ω {φ | ∃ φp ∈ compactlySupportedSmooth H Ω, ∃ φb ∈ compactlySupportedSmooth J Ω,
    (∀ δ, φb δ ≠ 0 → IsNuAcceptable v slope fun i => ρ i δ) ∧ φ = fun x => φp x.1 * φb x.2}
