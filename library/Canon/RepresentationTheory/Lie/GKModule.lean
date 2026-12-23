import Canon.Lemmas.ComplementaryLemmas.Automorphic.FiniteTranslates
import Canon.RepresentationTheory.Compact.GroupAlgebra
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Star.Unitary

open MeasureTheory
open scoped Manifold ContDiff Pointwise

/-- A continuous irreducible representation of `K` on `ℂⁿ`: a representative of a point of `K̂`.
See more: getz-hahn, §5.3, unnumbered (p. 26, prose).
Catalogue: nt-not-unitary-dual. -/
structure ContinuousIrrep (K : Type*) [Group K] [TopologicalSpace K] where
  /-- The dimension. -/
  n : ℕ
  /-- The action on `ℂⁿ`. -/
  rep : Representation ℂ K (Fin n → ℂ)
  continuous_apply : ∀ v, Continuous fun k => rep k v
  isIrreducible : rep.IsIrreducible

/-- Equivalence of representations (an invertible intertwiner exists).
See more: getz-hahn, §5.3, unnumbered (p. 26, prose).
Catalogue: nt-not-unitary-dual. -/
instance ContinuousIrrep.setoid (K : Type*) [Group K] [TopologicalSpace K] :
    Setoid (ContinuousIrrep K) where
  r σ τ := Nonempty (σ.rep.Equiv τ.rep)
  iseqv := ⟨fun σ => ⟨.refl σ.rep⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The unitary dual `K̂` of a compact group: equivalence classes of irreducible (continuous,
hence finite-dimensional and unitarisable) representations of `K`.
See more: getz-hahn, §5.3, unnumbered (p. 26, prose).
Catalogue: nt-not-unitary-dual. -/
def UnitaryDual (K : Type*) [Group K] [TopologicalSpace K] [CompactSpace K] : Type _ :=
  Quotient (ContinuousIrrep.setoid K)

namespace Representation

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The `σ`-isotypic subspace `V(σ)`: the sum of the `K`-stable subspaces of `V` on which `K`
acts by a representation in the class `σ`. A vector has `K`-type `σ` if it lies in `V(σ)`.
See more: getz-hahn, §5.3, unnumbered (p. 26, prose).
Catalogue: nt-def-isotypic-subspace. -/
def isotypicSubspace (ρ : Representation ℂ K V) (σ : UnitaryDual K) : Submodule ℂ V :=
  sSup {U | ∃ (τ : ContinuousIrrep K) (h : ∀ k, U ≤ U.comap (ρ k)),
    (Quotient.mk _ τ : UnitaryDual K) = σ ∧ Nonempty ((ρ.subrepresentation U h).Equiv τ.rep)}

/-- The space `V_fin = ⊕_{σ ∈ K̂} V(σ)` of `K`-finite vectors.
See more: getz-hahn, Definition 5.10.
Catalogue: nt-def-k-finite-vector. -/
def kFiniteVectors (ρ : Representation ℂ K V) : Submodule ℂ V :=
  ⨆ σ : UnitaryDual K, ρ.isotypicSubspace σ

end Representation

/-- A `(𝔤, K)`-module for the pair `(𝔤, K)` with `Ad : K → GL(𝔤)`, `𝔨 = Lie(K) ≤ 𝔤` and
`exp : 𝔨 → K`: a complex vector space `V` with a representation of `𝔤` and of `K` such that
(1) `V` is a countable direct sum of finite-dimensional `K`-stable subspaces (on which `K` acts
continuously); (2) `π(X)φ = (d/dt) π(exp tX)φ |_{t=0}` for `X ∈ 𝔨`; (3)
`π(k)π(X)π(k⁻¹) = π(Ad(k)X)`.
See more: getz-hahn, Definition 5.14.
Catalogue: nt-def-g-k-module. -/
structure GKModule (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (K : Type*) [Group K]
    [TopologicalSpace K] (Ad : Representation ℝ K 𝔤) (𝔨 : LieSubalgebra ℝ 𝔤) (exp : 𝔨 → K)
    (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The action of `𝔤`. -/
  lie : 𝔤 →ₗ[ℝ] Module.End ℂ V
  map_lie : ∀ X Y : 𝔤, lie ⁅X, Y⁆ = lie X * lie Y - lie Y * lie X
  /-- The action of `K`. -/
  rep : Representation ℂ K V
  continuous_apply : ∀ (v : V) (ℓ : Module.Dual ℂ V), Continuous fun k => ℓ (rep k v)
  exists_decomposition : ∃ W : ℕ → Submodule ℂ V, iSupIndep W ∧ ⨆ i, W i = ⊤ ∧
    ∀ i, FiniteDimensional ℂ (W i) ∧ ∀ k, W i ≤ (W i).comap (rep k)
  hasDerivAt : ∀ (X : 𝔨) (v : V) (ℓ : Module.Dual ℂ V),
    HasDerivAt (fun t : ℝ => ℓ (rep (exp (t • X)) v)) (ℓ (lie X v)) 0
  conj_eq : ∀ (k : K) (X : 𝔤), rep k * lie X * rep k⁻¹ = lie (Ad k X)

/-- A `(𝔤, K)`-module is admissible if its summands can be taken of pairwise distinct `K`-types,
i.e. every isotypic subspace `V(σ)` is finite-dimensional.
See more: getz-hahn, Definition 5.14.
Catalogue: nt-def-g-k-module. -/
def GKModule.IsAdmissible {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] {Ad : Representation ℝ K 𝔤} {𝔨 : LieSubalgebra ℝ 𝔤}
    {exp : 𝔨 → K} {V : Type*} [AddCommGroup V] [Module ℂ V] (M : GKModule 𝔤 K Ad 𝔨 exp V) : Prop :=
  ∀ σ : UnitaryDual K, FiniteDimensional ℂ (M.rep.isotypicSubspace σ)

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) [CompactSpace K]

/-- A representation of `G` (on a Hilbert space) is admissible with respect to the compact
subgroup `K` if `dim V(σ) < ∞` for every `σ ∈ K̂`.
See more: getz-hahn, §5.3, unnumbered (p. 26, prose).
Catalogue: nt-def-admissible-representation. -/
def IsKAdmissible {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ σ : UnitaryDual K, FiniteDimensional ℂ (isotypicSubspace (ρ.comp K.subtype) σ)

/-- A continuous representation of `G` on a Hilbert space `V` (each `π(g)` bounded, each orbit map
`g ↦ π(g)v` continuous) is admissible if `π(1_σ)V` is finite-dimensional for every irreducible `σ`
of `K`, where `π(1_σ)v = ∫_K 1_σ(k) π(k)v dμ(k)` (`1_σ` the fundamental idempotent, `μ` a Haar
measure on the Borel space `K`; any normalisation, since `1_σ` carries `μ(K)⁻¹`).
See more: getz-hahn, Definition 3.7.
Catalogue: nt-def-admissible-representation-2. -/
def IsAdmissibleViaIdempotents [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsHaarMeasure] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : Representation ℂ G V) : Prop :=
  (∀ v : V, Continuous fun g => ρ g v) ∧ (∀ g, Continuous (ρ g)) ∧
    ∀ σ : ContinuousIrrep K, FiniteDimensional ℂ
    (Submodule.span ℂ (Set.range fun v : V => ∫ k, fundamentalIdempotent μ σ.rep k • ρ k v ∂μ))

/-- Two Hilbert space representations of `G` are infinitesimally equivalent if their
`(𝔤, K)`-modules of `K`-finite vectors are isomorphic: a linear isomorphism `T` commuting with `K`
and carrying `(d/dt) ρ₁(exp tX) v|₀ = w` to `(d/dt) ρ₂(exp tX) (Tv)|₀ = Tw`.
See more: getz-hahn, §5.3, unnumbered (p. 27, prose, following Remark 5.16).
Catalogue: nt-def-infinitesimal-equivalence. -/
def InfinitesimallyEquivalent {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (exp : 𝔤 → G)
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) : Prop :=
  ∃ T : kFiniteVectors (ρ₁.comp K.subtype) ≃ₗ[ℂ] kFiniteVectors (ρ₂.comp K.subtype),
    (∀ (k : K) (v w : kFiniteVectors (ρ₁.comp K.subtype)),
      (w : V₁) = ρ₁ k v → (T w : V₂) = ρ₂ k (T v)) ∧
    ∀ (X : 𝔤) (v w : kFiniteVectors (ρ₁.comp K.subtype)),
      HasDerivAt (fun t : ℝ => ρ₁ (exp (t • X)) v) (w : V₁) 0 ↔
        HasDerivAt (fun t : ℝ => ρ₂ (exp (t • X)) (T v)) (T w : V₂) 0

end Representation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G]

/-- The complex-valued smooth functions on the Lie group `G` (the test functions).
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
def smoothComplexFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := (ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hf

variable {I G} in
/-- The left translate `y ↦ f(x y)` of a smooth function.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
def smoothComplexFunctions.translate (x : G) :
    smoothComplexFunctions I G →ₗ[ℂ] smoothComplexFunctions I G where
  toFun f := ⟨fun y => f.1 (x * y), f.2.comp contMDiff_mul_left⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I G} in
/-- The right translate `y ↦ f(y x)` of a smooth function.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
def smoothComplexFunctions.translateRight (x : G) :
    smoothComplexFunctions I G →ₗ[ℂ] smoothComplexFunctions I G where
  toFun f := ⟨fun y => f.1 (y * x), f.2.comp contMDiff_mul_right⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I G} in
/-- A distribution `T` on `G` is `K`-finite: its translates `f ↦ T(f(k · l))` by elements `k` and
`l` of the subgroup `K` span a finite-dimensional space.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
class smoothComplexFunctions.IsKFinite (K : Subgroup G)
    (T : smoothComplexFunctions I G →ₗ[ℂ] ℂ) : Prop where
  fg_span : (Submodule.span ℂ (Set.range fun k : K × K =>
    T ∘ₗ translate (k.1 : G) ∘ₗ translateRight (k.2 : G))).FG

namespace smoothComplexFunctions

variable {I G} {K : Subgroup G} {S T : smoothComplexFunctions I G →ₗ[ℂ] ℂ}

/-- A distribution is `K`-finite if its translates lie in a finite-dimensional space. -/
theorem isKFinite_of_forall_mem {V : Submodule ℂ (smoothComplexFunctions I G →ₗ[ℂ] ℂ)} (hV : V.FG)
    (h : ∀ k l : K, T ∘ₗ translate (k : G) ∘ₗ translateRight (l : G) ∈ V) : IsKFinite K T :=
  ⟨Submodule.FG.of_le hV (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => h k.1 k.2))⟩

/-- The zero distribution is `K`-finite. -/
instance : IsKFinite K (0 : smoothComplexFunctions I G →ₗ[ℂ] ℂ) :=
  isKFinite_of_forall_mem Submodule.fg_bot fun _ _ => (Submodule.mem_bot ℂ).2 rfl

/-- For a finite group `K` every distribution is `K`-finite. -/
instance [Finite K] : IsKFinite K T :=
  ⟨Submodule.fg_span (Set.finite_range _)⟩

/-- A sum of `K`-finite distributions is `K`-finite. -/
theorem IsKFinite.add (hS : IsKFinite K S) (hT : IsKFinite K T) : IsKFinite K (S + T) :=
  isKFinite_of_forall_mem (hS.fg_span.sup hT.fg_span) fun k l => by
    rw [LinearMap.add_comp]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨(k, l), rfl⟩)
      (Submodule.subset_span ⟨(k, l), rfl⟩)

/-- A multiple of a `K`-finite distribution is `K`-finite. -/
theorem IsKFinite.smul (c : ℂ) (hT : IsKFinite K T) : IsKFinite K (c • T) :=
  isKFinite_of_forall_mem hT.fg_span fun k l => by
    rw [LinearMap.smul_comp]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(k, l), rfl⟩)

/-- The convolution `f ↦ S_x(T_y(f(x y)))` of `K`-finite distributions is `K`-finite. -/
theorem IsKFinite.convolution (hS : IsKFinite K S) (hT : IsKFinite K T)
    (h : ∀ f, (fun x => T (translate x f)) ∈ smoothComplexFunctions I G)
    {U : smoothComplexFunctions I G →ₗ[ℂ] ℂ} (hU : ∀ f, U f = S ⟨_, h f⟩) : IsKFinite K U := by
  let R : Submodule ℂ (smoothComplexFunctions I G →ₗ[ℂ] ℂ) :=
    { carrier := {T | ∀ f, (fun x => T (translate x f)) ∈ smoothComplexFunctions I G}
      zero_mem' := fun _ => zero_mem _
      add_mem' := fun h h' f => add_mem (h f) (h' f)
      smul_mem' := fun c _ h f => Submodule.smul_mem _ c (h f) }
  let A : R →ₗ[ℂ] smoothComplexFunctions I G →ₗ[ℂ] smoothComplexFunctions I G :=
    { toFun := fun T =>
        { toFun := fun f => ⟨_, T.2 f⟩
          map_add' := fun f g => Subtype.ext (funext fun x => by simp only [map_add]; rfl)
          map_smul' := fun c f => Subtype.ext (funext fun x => by simp only [map_smul]; rfl) }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let τ : K × K → R := fun k => ⟨T ∘ₗ translate (k.1 : G) ∘ₗ translateRight (k.2 : G), fun f => by
    refine ((h (translateRight (k.2 : G) f)).comp (contMDiff_mul_right (a := (k.1 : G)))).congr
      fun x => congrArg T (Subtype.ext (funext fun y => congrArg f.1 ?_))
    simp only [mul_assoc]⟩
  have h1 : (Submodule.span ℂ (Set.range τ)).FG := by
    refine Submodule.fg_of_fg_map_injective R.subtype R.injective_subtype ?_
    rw [Submodule.map_span, ← Set.range_comp]
    exact hT.fg_span
  refine isKFinite_of_forall_mem (Submodule.FG.map₂
    ((LinearMap.llcomp ℂ _ _ ℂ).compl₂ A) hS.fg_span h1) fun k l => ?_
  have h2 : U ∘ₗ translate (k : G) ∘ₗ translateRight (l : G) = (LinearMap.llcomp ℂ _ _ ℂ).compl₂ A
      (S ∘ₗ translate ((k, 1) : K × K).1 ∘ₗ translateRight ((k, 1) : K × K).2) (τ (1, l)) :=
    LinearMap.ext fun f => (hU _).trans (congrArg S (Subtype.ext (funext fun x => ?_)))
  · rw [h2]
    exact Submodule.apply_mem_map₂ _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩)
  · refine congrArg T (Subtype.ext (funext fun y => congrArg f.1 ?_))
    simp [mul_assoc]

/-- A distribution with a continuous density on a compact group is `K`-finite if the
translates of the density span a finite-dimensional space. -/
theorem isKFinite_of_density {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [CompactSpace L] [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsHaarMeasure]
    (j : L →ₜ* G) {c : L → ℂ} (hc : Continuous c) (hc' : c ∈ ComplementaryLemmas.finiteTranslates L)
    (hT : ∀ f, T f = ∫ k, c k * f.1 (j k) ∂μ) : IsKFinite j.toMonoidHom.range T := by
  have := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  let W := Submodule.span ℂ (Set.range fun (k : L × L) (x : L) => c (k.1 * x * k.2))
  have hW : ∀ w ∈ W, Continuous w := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact hc.comp ((continuous_const_mul _).mul_const _)
    | zero => exact continuous_const
    | add u v _ _ hu hv => exact hu.add hv
    | smul a u _ hu => exact hu.const_smul a
  have hi : ∀ (w : W) (f : smoothComplexFunctions I G),
      Integrable (fun k => w.1 k * f.1 (j k)) μ := fun w f =>
    ((hW w w.2).mul (f.2.continuous.comp (map_continuous j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let D : W →ₗ[ℂ] smoothComplexFunctions I G →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun w f => ∫ k, w.1 k * f.1 (j k) ∂μ)
      (fun w w' f => by
        rw [← integral_add (hi w f) (hi w' f)]
        simp only [Submodule.coe_add, Pi.add_apply, add_mul])
      (fun a w f => by
        rw [smul_eq_mul, ← integral_const_mul]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun w f f' => by
        rw [← integral_add (hi w f) (hi w f')]
        simp only [Submodule.coe_add, Pi.add_apply, mul_add])
      (fun a w f => by
        rw [smul_eq_mul, ← integral_const_mul]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm])
  have hWf : FiniteDimensional ℂ W := hc'
  refine isKFinite_of_forall_mem (V := LinearMap.range D)
    (Module.Finite.iff_fg.1 inferInstance) ?_
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  refine ⟨⟨_, Submodule.subset_span ⟨(a⁻¹, b⁻¹), rfl⟩⟩, LinearMap.ext fun f => ?_⟩
  refine Eq.trans ?_ (hT _).symm
  let F (x : L) : ℂ := c (a⁻¹ * x * b⁻¹) * f.1 (j x)
  change ∫ x, F x ∂μ = ∫ x, c x * f.1 (j a * j x * j b) ∂μ
  rw [← integral_mul_right_eq_self F b, ← integral_mul_left_eq_self (fun x => F (x * b)) a]
  simp only [F, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left, map_mul]

end smoothComplexFunctions

variable {I G} in
/-- The distributions `T` that make up the archimedean Hecke algebra `H(G, K)`.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
structure smoothComplexFunctions.IsHecke (K : Subgroup G)
    (T : smoothComplexFunctions I G →ₗ[ℂ] ℂ) : Prop where
  /-- `T` is supported on `K`: it vanishes on test functions that vanish near `K`. -/
  apply_eq_zero : ∀ f : smoothComplexFunctions I G,
    (∃ U ∈ nhdsSet (K : Set G), ∀ x ∈ U, f.1 x = 0) → T f = 0
  /-- The translates `x ↦ T(f(x ·))` are smooth. -/
  smooth : ∀ f, (fun x => T (translate x f)) ∈ smoothComplexFunctions I G
  /-- `T` is `K`-finite. -/
  [isKFinite : IsKFinite K T]

/-- The archimedean Hecke algebra `H(G, K)` of the compact subgroup `K`: `K`-finite distributions on
`G` supported on `K` (vanishing on test functions that vanish near `K`) whose translates
`x ↦ T(f(x ·))` are smooth, so that the convolution below is defined. The source does not print
the word `K`-finite, which belongs to the usual definition: without it the point mass at `1` would
be a unit.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
def archimedeanHeckeAlgebra (K : Subgroup G) [CompactSpace K] :
    Submodule ℂ (smoothComplexFunctions I G →ₗ[ℂ] ℂ) where
  carrier := {T | smoothComplexFunctions.IsHecke K T}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => zero_mem _⟩
  add_mem' hS hT :=
    have := hS.isKFinite.add hT.isKFinite
    ⟨fun f hf => by simp only [LinearMap.add_apply, hS.1 f hf, hT.1 f hf, add_zero],
      fun f => add_mem (hS.2 f) (hT.2 f)⟩
  smul_mem' c _ hT :=
    have := hT.isKFinite.smul c
    ⟨fun f hf => by simp only [LinearMap.smul_apply, hT.1 f hf, smul_zero],
      fun f => Submodule.smul_mem _ c (hT.2 f)⟩

variable {I G}

/-- Convolution `(S * T)(f) = S_x(T_y(f(x y)))` in the archimedean Hecke algebra. It lands in
`H(G, K)`: `S * T` is regular because `T_y(f(x y z))` is the `x`-translate of `y ↦ T_z(f(y z))`,
and it is supported on `K` because `K` is compact (a neighbourhood `V K` of `K` and `K V'` of `K`
with `V K K V' ⊆ U` for any open `U ⊇ K`).
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
def archimedeanHeckeAlgebra.convolution {K : Subgroup G} [CompactSpace K]
    (S T : archimedeanHeckeAlgebra I G K) : archimedeanHeckeAlgebra I G K where
  val :=
    { toFun f := S.1 ⟨_, T.2.2 f⟩
      map_add' f g := by
        rw [← map_add]; congr 1
        exact Subtype.ext (funext fun x => by
          simp only [map_add, Submodule.coe_add, Pi.add_apply])
      map_smul' c f := by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        exact Subtype.ext (funext fun x => by
          simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]) }
  property := by
    have htr : ∀ (x : G) (f : smoothComplexFunctions I G),
        (⟨_, T.2.2 (smoothComplexFunctions.translate x f)⟩ : smoothComplexFunctions I G) =
          smoothComplexFunctions.translate x ⟨_, T.2.2 f⟩ := fun x f =>
      Subtype.ext (funext fun y => congrArg T.1 (Subtype.ext (funext fun z =>
        congrArg f.1 (mul_assoc x y z).symm)))
    refine { apply_eq_zero := fun f ⟨U, hU, hfU⟩ => S.2.1 _ ?_, smooth := fun f => ?_,
             isKFinite := S.2.isKFinite.convolution T.2.isKFinite T.2.2 fun _ => rfl }
    · have := topologicalGroup_of_lieGroup I ∞ (G := G)
      have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr ‹_›
      have hKU : (K : Set G) ⊆ interior U := subset_interior_iff_mem_nhdsSet.mpr hU
      obtain ⟨V₁, hV₁, hKV₁⟩ := compact_open_separated_mul_right hK isOpen_interior hKU
      obtain ⟨V₂, hV₂o, hV₂1, hV₂⟩ := exists_open_nhds_one_mul_subset hV₁
      have hW : (K : Set G) ⊆ (K : Set G) * V₂ := fun k hk => ⟨k, hk, 1, hV₂1, mul_one k⟩
      obtain ⟨V₃, hV₃, hV₃K⟩ := compact_open_separated_mul_left hK (hV₂o.mul_left) hW
      refine ⟨interior V₃ * (K : Set G), isOpen_interior.mul_right.mem_nhdsSet.mpr fun k hk =>
        ⟨1, mem_interior_iff_mem_nhds.mpr hV₃, k, hk, one_mul k⟩, ?_⟩
      rintro _ ⟨a, ha, k, hk, rfl⟩
      refine T.2.1 _ ⟨(K : Set G) * V₂, hV₂o.mul_left.mem_nhdsSet.mpr hW, ?_⟩
      rintro _ ⟨k', hk', b, hb, rfl⟩
      obtain ⟨k'', hk'', b', hb', he⟩ :=
        hV₃K ⟨a, interior_subset ha, k * k', K.mul_mem hk hk', rfl⟩
      refine hfU _ (interior_subset (hKV₁ ⟨k'', hk'', b' * b, hV₂ ⟨b', hb', b, hb, rfl⟩, ?_⟩))
      change k'' * (b' * b) = a * k * (k' * b)
      have he : k'' * b' = a * (k * k') := he
      rw [← mul_assoc, he, mul_assoc, mul_assoc, mul_assoc]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, htr]
      exact S.2.2 _

/-- The convolution product of `H(G, K)`.
See more: getz-hahn, equation (3.3.1).
Catalogue: nt-con-archimedean-hecke-algebra. -/
instance archimedeanHeckeAlgebra.instMul {K : Subgroup G} [CompactSpace K] :
    Mul (archimedeanHeckeAlgebra I G K) :=
  ⟨archimedeanHeckeAlgebra.convolution⟩

/-- The weight-`k` idempotent `ξ_k`, as a density against the probability Haar measure on `O(2)`:
the idempotent of the `Ind_{SO(2)}^{O(2)}(r_θ ↦ e^{ikθ})`-isotypic part: `4 cos kθ` at `r_θ` and
`0` off `SO(2)` for `k ≠ 0`; `1 + det` for `k = 0` (the induced representation is `1 ⊕ det`).
Its element of `H_∞` is `Matrix.orthogonalGroup.weightIdempotentHecke`.
See more: getz-hahn, p. 33, prose.
Catalogue: nt-con-weight-k-k-type-idempotent. -/
noncomputable def Matrix.orthogonalGroup.weightIdempotent (k : ℤ)
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) : ℂ :=
  if (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 then
    if k = 0 then 2 else 4 * (((Polynomial.Chebyshev.T ℝ k).eval
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) : ℝ) : ℂ)
  else 0

namespace Matrix.orthogonalGroup

/-- The density `ξ_k` is a polynomial in the entries. -/
theorem weightIdempotent_eq (k : ℤ) (g : orthogonalGroup (Fin 2) ℝ) :
    weightIdempotent k g = (((1 + (g : Matrix (Fin 2) (Fin 2) ℝ).det) / 2 * (if k = 0 then 2 else
      4 * (Polynomial.Chebyshev.T ℝ k).eval ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) : ℝ) : ℂ) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    have h := Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (A := (g : Matrix (Fin 2) (Fin 2) ℝ)) g.2)
    exact mul_self_eq_one_iff.mp (by simpa only [star_trivial] using h)
  simp only [weightIdempotent]
  rcases hdet with h | h
  · simp only [h, ↓reduceIte]
    split_ifs <;> push_cast <;> ring
  · simp only [h, neg_eq_self, one_ne_zero, ↓reduceIte, add_neg_cancel, zero_div, zero_mul,
      Complex.ofReal_zero]

/-- The translates of the density `ξ_k` span a finite-dimensional space. -/
theorem weightIdempotent_mem_finiteTranslates (k : ℤ) :
    weightIdempotent k ∈ ComplementaryLemmas.finiteTranslates (orthogonalGroup (Fin 2) ℝ) := by
  let ρ : orthogonalGroup (Fin 2) ℝ →* Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.ofRealHom.mapMatrix (m := Fin 2)).toMonoidHom.comp (orthogonalGroup (Fin 2) ℝ).subtype
  let e (i j : Fin 2) : ComplementaryLemmas.finiteTranslates (orthogonalGroup (Fin 2) ℝ) :=
    ⟨_, ComplementaryLemmas.entry_mem_finiteTranslates ρ i j⟩
  let c : ComplementaryLemmas.finiteTranslates (orthogonalGroup (Fin 2) ℝ) :=
    if k = 0 then 2 else 4 * Polynomial.aeval (e 0 0) (Polynomial.Chebyshev.T ℂ k)
  let P := algebraMap ℂ _ (1 / 2) * (1 + (e 0 0 * e 1 1 - e 0 1 * e 1 0)) * c
  have h : weightIdempotent k = P.1 := funext fun g => by
    let φ := (Pi.evalAlgHom ℂ (fun _ : orthogonalGroup (Fin 2) ℝ => ℂ) g).comp
      (ComplementaryLemmas.finiteTranslates (orthogonalGroup (Fin 2) ℝ)).val
    change _ = φ P
    have hφ (i j : Fin 2) : φ (e i j) = ((g : Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ) := rfl
    have hc : φ c = if k = 0 then 2 else
        4 * (Polynomial.Chebyshev.T ℂ k).eval ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) := by
      simp only [c, apply_ite φ, map_mul, map_ofNat, ← Polynomial.aeval_algHom_apply, hφ,
        Polynomial.coe_aeval_eq_eval]
    simp only [P, weightIdempotent_eq, map_mul, map_add, map_sub, map_one, hφ, hc, det_fin_two,
      AlgHom.commutes]
    have hT : (((Polynomial.Chebyshev.T ℝ k).eval ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) : ℝ) : ℂ) =
        (Polynomial.Chebyshev.T ℂ k).eval ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) :=
      @Polynomial.Chebyshev.algebraMap_eval_T ℝ ℂ _ _ _ _ _
    rw [← hT, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> push_cast <;> ring
  exact h ▸ P.2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `O(n)` inside `GL(ℝⁿ) = (ℝⁿ →L[ℝ] ℝⁿ)ˣ`, a Lie group as the units of a complete normed
algebra (`Units` in `Geometry/Manifold/Instances/UnitsOfNormedAlgebra`): `A ↦ (x ↦ A x)`.
See more: getz-hahn, p. 33, prose.
Catalogue: nt-con-weight-k-k-type-idempotent. -/
noncomputable def toGL :
    orthogonalGroup n ℝ →ₜ* (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)ˣ where
  toMonoidHom := (Units.map (toEuclideanCLM (n := n) (𝕜 := ℝ)).toRingEquiv.toMonoidHom).comp
    Unitary.toUnits
  continuous_toFun := by
    have hc : Continuous fun A : Matrix n n ℝ => toEuclideanCLM (n := n) (𝕜 := ℝ) A :=
      LinearMap.continuous_of_finiteDimensional
        (toEuclideanCLM (n := n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
    refine Units.continuous_iff.mpr ⟨hc.comp continuous_subtype_val, ?_⟩
    exact hc.comp (continuous_star.comp continuous_subtype_val)

/-- `O(n)` is compact: it is closed and its entries lie in `[-1, 1]`.
See more: getz-hahn, p. 33, prose.
Catalogue: nt-con-weight-k-k-type-idempotent. -/
instance : CompactSpace (orthogonalGroup n ℝ) := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_unitary fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary hA i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

/-- `O(n)` is a compact subgroup of `GL(ℝⁿ)`.
See more: getz-hahn, p. 33, prose.
Catalogue: nt-con-weight-k-k-type-idempotent. -/
instance : CompactSpace (toGL (n := n)).toMonoidHom.range :=
  isCompact_iff_compactSpace.mp (by
    rw [MonoidHom.coe_range]; exact isCompact_range (map_continuous (toGL (n := n))))

/-- `End(ℝ²)`, whose units are `GL₂(ℝ)`. -/
local notation "𝔐₂" => EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)

/-- The weight-`k` idempotent `ξ_k ∈ H_∞ = H(GL₂(ℝ), O(2))`: the distribution
`f ↦ ∫_{O(2)} ξ_k(g) f(g) dμ(g)`, with `ξ_k` the density `weightIdempotent k` and `μ` the
probability Haar measure on `O(2)`. It is supported on `O(2)` (the integrand vanishes when `f`
vanishes near `O(2)`) and regular (`x ↦ ∫ ξ_k(g) f(x g) dμ(g)` is smooth, by differentiation
under the integral sign through a cut-off equal to `1` on `O(2)` and supported in a compact set of
units), so it lies in `archimedeanHeckeAlgebra`.
See more: getz-hahn, p. 33, prose.
Catalogue: nt-con-weight-k-k-type-idempotent. -/
noncomputable def weightIdempotentHecke (k : ℤ) [MeasurableSpace (orthogonalGroup (Fin 2) ℝ)]
    [BorelSpace (orthogonalGroup (Fin 2) ℝ)] (μ : Measure (orthogonalGroup (Fin 2) ℝ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    archimedeanHeckeAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ toGL.toMonoidHom.range :=
  have hP : ∃ P : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℂ,
      Continuous P ∧ ∀ g, weightIdempotent k g = P (toGL g) := by
    let e : Fin 2 → Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun i j A => (A (EuclideanSpace.single j 1)).ofLp i
    have he : ∀ i j, Continuous (e i j) := fun i j =>
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _ |>.comp
        (continuous_id.clm_apply continuous_const))
    have hge : ∀ (g : orthogonalGroup (Fin 2) ℝ) i j, e i j (toGL g) = (g : Matrix _ _ ℝ) i j :=
      fun g i j => by
        show ((g : Matrix _ _ ℝ) *ᵥ Pi.single j 1) i = _
        rw [mulVec_single_one]; rfl
    refine ⟨fun A => (((1 + (e 0 0 A * e 1 1 A - e 0 1 A * e 1 0 A)) / 2 *
      (if k = 0 then 2 else 4 * (Polynomial.Chebyshev.T ℝ k).eval (e 0 0 A)) : ℝ) : ℂ), ?_, ?_⟩
    · refine Complex.continuous_ofReal.comp (Continuous.mul (by fun_prop) ?_)
      exact continuous_if_const _ (fun _ => continuous_const)
        (fun _ => continuous_const.mul ((Polynomial.continuous _).comp (he 0 0)))
    · intro g
      simp only [hge, ← Matrix.det_fin_two, weightIdempotent_eq]
  have hcont : Continuous fun g : orthogonalGroup (Fin 2) ℝ => weightIdempotent k g :=
    let ⟨_, hc, h⟩ := hP; (funext h) ▸ hc.comp (Units.continuous_val.comp (map_continuous toGL))
  have hint : ∀ f : smoothComplexFunctions 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
      Integrable (fun g => weightIdempotent k g * f.1 (toGL g)) μ := fun f =>
    (hcont.mul (f.2.continuous.comp (map_continuous toGL))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hreg : ∀ {f : 𝔐₂ˣ → ℂ}, ContMDiff 𝓘(ℝ, 𝔐₂) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff 𝓘(ℝ, 𝔐₂) 𝓘(ℝ, ℂ) ∞ fun x => ∫ g, weightIdempotent k g * f (x * toGL g) ∂μ := by
    intro f hf
    obtain ⟨P, hPc, hPξ⟩ := hP
    let : MeasurableSpace 𝔐₂ := borel 𝔐₂
    have : BorelSpace 𝔐₂ := ⟨rfl⟩
    obtain ⟨F, hF, hF1⟩ : ∃ F : 𝔐₂ → ℂ, ContDiffOn ℝ ∞ F {x | IsUnit x} ∧
        ∀ x : 𝔐₂ˣ, F x = f x := ⟨fun p => f ((chartAt 𝔐₂ (1 : 𝔐₂ˣ)).symm p),
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
        ((contMDiffOn_chart_symm (x := (1 : 𝔐₂ˣ))).mono fun _ ⟨u, hu⟩ =>
          hu ▸ (chartAt 𝔐₂ (1 : 𝔐₂ˣ)).map_source (Set.mem_univ u))),
        fun x => congrArg f ((chartAt 𝔐₂ (1 : 𝔐₂ˣ)).left_inv (Set.mem_univ x))⟩
    have hC : IsCompact (Set.range fun g : orthogonalGroup (Fin 2) ℝ => (toGL g : 𝔐₂)) :=
      isCompact_range (Units.continuous_val.comp (map_continuous toGL))
    obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC Units.isOpen
      (by rintro _ ⟨g, rfl⟩; exact (toGL g).isUnit)
    obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, 𝔐₂) (n := ⊤)
      isOpen_interior.isClosed_compl hC.isClosed (Set.disjoint_compl_left_iff_subset.mpr hCL)
    have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
    have hχL : tsupport χ ⊆ L := closure_minimal (fun y hy => by_contra fun hyL =>
      hy (hχ0 fun h => hyL (interior_subset h))) hL.isClosed
    let g : 𝔐₂ → 𝔐₂ → ℂ := fun p y => (χ y : ℂ) * F (p * y)
    let Ψ : 𝔐₂ → ℂ := fun p => convolution (fun t : 𝔐₂ => P (-t)) (g p)
      (ContinuousLinearMap.mul ℝ ℂ) (Measure.map (fun g => -(toGL g : 𝔐₂)) μ) 0
    have hφ : Topology.IsClosedEmbedding fun g : orthogonalGroup (Fin 2) ℝ => -(toGL g : 𝔐₂) :=
      (continuous_neg.comp (Units.continuous_val.comp (map_continuous toGL))).isClosedEmbedding
        fun a b h => Subtype.ext (toEuclideanCLM.injective (neg_injective h))
    have hΦ : (fun x : 𝔐₂ˣ => ∫ g, weightIdempotent k g * f (x * toGL g) ∂μ) =
        Ψ ∘ Units.val := by
      funext x
      simp only [Ψ, Function.comp_apply, convolution_def, hφ.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only [g, zero_sub, neg_neg, ContinuousLinearMap.mul_apply', hPξ, ← Units.val_mul, hF1,
        hχ1 ⟨a, rfl⟩, Pi.one_apply, Complex.ofReal_one, one_mul]
    have hΨ : ∀ x₀ : 𝔐₂ˣ, ContDiffAt ℝ ∞ Ψ x₀ := by
      intro x₀
      obtain ⟨s, hs, hso, hx₀s⟩ := eventually_nhds_iff.mp
        (hL.eventually_forall_of_forall_eventually (x₀ := (x₀ : 𝔐₂))
          (P := fun p y => IsUnit (p * y)) fun y hy =>
            (Units.isOpen.preimage continuous_mul).mem_nhds (x₀.isUnit.mul (hLU hy)))
      have hg : ContDiffOn ℝ ∞ ↿g (s ×ˢ Set.univ) := by
        rintro ⟨p, y⟩ ⟨hp, -⟩
        refine ContDiffAt.contDiffWithinAt ?_
        by_cases hy : y ∈ tsupport χ
        · have h1 : ContDiffAt ℝ ∞ (fun q : 𝔐₂ × 𝔐₂ => F (q.1 * q.2)) (p, y) :=
            (hF.contDiffAt (Units.isOpen.mem_nhds (hs p hp y (hχL hy)))).comp (p, y)
              contDiff_mul.contDiffAt
          exact (Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_snd)).contDiffAt.mul h1
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            (notMem_tsupport_iff_eventuallyEq.mp hy)] with q hq
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.zero_apply] at hq
          show ((χ q.2 : ℝ) : ℂ) * F (q.1 * q.2) = 0
          rw [hq, Complex.ofReal_zero, zero_mul]
      exact (contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.mul ℝ ℂ)
        (v := fun _ : 𝔐₂ => (0 : 𝔐₂)) contDiffOn_const hso hL (fun p y _ hy => by
          simp only [g, hχ0 fun h => hy (interior_subset h), Pi.zero_apply,
            Complex.ofReal_zero, zero_mul])
        (hPc.comp continuous_neg).locallyIntegrable hg).contDiffAt (hso.mem_nhds hx₀s)
    rw [hΦ]
    exact fun x₀ => (contMDiffAt_iff_contDiffAt.mpr (hΨ x₀)).comp x₀
      Units.contMDiff_val.contMDiffAt
  { val :=
      { toFun f := ∫ g, weightIdempotent k g * f.1 (toGL g) ∂μ
        map_add' f f' := by
          simp only [Submodule.coe_add, Pi.add_apply, mul_add]
          exact integral_add (hint f) (hint f')
        map_smul' c f := by
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_left_comm _ c]
          exact integral_const_mul c _ }
    property :=
      { apply_eq_zero := fun f ⟨_, hU, hfU⟩ =>
          integral_eq_zero_of_ae (Filter.Eventually.of_forall fun g => by
            show weightIdempotent k g * f.1 (toGL g) = 0
            rw [hfU (toGL g) (subset_of_mem_nhdsSet hU ⟨g, rfl⟩), mul_zero])
        smooth := fun f => hreg f.2
        isKFinite := smoothComplexFunctions.isKFinite_of_density μ toGL hcont
          (weightIdempotent_mem_finiteTranslates k) fun _ => rfl } }

end Matrix.orthogonalGroup
