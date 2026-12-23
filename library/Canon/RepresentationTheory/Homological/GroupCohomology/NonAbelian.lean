import Canon.RepresentationTheory.Homological.GroupCohomology.Continuous
import Canon.RingTheory.FormalGroup.GaloisDescent
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix

universe u

open CategoryTheory

namespace Module.Basis

variable {ι Λ W : Type*} [Finite ι] [Semiring Λ] [TopologicalSpace Λ] [AddCommMonoid W]
  [Module Λ W]

/-- The *product topology* on a finite free `Λ̃`-module `W` defined by a basis `b`: the topology
making the coordinate isomorphism `W ≃ Λ̃^d` a homeomorphism, with `Λ̃^d` given the product of the
topologies of the factors. For a topological ring `Λ̃` it is `moduleTopology Λ̃ W`, and so it does
not depend on `b`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, unnumbered (p. 250).
Catalogue: nt-con-product-topology-on-a-finite-free-module. -/
@[instance_reducible] noncomputable def productTopology (b : Basis ι Λ W) : TopologicalSpace W :=
  TopologicalSpace.induced b.equivFun inferInstance

end Module.Basis

namespace TateSen

variable {Λ : Type*} [Semiring Λ] (v : Λ → WithTop ℝ)

/-- `Λ̃_{≥m} = {x ∈ Λ̃ : v(x) ≥ m}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, unnumbered, p. 250.
Catalogue: nt-con-topology-on-a-finite-free-module-and-its-filtration-w-m. -/
def ringFiltration (m : ℝ) : Set Λ :=
  {x | (m : WithTop ℝ) ≤ v x}

variable {ι W : Type*} [AddCommMonoid W] [Module Λ W]

/-- `W_{≥m}` for a finite free `Λ̃`-module `W` with basis `b`: the elements `Σ aᵢ bᵢ` with every
`aᵢ ∈ Λ̃_{≥m}`, i.e. `Λ̃_{≥m}` times the `Λ̃_{≥0}`-span of `b`. The source writes `Λ̃_{≥m} · W`;
see the module docstring for why the coordinate reading is used.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, unnumbered, p. 250.
Catalogue: nt-con-topology-on-a-finite-free-module-and-its-filtration-w-m. -/
def moduleFiltration (b : Module.Basis ι Λ W) (m : ℝ) : Set W :=
  {w | ∀ i, b.repr w i ∈ ringFiltration v m}

/-- `v_Λ(M) = min_{i,j} v_Λ(m_{ij})` for a matrix `M` over `Λ̃`. It is stated for rectangular
matrices over any finite index types; the empty matrix has `v_Λ = +∞`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 14.1.1.
Catalogue: nt-def-v-m-for-a-matrix-m-over. -/
def matrixVal {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n Λ) : WithTop ℝ :=
  Finset.univ.inf fun ij : m × n => v (M ij.1 ij.2)

/-- The valuation of `w ∈ W` in the basis `b`: `v(w) = minᵢ v_Λ(aᵢ)` for `w = Σ aᵢ bᵢ`. This is
the valuation on `W` that the source extends to cochains. It depends on `b`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, prose (before Lemma 14.3.1).
Catalogue: nt-def-valuation-v-extended-to-continuous-cochains. -/
noncomputable def basisVal [Fintype ι] (b : Module.Basis ι Λ W) (w : W) : WithTop ℝ :=
  Finset.univ.inf fun i => v (b.repr w i)

/-- `v_Λ(f) = inf_{g ∈ Gⁿ} v(f(g₁, …, gₙ))` for an `n`-cochain `f : Gⁿ → W`, with `v` on `W` taken
in the basis `b`. It is defined for every cochain. For a continuous cochain on a compact `G` it is
`> -∞`; in general it is an element of `EReal`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, prose (before Lemma 14.3.1).
Catalogue: nt-def-valuation-v-extended-to-continuous-cochains. -/
noncomputable def cochainVal [Fintype ι] (b : Module.Basis ι Λ W) {G : Type*} {n : ℕ}
    (f : (Fin n → G) → W) : EReal :=
  ⨅ g, (WithBot.some (basisVal v b (f g)) : EReal)

end TateSen

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Λ : Type*) {W : Type u} [Ring Λ] [TopologicalSpace Λ] [Algebra k Λ] [AddCommGroup W]
  [Module Λ W] [Module k W] [IsScalarTower k Λ W] [TopologicalSpace W] [IsModuleTopology Λ W]

/-- The continuous cochain complex `C^•(G, W)` for a `Λ̃`-module `W` with its canonical topology
(the module topology, which for finite free `W` is the product topology of any basis). Here
`Cⁿ(G, W)` is the module of continuous maps `Gⁿ → W`, and `∂` is the usual inhomogeneous
coboundary. `G` acts `k`-linearly on `W`, `Λ̃` being a `k`-algebra, and continuously on `G × W`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.3, unnumbered (p. 250).
Catalogue: nt-def-continuous-group-cohomology-cochain-complex. -/
noncomputable def moduleTopologyCochains (ρ : Representation k G W)
    (hρ : Continuous fun p : G × W => ρ p.1 p.2) : CochainComplex (ModuleCat k) ℕ :=
  haveI := IsModuleTopology.topologicalAddGroup Λ W
  haveI : ContinuousConstSMul k W := ⟨fun c => by
    simpa only [algebraMap_smul] using
      (continuous_const_smul (algebraMap k Λ c) : Continuous fun w : W => algebraMap k Λ c • w)⟩
  ContinuousCohomology.inhomogeneousCochains (Rep.of ρ) hρ

end ContinuousCohomology

namespace Matrix

variable (G Λ : Type*) [Monoid G] [Semiring Λ] [MulSemiringAction G Λ] (n : Type*) [Fintype n]
  [DecidableEq n]

/-- `G` acts entrywise on square matrices over `Λ̃`, `g(M)_{ij} = g(M_{ij})`. Since `G` acts by
ring automorphisms, `g(MN) = g(M) g(N)` and `g(1) = 1`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 14.1.2.
Catalogue: nt-def-continuous-cohomology-h-1-g-gl-d-classifying-finite-free-sem. -/
abbrev entrywiseMulDistribMulAction : MulDistribMulAction G (Matrix n n Λ) where
  toMulAction := inferInstance
  smul_mul g P Q := by
    ext i j
    simp only [smul_apply, mul_apply, Finset.smul_sum, smul_mul']
  smul_one g := by
    ext i j
    rw [smul_apply, one_apply]
    split_ifs <;> simp only [smul_one, smul_zero]

/-- The entrywise action of `G` on `GL_n(Λ̃)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 14.1.2.
Catalogue: nt-def-continuous-cohomology-h-1-g-gl-d-classifying-finite-free-sem. -/
abbrev GeneralLinearGroup.entrywiseMulDistribMulAction : MulDistribMulAction G (GL n Λ) :=
  letI := Matrix.entrywiseMulDistribMulAction G Λ n
  Units.mulDistribMulActionRight

end Matrix

namespace groupCohomology

/-- The pointed set `H¹(G, GL_d(Λ̃))` of continuous `1`-cocycles `G → GL_d(Λ̃)` modulo being
cohomologous. `G` acts entrywise, `GL_d(Λ̃)` carries the topology of `Λ̃` entrywise (via the units
of the matrix ring), and the base point is the class of the trivial cocycle. It classifies the
finite free rank-`d` `Λ̃`-modules with a continuous semilinear `G`-action (Exercise 14.4.1; the
classifying map is a theorem).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 14.1.2.
Catalogue: nt-def-continuous-cohomology-h-1-g-gl-d-classifying-finite-free-sem. -/
abbrev ContinuousH1GL (G Λ : Type*) [Group G] [TopologicalSpace G] [Semiring Λ]
    [TopologicalSpace Λ] [MulSemiringAction G Λ] (d : ℕ) : Type _ :=
  letI := Matrix.GeneralLinearGroup.entrywiseMulDistribMulAction G Λ (Fin d)
  ContinuousH1 G (GL (Fin d) Λ)

end groupCohomology
