import Canon.Skein.Stated.QuantumModuli

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold MatrixGroups TensorProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The boundary component `∂ ∋ v_a` of every edge `a` holds exactly `k` edges of `Σ`: the regime
of the quantum moment maps. For `k = 1` it is the hypothesis of KK's Theorem 8.1, a bound of at
most one edge per boundary component; since `a` lies on its own component, "at most one" means
exactly one on a marked component. For `k = 2` it is the edge count of `Σ*` (as recalled in the
proof of KK's Lemma 8.11): a shadow of `Σ*`, not `Σ*` itself (that `Σ` is the triangle
completion of a surface in the `k = 1` regime is not asked).
See more: karuo-korinman-semi-weight, Theorem 8.1 (auxiliary; the
printed notion is `µ_q`).
See more: karuo-korinman-semi-weight, p. 42, prose (proof of Lemma 8.11; auxiliary).
Catalogue: qt-con-quantum-moment-map-2. -/
def ArcMarkedSurface.EdgesPerComponent (k : ℕ) : Prop :=
  ∀ a : S.Edge, Nat.card {b : S.Edge // S.basepoint b ∈
    connectedComponentIn (𝓝.boundary F) (S.basepoint a)} = k

namespace Kauffman

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) (M : ArcMarkedSurface 𝓝' F') [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  (oM : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))

/-- `µ_q^j : S_A(M) → S_A(Σ)` for `M = m₁` (`k = 1`, `S_A(m₁) = B_qSL₂`) or `M = D₁` (`k = 2`):
induced by an embedding of `M` carrying its outer circle onto `∂ ∋ v_a` (so onto a collar of `∂`)
and its edges to distinct edges of `∂`, `[L] ↦ [ι(L)]`. For `k = 2` this is the unreduced lift
`S_A(D₁) → S_A(Σ*)` of the source's factor `D_qB = S̄_A(D₁) → S̄_A(Σ*)` of `µ_q*`.
Regime (field `regime`, `S.EdgesPerComponent k`): KK define `µ_q` (`k = 1`) only for surfaces
satisfying Theorem 8.1's hypothesis of at most one edge per boundary component, and `µ_q*`
(`k = 2`) only on `Σ*`, with two edges per marked component; `collar` and `target_injective`
bound only the edges of `M`, so without the field nothing fixes the count on `Σ`. For `k = 2`
the field asks the edge count of `Σ*` only. Theorem 8.1's ⸢connected essential⸣ is not asked.
See more: karuo-korinman-semi-weight, p. 42, prose (proof of Lemma 8.11).
See more: karuo-korinman-semi-weight, Theorem 8.1 (the regime).
Catalogue: qt-con-quantum-moment-map-2. -/
structure QuantumMomentMapAt (k : ℕ) (a : S.Edge) where
  k_eq : k = 1 ∨ k = 2
  /-- The regime: every boundary component of `Σ` meeting an edge holds exactly `k` edges. -/
  regime : S.EdgesPerComponent k
  model : M.IsPuncturedPolygon k 1
  /-- The embedding `ι : M ↪ Σ`. -/
  emb : M.Embedding S oM o
  target_injective : Function.Injective emb.target
  collar : ∀ m, emb.toFun '' connectedComponentIn (𝓝'.boundary F') (M.basepoint m) =
    connectedComponentIn (𝓝.boundary F) (S.basepoint a)
  /-- The morphism `µ_q^j`. -/
  toAlgHom : StatedSkeinAlgebra M oM R ω →ₐ[R] StatedSkeinAlgebra S o R ω
  map_of : ∀ (L : M.StatedTangle) (L' : S.StatedTangle),
    L'.ribbon = (fun x => (emb.toFun x.1, x.2)) '' L.ribbon →
    (∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x v ∧ (emb.toFun x.1, x.2) = y) →
    toAlgHom (StatedSkeinAlgebra.of M oM R ω L) = StatedSkeinAlgebra.of S o R ω L'

variable {S o R ω M oM} in
/-- The quantum moment map `µ_q = ⊗_j µ_q^j : S_A(M)^{⊗n} → S_A(Σ)`, `⊗_j x_j ↦ µ_q^1(x_1) ⋯
µ_q^n(x_n)`, one factor per marked boundary component: `j ↦ ∂ ∋ v_{a_j}` is a bijection from `Fin n`
onto the components meeting `A` (`µ_q` for `M = m₁`; for `M = D₁`, `Σ = Σ*` the unreduced lift
`S_A(D₁)^{⊗|A|} → S_A(Σ*)` of `µ_q* : (D_qB)^{⊗|A|} → S̄_A(Σ*)`, `D_qB = S̄_A(D₁)`).
Each `μ j` carries the regime (`(μ j).regime`): KK define `µ_q` only for surfaces with at most
one edge per boundary component (Theorem 8.1) and `µ_q*` only on `Σ*`, with two edges per marked
component. Inside the regime the indexing by marked components is KK's indexing by boundary
punctures `p∂_j` (with `k = 1`, `j ↦ a j` is then a bijection onto the edges).
See more: karuo-korinman-semi-weight, p. 42, prose (proof of Lemma 8.11).
Catalogue: qt-con-quantum-moment-map-2. -/
def quantumMomentMap {k n : ℕ} {a : Fin n → S.Edge}
    (μ : ∀ j, QuantumMomentMapAt S o R ω M oM k (a j))
    (_hinj : Function.Injective fun j => connectedComponentIn (𝓝.boundary F) (S.basepoint (a j)))
    (_hsurj : ∀ b, ∃ j, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint (a j))) :
    (⨂[R] _ : Fin n, StatedSkeinAlgebra M oM R ω) →ₗ[R] StatedSkeinAlgebra S o R ω :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin R n _).compLinearMap fun j => (μ j).toAlgHom.toLinearMap)

variable {G FH FD : Type*} [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace FH]
  [ChartedSpace H FH] [TopologicalSpace FD] [ChartedSpace H FD] {ι : Type*}
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) G] [SecondCountableTopology G]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) FH] [SecondCountableTopology FH]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) FD] [SecondCountableTopology FD]

end Kauffman
