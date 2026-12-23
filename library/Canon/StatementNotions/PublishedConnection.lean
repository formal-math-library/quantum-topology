/-
Hitchin's connection with the constants of a publication.
-/
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# A published formula for Hitchin's connection

Let `L` be a prequantum line bundle of a symplectic manifold `(M, ω)`: its connection has the
curvature `-√-1 ω`.  For the complex structures on `M` that the points of Teichmüller space give,
Andersen's paper on asymptotic faithfulness writes Hitchin's connection in the spaces of holomorphic
sections of `L^k` as

`∇_v s = v[s] - (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`, where `v[I] = G·ω`.

Here are the operators of this formula, with its signs and constants, for any such manifold and then
for the moduli space of flat `SU(n)`-connections, where `L` generates the Picard group and `ω` is a
multiple of the form of Atiyah and Bott.  The operators that give a connection in the Verlinde
bundles are those of `QuantumRep.SUn.QuantumModuli.IsHitchinFormula`.

A line bundle is given by the circle bundle of its unit vectors, as in
`QuantumRep.SUn.PrequantumModuli`.

## Main definitions

* `StatementNotions.PrequantumCircleBundle`: the line bundles `L`.
* `StatementNotions.ArePublishedPotentials`: the Ricci potentials `F`.
* `StatementNotions.IsPublishedFormula`: the operator of a tangent vector `v`.
* `StatementNotions.prequantumCircleBundle`: the line bundle on the moduli space.
* `StatementNotions.HasPublishedFormula`: the operators on the moduli space.
-/

open FlatConnection Manifold MeasureTheory QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Real Topology

noncomputable section

namespace StatementNotions

/-- The value at `p` of `(Δ_G s - 2 ∇_{G∂F} s + k f s) / 2(k + n)`, for the covariant derivative `D`
and `G = ∑ a_ij W_i ⊗ W_j`: the second order term `Δ_G s` is `∑ D_{W_i} (a_ij D_{W_j} s)`, and the
vector `G∂F` is `∑ a_ij dF_j W_i`, where `dF_j` is the value of the differential of `F` on `W_j`. -/
def publishedFormulaValue {X V : Type*} (D : (X → ℂ) → X → V → ℂ) (k n : ℕ) {N : ℕ}
    (a : Fin N → Fin N → X → ℂ) (W : Fin N → X → V) (dF : Fin N → ℂ) (f : ℂ) (s : X → ℂ)
    (p : X) : ℂ :=
  1 / (2 * ((k : ℂ) + n)) *
    ((∑ i, ∑ j, D (fun q => a i j q * D s q (W j q)) p (W i p)) -
      2 * (∑ i, ∑ j, a i j p * dF j * D s p (W i p)) + k * f * s p)

section General

variable {E H E' H' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (P : Type*) [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]

/-- A **prequantum line bundle** `L` on `M`: a Hermitian line bundle with a compatible connection
that has the curvature `-√-1 ω`, for the two-form `ω` called `form`.  It is given by the circle
bundle `P` of its unit vectors with the connection form `√-1 θ`, and its sections are the functions
`s` on `P` with `s (c • p) = c⁻¹ * s p`.

See more: andersen-asymptotic-faithfulness p.8
See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.8
See more: standard notion (prequantum line bundle)
Convention: with the curvature `-√-1 ω` the class `c₁(L)` is that of `ω / 2π`; `M` need not be compact, and `ω` may be degenerate. -/
structure PrequantumCircleBundle where
  /-- The two-form `ω`. -/
  form : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ
  /-- The rotations of the fibres. -/
  [action : MulAction Circle P]
  free : ∀ (c : Circle) (p : P), c • p = p → c = 1
  contMDiff_rotation : ContMDiff (𝓘(ℝ).prod I') I' ∞ fun q : ℝ × P => Circle.exp q.1 • q.2
  /-- The projection to the manifold. -/
  proj : P → M
  surjective_proj : Function.Surjective proj
  proj_eq_iff : ∀ p q, proj p = proj q ↔ ∃ c : Circle, c • p = q
  contMDiff_proj : ContMDiff I' I ∞ proj
  surjective_mfderiv_proj : ∀ p, Function.Surjective (mfderiv I' I proj p)
  /-- The connection form, divided by `√-1`. -/
  θ : Π p : P, TangentSpace I' p →L[ℝ] ℝ
  contMDiff_θ : ∀ X : Π p : P, TangentSpace I' p,
    ContMDiff I' I'.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I' P)) →
      ContMDiff I' 𝓘(ℝ) ∞ fun p => θ p (X p)
  θ_vertical : ∀ p, θ p (mfderiv 𝓘(ℝ) I' (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : E') = 1
  θ_invariant : ∀ (c : Circle) (p : P) (v : TangentSpace I' p),
    θ (c • p) (mfderiv I' I' (fun q => c • q) p v) = θ p v
  curvature : HasCurvatureForm I' θ fun p v w =>
    form (proj p) (mfderiv I' I proj p v) (mfderiv I' I proj p w) / (2 * π)

namespace PrequantumCircleBundle

variable {I M I' P} (L : PrequantumCircleBundle I M I' P)

/-- The smooth sections of `L ^ k`, as functions on the circle bundle. -/
def IsSmoothSection (k : ℕ+) (s : P → ℂ) : Prop :=
  letI := L.action
  ContMDiff I' 𝓘(ℝ, ℂ) ∞ s ∧ ∀ (c : Circle) (p : P), s (c • p) * (c : ℂ) ^ (k : ℕ) = s p

/-- The covariant derivative of a section of `L ^ k` along a tangent vector of the circle bundle. -/
def cov (k : ℕ+) (s : P → ℂ) (p : P) (v : E') : ℂ :=
  covDeriv I' L.θ k s p v

/-- The differential of the projection of the circle bundle. -/
def dproj (p : P) (v : E') : E :=
  mfderiv I' I L.proj p v

/-- Near `p` the bivector `G` is `∑ a_ij X_i ⊗ X_j` for the Hamiltonian vector fields `X_i` of the
functions `h_i`, to which the fields `W_i` on the circle bundle project. -/
def IsHamiltonianDecomposition (G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) (p : P) {N : ℕ}
    (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ) (W : Fin N → P → E') : Prop :=
  (∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (a i j)) ∧ (∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i)) ∧
  (∀ᶠ q in 𝓝 p, ∀ i, L.form (L.proj q) (L.dproj q (W i q)) = mvfderiv I (h i) (L.proj q)) ∧
  ∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (L.proj q))
    (complexCovector (E := E) (L.form (L.proj q))) (fun X Y => L.form (L.proj q) X Y)
    (fun i j => a i j (L.proj q)) fun i => L.dproj q (W i q)

end PrequantumCircleBundle

variable {I M I' P} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {𝒯 : Type*}

/-- The functions `F σ` on the symplectic manifold `(M, Ω)` are the **Ricci potentials** of the
complex structures `J σ`, for the constant `n`: each `J σ` makes `(M, Ω)` a Kähler manifold, and
`F σ` is the real function with average zero for which `Ric_σ = 2nΩ + 2√-1 ∂∂̄F_σ`.

See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.7
Convention: `M` need not be compact; the potentials are integrable. -/
def ArePublishedPotentials (Ω : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ) (n : ℕ)
    (J : 𝒯 → Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m) (F : 𝒯 → M → ℝ) : Prop :=
  ∀ σ, ∃ (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω)
    (ric : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ),
    K.J = J σ ∧ Integrable (F σ) vol.μ ∧ IsRicciPotential K vol n ric (F σ)

/-- `u` is the operator `u(v)` on the smooth sections `s` of `L^k`,

`u(v) s = (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`,

for a prequantum line bundle `L` of the symplectic manifold `(M, ω)`.  The points `σ` of Teichmüller
space `𝒯` give the complex structures `J σ` on `M`, with the Ricci potentials `F σ`, and `v` is the
velocity of the path `c` at the time `t`.  The bivector `G` is symmetric, lies in the holomorphic
tangent bundle and has `v[J] = G·ω`.  Near a point let `G = ∑ a_ij X_i ⊗ X_j` with Hamiltonian
vector fields `X_i`.  These have no divergence, so the trace `Δ_G s` of `∇(G∇s)` is
`∑ ∇_{X_i}(a_ij ∇_{X_j} s)`, and `G∂F` is `∑ a_ij dF(X_j) X_i`.

See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.8
See more: andersen-asymptotic-faithfulness p.7
Convention: `M` need not be compact, and any set may stand for `𝒯`; `G·ω` takes `Y` to the contraction of `G` with `ω(Y, ·)`, the part of type `(1, 0)` of `v[J]Y`: so `Δ_G` has the sign that the condition on `u(v)` needs. -/
def IsPublishedFormula (L : PrequantumCircleBundle I M I' P) (n : ℕ) (k : ℕ+)
    (J : 𝒯 → Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m) (F : 𝒯 → M → ℝ) (c : ℝ → 𝒯) (t : ℝ)
    (u : (P → ℂ) → P → ℂ) : Prop :=
  ArePublishedPotentials L.form n J F ∧
  ∃ (J' : M → E → E) (F' : M → ℝ) (G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)),
    (∀ m Y, HasDerivAt (fun τ => (J (c τ) m : E →L[ℝ] E) Y) (J' m Y) t) ∧
    (∀ m, HasDerivAt (fun τ => F (c τ) m) (F' m) t) ∧
    (∀ m, IsContractedBivector (E := E) (J (c t) m) (J' m)
      (complexCovector (E := E) (ContinuousLinearMap.flip (L.form m))) (G m)) ∧
    ∀ s, L.IsSmoothSection k s → ∀ (p : P) (N : ℕ) (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ)
      (W : Fin N → P → E'), L.IsHamiltonianDecomposition G p a h W →
        u s p = publishedFormulaValue (L.cov k) k n (fun i j q => a i j (L.proj q)) W
          (fun j => mvfderiv I (F (c t)) (L.proj p) (L.dproj p (W j p)))
          (F' (L.proj p)) s p

end General

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The two-form `ω` on the moduli space for which the connection of the line bundle `L` has the
curvature `-√-1 ω`. -/
def prequantumForm (m : irreducibleModuli g n d) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
  letI := Q.charted
  (2 * π) • (Q.symplecticForm m : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ)

/-- The **prequantum line bundle `L` on the moduli space** of flat `SU(n)`-connections.  It
generates the Picard group, and its curvature is a multiple of the form of Atiyah and Bott.

See more: andersen-asymptotic-faithfulness p.5
See more: andersen-asymptotic-faithfulness p.6
Convention: for p.5's `ω`, `atiyahBottPairing`, the curvature of `∇` is `-√-1 (4πn/gcd(n,d)) ω` (proved), so that `L` generates the Picard group (p.6); the constant on p.5 is garbled. On a singular moduli space this is the line bundle over its smooth locus. -/
def prequantumCircleBundle : letI := Q.charted
    PrequantumCircleBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d) (𝓡 (moduliDim g n + 1))
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  letI := Q.charted
  letI : MulAction Circle {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
    { smul := fun c p => ⟨c • p.1, ((Q.proj_eq_iff _ _).2 ⟨c, rfl⟩) ▸ p.2⟩
      one_smul := fun p => Subtype.ext (one_smul Circle p.1)
      mul_smul := fun a b p => Subtype.ext (mul_smul a b p.1) }
  { form := prequantumForm Q
    free := fun c p h => Q.free c p.1 (congrArg Subtype.val h)
    contMDiff_rotation := Q.contMDiff_rotation
    proj := Q.projIrr
    surjective_proj := fun m => by
      obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
      exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩
    proj_eq_iff := fun p q => Subtype.ext_iff.trans ((Q.proj_eq_iff _ _).trans
      (exists_congr fun c => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))
    contMDiff_proj := Q.contMDiff_proj
    surjective_mfderiv_proj := Q.surjective_mfderiv_proj
    θ := Q.θ
    contMDiff_θ := Q.contMDiff_θ
    θ_vertical := Q.θ_vertical
    θ_invariant := fun c p v => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective c
      exact Q.θ_invariant t p v
    curvature := fun X Y hX hY p => (Q.curvature X Y hX hY p).trans <| congrArg (-(2 * π) * ·)
      (mul_div_cancel_left₀ _ Real.two_pi_pos.ne').symm }

/-- The operators `u(v)` on the smooth sections of `L^k`, for the prequantum line bundle `L` on the
moduli space of flat `SU(n)`-connections, have the published formula: for every tangent vector `v`
of Teichmüller space, the velocity of a path `c` at a time `t`, `u(v)` is the operator of
`IsPublishedFormula` for the complex structures that Teichmüller space gives on the moduli space,
with the same potentials for all `v`.

The source's form `ω` has `Ric = 2nω + 2√-1 ∂∂̄F`, and `L`, which generates the Picard group, has the
curvature `-√-1 λω` with `λ = n / gcd(n, d)`.  So the bundle `L^k` has the level `λk`, and the
formula is that of this level.  In the units `λω` it is the one written here: `G` and the level are
divided by `λ`, and the constant `n` becomes `gcd(n, d)`.

See more: andersen-asymptotic-faithfulness p.7
Convention: `∇` on `L` has the curvature `-√-1 λω`, `λ = n/gcd(n, d)` (p.6: `L` generates `Pic`; the constants on pp. 5 and 8 are garbled), so the `k` of (3) is `λk`; written with `λω` for `ω`, the `n` of (3) and (4) is `gcd(n, d)`, for `d = 0` the same. On a singular moduli space this is the formula on its smooth locus. -/
def HasPublishedFormula (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  letI : MeasurableSpace (irreducibleModuli g n d) := borel _
  haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  ∃ F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ,
    ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      IsPublishedFormula (prequantumCircleBundle Q) (ricciConstant n d) k
        (fun σ : {h // IsTeichmullerPoint h} => Q.J σ.1 σ.2) (fun σ => F σ.1)
        (fun τ => ⟨c τ, hc.1 τ⟩) t (u (c t) (markingVelocity c t))

end StatementNotions

end
