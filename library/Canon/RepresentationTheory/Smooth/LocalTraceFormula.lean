import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.GLTwo
import Canon.RepresentationTheory.Smooth.ShalikaGerm

noncomputable section

open MeasureTheory

namespace LieAlgebra

variable (K : Type*) [NormedField K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤]
  [MeasurableSpace 𝔤] {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MulAction G 𝔤] (A : Subgroup G) (ℒ : Finset (Subgroup G))
  (Aₘ : Subgroup G → Subgroup G) (𝒯 : Subgroup G → Finset (Subgroup G))
  (μ : ∀ M, QuotientHaarData G (Aₘ M)) (dX : Subgroup G → Measure 𝔤)

/-- The distribution `T_w` on `𝔤 × 𝔤` attached to a family of weight factors `w_M`:
`T_w(f₁,f₂) = Σ_{M∈L} (|W_M|/|W|) Σ_{T∈T_M} (1/n_M) ∫_{𝔱_reg} |D(X)| ∫_{A_M\G} ∫_{A_M\G}
f₁(h⁻¹Xh) f₂(g⁻¹Xg) w_M(h,g) dḣ dġ dX`, with `|W_M| = |N_M(A)/A|`, `n_M = |N_M(T)/T|`,
`𝔱_reg = {X ∈ 𝔤_rs | G_X = T}`, `dX` on `𝔱` and `dḣ`, `dġ` the quotient measure on `A_M\G`.
See more: clay-harmonic-analysis-trace-formula, §24.1, eq. (24.1.1).
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors. -/
def weightedLocalTraceDistribution (w : Subgroup G → G → G → ℂ) (f₁ f₂ : 𝔤 → ℂ) : ℂ :=
  ∑ M ∈ ℒ, ((A.weylGroupCard M : ℂ) / A.weylGroupCard ⊤) *
    ∑ T ∈ 𝒯 M, (T.weylGroupCard M : ℂ)⁻¹ *
      ∫ X in {X : 𝔤 | IsRegular K X ∧ MulAction.stabilizer G X = T},
        (‖weylDiscriminant K X‖ : ℂ) * ∫ p, ∫ q, f₁ (p.out⁻¹ • X) * f₂ (q.out⁻¹ • X) *
          w M p.out q.out ∂(μ M).quot ∂(μ M).quot ∂dX T

variable {ι Mr Nr : Type} [AddCommGroup Mr] [AddCommGroup Nr] (P : RootPairing ι ℤ Mr Nr)
  (Lr : Subgroup G → Set ι) (Kc : Subgroup G) (U : Set ι → Subgroup G)
  (H : ∀ M : Subgroup G, M →* Multiplicative (Nr ⧸ Submodule.span ℤ (P.coroot '' Lr M)))
  {κ : Subgroup G → Type*} [∀ M, Fintype (κ M)]
  (e : ∀ M, Module.Basis (κ M) ℤ (P.leviCorootKernel (Lr M)))

/-- The cuspidal distribution `T_cusp(f₁,f₂) = Σ_{M∈L} (-1)^{dim(A_M/A_G)} |Z_M|⁻¹ (|W_M|/|W|)
Σ_{T∈T_M} (1/n_M) ∫_{𝔱_reg} |D(X)| O_X(f₁) WO_X(f₂) dX`, with `O_X(f) = ∫_{A_M\G} f(g⁻¹Xg) dġ`
and `WO_X(f) = ∫_{A_M\G} f(g⁻¹Xg) v_M(g) dġ`, `v_M(g)` the volume of the hull of the
`H_P(g)`, `P ∈ P(M)`; `dim(A_M/A_G)` is the rank of `Λ_M^0` (roots `Lr M` of `M` in `P`).
See more: clay-harmonic-analysis-trace-formula, §24.10, eq. (24.10.9).
Catalogue: nt-def-the-cuspidal-distribution-t-cusp. -/
def cuspidalLocalTraceDistribution (f₁ f₂ : 𝔤 → ℂ) : ℂ :=
  ∑ M ∈ ℒ, ((-1) ^ Module.finrank ℤ (P.leviCorootKernel (Lr M)) *
      (Nat.card (P.dualDerivedCenter (Lr M)) : ℂ)⁻¹ *
      ((A.weylGroupCard M : ℂ) / A.weylGroupCard ⊤)) *
    ∑ T ∈ 𝒯 M, (T.weylGroupCard M : ℂ)⁻¹ *
      ∫ X in {X : 𝔤 | IsRegular K X ∧ MulAction.stabilizer G X = T},
        (‖weylDiscriminant K X‖ : ℂ) * (μ M).orbitalIntegral X f₁ *
          (μ M).weightedOrbitalIntegral P (Lr M) M Kc U (H M) (e M) X f₂ ∂dX T

/-- The invariant distribution `I_φ(f) = T_cusp(f, φ)` on `𝔤` attached to a cusp form `φ`
(the cuspidal argument is the second one, the one carrying the weight `v_M`).
See more: clay-harmonic-analysis-trace-formula, §25.2, eq. (25.2.1).
Catalogue: nt-def-the-invariant-distribution-i-on-g. -/
def cuspFormInvariantDistribution (φ f : 𝔤 → ℂ) : ℂ :=
  cuspidalLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX P Lr Kc U H e f φ

end LieAlgebra

namespace BruhatTits

variable (O : Type*) [CommRing O] (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
  [MeasurableSpace (GL (Fin 2) F)] [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]

/-- The invariant distribution `I_φ(f) = J(f, φ)` on `𝔤 = M_2(F)` for `φ ∈ C_c^∞(𝔤_e)`, given by
(10.4.1): `I_φ(f) = ∫_𝔤 f(X) F_φ(X) dX`, where `F_φ` is the conjugation-invariant function of
(10.4.2) (`O_X(φ)` at elliptic `X`, `-WO_X(φ)` on `Lie(A)_reg`, `0` off `𝔤_rs`), for measures
`dġ` on `A\G`, `dż` on `A_G\G` and `dX` on `𝔤`.
See more: clay-harmonic-analysis-trace-formula, §10.4, unnumbered.
Catalogue: nt-con-the-invariant-distribution-i-phi-on-g-associated-to-phi-in-c. -/
def ellipticInvariantDistribution
    (dg : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus F))))
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) F)))))
    (dX : Measure (Matrix (Fin 2) (Fin 2) F)) (φ f : Matrix (Fin 2) (Fin 2) F → ℂ) : ℂ :=
  ∫ X, f X * invariantOrbitalFunction O F dg dz φ X ∂dX

end BruhatTits
