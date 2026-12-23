/-
Projective flatness of Hitchin's connection in the Verlinde bundle: statement.
-/
import Canon.QuantumRep.SUn.AtiyahBottForm
import Canon.QuantumRep.SUn.HitchinFlatness
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hitchin's connection is projectively flat: statement

* `QuantumRep.SUn.exists_hitchinConnection_projectivelyFlat`: the theorem of Axelrod, Della
  Pietra and Witten and of Hitchin.
-/

open FlatConnection
open scoped Manifold ContDiff MatrixGroups

namespace QuantumRep.SUn

/-- **Hitchin's connection in the Verlinde bundle is projectively flat** (Axelrod, Della Pietra
and Witten; Hitchin).

Let `g ≥ 2` and `n ≥ 2`, and let `n` and `d` be coprime or `(g, n, d) = (2, 2, 0)`.  The moduli
space `M` is compact and Hausdorff, and for coprime `n` and `d` all its points are irreducible.
It carries the symplectic form of Atiyah and Bott, an ample line bundle `L` with a connection whose
curvature is a multiple of this form, and the complex structures of Teichmüller space.  For every
such `L` and every `k ≥ 1` there is a smooth structure on `M` with the irreducible locus as an open
part, so that `M` is a compact smooth manifold.  The spaces `H⁰(M_σ, L_σ^k)` form a sub-bundle of
finite rank of the trivial bundle, and the operators

`u(v) = (Δ_G - 2∇_{G∂F} + √-1 κ f_G) / 2(κ + n)`, where `G = G(v)` and `f_G = -√-1 v[F]`,

exist, where `√-1 κ ω` is the curvature of `L^k`.  For all of them:

(a) `∇̂_v = v[·] - u(v)` takes smooth sections of `V_k` to `V_k`-valued one-forms, so that it is
a connection on `V_k`;

(b) its curvature is a scalar two-form times the identity; hence through every non-zero vector
passes a covariantly constant section of `P(V_k)`, whose connection is flat.

Catalogue: qt-thm-w-projective-flatness-of-the-hitchin-connection-on
First proved or stated (we believe): Hitchin (1990), Flat connections and geometric quantization; Axelrod, Della Pietra, Witten (1991), Geometric quantization of Chern–Simons gauge theory; van Geemen, de Jong (1998), On Hitchin's connection (genus two, rank two, trivial determinant).
See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.5
Convention: for coprime `n`, `d` no `L` has curvature `-√-1ω` and (4): `K = L^(-2)`. So `L^k` has `√-1κω` (sign of p.5), `κ = kn/gcd(n,d)` the `k` of (3); `F` varies along the `(1,0)`-vector of real part `v`, as `∇̂ = ∇̂ᵗ` on `T^(0,1)`. Else (3) gives no connection (proved). `(2,2,0)`: on the irreducible locus. -/
theorem exists_hitchinConnection_projectivelyFlat {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    CompactSpace (SpecialUnitaryModuli g n d) ∧ T2Space (SpecialUnitaryModuli g n d) ∧
    (Nat.Coprime d.val n → irreducibleModuli g n d = Set.univ) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (Q : QuantumModuli g n d) (k : ℕ+),
      (haveI := Fact.mk hg
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * ((n ^ 2 - 1) * (g - 1)))))
            (SpecialUnitaryModuli g n d),
          IsManifold (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞ (SpecialUnitaryModuli g n d) ∧
          IsLocalDiffeomorph (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞
            (Subtype.val : irreducibleModuli g n d → SpecialUnitaryModuli g n d)) ∧
      (∃ N : ℕ, ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh) ∧
        Module.finrank ℂ (Q.verlindeFibre k h hh) = N) ∧
      (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh,
        ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s) ∧
      (∃ u, Q.HasExplicitFormula k u) ∧
      ∀ u, Q.HasExplicitFormula k u →
        Q.PreservesVerlindeBundle k u ∧
        Q.HasScalarCurvature k u ∧
        ∃ hop : Q.IsHitchinOperator k u, ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ T, Q.IsCovariantConstant k u hop T ∧ T h = s :=
  sorry

end QuantumRep.SUn
