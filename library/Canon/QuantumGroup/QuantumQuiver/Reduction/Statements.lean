/-
The Azumaya property of quantised multiplicative quiver varieties: the statement.
-/
import Canon.QuantumGroup.QuantumQuiver.BigCell
import Canon.QuantumGroup.QuantumQuiver.Reduction.CoherentOn
import Canon.QuantumGroup.QuantumQuiver.Reduction.MomentSquare
import Canon.QuantumGroup.QuantumQuiver.Reduction.Sheaf
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Quantised multiplicative quiver varieties at odd roots of unity

Frobenius quantum Hamiltonian reduction gives a coherent sheaf of algebras on the multiplicative
quiver variety `Proj S`, Azumaya on the stable locus.
-/

namespace QuantumGroup

open scoped TensorProduct
open DetLocalizedQuantumQuiverAlgebra ShortProofs.AlgebraSheaf

/-- **Azumaya property of quantised multiplicative quiver varieties** (Ganev–Jordan–Safronov,
Theorem 5.35).  Let `q` be a primitive root of unity of odd order `ℓ > 1` and `Q` a finite quiver
with dimension vector `d`.  Let `δ` be the function on `M_fr(Q, d)°` which is the product of the
determinants of the loops of `Q`, so `δ = 1` if there are none.  The map `S → R` below can have a
kernel: `Disproofs.QuantumQuiver.exists_semiInvariant_frobenius_mem`.

1. The algebra `D_q(Mat(Q, d))` is finite over its centre, which is isomorphic to the coordinate
   ring `O(M_fr(Q, d))`.  So is its localisation `D_q = D_q(Mat(Q, d))°` at the determinants: there
   is a central embedding `Fr`, quantum Frobenius, of `Z = O(M_fr(Q, d)°)` in `D_q`, for which the
   centre is `Z[δ⁻¹]`.  Its image contains the `ℓ`-th powers of the generators of all arrows between
   different vertices.
2. On `O(GL_d) ⊆ O_q(GL_d)` the quantum moment map is the classical one followed by `Fr`.  `D_q` is
   Azumaya over the points with `δ ≠ 0` whose moment map lies in the big cell `G°` at every vertex.
3. Let `θ` be a character of `GL_d` and `ξ` non-zero scalars.  Then `Fr` takes the ideal `I` of the
   fibre over `g_ξ = ξ^ℓ` (`Supplements.QuantumQuiver.map_comp_reflectionFrobenius`) into the left
   ideal `I_q`; the invariants of the small quantum group in `D_q / I_q` form an algebra, and so do
   the semi-invariants `R`, with added degrees; `Fr` maps `S` into `R`.  On `M = M(Q, d, ξ^ℓ, θ) =
   Proj S` there is the sheaf of algebras `A^θ_ξ` attached to `R`, with sections `R[f⁻¹]` in degree
   zero on each `D(f)`.  It is a coherent sheaf of `O_M`-algebras on the open set `U` where `δ ≠ 0`,
   which is `M` if there are no loops.  If `ξ` satisfies the constraint below, it is an Azumaya
   algebra on the open locus of `θ`-stable points of `U`, and `S → R` kills only functions that
   vanish at these points.

First proved or stated (we believe): Ganev, Jordan, Safronov (2019), The quantum Frobenius for character varieties and multiplicative quiver varieties [preprint, published 2024]; Ganev (2018), Quantizations of multiplicative hypertoric varieties at a root of unity [loop-free, all dimensions one].
See more: ganev-jordan-safronov p.59
Convention: loops are read as `GL × GL`, by `δ ≠ 0`; `∏ ξ_v = 1` reads `∏ ξ_v^d_v = q^(2 Σ d_s d_t)`, else `I_q` can be all. `S ⊂ R` up to functions zero at stable points: else false (`d = (1, 2)`, two arrows, `ξ = (q⁸, 1)`). `ξ_q = ξ_v` on generators; `R~` on `Proj S` per `D(f)`; `ℂ`-points.

Catalogue: qt-thm-w-azumaya-property-of-quantized-multiplicative-qui -/
theorem exists_frobenius_reduction_isAzumaya_quantumQuiver (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    let Z := FramedLocusRing ℂ Q d
    let D := DetLocalizedQuantumQuiverAlgebra q Q d
    let σ := FramedLocusRing.action Q d
    let δ : Z := ∏ e, if h : Q.s e = Q.t e then
      Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
        FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)) else 1
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    Module.Finite (Subalgebra.center ℂ D) D ∧
    ∃ (Fr : Z →ₐ[ℂ] D) (hFr : ∀ z a, Fr z * a = a * Fr z) (hi : Function.Injective Fr)
      (hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi),
      (IsUnit (Fr δ) ∧
        (∀ c ∈ Subalgebra.center ℂ D, ∃ z n, Fr δ ^ n * c = Fr z) ∧
        ∀ e, Q.s e ≠ Q.t e → ∀ (i : Fin (d (Q.s e))) (j : Fin (d (Q.t e))),
          gen q Q d (.inl e) i j ^ ℓ ∈ Fr.range ∧ gen q Q d (.inr e) j i ^ ℓ ∈ Fr.range) ∧
      (letI := Fr.toRingHom.toAlgebra' hFr
      ∀ p : PrimeSpectrum Z, δ ∉ p.asIdeal →
        (∀ v, (FramedLocusRing.momentMap ℂ Q d v).map
            (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
          bigCell (Localization.AtPrime p.asIdeal) (d v)) →
        IsAzumaya (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[Z] D)) ∧
      ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
        let Iq := momentIdeal q Q d (fun v => (ξ v : ℂ))
        let I := FramedLocusRing.fibreIdeal ℂ Q d (fun v => (ξ v : ℂ) ^ ℓ)
        let R := QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ
        let M := multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ
        (∀ z ∈ I, Fr z ∈ Iq) ∧
        (∀ x ∈ QuantumGlModuleAlgebra.smallInvariants q ξ,
          ∀ y ∈ QuantumGlModuleAlgebra.smallInvariants q ξ,
            ∃ z ∈ QuantumGlModuleAlgebra.smallInvariants q ξ, ∀ a b : D,
              ⟦a⟧ = x → ⟦b⟧ = y → ⟦a * b⟧ = z) ∧
        (∀ m n, ∀ a ∈ R m, ∀ b ∈ R n, a * b ∈ R (m + n)) ∧
        ∃ (hS : ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ R m) (hδ : δ ∈ σ.semiInvariants I θ 0)
          (A : TopCat.Sheaf RingCat M) (ι : M.ringCatSheaf ⟶ A),
          let U : M.Opens := basicLocus ⟨δ, hδ⟩
          IsReductionSheaf hμ hS A ι ∧ IsCoherentOn A ι U ∧
            (∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
              IsAzumayaOn A ι (stableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ ⊓ U) ∧
              ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ Iq → ∀ x : Z →ₐ[ℂ] ℂ,
                (∀ y ∈ I, x y = 0) → x δ ≠ 0 → FramedLocusRing.IsStablePoint θ x → x z = 0) := by
  sorry

end QuantumGroup
