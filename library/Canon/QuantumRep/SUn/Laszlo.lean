/-
The comparison of Hitchin's connection with the connection of Tsuchiya, Ueno and Yamada.
-/
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Connections with the same horizontal lines

A connection of a projective bundle is known from its horizontal curves: curves of lines, each
given by a non-zero vector.  Isomorphisms of the fibres form an isomorphism of projective bundles
with connection when, over every path, the horizontal curves of lines of the one connection are
exactly the images of those of the other.

## Main definitions

* `QuantisationTheory.HasHorizontalLines`: a set of curves gives all horizontal curves of lines.
* `QuantisationTheory.CarriesHitchinToWZW`: the isomorphisms of the projectivised Verlinde bundle
  with Hitchin's connection with the projectivised vacua with the WZW connection.
-/

noncomputable section

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

namespace QuantisationTheory

/-- The lines of the curves `images` are exactly the horizontal curves of lines: a curve `Φ` is
horizontal after scaling by numbers of which none is zero if and only if at every time it is a
non-zero multiple of one curve among `images`. -/
def HasHorizontalLines {V : Type*} [AddCommGroup V] [Module ℂ V]
    (horizontal images : (ℝ → V) → Prop) : Prop :=
  ∀ Φ : ℝ → V,
    (∃ a : ℝ → ℂ, (∀ t, a t ≠ 0) ∧ horizontal fun t => a t • Φ t) ↔
      ∃ Ψ, images Ψ ∧ ∀ t, ∃ b : ℂ, b ≠ 0 ∧ Φ t = b • Ψ t

variable {g N : ℕ}

/-- The linear isomorphisms `e` of the fibres form **an isomorphism of projective bundles with
connection** over Teichmüller space, from `P(V_k)` with Hitchin's connection to the projectivised
vacua with the WZW connection: over every path of Teichmüller space a curve of lines of vacua is
horizontal for the WZW connection if and only if it is the image under `e` of a covariantly
constant section for Hitchin's connection.

See more: andersen-asymptotic-faithfulness p.3
See more: andersen-ueno-rt-from-cft p.3
Convention: Laszlo's isomorphism; its existence is the theorem; connections are given by horizontal lines, so `e` is constant in flat frames, up to scalars; `u` gives Hitchin's; `-*` on `M` makes the curve at `h` the conjugate of `ℍ/h(π)`; covariant constants on simply connected `T` stand for horizontal curves. -/
def CarriesHitchinToWZW (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ))
    (hu : Q.IsProjectiveHitchinConnection k u)
    (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c,
    HasHorizontalLines (IsWZWHorizontal hN k fun t => mirrorMarking (c t)) fun Ψ =>
      ∃ (S : _) (s : ∀ h hh, Q.verlindeFibre k h hh),
        (∀ h hh, (s h hh).1 = S h) ∧ Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧
          Ψ = fun t => vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t)))

end QuantisationTheory

end
