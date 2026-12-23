/-
The invariant of Le, Murakami and Ohtsuki determines the unified invariant: statement.
-/
import Canon.Bordism.Basic
import Canon.HabiroRing.Basic
import Canon.HabiroRing.Taylor
import Canon.Kirby.Surgery
import Canon.Knot.Morse
import Canon.LMO.Universal
import Canon.Manifold3.HomologySphere
import Canon.WRT.Invariant
import Canon.WRT.OhtsukiSeries
import Canon.WRT.UnifiedSurgery

/-!
# The LMO invariant determines the unified invariant

For integral homology spheres `M` and `M'`:

* the expansion of the unified invariant at any one root of unity determines the unified
  invariant, and with it the invariants of Witten, Reshetikhin and Turaev at all roots of unity;
* the unified invariants of `M` and `M'` are equal exactly when their Ohtsuki series are equal;
* if the invariants of Le, Murakami and Ohtsuki of `M` and `M'` are equal, then so are their
  Ohtsuki series, their unified invariants, and their invariants of Witten, Reshetikhin and
  Turaev at all roots of unity.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The invariant of Le, Murakami and Ohtsuki determines the unified invariant.  Let `M` and `M'`
be oriented integral homology spheres.  Then `M` and `M'` have Morse surgery presentations,
unified invariants and Ohtsuki series; a unified invariant of `M` is a value of Habiro's formula
`J_M = J_{L⁰}(ω^{-f_1}, …, ω^{-f_m})` on an admissible framed link presenting `M`.

* For every root of unity `ξ` the expansion `ι_ξ` of the unified invariant determines it, and with
  it the invariants of Witten, Reshetikhin and Turaev: if the expansions at `ξ` of the unified
  invariants of `M` and `M'` are equal, then the unified invariants are equal, and `τ_ζ(M)` and
  `τ_ζ(M')` are the same number at every root of unity `ζ`.
* The unified invariants of `M` and `M'` are equal exactly when their Ohtsuki series are equal.
* If the LMO invariants of `M` and `M'` are equal, that is, if the series `Ω(M)` and `Ω(M')`
  computed from a Morse framed link presenting `M` and from one presenting `M'` are equal, then
  their Ohtsuki series are equal, their unified invariants are equal, and `τ_ζ(M)` and `τ_ζ(M')`
  are the same number at every root of unity `ζ`.

Catalogue: qt-cor-the-lmo-invariant-determines-j-m
First proved or stated (we believe): Habiro (2008), A unified Witten-Reshetikhin-Turaev invariant for integral homology spheres.
See more: habiro-unified-wrt p.4
Convention: LMO invariant of `M`: `LMO.omegaSeries M L`, any Morse framed link `L` presenting `M`; `ι_ξ`: `HabiroRingB.taylor` at `ξ` in `ℂ`; `τ_ζ(M) = t`: `t` is the only `s` with `WRT.IsValue r A M o s`, all primitive `4r`-th roots of unity `A` with `A⁴ = ζ`; existence is stated; smooth manifolds. -/
theorem isUnifiedInvariant_eq_of_lmo_eq (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier) :
    (∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        L.toLink.IsMorse ∧ Kirby.IsSurgery L.toSphere M.carrier M.orientation) ∧
      (∃ (k' : ℕ) (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'),
        L'.toLink.IsMorse ∧ Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation) ∧
      (∃ J : HabiroRingB, IsUnifiedSurgeryValue M.carrier M.orientation J) ∧
      (∃ J' : HabiroRingB, IsUnifiedSurgeryValue M'.carrier M'.orientation J') ∧
      (∃ x : PowerSeries ℤ, IsOhtsukiSeries M.carrier M.orientation x) ∧
      (∃ x' : PowerSeries ℤ, IsOhtsukiSeries M'.carrier M'.orientation x') ∧
      (∀ (ξ : ℂ) (hξ : IsOfFinOrder ξ) (J J' : HabiroRingB),
        IsUnifiedSurgeryValue M.carrier M.orientation J →
        IsUnifiedSurgeryValue M'.carrier M'.orientation J' →
        HabiroRingB.taylor ξ hξ J = HabiroRingB.taylor ξ hξ J' →
        J = J' ∧
        ∀ (ζ : ℂ) (A : ℂˣ), IsOfFinOrder ζ → (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∃ t : ℂ, ∀ s : ℂ, (IsValue (orderOf ζ) A M.carrier M.orientation s ↔ s = t) ∧
              (IsValue (orderOf ζ) A M'.carrier M'.orientation s ↔ s = t)) ∧
      (∀ (J J' : HabiroRingB) (x x' : PowerSeries ℤ),
        IsUnifiedSurgeryValue M.carrier M.orientation J →
        IsUnifiedSurgeryValue M'.carrier M'.orientation J' →
        IsOhtsukiSeries M.carrier M.orientation x →
        IsOhtsukiSeries M'.carrier M'.orientation x' → (J = J' ↔ x = x')) ∧
      ∀ (k k' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
          (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k')
          (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse)
          (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
          (hS' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation),
        LMO.omegaSeries M L hL hS = LMO.omegaSeries M' L' hL' hS' →
        (∀ x x' : PowerSeries ℤ, IsOhtsukiSeries M.carrier M.orientation x →
          IsOhtsukiSeries M'.carrier M'.orientation x' → x = x') ∧
        (∀ J J' : HabiroRingB, IsUnifiedSurgeryValue M.carrier M.orientation J →
          IsUnifiedSurgeryValue M'.carrier M'.orientation J' → J = J') ∧
        ∀ (ζ : ℂ) (A : ℂˣ), IsOfFinOrder ζ → (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∃ t : ℂ, ∀ s : ℂ, (IsValue (orderOf ζ) A M.carrier M.orientation s ↔ s = t) ∧
              (IsValue (orderOf ζ) A M'.carrier M'.orientation s ↔ s = t) :=
  sorry

end WRT
