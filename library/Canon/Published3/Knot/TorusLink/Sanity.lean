/-
Tests for torus links.
-/
import Canon.Published3.Knot.TorusLink
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Knot.Torus.Witnesses.Hopf
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Linking
import Canon.Knot.Torus.Witnesses.Radius

/-!
# Tests for `Published3.torusLink`
-/

namespace Published3

namespace TorusLinkSanity

open Real
open scoped Manifold

/-- Every component of `T(p, q)` is isotopic to the torus knot `T(p / d, q / d)`, `d = gcd(p, q)`:
the link is made of `d` copies of this knot. -/
theorem component_isotopic (p q : ℤ) (k : Fin (Int.gcd p q))
    (h : Int.gcd (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) = 1) :
    ((torusLink p q).component k).IsotopicB
      (Knot.torusKnot (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) h) :=
  Knot.torusLink_component_isotopic p q k h

/-- For coprime `p` and `q` the torus link `T(p, q)` is the torus knot `T(p, q)`. -/
theorem component_eq_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (k : Fin (Int.gcd p q)) :
    (torusLink p q).component k = Knot.torusKnot p q h := by
  have hk : k = ⟨0, h ▸ Nat.one_pos⟩ := Fin.ext (by have := k.isLt; omega)
  rw [hk]
  rfl

/-- A point `(z₁, z₂)` of `S³ ⊂ ℂ²` lies on `T(p, q)`, for `p`, `q` not both zero, if and only if
`|z₁|² = |z₂|² = 1/2` and `(√2 z₁)^p = (√2 z₂)^q`. -/
theorem mem_carrier_iff (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusLink p q).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
        (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q :=
  Knot.mem_carrier_torusLink_iff p q hpq x

/-- For positive `p` and `q` the link of the plane curve `z₁^p = z₂^q`, its intersection with the
3-sphere, is isotopic to the torus link `T(p, q)`. -/
theorem exists_isotopic_carrier_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q),
      L.IsotopicB (torusLink p q) ∧
        L.carrier = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} :=
  Knot.TorusRadius.exists_isotopic_torusLink_carrier_eq hp hq

/-- The torus link `T(p, q)` has `|p|` points on the circle `z₂ = 1/√2` of the Clifford torus. -/
theorem ncard_inter_meridian (p q : ℤ) (hp : p ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0}.ncard = p.natAbs :=
  Knot.ncard_carrier_torusLink_inter_meridian p q hp

/-- The torus link `T(p, q)` has `|q|` points on the circle `z₁ = 1/√2` of the Clifford torus. -/
theorem ncard_inter_longitude (p q : ℤ) (hq : q ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0}.ncard = q.natAbs :=
  Knot.ncard_carrier_torusLink_inter_longitude p q hq

/-- The torus link `T(2, 2)` is the Hopf link of the two coordinate circles of `S³ ⊂ ℂ²`: a link
with the components `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` is isotopic to it. -/
theorem hopf_isotopic_two_two
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t).1 = !₂[cos t, sin t, 0, 0]) (h1 : ∀ t, (L 1 t).1 = !₂[0, 0, cos t, sin t]) :
    L.IsotopicB (torusLink 2 2) := by
  have hL : L = Knot.TorusHopf.coordinateHopf := by
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    fin_cases i
    · exact (h0 t).trans (Knot.TorusHopf.coordinateHopf_zero t).symm
    · exact (h1 t).trans (Knot.TorusHopf.coordinateHopf_one t).symm
  rw [hL]
  exact Knot.TorusHopf.coordinateHopf_isotopic_torusLink

/-- The two components of the torus link `T(2, 2)` have linking number `+1`. -/
theorem sphereLinkingNumber_two_two :
    (torusLink 2 2).sphereLinkingNumber ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 :=
  Knot.TorusHopf.sphereLinkingNumber_torusLink_two_two

/-- The torus link `T(0, 0)` is empty. -/
theorem carrier_zero_zero : (torusLink 0 0).carrier = ∅ := by
  have h : IsEmpty (Fin (Int.gcd 0 0)) := by
    rw [Int.gcd_zero_left]
    exact Fin.isEmpty
  simp [Knot.Link.carrier]

end TorusLinkSanity

end Published3
