/-
The perturbative `SO(3)` series of a rational homology sphere.
-/
import Canon.WRT.PerturbativeInvariant.Proofs

/-!
# The perturbative `SO(3)` series

The Ohtsuki series is a perturbative `SO(3)` series, as its congruences give the shorter ones,
and there is no other.

## Main results

* `WRT.IsRationalOhtsukiSeries.isPerturbativePSUSeries`
* `WRT.existsUnique_isPerturbativePSUSeries_two`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- The congruences of Ohtsuki give those of the perturbative invariant of every degree. -/
theorem IsRationalOhtsukiSeries.isPerturbativePSUSeries {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : PowerSeries ℚ} (h : IsRationalOhtsukiSeries M o x) :
    IsPerturbativePSUSeries 2 M o x := by
  obtain ⟨hM, P, hP⟩ := h
  refine ⟨hM, fun k => ⟨max P (2 * k + 3), fun p hp ho hlt => ?_⟩⟩
  obtain ⟨t, ht, hint, hc⟩ := hP p hp ho (by omega)
  exact ⟨t, ht, fun i hi => hint i (by omega),
    CyclotomicAdic.exists_congruence_of_le hp (fun i => PowerSeries.coeff i x) (by omega)
      (fun i _ hi => hint i hi) hc⟩

/-- A rational homology sphere has exactly one perturbative `SO(3)` series. -/
theorem existsUnique_isPerturbativePSUSeries_two (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃! x : PowerSeries ℚ, IsPerturbativePSUSeries 2 M.carrier M.orientation x := by
  obtain ⟨x, hx⟩ := (exists_isRationalOhtsukiSeries_proved M hM).2
  refine ⟨x, hx.isPerturbativePSUSeries, fun y hy => PowerSeries.ext (congrFun
    (CyclotomicAdic.ratSeq_ext (a := fun i => PowerSeries.coeff i y)
      (b := fun i => PowerSeries.coeff i x) fun n N => ?_))⟩
  obtain ⟨P, hP⟩ := hy.2 n
  obtain ⟨Q, hQ⟩ := hx.isPerturbativePSUSeries.2 n
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P Q) (max N 2) + 1)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨t, ht, -, hc⟩ := hP p hp ho (by omega)
  obtain ⟨t', ht', -, hc'⟩ := hQ p hp ho (by omega)
  obtain rfl : t' = t := (ht t').1 ((ht' t').2 rfl)
  exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, hc, hc'⟩

end WRT

end
