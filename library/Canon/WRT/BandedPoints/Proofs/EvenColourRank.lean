/-
Dimensions of spaces of surfaces with evenly coloured banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ColourMaps
import Canon.Bridge.Proofs.GilmerMasbaum.CutModel
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.StandardDuals
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Count
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.WRT.SpherePoints

/-!
# Dimensions of spaces with evenly coloured points

At a prime `p = 2 m + 1` and a primitive `2 p`-th root of unity, the space of a connected surface
of genus `g` with points coloured by even numbers up to `p - 3` has as dimension the number of
paths of admissible colours through `g` loops with sticks and the points.

## Main results

* `FurtherTheory.WRT.finrank_pointStateSpace_eq_card_legPath`: the count.
* `FurtherTheory.WRT.finrank_sphere_pair`: two points on the sphere, a line for equal colours and
  zero for different ones.
-/

open scoped Manifold ContDiff
open BordismB Set Module AlgebraicTopology

noncomputable section

namespace FurtherTheory.WRT

open _root_.WRT _root_.WRT.PointStateSpace _root_.WRT.PointFilling _root_.WRT.BandedPoints
open _root_.WRT.SpherePoints
open Canon.BHMVPlanar (LegPath)

variable {S : ExtendedSurface}

/-- The space of a surface that is standard of genus `g`, with evenly coloured points, has a basis
indexed by the admissible paths through the loops and the points. -/
theorem nonempty_basis_legPath {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ 2 * m + 1) {g : ℕ}
    (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) :
    Nonempty (Basis (LegPath (2 * m - 1) m g P.colour) ℂ
      (PointStateSpace (2 * m + 1) A P)) := by
  classical
  choose θ hθ using fun W =>
    ((Canon.exists_bhmv_tqft_proved _ (by omega) A hA).1 W).exists
  obtain ⟨hfin, hfr⟩ :=
    GilmerMasbaum.finrank_bhmvSpace_cutSurface_le (m := m) hm hA hθ (g + P.count)
  obtain ⟨Λ, act, hact, hΛ⟩ := exists_colourMaps hm hA hθ P g e he
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  obtain ⟨v, hv⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  obtain ⟨w, hw⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  have hη : eta (2 * m + 1) A ≠ 0 := fun h0 => v.ne_zero (Subtype.ext (by
    rw [hv, h0, zero_mul]; rfl))
  have hκ : kappa (2 * m + 1) A ≠ 0 := fun h0 => w.ne_zero (Subtype.ext (by rw [hw, h0]; rfl))
  choose X Y u k E' N J r K hN hX hu hXY hY using fun x : LoopColouring m P.count =>
    exists_dual_standard hA hm e he P (fun i => (x.2.1 i : ℕ)) fun i => ⟨(x.2.2 i).1, by
      have h₁ := (x.2.2 i).2
      have h₂ := (x.1 i).isLt
      omega⟩
  have hcard : finrank ℂ (Canon.bhmvSpace θ (GilmerMasbaum.cutSurface (g + P.count)).toOther) ≤
      ∑ x : LoopColouring m P.count,
        Fintype.card (LegPath (2 * m - 1) m g fun i => (x.2.1 i : ℕ)) := by
    refine hfr.trans (le_of_eq ?_)
    rw [← Canon.BHMVPlanar.sum_card_legPath (show 2 * m ≤ 2 * m - 1 + 1 by omega),
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun e _ => (Finset.sum_subtype _ (by simp) _)
  have hc : ∀ i, P.colour i < 2 * m - 1 + 1 := fun i => by have := (hP i).2; omega
  let x₀ : LoopColouring m P.count := ⟨fun _ => ⟨m - 1, by omega⟩, fun i => ⟨P.colour i, hc i⟩,
    fun i => ⟨(hP i).1, by
      have h := (hP i).2
      show P.colour i ≤ 2 * (m - 1)
      omega⟩⟩
  obtain ⟨b, -, -⟩ := exists_bases_of_tests (by omega) hA (fun x => P.withColouring x) Λ act hact
    hΛ X Y (fun x z => eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k x * u x z)
    (fun x z => mul_ne_zero (mul_ne_zero hη (zpow_ne_zero _ hκ)) (hu x z).1) hXY hcard x₀
  exact ⟨b⟩

/-- So the dimension is the number of these paths. -/
theorem finrank_pointStateSpace_eq_card_legPath {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ 2 * m + 1) {g : ℕ}
    (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) :
    finrank ℂ (PointStateSpace (2 * m + 1) A P) =
      Fintype.card (LegPath (2 * m - 1) m g P.colour) := by
  obtain ⟨b⟩ := nonempty_basis_legPath hA hm P hP e he
  exact finrank_eq_card_basis b


/-- The sphere is connected. -/
theorem connectedSpace_sphereSurface : ConnectedSpace sphereSurface.surface.carrier :=
  Manifold.connectedSpace_sphere 2

/-- The sphere is the standard surface of genus zero. -/
theorem exists_standard_sphereSurface :
    ∃ e : sphereSurface.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        Canon.HandlebodyProfile.Surface 0,
      Canon.IsOrientationPreserving sphereSurface.surface.toOther.reverse.orientation
        (Canon.StandardCollar.orientation 0) e := by
  have : ConnectedSpace sphereSurface.surface.toOther.reverse.carrier :=
    connectedSpace_sphereSurface
  obtain ⟨g, e, he⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface
    sphereSurface.surface.toOther.reverse
  have h : finrank ℝ (singularCohomologyB ℝ sphereSurface.surface.carrier ℝ 1) = 2 * g :=
    BordismB.ClosedOrientedManifold.finrank_cohomologyOne_of_homeomorph e.toHomeomorph
  have : Subsingleton (singularCohomologyB ℝ sphereSurface.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain rfl : g = 0 := by
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  exact ⟨e, he⟩

/-- Two even colours are joined by one path if they agree and by none otherwise. -/
theorem card_legPath_pair {m a b : ℕ} (ha : Even a ∧ a + 3 ≤ 2 * m + 1)
    (hb : Even b ∧ b + 3 ≤ 2 * m + 1) :
    Fintype.card (LegPath (2 * m - 1) m 0 ![a, b]) = if a = b then 1 else 0 := by
  classical
  obtain ⟨⟨s, hs⟩, ha⟩ := ha
  obtain ⟨-, hb⟩ := hb
  split_ifs with hab
  · subst hab
    refine Fintype.card_eq_one_iff.2 ⟨⟨(Fin.elim0, Fin.elim0,
      ![0, ⟨a, by omega⟩, 0]), fun j => j.elim0, ?_⟩, ?_⟩
    · simp only [Canon.TL.colourPaths, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨rfl, rfl, fun t => ?_⟩
      fin_cases t <;> simp [Fin.append, Fin.addCases, Canon.TL.truncatedCG] <;> omega
    · rintro ⟨⟨x, y, z⟩, hx, hz⟩
      simp only [Canon.TL.colourPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨h0, h2, h⟩ := hz
      have h1 := h ⟨0, by omega⟩
      simp [Fin.append, Fin.addCases, Canon.TL.truncatedCG, h0] at h1
      refine Subtype.ext (Prod.ext (funext fun j => j.elim0) (Prod.ext (funext fun j => j.elim0)
        (funext fun t => Fin.ext ?_)))
      fin_cases t
      · simpa using h0
      · simp; omega
      · simpa using h2
  · refine Fintype.card_eq_zero_iff.2 ⟨fun ⟨⟨x, y, z⟩, hx, hz⟩ => hab ?_⟩
    simp only [Canon.TL.colourPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h0, h2, h⟩ := hz
    have h1 := h ⟨0, by omega⟩
    have h1' := h ⟨1, by omega⟩
    simp [Fin.append, Fin.addCases, Canon.TL.truncatedCG, h0] at h1
    simp [Fin.append, Fin.addCases, Canon.TL.truncatedCG] at h1'
    have h2' : (z 2 : ℕ) = 0 := h2
    omega

/-- Two points of even colours `a`, `b` up to `p - 3` on the sphere have a line if `a = b` and zero
otherwise, at every prime `p ≥ 5`.  For `a = b = 2` the four strands alone would give two
dimensions, so the idempotents cut exactly the turnbacks. -/
theorem finrank_sphere_pair {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {a b : ℕ} (ha : Even a ∧ a + 3 ≤ p)
    (hb : Even b ∧ b + 3 ≤ p) :
    finrank ℂ (PointStateSpace p A (points ![a, b])) = if a = b then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have := connectedSpace_sphereSurface
  obtain ⟨e, he⟩ := exists_standard_sphereSurface
  rw [finrank_pointStateSpace_eq_card_legPath hA (by omega) (points ![a, b])
    (fun i => by fin_cases i; exacts [ha, hb]) e he]
  exact card_legPath_pair ha hb

end FurtherTheory.WRT

end
