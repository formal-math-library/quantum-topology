/-
Tests for the invariants of Reshetikhin and Turaev as functions of a framed link.
-/
import Canon.Published3.WRT.SurgeryValue
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.WRT.LinkValue
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.Pair.Sanity

/-!
# Tests for the invariants of Reshetikhin and Turaev on framed links

* The invariant of a 3-manifold has a value exactly if a framed link with this value gives the
  manifold by surgery.
* Values: the empty link has the value `η` only; the unknots with framing `±1`, which also give the
  3-sphere, have the value `η`, and the unknot with framing `0` has the value `1`.
* At `p = 4` the invariant is trivial.
* Every framed link has a value.
-/

noncomputable section

namespace Published3.WRT

open Diagram
open scoped Manifold ContDiff

/-- Property. The values of the invariant of an oriented 3-manifold, with the empty link in it, are
the values on the framed links from which surgery gives the manifold. -/
theorem isPairValue_empty_iff_exists_isSurgeryValue {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M]
    (oM : Manifold.Orientation I M) (p : ℕ) (A : ℂˣ) (z : ℂ) :
    _root_.WRT.IsPairValue p A M oM (∅ : Skein.FramedLink I M) z ↔
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M oM ∧ IsSurgeryValue p A L z := by
  rw [_root_.WRT.PairSanity.isPairValue_empty_iff]
  exact ⟨fun ⟨D, o, f, ⟨n, L, hD, hL⟩, hz⟩ => ⟨n, L, hL, D, o, f, hD, hz⟩,
    fun ⟨n, L, hL, D, o, f, hD, hz⟩ => ⟨D, o, f, ⟨n, L, hD, hL⟩, hz⟩⟩

/-- Property. Every framed link of the 3-sphere has a value. -/
theorem exists_isSurgeryValue {n : ℕ} (p : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ z, IsSurgeryValue p A L z := by
  obtain ⟨D, o, f, h⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
  exact ⟨_, D, o, f, h, rfl⟩

/-- Value. The empty link, from which surgery gives the 3-sphere, has the value `η` and no other. -/
theorem isSurgeryValue_iff_eq_eta (p : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (z : ℂ) :
    IsSurgeryValue p A L z ↔ z = _root_.WRT.eta p A := by
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), D.IsFramedDiagramOfSphere o f L →
      _root_.WRT.pairDiagramValue p A D o f (fun _ => true) = _root_.WRT.eta p A := by
    rintro D o f ⟨-, -, -, -, e, -⟩
    exact _root_.WRT.PairSanity.pairDiagramValue_of_isEmpty p A D o f _ e.isEmpty
  constructor
  · rintro ⟨D, o, f, h, rfl⟩
    exact key D o f h
  · rintro rfl
    obtain ⟨D, o, f, h⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
    exact ⟨D, o, f, h, (key D o f h).symm⟩

/-- Value. For odd `p ≥ 3` and `A = exp(π i / p)` the unknots with framing `1` and `-1` have the
value `η = 2 sin(2π/p) / √p` of the empty link, and the unknot with framing `0` has the value
`1`. -/
theorem isSurgeryValue_unknot {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / p)) :
    IsSurgeryValue p A ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩
        ((2 * Real.sin (2 * Real.pi / p) / Real.sqrt p : ℝ) : ℂ) ∧
      IsSurgeryValue p A ⟨(Knot.unlink 1).toSphere, fun _ => -1⟩
        ((2 * Real.sin (2 * Real.pi / p) / Real.sqrt p : ℝ) : ℂ) ∧
      IsSurgeryValue p A ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩ 1 := by
  let o : _root_.WRT.PairSanity.circle.Orientation := LinkPoly.roundCircleOrientation
  have h1 : ∀ n : ℤ, _root_.WRT.PairSanity.circle.IsFramedDiagramOfSphere o (fun _ => n)
      ⟨(Knot.unlink 1).toSphere, fun _ => n⟩ := fun n => PD.isFramedDiagramOfSphere_unknot n o
  rw [← _root_.WRT.PairSanity.eta_exp p A (by omega) hA]
  refine ⟨⟨_, o, _, h1 1, ?_⟩, ⟨_, o, _, h1 (-1), ?_⟩, ⟨_, o, _, h1 0, ?_⟩⟩ <;>
    rw [_root_.WRT.PairSanity.pairDiagramValue_circle]
  · exact (_root_.WRT.eta_sq_mul_kappa_zpow_mul_colouredStabilizer_of_coe_eq hp h3 A hA
      (Or.inl rfl)).symm
  · exact (_root_.WRT.eta_sq_mul_kappa_zpow_mul_colouredStabilizer_of_coe_eq hp h3 A hA
      (Or.inr rfl)).symm
  · rw [sign_zero, SignType.coe_zero, neg_zero, zpow_zero, mul_one]
    exact (_root_.WRT.eta_sq_mul_colouredStabilizer_zero_of_coe_eq hp h3 A hA).symm

/-- Value. At `p = 4` and a primitive eighth root of unity `A` with `A² = i` every framed link has
the value `1` and no other: the Kirby colour is `1`. -/
theorem isSurgeryValue_four_iff {n : ℕ} (A : ℂˣ) (hA : (A : ℂ) ^ 2 = Complex.I)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) :
    IsSurgeryValue 4 A L z ↔ z = 1 := by
  have hη : _root_.WRT.eta 4 A = 1 := _root_.WRT.PairSanity.eta_values.2.1 A hA
  have hl : _root_.WRT.levelColours 4 = {0} := by decide
  have ht : ∀ k : ℤ, _root_.WRT.twistedColor A {0} k = 1 := fun k => by
    simp [_root_.WRT.twistedColor, _root_.WRT.twistFactor]
  have hκ : _root_.WRT.kappa 4 A = 1 := by
    rw [_root_.WRT.kappa, hη, hl, _root_.WRT.colouredStabilizer, ht, Polynomial.eval_one, mul_one]
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      _root_.WRT.pairDiagramValue 4 A D o f (fun _ => true) = 1 := by
    intro D o f
    rw [_root_.WRT.pairDiagramValue, hη, hκ, one_pow, one_zpow, one_mul, one_mul, hl]
    simp only [if_true, ht]
    exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one A D
  constructor
  · rintro ⟨D, o, f, -, rfl⟩
    exact key D o f
  · rintro rfl
    obtain ⟨D, o, f, h⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
    exact ⟨D, o, f, h, (key D o f).symm⟩

end Published3.WRT

end
