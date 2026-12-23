/-
Tests of the quantum SU(2) invariant of framed links in the normalisation of Kirby and Melvin.
-/
import Canon.Published3.WRT.KirbyMelvinLink
import Canon.Published3.WRT.SurgeryValue
import Canon.Lemmas.Checks.KirbyMelvinFormula
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.WRT.LinkValue
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.KirbyMelvin.Sanity
import Canon.WRT.SpinRefinement.Sanity

/-!
# Tests of the quantum `SU(2)` invariant of framed links

* The value of a framed diagram is `b ^ n c ^ σ` times its sum over the colours.
* Values: the empty link and the unknots with framing `±1`, which give the 3-sphere by surgery,
  have the value `1`; the unknot with framing `0`, which gives `S¹ × S²`, has the value `1 / b`.
* The invariant of a 3-manifold has a value exactly if a framed link with this value gives the
  manifold by surgery, and the invariant `⟨M⟩_r` is `b` times this one.
-/

noncomputable section

namespace Published3.WRT

open Diagram _root_.WRT
open scoped Manifold ContDiff Real

/-- Property: the formula of Kirby and Melvin, with `b = √(2/r) sin (π / r)` and
`c = exp (-3πi (r - 2) / 4r)`. -/
theorem kirbyMelvinValue_eq {r : ℕ} (hr : 2 ≤ r) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    kirbyMelvinValue r D o f =
      ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ Fintype.card D.Component *
        Complex.exp (-(3 * π * Complex.I * ((r : ℂ) - 2) / (4 * r))) ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature *
        colouredSum (wittenRoot r) (Finset.range (r - 1)) D o f :=
  Checks.KirbyMelvinFormula.diagramValue_eq hr D o f

/-- Property: every framed link of the 3-sphere has a value, for `r ≥ 2` and only then. -/
theorem exists_isKirbyMelvinLinkValue_iff {n : ℕ} (r : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ t, IsKirbyMelvinLinkValue r L t) ↔ 2 ≤ r := by
  refine ⟨fun ⟨_, h, _⟩ => h, fun hr => ?_⟩
  obtain ⟨D, o, f, h⟩ := exists_isFramedDiagramOfSphere L
  exact ⟨_, hr, D, o, f, h, rfl⟩

/-- Value: the empty link has the value `1` and no other. -/
theorem isKirbyMelvinLinkValue_empty {r : ℕ} (hr : 2 ≤ r)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (t : ℂ) :
    IsKirbyMelvinLinkValue r L t ↔ t = 1 := by
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), D.IsFramedDiagramOfSphere o f L →
      kirbyMelvinValue r D o f = 1 := by
    rintro D o f ⟨-, -, -, -, e, -⟩
    have h0 : D.numCrossings = 0 := by
      by_contra h
      exact (e (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))).elim0
    refine IsKirbyMelvinValue.diagramValue_empty r D o f h0 ?_
    rw [← PD.card_component_of_numCrossings_eq_zero D h0, Fintype.card_congr e, Fintype.card_fin]
  constructor
  · rintro ⟨-, D, o, f, h, rfl⟩
    exact key D o f h
  · rintro rfl
    obtain ⟨D, o, f, h⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨hr, D, o, f, h, (key D o f h).symm⟩

/-- Value: the unknots with framing `1` and `-1` have the value `1` of the empty link, and the
unknot with framing `0` has the value `1 / b`. -/
theorem isKirbyMelvinLinkValue_unknot {r : ℕ} (hr : 2 ≤ r) :
    IsKirbyMelvinLinkValue r ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ 1 ∧
      IsKirbyMelvinLinkValue r ⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ 1 ∧
      IsKirbyMelvinLinkValue r ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩
        (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) := by
  let o : LinkPoly.roundCircle.Orientation := LinkPoly.roundCircleOrientation
  have h1 : ∀ n : ℤ, LinkPoly.roundCircle.IsFramedDiagramOfSphere o (fun _ => n)
      ⟨(Knot.unlink 1).toSphere, fun _ => n⟩ := fun n => PD.isFramedDiagramOfSphere_unknot n o
  exact ⟨⟨hr, _, o, _, h1 1, (IsKirbyMelvinValue.diagramValue_circle_one r _ o _ hr rfl rfl
      fun _ => rfl).symm⟩,
    ⟨hr, _, o, _, h1 (-1), (IsKirbyMelvinValue.diagramValue_circle_neg_one r hr _ o _ rfl
      rfl fun _ => rfl).symm⟩,
    ⟨hr, _, o, _, h1 0, (IsKirbyMelvinValue.diagramValue_circle_zero r _ o _ hr rfl rfl
      fun _ => rfl).symm⟩⟩

/-- Property: for `r ≥ 3` the values of the invariant of an oriented 3-manifold are the values of
the framed links from which surgery gives the manifold. -/
theorem isKirbyMelvinValue_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (oM : Manifold.Orientation I M) {r : ℕ} (hr : 3 ≤ r)
    (t : ℂ) :
    IsKirbyMelvinValue r M oM t ↔
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M oM ∧ IsKirbyMelvinLinkValue r L t :=
  ⟨fun ⟨_, D, o, f, ⟨n, L, hD, hL⟩, ht⟩ => ⟨n, L, hL, Nat.le_of_succ_le hr, D, o, f, hD, ht⟩,
    fun ⟨n, L, hL, _, D, o, f, hD, ht⟩ => ⟨hr, D, o, f, ⟨n, L, hD, hL⟩, ht⟩⟩

/-- Link: the invariant `⟨M⟩_r`, whose value at the 3-sphere is `b`, is `b` times this one. -/
theorem isSurgeryValue_iff {n r : ℕ} (hr : 2 ≤ r)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) :
    IsSurgeryValue (2 * r) (wittenRoot r) L z ↔
      ∃ t, IsKirbyMelvinLinkValue r L t ∧
        z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t := by
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      pairDiagramValue (2 * r) (wittenRoot r) D o f (fun _ => true) =
        ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * kirbyMelvinValue r D o f := by
    intro D o f
    have e : {a : D.Component // (fun _ => true) a = true} ≃ D.Component :=
      Equiv.subtypeUnivEquiv fun _ => rfl
    have hs := Matrix.signature_reindex (Equiv.subtypeUnivEquiv fun _ => rfl :
      {a : D.Component // (fun _ => true) a = true} ≃ D.Component).symm
        ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ))
    have hc : levelColours (2 * r) = Finset.range (r - 1) := by
      rw [levelColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
    rw [kirbyMelvinValue_eq hr, pairDiagramValue, Fintype.card_congr e,
      SpinRefinementSanity.eta_wittenRoot hr, SpinRefinementSanity.kappa_wittenRoot hr,
      levelPhase_eq_exp hr, SpinRefinementSanity.levelNorm_eq_inv hr, Complex.ofReal_inv, inv_inv,
      pow_add, pow_one, Complex.exp_neg, inv_zpow, ← zpow_neg, hc, ← hs]
    simp only [mul_assoc]
    rfl
  constructor
  · rintro ⟨D, o, f, h, rfl⟩
    exact ⟨_, ⟨hr, D, o, f, h, rfl⟩, key D o f⟩
  · rintro ⟨t, ⟨-, D, o, f, h, rfl⟩, rfl⟩
    exact ⟨D, o, f, h, (key D o f).symm⟩

end Published3.WRT

end
