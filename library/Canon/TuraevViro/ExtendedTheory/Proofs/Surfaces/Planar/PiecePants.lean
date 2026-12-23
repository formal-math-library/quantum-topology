/-
The pair of pants with its incoming end bent, as a planar surface with arcs of the braiding.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.Proofs.Lift
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcTriangulation

/-!
# The pair of pants as a surface of a piece

A pair of pants with a standard planar model, its two incoming circles bent to the outgoing side,
is a connected planar surface.  Its three loops, the outgoing circle first, run round the unit
circle and the two circles of radius `1 / 12` from their rightmost points, so the arcs of the
braiding fulfil the hypotheses of triangulations through arcs.

## Main definitions

* `ShortProofs.TuraevViroExtended.pantsLoops`: the loops of the bent pair of pants.

## Main results

* `ShortProofs.TuraevViroExtended.circleCurve_pantsLoops`: the loops in the planar model.
* `ShortProofs.TuraevViroExtended.exists_braidTriangulation`: triangulations of the bent pair of
  pants through the arcs of the braiding.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A planar embedding has bijective derivatives. -/
theorem bijective_mfderiv_of_isPlanarEmbedding {M N : BordismB.ClosedOrientedManifold 1}
    {W : BordismB M N} {ι : W.carrier → ℂ} (h : W.IsPlanarEmbedding ι) (x : W.carrier) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x) := by
  obtain ⟨B, hB, -⟩ := h.preserves x
  exact (funext hB : ⇑B = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x) ▸ B.bijective

/-- The loop `t ↦ exp (2π t)` on each circle of the bent pair of pants, the outgoing one first. -/
def pantsLoops : Fin 3 → ℝ → (circle.sum (circle.sum circle).reverse).carrier :=
  ![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
    fun t => Sum.inr (Sum.inl (Circle.exp (2 * Real.pi * t))),
    fun t => Sum.inr (Sum.inr (Circle.exp (2 * Real.pi * t)))]

theorem isCircleLoops_pantsLoops : IsCircleLoops pantsLoops := by
  have h2 : IsCircleLoops (N := circle.sum circle)
      ![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
        fun t => Sum.inr (Circle.exp (2 * Real.pi * t))] :=
    (isCircleLoops_exp.append isCircleLoops_exp (L := ![fun t =>
        Sum.inl (Circle.exp (2 * Real.pi * t)), fun t => Sum.inr (Circle.exp (2 * Real.pi * t))])
      (fun i t => by fin_cases i; rfl) fun i t => by fin_cases i; rfl)
  exact isCircleLoops_exp.append (M := (circle.sum circle).reverse) (ℓ' :=
      ![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
        fun t => Sum.inr (Circle.exp (2 * Real.pi * t))])
    ⟨h2.eq_iff, h2.exists_eq, h2.contMDiff, h2.injective_mfderiv⟩ (fun i t => by fin_cases i; rfl)
    fun i t => by fin_cases i <;> rfl

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The centres of the three circles of the standard pair of pants. -/
def pantsCentres : Fin 3 → ℂ := ![0, -1 / 4, 1 / 4]

/-- The radii of the three circles of the standard pair of pants. -/
def pantsRadii : Fin 3 → ℝ := ![1, 1 / 12, 1 / 12]

/-- **The loops in the model.** -/
theorem circleCurve_pantsLoops (h : IsStandardPants W ι) (j : Fin 3) (t : ℝ) :
    circleCurve (S := W.bendIn) ι pantsLoops j t =
      pantsCentres j + (pantsRadii j : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  obtain ⟨-, -, hl, hr, ho⟩ := h
  let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  have h0 : z.1 0 = 0 := rfl
  set x := Circle.exp (2 * Real.pi * t) with hx
  have e0 : ι (W.outCollar (z, x)) = (x : ℂ) := by
    refine (ho (z, x)).trans ?_
    simp only [h0]
    simp
  have e1 : ι (W.inCollar (z, Sum.inl x)) = -1 / 4 + ((1 / 12 : ℝ) : ℂ) * (x : ℂ) := by
    refine (hl (z, x)).trans ?_
    simp only [h0]
    simp
  have e2 : ι (W.inCollar (z, Sum.inr x)) = 1 / 4 + ((1 / 12 : ℝ) : ℂ) * (x : ℂ) := by
    refine (hr (z, x)).trans ?_
    simp only [h0]
    simp
  rw [← Circle.coe_exp, ← hx]
  fin_cases j
  · exact e0.trans (by simp [pantsCentres, pantsRadii])
  · exact e1.trans (by simp [pantsCentres, pantsRadii])
  · exact e2.trans (by simp [pantsCentres, pantsRadii])

/-- At the marked points the loops are vertical. -/
theorem re_deriv_circleCurve_pantsLoops (h : IsStandardPants W ι) (j : Fin 3) :
    (deriv (circleCurve (S := W.bendIn) ι pantsLoops j) 0).re = 0 := by
  rw [funext (circleCurve_pantsLoops h j)]
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  rw [((h1.cexp.const_mul (pantsRadii j : ℂ)).const_add (pantsCentres j)).deriv]
  simp

/-- **Triangulations of the bent pair of pants through the arcs of the braiding.**  The three
arcs, read in the model, are `braidArc`; they start at the marked point of the outgoing circle
and end at those of the second, the first and the second incoming circle.  Any numbering of the
marked points is allowed and the triangulations are of class `C¹`.  The positive triangles are
counterclockwise once straightened with the division points fixed. -/
theorem exists_braidTriangulation (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ ≃ Fin 3)
    (hq : ∀ x, q x = pantsLoops (e x) 0) :
    ∃ γ : Fin 3 → ℝ → W.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → 0 < N ∧ ∃ U : SurfaceTriangulation false W.bendIn q,
        U.IsChordFree ∧ ∃ (φ : Fin (3 * N) → Fin U.triangulation.numVertices)
          (v : Fin 3 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U pantsLoops γ N φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            (∀ i (a : ℕ), a ≤ N → p (v i a) = braidArc i (a / N)) ∧
            ∀ j (a : Fin N), p (φ (finProdFinEquiv (j, a))) =
              circleCurve (S := W.bendIn) ι pantsLoops j ((a : ℕ) / N) := by
  have hrange : range ι = pantsAt (1 / 4) := h.2.1
  obtain ⟨γ, hγ, hin, hends, hmeet, htrans⟩ :=
    exists_braidArcs h.1.continuous h.1.1 hrange
  have hloop : ∀ j, ι (W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops j 0)) =
      pantsCentres j + (pantsRadii j : ℂ) := fun j =>
    (circleCurve_pantsLoops h j 0).trans (by simp)
  have hend : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0) := fun i => by
    refine ⟨h.1.1 ((hends i).1.trans ?_), h.1.1 ((hends i).2.trans ?_)⟩
    · rw [hloop]
      simp [pantsCentres, pantsRadii]
    · rw [hloop]
      fin_cases i <;> simp [pantsCentres, pantsRadii]
      all_goals norm_num
  have : ConnectedSpace W.bendIn.carrier := h.connectedSpace
  have hbd : ∀ i t, t = 0 ∨ t = 1 →
      ∃ j, γ i t = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops j 0) := by
    rintro i t (rfl | rfl)
    exacts [⟨0, (hend i).1⟩, ⟨_, (hend i).2⟩]
  obtain ⟨N₀, hN₀⟩ := exists_chordFree_through_arcs (S := W.bendIn)
    (h.1.2.1.of_le (by exact_mod_cast le_top)) h.1.1 (bijective_mfderiv_of_isPlanarEmbedding h.1)
    isCircleLoops_pantsLoops e hq γ braidArc
    (fun i => (contDiff_braidArc i).of_le (by exact_mod_cast le_top)) hγ
    (fun i t _ => deriv_braidArc_ne_zero i t) hbd hin hmeet
    fun i t j ht _ => htrans i t ht _ (re_deriv_circleCurve_pantsLoops h j)
  refine ⟨γ, hγ, hend, N₀, fun N hN => ?_⟩
  obtain ⟨hN, U, hU, φ, v, hcut, hcls, hplane⟩ := hN₀ N hN
  exact ⟨hN, U, hU, φ, v, hcut, hcls, hplane h.1.preserves⟩

end ShortProofs.TuraevViroExtended
