import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphCrossing
import Canon.Other.Proofs.Lemmas.Skein.Spin.SimpleCurveChart

/-!
# The sign of a knot in a slab of times

The right loop of a splice pair, in a thin slab of times of `F × S¹`, has minus the normalised
graph sign of that loop when the left loop rests at its value at zero. So a simple closed curve in
one time slice, framed by a field transverse to it, has minus the normalised graph sign of that
field.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Module

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A transverse field along a simple closed curve is a horizontal knot at time zero. -/
theorem isHorizontalKnot_transverse (γ : SimpleClosedCurve I F) {W : ℝ → TangentBundle I F}
    (hW : ContMDiff 𝓘(ℝ) I.tangent ∞ W) (hper : Periodic W 1) (hproj : ∀ t, (W t).proj = γ t)
    (hind : ∀ t, LinearIndependent ℝ ![γ.velocity t, (W t).2]) :
    IsHorizontalKnot W fun _ => 0 := by
  refine ⟨hW, hper, contDiff_const, fun _ => ⟨0, by simp⟩, fun s t hst _ => ?_,
    fun t => (hind t).ne_zero 1, fun t _ => ?_⟩
  · rw [hproj, hproj] at hst
    obtain ⟨k, hk⟩ := γ.injective_mod s t hst
    exact ⟨k, hk⟩
  · rw [show (fun v => (W v).proj) = γ.toFun from funext hproj]
    exact hind t

variable [FiniteDimensional ℝ E] [BoundarylessManifold I F] [T2Space F]
  {o : ManifoldOrientation (I.prod (𝓡 1)) (F × Circle)}
  {ε : FramedLink (I.prod (𝓡 1)) (F × Circle) → ℤˣ} {v₀ : NonzeroTangent I F}
  {q : FundamentalGroup (NonzeroTangent I F) v₀ → ℤˣ}

omit [BoundarylessManifold I F] in
/-- Beside the resting loop at its value at zero, the right loop of a splice pair in a slab of
times has minus the graph sign of that loop times the graph sign of the constant loop. -/
theorem IsSplicePair.flipSign_slab (hE : finrank ℝ E = 2) (hε : IsFlipSign o ε)
    (hq : ∀ (g) (u : ℝ → NonzeroTangent I F) (hu : IsHorizontalKnot (fun t => (u t).1) id),
      LoopRepresents u g → ε hu.knot = q g)
    {W : ℝ → NonzeroTangent I F} {ψ : ℝ × ℝ → F} {c : ℝ}
    (h : IsSplicePair ψ c (fun _ => (W 0).1) fun t => (W t).1)
    {g : FundamentalGroup (NonzeroTangent I F) v₀} (hg : LoopRepresents W g) :
    ε h.isHorizontalKnot_slab_eighth.knot = -(q g * q 1) := by
  have hper : Periodic W 1 := fun t => Subtype.ext (h.periodic_right t)
  obtain ⟨ℓ, p, hℓ, hgp⟩ := hg
  have hspliced : LoopRepresents
      (fun τ => (⟨spliceLoop (c / 4) (fun _ => (W 0).1) (fun t => (W t).1) τ,
        h.spliceLoop_ne_zero _ τ⟩ : NonzeroTangent I F)) g := by
    have hrep := loopRepresents_spliced (X := NonzeroTangent I F) (u := fun _ => W 0) (w := W)
      h.pos h.le continuous_const (h.smooth_right.continuous.subtype_mk fun t => (W t).2)
      (fun _ => rfl) hper
      (fun _ _ _ => rfl)
      (U := fun τ => ⟨spliceLoop (c / 4) (fun _ => (W 0).1) (fun t => (W t).1) τ,
        h.spliceLoop_ne_zero _ τ⟩)
      (fun τ k hk => Subtype.ext (if_pos ⟨k, hk⟩))
      (fun τ hk => Subtype.ext (if_neg fun ⟨k, e⟩ => hk k e)) p
      (Path.refl (W 0)) ℓ (fun _ => rfl) hℓ
    rw [hgp]
    refine Eq.mp ?_ hrep
    congr 1
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hconst : LoopRepresents (fun _ => W 0 : ℝ → NonzeroTangent I F)
      (1 : FundamentalGroup (NonzeroTangent I F) v₀) := by
    refine ⟨Path.refl (W 0), p, fun _ => rfl, ?_⟩
    show Path.Homotopic.Quotient.refl v₀ = Path.Homotopic.Quotient.mk _
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have e := h.flipSign_splice hE hε
  rw [hq _ _ _ hspliced, hq _ _ _ hconst] at e
  rw [e]
  have arith : ∀ a b : ℤˣ, b = -(-(a * b) * a) := by decide
  exact arith _ _

/-- The sign of a transverse field along a simple closed curve at time zero is minus the graph
sign of the field times the graph sign of the constant loop. -/
theorem flipSign_transverse (hE : finrank ℝ E = 2) (hε : IsFlipSign o ε)
    (hq : ∀ (g) (u : ℝ → NonzeroTangent I F) (hu : IsHorizontalKnot (fun t => (u t).1) id),
      LoopRepresents u g → ε hu.knot = q g)
    (γ : SimpleClosedCurve I F) {W : ℝ → NonzeroTangent I F}
    (hW : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (W t).1) (hper : Periodic W 1)
    (hproj : ∀ t, (W t).1.proj = γ t)
    (hind : ∀ t, LinearIndependent ℝ ![γ.velocity t, (W t).1.2])
    {g : FundamentalGroup (NonzeroTangent I F) v₀} (hg : LoopRepresents W g) :
    ε (isHorizontalKnot_transverse γ hW (fun t => congrArg Subtype.val (hper t)) hproj hind).knot =
      -(q g * q 1) := by
  have hper' : Periodic (fun t => (W t).1) 1 := fun t => congrArg Subtype.val (hper t)
  obtain ⟨ψ, c, h⟩ := exists_splicePair_transverse hE γ.contMDiff_toFun γ.periodic
    (fun t ht => let ⟨k, hk⟩ := γ.injective_mod 0 t ht.symm; ⟨k, by simpa using hk⟩)
    hW hper' hproj hind
  have hslab : h.isHorizontalKnot_slab_eighth.knot.IsIsotopic
      (isHorizontalKnot_transverse γ hW hper' hproj hind).knot := by
    refine isIsotopic_knot_of_family (U := fun x : ℝ × ℝ => (W x.2).1)
      (B := fun x : ℝ × ℝ => (1 - x.1) * (c / 8 * slabHeight c x.2))
      (hW.comp contDiff_snd.contMDiff)
      ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
        ((contDiff_slabHeight h.pos (by linarith [h.le])).comp contDiff_snd)))
      (fun r hr => ?_) _ _ (fun _ => rfl) (fun _ => rfl) (fun t => by simp) (fun t => by simp)
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simpa using isHorizontalKnot_transverse γ hW hper' hproj hind
    · have := h.isHorizontalKnot_slab (η := (1 - r) * (c / 8))
        (mul_pos (by linarith) (by linarith [h.pos]))
        (by nlinarith [hr.1, h.le, h.pos])
      simpa [mul_assoc] using this
  rw [← hε.isotopic hslab]
  exact h.flipSign_slab hE hε hq hg

end Canon.Skein

end
