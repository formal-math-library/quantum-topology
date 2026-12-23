/-
Twists of classes are bounded by crossing numbers, additive and invariant, up to constants.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Count
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Defs

/-!
# The laws of twists

The twist of two classes against a third is at most twice their crossing number up to a constant,
as it counts the translates of a line over the one which meet a line over the other.  It is
additive up to a constant, and automorphisms keep its absolute value up to a constant, as they
are induced by diffeomorphisms, whose lifts carry readings to readings.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.natAbs_twist_le`: the bound.
* `NormalSurfaces.Conjugacy.MarkedSurface.natAbs_twist_sub_add_le`: additivity.
* `NormalSurfaces.Conjugacy.MarkedSurface.natAbs_twist_smul_le`: invariance.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} (hp : IsCoveringMap p) (hps : Surjective p)
  {c x y z : M.Curve}

/-- **The bound.**  The twist is at most a multiple of the crossing number and one more. -/
theorem natAbs_twist_le (hcx : M.inter c x ≠ 0) (hcy : M.inter c y ≠ 0) :
    (twist p hp hps c x y).natAbs ≤ 11 * (M.inter x y + 1) := by
  obtain ⟨X, Y, g, hX, hY, hXc, hYc, -, -⟩ := exists_isReading hp hps hcx hcy
  set L := (frame p hp hps c).1
  have hL : M.Carries L.curve c.1 := (frame_spec hp hps hcx).1
  obtain ⟨ι, e, r, W, he, -, hW⟩ := exists_lines_in_family hp hps ![L, X, Y] (fun i => by
    fin_cases i
    exacts [hL.not_null, hX.not_null, hY.not_null])
  obtain ⟨hLe, hLh, -, hLs⟩ := hW 0
  obtain ⟨hXe, hXh, hXd, -⟩ := hW 1
  obtain ⟨hYe, hYh, hYd, -⟩ := hW 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hLh hLs hXh hXd hYh hYd
  have hXc' := hXc.congr hLs hXd
  have hYc' := hYc.congr hLs hYd
  refine ((natAbs_lineTwist_bounds hp hps hcx (hL.of_isHomotopicTo hLh)
    (hX.of_isHomotopicTo hXh) (hY.of_isHomotopicTo hYh) hXc' hYc' (.inl rfl)).2).trans ?_
  rcases eq_or_ne (r 1) (r 2) with h | h
  · have := he.natAbs_lineTwist_le_one hp hps hLe (X := W 1) (Y := W 2) (iX := r 2) (h ▸ hXe) hYe
      hXc' hYc' (.inl rfl)
    omega
  · obtain ⟨-, hLX, hXL⟩ := he.across hp hps hLe hXe (.inl rfl) hXc'
    obtain ⟨-, hLY, hYL⟩ := he.across hp hps hLe hYe (.inl rfl) hYc'
    have hXY := he.inPosition hXe hYe h
    have := natAbs_lineTwist_le hp hps hLX hLY hXY hXL hYL (.inl rfl)
    rw [← inter_eq_ncard (hX.of_isHomotopicTo hXh) (hY.of_isHomotopicTo hYh) hXY.transverse
      hXY.minimal] at this
    omega

/-- **Additivity** up to a constant. -/
theorem natAbs_twist_sub_add_le (hcx : M.inter c x ≠ 0) (hcy : M.inter c y ≠ 0)
    (hcz : M.inter c z ≠ 0) :
    (twist p hp hps c x z - (twist p hp hps c x y + twist p hp hps c y z)).natAbs ≤ 29 := by
  obtain ⟨X, Y, h, hX, hY, hXc, hYc, hh, hhs⟩ := exists_isReading hp hps hcx hcy
  obtain ⟨-, Z, k, -, hZ, -, hZc, hk, hks⟩ := exists_isReading hp hps hcy hcz
  have hxz := natAbs_lineTwist_sub_twist_le hp hps hcx
    (X := X) (Y := Z) ⟨hX, hZ, hXc, hZc, hk, hks⟩
  have hxy := natAbs_lineTwist_sub_twist_le hp hps hcx
    (X := X) (Y := Y) ⟨hX, hY, hXc, hYc, hh, hhs⟩
  have hyz := natAbs_lineTwist_sub_twist_le hp hps hcy
    (X := Y) (Y := Z) ⟨hY, hZ, hYc, hZc, hk, hks⟩
  have := natAbs_lineTwist_sub_add_le hp hps (frame_spec hp hps hcx).1.not_null hX.not_null
    hY.not_null hZ.not_null hXc hYc hZc hh hk (hhs.trans hks.symm)
  omega

/-- **Automorphisms keep absolute twists** up to a constant. -/
theorem natAbs_twist_smul_le (φ : MulAut (SurfaceGroup G)) (hcx : M.inter c x ≠ 0)
    (hcy : M.inter c y ≠ 0) :
    (twist p hp hps (φ • c) (φ • x) (φ • y)).natAbs ≤
      (twist p hp hps c x y).natAbs + 17 := by
  obtain ⟨X, Y, h, hr⟩ := exists_isReading hp hps hcx hcy
  have key := natAbs_lineTwist_sub_twist_le hp hps hcx hr
  obtain ⟨hX, hY, hXc, hYc, hh, -⟩ := hr
  set L := (frame p hp hps c).1
  obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries φ
  obtain ⟨Ψ, θ, hΨ, hθ⟩ :=
    (isQuotientCoveringMap_deckTransformations hp hps).exists_lift_homeomorph Φ.toHomeomorph
  have himage : ∀ W : Line p, ∃ W' : Line p,
      W'.range = Ψ '' W.range ∧ W'.elt = θ W.elt ∧
        ∀ q, M.Carries W.curve q → M.Carries W'.curve (φ • q) := fun W => by
    obtain ⟨W', hc, hr, he⟩ := W.exists_line_map Ψ θ hθ (f := Φ) hΨ
      (a := W.curve.image Φ.contMDiff Φ.injective fun z =>
        (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) fun t => rfl
    exact ⟨W', hr, he, fun q hq => hc ▸ hΦ _ q hq⟩
  obtain ⟨L', hLr, hLe, hL'⟩ := himage L
  obtain ⟨X', hXr, hXe, hX'⟩ := himage X
  obtain ⟨Y', hYr, hYe, hY'⟩ := himage Y
  have hcross : ∀ g, Crosses L.range g → Crosses L'.range (θ g) := fun g hg => by
    have hmap : ∀ a b, SameEnds L'.range (θ a) (θ b) ↔ SameEnds L.range a b := fun a b => by
      rw [hLr]
      exact sameEnds_map Ψ θ.toMonoidHom hθ
    exact ⟨(hmap _ _).2 hg.1, by rw [← map_inv]; exact (hmap _ _).2 hg.2.1,
      fun hs => hg.2.2 (by rw [← map_inv] at hs; exact (hmap _ _).1 hs)⟩
  have hdir : θ h = Y'.elt ∨ θ h = Y'.elt⁻¹ := by
    rcases hh with rfl | rfl
    · exact .inl hYe.symm
    · exact .inr (by rw [hYe, map_inv])
  have hmap : lineTwist L'.elt X'.range (θ h) = lineTwist L.elt X.range h := by
    rw [hLe, hXr]
    exact lineTwist_map Ψ θ.toMonoidHom hθ L.elt
  have := (natAbs_lineTwist_bounds hp hps (by rwa [M.inter_smul]) (L := L') (X := X') (Y := Y')
    (c := φ • c) (x := φ • x) (y := φ • y) (hL' _ (frame_spec hp hps hcx).1) (hX' _ hX)
    (hY' _ hY)
    (hXe ▸ hcross _ hXc) (hYe ▸ hcross _ hYc) hdir).2
  rw [hmap] at this
  omega

end NormalSurfaces.Conjugacy.MarkedSurface

end
