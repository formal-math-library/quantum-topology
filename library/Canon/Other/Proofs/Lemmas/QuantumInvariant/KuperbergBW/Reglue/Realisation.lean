import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedSaddles
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regluing
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# Two cut systems realised by a middle surface

For two maximal cut systems with equally many curves on a closed oriented surface, the lower part
of a standard flow is glued to itself so that the surface becomes a middle surface, the first
system the feet of the saddles of index one and the second those of index two.

## Main results

* `CutVertex.exists_splittingNode`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {g : ℕ} {F : ClosedOrientedManifold 2} [ConnectedSpace F.carrier]

/-- Two maximal cut systems of a surface are realised by a middle surface: a positive
diffeomorphism carries the first to the feet of the saddles of index one, the second to those of
index two. -/
theorem CutVertex.exists_splittingNode (a b : CutVertex g F.carrier) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier),
      IsOrientationPreserving F.orientation N.middle.surface.orientation φ ∧ N.genus = g ∧
      (∃ e : Fin g ≃ N.flow.zeros 1,
        ∀ i, N.middle.comingFrom (e i).1 = φ '' (a.curve i).range) ∧
      ∃ e : Fin g ≃ N.flow.reverse.zeros 1,
        ∀ i, N.middle.reverse.comingFrom (e i).1 = φ '' (b.curve i).range := by
  obtain ⟨T⟩ := exists_standardSetting g
  have := T.middle.connectedSpace
  obtain ⟨α, hα, hαa⟩ := a.exists_diffeomorph_image_eq (S' := T.middle.surface) T.lowVertex
  obtain ⟨β, hβ, hβb⟩ := b.exists_diffeomorph_image_eq (S' := T.middle.surface) T.lowVertex
  -- the gluing map of the two copies of the lower part
  set ψ := α.symm.trans β with hψ
  have hψo : IsOrientationPreserving T.middle.surface.orientation T.middle.surface.orientation
      ψ.symm :=
    (hβ.comp hα.symm_diffeomorph (β.mdifferentiable (by simp))
      (α.symm.mdifferentiable (by simp))).symm_diffeomorph
  obtain ⟨jA, jB, d⟩ := T.middle.isGluedAlong_regluing (φ := ψ.symm) hψo
  have hiff : ∀ x y, jA x = jB y ↔
      ∃ p t, x = T.middle.collarLow (p, t) ∧ y = T.middle.collarLow (ψ p, -t) := fun x y => by
    refine (d.eq_iff x y).trans ⟨fun ⟨p, t, hy, hx⟩ => ⟨ψ.symm p, -t, hx, ?_⟩,
      fun ⟨p, t, hx, hy⟩ => ⟨ψ p, -t, hy, ?_⟩⟩
    · rw [ψ.apply_symm_apply, neg_neg, hy]
    · rw [hx, ψ.symm_apply_apply, neg_neg]
  have hor : IsOrientationPreserving
      (T.middle.surface.orientation.prod ManifoldOrientation.real)
      (T.middle.regluing ψ.symm hψo).orientation (jA ∘ T.middle.collarLow) := fun z =>
    PreservesOrientationAt.comp (g := jA) (d.preservesOrientation_left _)
      (T.middle.preservesOrientationAt_collarLow z)
      (d.isLocalDiffeomorph_left.mdifferentiable (by simp) _)
      (T.middle.isLocalDiffeomorph_collarLow.mdifferentiable (by simp) _)
  obtain ⟨H, m, e, he, hcol, hcard, hz1, hz2, -⟩ :=
    T.middle.exists_middleSurface_collar_of_glued T.middle ψ d.isLocalDiffeomorph_left
      d.isLocalDiffeomorph_right d.injective_left d.injective_right d.cover hiff hor
  -- the collar seen from the second copy
  have hcol' : ∀ p t,
      m.reverse.collar (e (ψ.symm p), t) = jB (T.middle.collarLow (p, t)) := fun p t => by
    rw [m.reverse_collar, hcol]
    exact (hiff _ _).2 ⟨ψ.symm p, -t, rfl, by rw [ψ.apply_symm_apply, neg_neg]⟩
  have hz2' : ∀ x, x ∈ H.reverse.zeros 1 ↔
      ∃ y : T.flow.lowPart, y.1 ∈ T.flow.zeros 1 ∧ jB y = x := fun x => by
    rw [show H.reverse.zeros 1 = H.zeros 2 from H.toLinearZeroFlow.reverse_zeros (by norm_num)]
    exact hz2 x
  obtain ⟨eL, heL⟩ := exists_saddleNumbering T.lowIndex d.injective_left hz1
  obtain ⟨eH, heH⟩ := exists_saddleNumbering T.lowIndex d.injective_right hz2'
  have hcores : ∀ i, (T.lowVertex.curve i).range = T.middle.comingFrom (T.lowIndex i).1 := fun i =>
    T.lowBands.range_core (T.lowIndex i)
  refine ⟨_, ⟨H, m⟩, α.trans e, he.comp hα (e.mdifferentiable (by simp))
    (α.mdifferentiable (by simp)), ?_, ⟨eL, fun i => ?_⟩, ⟨eH, fun i => ?_⟩⟩
  · show (H.zeros 1).card = g
    rw [hcard, ← Fintype.card_coe, ← Fintype.card_congr T.lowIndex, Fintype.card_fin]
  · obtain ⟨x, hx, hjx⟩ := heL i
    rw [← hjx, T.middle.comingFrom_eq_image m d.isLocalDiffeomorph_left d.injective_left
      e.bijective hcol, hx, ← hcores, ← hαa, ← image_comp]
    rfl
  · obtain ⟨x, hx, hjx⟩ := heH i
    rw [← hjx, T.middle.comingFrom_eq_image m.reverse d.isLocalDiffeomorph_right d.injective_right
      (f := fun p => e (ψ.symm p)) (e.bijective.comp ψ.symm.bijective) hcol', hx, ← hcores,
      ← hβb]
    refine (image_comp (fun p => e (ψ.symm p)) β _).symm.trans (image_congr fun p _ => ?_)
    show e (ψ.symm (β p)) = e (α p)
    simp [hψ]
    rfl

end Canon

end
