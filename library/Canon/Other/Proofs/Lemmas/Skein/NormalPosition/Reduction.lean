import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPieceRemoval
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.InnerLoop
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.TanglePieces
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Compression

/-!
# Moving a diagram to normal position

An embedded diagram without trivial loops is moved, by a motion of the surface fixed near the
boundary, to a transverse one all whose back pieces are on boundary edges: while there is a back
piece on an interior edge, an innermost one is pushed across and the shadow meets the skeleton in
fewer points. If there is then no back piece the diagram is in normal position after a change of
heights; otherwise some arc is an empty back piece on a boundary edge.

## Main results

* `Canon.IdealTriangulation.exists_family_backPieces_boundary`
* `Canon.SurfaceGluing.exists_isNormal_or_returning`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

section MapTrans

variable {F F' F'' : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F'] [TopologicalSpace F''] [ChartedSpace (EuclideanHalfSpace 2) F'']
  [IsManifold (𝓡∂ 2) ∞ F'']

/-- Tangles are moved functorially. -/
lemma Skein.Tangle.map_trans (T : Tangle F) (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F')
    (χ : F' ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F'') : (T.map ψ).map χ = T.map (ψ.trans χ) := by
  have e : ∀ q : FramedPoint F,
      tangentMap thickeningModel thickeningModel (thickMap χ)
          (tangentMap thickeningModel thickeningModel (thickMap ψ) q) =
        tangentMap thickeningModel thickeningModel (thickMap (ψ.trans χ)) q := fun q => by
    rw [show thickMap (ψ.trans χ) = thickMap χ ∘ thickMap ψ from rfl,
      tangentMap_comp_at q ((contMDiff_thickMap χ).mdifferentiableAt (by simp))
        ((contMDiff_thickMap ψ).mdifferentiableAt (by simp))]
  simp only [Tangle.map, Tangle.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun i => funext fun t => e _, funext fun i => funext fun t => e _⟩

end MapTrans

variable {S : MarkedSurface}

namespace IdealTriangulation

variable {T : IdealTriangulation S} {α : Tangle S.punctured}

/-- The loops of a moved diagram without trivial loops meet the edges. -/
lemma exists_loop_mem_skeleton (hα : α.IsEmbeddedDiagram) (hl : ∀ l, ¬α.IsTrivialLoop l)
    (ψ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) (l : Fin α.numLoops) :
    ∃ t, (α.map ψ).strandShadow (.inl l) t ∈ T.skeleton :=
  by_contra fun hn => hl l
    (isTrivialLoop_of_forall_notMem_skeleton (hα.map ψ) (not_exists.1 hn)).of_map

/-- **Only boundary edges keep back pieces.** An embedded diagram without trivial loops is moved,
fixed near the boundary, to a transverse one all whose back pieces are on boundary edges. -/
theorem exists_family_backPieces_boundary (hα : α.IsEmbeddedDiagram)
    (hl : ∀ l, ¬α.IsTrivialLoop l) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      T.IsTransverseTangle (α.map (Φ 1)) ∧
      ∀ c a b p z, T.IsBackPiece (α.map (Φ 1)) c a b p z →
        (T.edge (T.side p.1 p.2)).IsBoundary := by
  classical
  suffices ∀ n, ∀ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) →
      (∀ x, Φ 0 x = x) →
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) →
      T.IsTransverseTangle (α.map (Φ 1)) →
      ((α.map (Φ 1)).surfaceShadow ∩ T.skeleton).ncard = n →
      ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
        T.IsTransverseTangle (α.map (Φ 1)) ∧
        ∀ c a b p z, T.IsBackPiece (α.map (Φ 1)) c a b p z →
          (T.edge (T.side p.1 p.2)).IsBoundary by
    obtain ⟨Φ, hΦ, hΦ0, hΦb, hΦt⟩ := T.exists_family_isTransverseTangle (α := α)
    exact this _ Φ hΦ hΦ0 hΦb hΦt rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Φ hΦ hΦ0 hΦb hΦt hn
    by_cases hb : ∀ c a b p z, T.IsBackPiece (α.map (Φ 1)) c a b p z →
        (T.edge (T.side p.1 p.2)).IsBoundary
    · exact ⟨Φ, hΦ, hΦ0, hΦb, hΦt, hb⟩
    push Not at hb
    obtain ⟨c₀, a₀, b₀, p, z₀, h₀, hint⟩ := hb
    obtain ⟨c, a, b, z, hz⟩ := hΦt.exists_isEmptyBackPiece (hα.map (Φ 1)) h₀
    obtain ⟨Ψ, hΨ, hΨ0, hΨb, hΨt, hlt⟩ := hz.exists_family_fewer hΦt (hα.map (Φ 1))
      (exists_loop_mem_skeleton hα hl (Φ 1))
      ((T.edge _).isInterior_or_isBoundary.resolve_right hint)
    rw [Tangle.map_trans] at hΨt hlt
    refine ih _ (hn ▸ hlt) (fun s => (Φ s).trans (Ψ s))
      (hΨ.comp (contMDiff_fst.prodMk hΦ)) (fun x => ?_) (fun x hx => ?_) hΨt rfl
    · show Ψ 0 (Φ 0 x) = x
      rw [hΦ0, hΨ0]
    · filter_upwards [hΦb x hx, hΨb x hx] with y h₁ h₂ s
      show Ψ s (Φ s y) = y
      rw [h₁, h₂]

end IdealTriangulation

namespace SurfaceGluing

open IdealTriangulation

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **Normal or returning.** An embedded diagram without trivial loops is moved, fixed near the
boundary, to a diagram that is in normal position after a change of heights away from the ends, or
has an arc that is an empty back piece on a boundary edge. -/
theorem exists_isNormal_or_returning (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {α : Tangle S.punctured} (hα : α.IsEmbeddedDiagram)
    (hl : ∀ l, ¬α.IsTrivialLoop l) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      T.IsTransverseTangle (α.map (Φ 1)) ∧
      ((∃ H : (α.map (Φ 1)).Heights,
          (∀ q : α.End, H.arcHeight q.1 (endTime q.2) = (α.endPoint q).height) ∧
          ∃ β, G.IsNormal Tp (H.tangle (hα.map (Φ 1)).isVertical) β) ∨
        ∃ (i : Fin α.numArcs) (p : Fin T.numFaces × Fin 3) (z : ℝ → EuclideanPlane),
          (T.edge (T.side p.1 p.2)).IsBoundary ∧
            T.IsEmptyBackPiece (α.map (Φ 1)) (.inr i) 0 1 p z) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦb, hΦt, hback⟩ := T.exists_family_backPieces_boundary hα hl
  refine ⟨Φ, hΦ, hΦ0, hΦb, hΦt, ?_⟩
  by_cases hex : ∃ c a b p z, T.IsBackPiece (α.map (Φ 1)) c a b p z
  · obtain ⟨c₀, a₀, b₀, p, z₀, h₀⟩ := hex
    have hb := hback c₀ a₀ b₀ p z₀ h₀
    obtain ⟨c, a, b, z, hz⟩ := hΦt.exists_isEmptyBackPiece (hα.map (Φ 1)) h₀
    obtain ⟨hEa, hEb⟩ := hz.1.left_mem_inner
    obtain ⟨hc, ha⟩ := eq_endTime_of_isBoundary hz.1.left_mem hb hEa
    obtain ⟨-, hb'⟩ := eq_endTime_of_isBoundary hz.1.right_mem hb hEb
    have hlt := hz.1.lt
    rcases c with i | i
    · simp at hc
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> first
        | exact ⟨rfl, rfl⟩
        | linarith
    exact .inr ⟨i, p, z, hb, hz⟩
  · obtain ⟨H, hH, hβ⟩ := exists_isNormal_of_forall_not_isBackPiece htri hG hΦt (hα.map (Φ 1))
      (exists_loop_mem_skeleton hα hl (Φ 1)) fun c a b p z hz => hex ⟨c, a, b, p, z, hz⟩
    exact .inl ⟨H, fun q => hH q, hβ⟩

end SurfaceGluing

end Canon

end
