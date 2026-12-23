import Canon.Other.Proofs.Skein.QuantumTrace.StateSum
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Inverse images and compatible states of a stack

Projections of pieces commute with changes of height, so the stack of inverse images is an inverse
image of the stack. Its compatible states are the pairs of compatible states of the factors.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- An end of a stack is an end of one of the factors, squeezed into the heights of that factor,
with its sign. -/
lemma end_stack_cases (α β : StatedTangle F) (p : (α.stack β).End) :
    (∃ q : α.End, (α.stack β).endPoint p = heightMap (1/2) (1/2) (α.endPoint q) ∧
        (α.stack β).state p = α.state q) ∨
      ∃ q : β.End, (α.stack β).endPoint p = heightMap (1/2) 0 (β.endPoint q) ∧
        (α.stack β).state p = β.state q := by
  obtain ⟨i, b⟩ := p
  induction i using Fin.addCases with
  | left i => exact .inl ⟨(i, b), by simp [Tangle.endPoint], by simp⟩
  | right i => exact .inr ⟨(i, b), by simp [Tangle.endPoint], by simp⟩

/-- The height of a squeezed end tells the factor. -/
lemma _root_.Canon.Skein.Tangle.squeezedEnd_ne (α : Tangle F) {X : Type*} (g : F → X) (p : α.End)
    {F' : Type*}
    [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F']
    (T : Tangle F') (g' : F' → X) (q : T.End) :
    (g (heightMap (1/2) (1/2) (α.endPoint p)).proj.1,
        (heightMap (1/2) (1/2) (α.endPoint p)).proj.2) ≠
      (g' (heightMap (1/2) 0 (T.endPoint q)).proj.1,
        (heightMap (1/2) 0 (T.endPoint q)).proj.2) := fun e => by
  have h₁ : 0 < (α.endPoint p).proj.2 :=
    (α.isTangleBand.arc_height p.1 _ (by cases p.2 <;> simp [endTime])).1
  have h₂ : (T.endPoint q).proj.2 < 1 :=
    (T.isTangleBand.arc_height q.1 _ (by cases q.2 <;> simp [endTime])).2
  have e₂ : 1 / 2 * (α.endPoint p).proj.2 + 1 / 2 = 1 / 2 * (T.endPoint q).proj.2 + 0 :=
    congrArg Prod.snd e
  linarith

end Canon.Skein.StatedTangle

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- The projection of a piece on framed points commutes with changes of height. -/
lemma framedProj_heightMap (k : Fin G.numPieces) (a b : ℝ)
    (q : FramedPoint (G.piece k).punctured) :
    G.framedProj k (heightMap a b q) = heightMap a b (G.framedProj k q) := by
  have hp : MDifferentiable thickeningModel thickeningModel (G.thickProj k) :=
    (((G.proj_contMDiff k).prodMap contMDiff_id).mdifferentiable (by simp))
  have hh : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
      [IsManifold (𝓡∂ 2) ∞ F], MDifferentiable thickeningModel thickeningModel
        (fun y : F × ℝ => (y.1, a * y.2 + b)) :=
    fun {_} _ _ _ => (contMDiff_heightChange a b).mdifferentiable (by simp)
  rw [framedProj, ← tangentMap_heightChange, ← tangentMap_heightChange]
  exact (congrFun (tangentMap_comp hp hh) q).symm.trans (congrFun (tangentMap_comp hh hp) q)

/-- Inverse images commute with changes of height. -/
lemma preimage_heightMap_image (k : Fin G.numPieces) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (A : Set (FramedPoint S.punctured)) :
    G.framedProj k ⁻¹' (heightMap a b '' A) = heightMap a b '' (G.framedProj k ⁻¹' A) := by
  refine Subset.antisymm (fun q ⟨x, hx, he⟩ => ⟨heightMap a⁻¹ (-b / a) q, ?_, ?_⟩) ?_
  · rw [mem_preimage, framedProj_heightMap, ← he, heightMap_heightMap, inv_mul_cancel₀ ha,
      show a⁻¹ * b + -b / a = 0 by ring, heightMap_one_zero]
    exact hx
  · rw [heightMap_heightMap, mul_inv_cancel₀ ha, show a * (-b / a) + b = 0 by field_simp; ring,
      heightMap_one_zero]
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hq, (framedProj_heightMap k a b q).symm⟩

/-- An affine change of height is injective on the thickening. -/
lemma heightChange_cancel {X : Type*} {a b : ℝ} (ha : a ≠ 0) {x y : X × ℝ}
    (h : (x.1, a * x.2 + b) = (y.1, a * y.2 + b)) : x = y :=
  Prod.ext (Prod.ext_iff.1 h).1 (mul_left_cancel₀ ha (add_right_cancel (Prod.ext_iff.1 h).2))

/-- Equal changes of height of the thickened projections may be cancelled. -/
lemma thickProj_cancel {k k' : Fin G.numPieces} {a b : ℝ} {x : (G.piece k).punctured × ℝ}
    {y : (G.piece k').punctured × ℝ}
        (h : G.thickProj k (x.1, a * x.2 + b) = G.thickProj k' (y.1, a * y.2 + b))
    (ha : a ≠ 0 := by norm_num) :
    G.thickProj k x = G.thickProj k' y :=
  heightChange_cancel ha h

variable {α α' : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}

/-- The stack of inverse images is an inverse image of the stack. -/
theorem IsPreimage.stack (h : G.IsPreimage α.toTangle β) (h' : G.IsPreimage α'.toTangle β')
    (s : ∀ k, (β k).End → ℤˣ) (s' : ∀ k, (β' k).End → ℤˣ) :
    G.IsPreimage (α.stack α').toTangle
      (fun k => ((⟨β k, s k⟩ : StatedTangle _).stack ⟨β' k, s' k⟩).toTangle) := fun k => by
  rw [StatedTangle.support_stack, StatedTangle.support_stack, preimage_union,
    preimage_heightMap_image k (by norm_num : (1 / 2 : ℝ) ≠ 0),
    preimage_heightMap_image k (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact congrArg₂ _ (congrArg _ (h k)) (congrArg _ (h' k))

open scoped Classical in
/-- A sum over the compatible states of a stack of inverse images is the double sum over the
compatible states of the factors. -/
theorem sum_compatibleStates_stack (s₀ : ∀ k, (β k).End → ℤˣ) (s₀' : ∀ k, (β' k).End → ℤˣ)
    {M : Type*} [AddCommMonoid M]
    (f : (∀ k, ((⟨β k, s₀ k⟩ : StatedTangle _).stack ⟨β' k, s₀' k⟩).End → ℤˣ) → M) :
    ∑ s ∈ G.compatibleStates (α.stack α')
        (fun k => ((⟨β k, s₀ k⟩ : StatedTangle _).stack ⟨β' k, s₀' k⟩).toTangle), f s =
      ∑ s ∈ G.compatibleStates α β, ∑ s' ∈ G.compatibleStates α' β',
        f (fun k => ((⟨β k, s k⟩ : StatedTangle _).stack ⟨β' k, s' k⟩).state) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij'
    (fun x _ k => ((⟨β k, x.1 k⟩ : StatedTangle _).stack ⟨β' k, x.2 k⟩).state)
    (fun t _ => (fun k p => t k (Fin.castAdd _ p.1, p.2), fun k p => t k (Fin.natAdd _ p.1, p.2)))
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨s, s'⟩ hs
    simp only [Finset.mem_product, compatibleStates, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ⊢
    refine ⟨fun k p k' p' e => ?_, fun k p q e => ?_⟩
    · obtain ⟨r, hr, hrs⟩ | ⟨r, hr, hrs⟩ :=
          StatedTangle.end_stack_cases (⟨β k, s k⟩ : StatedTangle _) ⟨β' k, s' k⟩ p <;>
        obtain ⟨r', hr', hrs'⟩ | ⟨r', hr', hrs'⟩ :=
          StatedTangle.end_stack_cases (⟨β k', s k'⟩ : StatedTangle _) ⟨β' k', s' k'⟩ p' <;>
        refine hrs.trans (Eq.trans ?_ hrs'.symm) <;>
        replace e : G.thickProj k _ = G.thickProj k' _ :=
          ((congrArg (fun x => G.thickProj k x.proj) hr).symm.trans e).trans
            (congrArg (fun x => G.thickProj k' x.proj) hr')
      · exact hs.1.1 k r k' r' (thickProj_cancel e)
      · exact absurd e ((β k).squeezedEnd_ne (G.proj k) r (β' k') (G.proj k') r')
      · exact absurd e.symm ((β k').squeezedEnd_ne (G.proj k') r' (β' k) (G.proj k) r)
      · exact hs.2.1 k r k' r' (thickProj_cancel e)
    · obtain ⟨r, hr, hrs⟩ | ⟨r, hr, hrs⟩ :=
          StatedTangle.end_stack_cases (⟨β k, s k⟩ : StatedTangle _) ⟨β' k, s' k⟩ p <;>
        obtain ⟨r', hr', hrs'⟩ | ⟨r', hr', hrs'⟩ := StatedTangle.end_stack_cases α α' q <;>
        refine hrs.trans (Eq.trans ?_ hrs'.symm) <;>
        replace e : G.thickProj k _ = _ :=
          ((congrArg (fun x => G.thickProj k x.proj) hr).symm.trans e).trans
            (congrArg (·.proj) hr')
      · exact hs.1.2 k r r' (heightChange_cancel (by norm_num) e)
      · exact absurd e ((β k).squeezedEnd_ne (G.proj k) r α'.toTangle id r')
      · exact absurd e.symm (α.squeezedEnd_ne id r' (β' k) (G.proj k) r)
      · exact hs.2.2 k r r' (heightChange_cancel (by norm_num) e)
  · intro t ht
    simp only [Finset.mem_product, compatibleStates, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht ⊢
    refine ⟨⟨fun k p k' p' e => ht.1 _ _ _ _ ?_, fun k p q e => ?_⟩,
      fun k p k' p' e => ht.1 _ _ _ _ ?_, fun k p q e => ?_⟩
    · simpa [Tangle.endPoint, thickProj, heightMap] using e
    · refine (ht.2 k (Fin.castAdd _ p.1, p.2) (Fin.castAdd _ q.1, q.2) ?_).trans (by simp)
      simpa [Tangle.endPoint, thickProj, heightMap, Prod.ext_iff] using e
    · simpa [Tangle.endPoint, thickProj, heightMap] using e
    · refine (ht.2 k (Fin.natAdd _ p.1, p.2) (Fin.natAdd _ q.1, q.2) ?_).trans (by simp)
      simpa [Tangle.endPoint, thickProj, heightMap, Prod.ext_iff] using e
  · rintro ⟨s, s'⟩ -
    simp
  · intro t _
    funext k ⟨i, b⟩
    induction i using Fin.addCases <;> simp

end Canon.SurfaceGluing

end
