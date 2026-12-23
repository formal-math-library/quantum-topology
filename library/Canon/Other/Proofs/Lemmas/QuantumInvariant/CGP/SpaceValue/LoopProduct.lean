import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops

/-!
# Loops that each multiply the value by a scalar

When each component of a link, added to the graph with any further components of the link, is a
scalar on the value, the link multiplies the value by the product of the scalars.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_eq_prod`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

/-- A framed link covers the ranges of its curves. -/
lemma image_toFramedLink_eq_iUnion (C : SpatialFramedLink) :
    C.toFramedLink.image = ⋃ i, range (C.curve i) := by
  simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, ← Set.range_comp]
  rfl

end SpatialFramedLink

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- Adding no loops does not change the value. -/
lemma value_withLoops_of_isEmpty (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.numComponents = 0)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image) :
    (G.withLoops L c hd).value = G.value := by
  refine (value_eq_value_of_isIsotopic (.rel _ _ (.of_hasPieces ?_))).symm
  have he : Disjoint (ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1.image
      G.1.image := by
    simp [EmbeddedRibbonGraph.image, ClosedEmbeddedRibbonGraph.empty]
  set Z := (ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1
  have h0 : (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c).1.HasPieces Z
      Z.loop Z.edge Z.coupon :=
    ⟨(finCongr hL).symm, Equiv.refl _, Equiv.refl _, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact (EmbeddedRibbonGraph.hasPieces_empty_union G.1 he).trans
    (h0.union (EmbeddedRibbonGraph.hasPieces_self G.1)
      ((FramedLink.image_toRibbonGraph L c).symm ▸ hd) he)

/-- A link each component of which, beside any others of it, multiplies the value by a scalar,
multiplies it by their product. -/
theorem value_withLoops_eq_prod (G : SpaceRibbonGraph r) (C : SpatialFramedLink)
    (V : Fin C.numComponents → UnrolledWeightModule r) (x : Fin C.numComponents → ℂ)
    (hd : Disjoint C.toFramedLink.image G.1.image)
    (step : ∀ (j : Fin C.numComponents) (m : ℕ) (f : Fin m ↪ Fin C.numComponents),
      j ∉ range f →
      ∀ (h₁ : Disjoint (C.selectComponents f).toFramedLink.image G.1.image)
        (h₂ : Disjoint (C.selectComponents ⟨fun _ : Fin 1 => j,
            injective_of_subsingleton _⟩).toFramedLink.image
          (G.withLoops (C.selectComponents f).toFramedLink (fun k : Fin m => V (f k)) h₁).1.image),
        ((G.withLoops (C.selectComponents f).toFramedLink (fun k : Fin m => V (f k)) h₁).withLoops
            (C.selectComponents ⟨fun _ : Fin 1 => j,
              injective_of_subsingleton _⟩).toFramedLink (fun _ : Fin 1 => V j) h₂).value =
          x j * (G.withLoops (C.selectComponents f).toFramedLink
            (fun k : Fin m => V (f k)) h₁).value) :
    (G.withLoops C.toFramedLink V hd).value = (∏ j, x j) * G.value := by
  suffices h : ∀ (m : ℕ) (f : Fin m ↪ Fin C.numComponents)
      (hf : Disjoint (C.selectComponents f).toFramedLink.image G.1.image),
      (G.withLoops (C.selectComponents f).toFramedLink (fun k : Fin m => V (f k)) hf).value =
        (∏ k, x (f k)) * G.value by
    exact h C.numComponents (Function.Embedding.refl _) hd
  intro m
  induction m with
  | zero =>
    intro f hf
    refine (value_withLoops_of_isEmpty G _ rfl _ hf).trans ?_
    simp
  | succ m ih =>
    intro f hf
    set f₁ : Fin m ↪ Fin C.numComponents := Fin.castSuccEmb.trans f
    set f₂ : Fin 1 ↪ Fin C.numComponents := ⟨fun _ => f (Fin.last m), injective_of_subsingleton _⟩
    set L := (C.selectComponents f).toFramedLink
    set L₁ := (C.selectComponents f₁).toFramedLink
    set L₂ := (C.selectComponents f₂).toFramedLink
    let e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents :=
      (finSumFinEquiv (m := m) (n := 1)).symm
    have hcast : ∀ k : Fin m, Fin.castAdd 1 k = Fin.castSucc k := fun k => rfl
    have hlast : ∀ k : Fin 1, Fin.natAdd m k = Fin.last m := fun k => by
      ext; simp
    have hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i) := fun i => by
      obtain ⟨k | k, rfl⟩ := (finSumFinEquiv (m := m) (n := 1)).surjective i
      · show _ = Sum.elim _ _ ((finSumFinEquiv (m := m) (n := 1)).symm _)
        rw [Equiv.symm_apply_apply]
        rfl
      · show _ = Sum.elim _ _ ((finSumFinEquiv (m := m) (n := 1)).symm _)
        rw [Equiv.symm_apply_apply]
        show _ = (C.selectComponents f₂).toFramedLink.band k
        rw [show finSumFinEquiv (Sum.inr k) = Fin.last m from hlast k]
        rfl
    have him := FramedLink.image_eq_union e hb
    have h₁ : Disjoint L₁.image G.1.image := hf.mono_left (him ▸ subset_union_left)
    have h₂ : Disjoint L₂.image (G.withLoops L₁ (fun k : Fin m => V (f₁ k)) h₁).1.image :=
      (disjoint_union_right.2 ⟨FramedLink.disjoint_image_parts e hb,
        hf.mono_left (him ▸ subset_union_right)⟩).mono_right
          (image_withLoops (G := G) (L := L₁) _ h₁).subset
    have hc : (fun i => Sum.elim (fun k : Fin m => V (f₁ k)) (fun _ : Fin 1 => V (f (Fin.last m)))
        (e i)) = fun k : Fin (m + 1) => V (f k) := by
      funext i
      obtain ⟨k | k, rfl⟩ := (finSumFinEquiv (m := m) (n := 1)).surjective i
      · show Sum.elim _ _ ((finSumFinEquiv (m := m) (n := 1)).symm _) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · show Sum.elim _ _ ((finSumFinEquiv (m := m) (n := 1)).symm _) = _
        rw [Equiv.symm_apply_apply, show finSumFinEquiv (Sum.inr k) = Fin.last m from hlast k]
        rfl
    have hiso := withLoops_withLoops_isIsotopic (G := G) e hb (fun k : Fin m => V (f₁ k))
      (fun _ : Fin 1 => V (f (Fin.last m))) hf h₁ h₂
    refine ((congrArg (fun c => (G.withLoops L c hf).value) hc).symm.trans
      (value_eq_value_of_isIsotopic hiso)).trans ((step (f (Fin.last m)) m f₁ ?_ h₁ h₂).trans
      ((congrArg (x (f (Fin.last m)) * ·) (ih f₁ h₁)).trans ?_))
    rotate_left
    · rw [Fin.prod_univ_castSucc]
      simp only [f₁, Function.Embedding.trans_apply, Fin.coe_castSuccEmb]
      ring
    · rintro ⟨k, hk⟩
      exact Fin.castSucc_ne_last k (f.injective hk)

end SpaceRibbonGraph

end Canon

end
