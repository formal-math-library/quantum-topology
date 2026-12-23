import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordClosureIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.OrientedBraidForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.PlainInvariance
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Diagram

/-!
# Weighted sums of framed links under a band slide

A component `i` of a framed link is banded to a parallel of a component `j`. If the weights of `j`
absorb every colour that `i` may carry and all weights are the same on dual classes, then the
weighted sum is kept, each component carrying its weights along.

## Main results

* `HandleCalculus.weightedSum_eq_sum_closedWord`
* `HandleCalculus.weightedSum_eq_of_slide`
* `HandleCalculus.weightedSum_eq_of_isBandedAlong`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.BraidGroup Canon.BraidWord Canon.CableFormula

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Fintype (SimpleClass C)] [IsFusionCategory k C] [IsFiniteSemisimpleSpherical k C]

omit [IsFiniteSemisimpleSpherical k C] in
/-- The weighted sum of a numbered diagram of a labelled closure with other framings is that of
the closed word with the twist scalars to the changes of the framing numbers. -/
theorem weightedSum_eq_sum_closedWord {n : ℕ} {w : BraidWord (n + 1)} {F : SpatialFramedLink}
    {f : Fin (n + 1) → Fin F.numComponents} (hf : IsLabelledClosure (ofWord w) F f)
    {φ : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (F.curve i) (φ i)}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := ⟨F.toLink, φ, hφ⟩) d)
    (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      f ∘ Fin.rev) (W : Fin F.numComponents → SimpleClass C → k) :
    weightedSum W d = ∑ ψ : Fin F.numComponents → SimpleClass C, (∏ i, W i (ψ i)) *
      (∏ i, twistScalar k (ψ i).rep ^
        ((⟨F.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber i - F.framingNumber i)) *
        endScalar k (X := 𝟙_ C) ((closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents))
          (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) hc)).eval (fun i => (ψ i).rep)
          (noCouponMap fun i => (ψ i).rep)) := by
  obtain ⟨w', hw', hc', hdw'⟩ := hf.exists_isNumberedDiagram
  obtain ⟨h₁, h₂, he⟩ := BraidWord.wordIsotopic_closeUp (f ∘ Fin.rev) hw' hc' hc
  rw [weightedSum]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ψ _ => ?_
  rw [mul_assoc]
  congr 1
  let θ : Fin F.numComponents → kˣ := fun i =>
    Units.mk0 (twistScalar k (ψ i).rep) (twistScalar_ne_zero _)
  have e := SlicedTangle.eval_eq_smul_of_plainIsotopic (F := fun i => (ψ i).rep) (θ := θ)
    (fun i => twist_eq_smul (ψ i).rep)
    (SlicedTangle.plainIsotopic_of_isNumberedDiagram
      (M := F.toLink) (φ := F.framing) (hφ := F.isFraming) hdw' hd).symm
  refine (congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g) e).trans ?_
  refine (endScalar_smul _ _).trans ?_
  rw [hdw'.selfWeight_eq, hd.selfWeight_eq, ← Finset.prod_div_distrib, Units.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, zpow_sub₀ (twistScalar_ne_zero _), div_eq_mul_inv]
    rfl
  · exact congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g)
      (eval_eq_of_equivalent (respectsCouponMoves_noCoupon _) he)

/-- **The slide at a crossing of a closed braid keeps the weighted sum** when the weights of the
component slid over absorb the colours of the one that slides. -/
theorem weightedSum_eq_of_slide {M L : SpatialFramedLink} {i j : Fin M.numComponents}
    (hij : i ≠ j) {n : ℕ} {u w : BraidWord (n + 1)} {e : Fin (n + 1 - 1)}
    {f : Fin (n + 1) → Fin M.numComponents}
    (hf : IsLabelledClosure (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) M f)
    (hlow : f (toPerm (ofWord u) (left e)) = j) (hup : f (toPerm (ofWord u) (right e)) = i)
    {s : Fin (n + 1) → ℕ} (hs : ∀ p, s p = if f p = j then 2 else 1)
    {N d : ℕ} (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    {g : Fin (N + 1) → Fin L.numComponents}
    (hg : IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) L g)
    {χ : Fin M.numComponents ≃ Fin L.numComponents}
    (hlab : ∀ (P : Fin (N + 1)) (p : Fin (n + 1)) (a : ℕ), a < s p →
      (P : ℕ) = blockStart s p + a → g P = χ (if f p = j ∧ a + d = 1 then i else f p))
    {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ l, IsFraming (L.curve l) (φ l)}
    (hfr : ∀ l, (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ l) =
      L.framingNumber (χ l) + if l = i then 1 else 0)
    (W : Fin M.numComponents → SimpleClass C → k)
    (hW : ∀ a, W i a ≠ 0 → Absorbs (fun t : SimpleClass C => t.rep) (W j) a.rep)
    {dM : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] []}
    (hM : dM.IsNumberedDiagram)
    {dL : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hL : IsNumberedDiagram (F := ⟨L.toLink, φ, hφ⟩) dL) :
    weightedSum W dM = weightedSum (W ∘ χ.symm) dL := by
  classical
  -- the labels of the cable, read on the braid
  let c : Fin (N + 1) → Fin M.numComponents := fun P => χ.symm (g P)
  have hcP : ∀ (P : Fin (N + 1)) p l, l < s p → (P : ℕ) = blockStart s p + l →
      c P = if f p = j ∧ l + d = 1 then i else f p := fun P p l hl h => by
    simp only [c, hlab P p l hl h, Equiv.symm_apply_apply]
  obtain ⟨hW', key⟩ := sum_weight_mul_eval_slide (isCompleteSimpleFamily_rep (C := C) k)
    (θ := fun t => twistScalar k t.rep) (fun t => twist_eq_smul t.rep) f u w e hij (W j)
    (fun ψ => ∏ l ∈ Finset.univ.erase j, W l (ψ l))
    (fun ψ t => Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
    (fun ψ hψ => hW _ (Finset.prod_ne_zero_iff.1 hψ i
      (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)))
    hf.topColours_rev
    (fun p q hp hq => (hf.apply_eq_iff p q).1 (hp.trans hq.symm)) hlow hup s hs hN hd c hcP
  have hmul : ∀ ψ : Fin M.numComponents → SimpleClass C,
      W j (ψ j) * ∏ l ∈ Finset.univ.erase j, W l (ψ l) = ∏ l, W l (ψ l) :=
    fun ψ => Finset.mul_prod_erase _ (fun l => W l (ψ l)) (Finset.mem_univ j)
  simp only [hmul] at key
  rw [weightedSum_eq_sum_closedWord hf (φ := M.framing) (hφ := M.isFraming) hM hf.topColours_rev,
    weightedSum_eq_sum_closedWord hg hL hg.topColours_rev]
  simp only [sub_self, zpow_zero, Finset.prod_const_one, mul_one]
  rw [key, ← (χ.arrowCongr (Equiv.refl (SimpleClass C))).sum_comp]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hE : ∀ l, ((χ.arrowCongr (Equiv.refl (SimpleClass C))) ψ) (χ l) = ψ l := fun l => by
    simp
  have hE' : ∀ l, ((χ.arrowCongr (Equiv.refl (SimpleClass C))) ψ) l = ψ (χ.symm l) := fun l => rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rw [← χ.prod_comp]
    exact Finset.prod_congr rfl fun l _ => by simp
  · rw [← χ.prod_comp, Finset.prod_eq_single i
      (fun l _ hl => by rw [hfr, if_neg hl, add_zero, sub_self, zpow_zero])
      (fun h => absurd (Finset.mem_univ _) h), hfr, if_pos rfl, add_sub_cancel_left, zpow_one, hE]
  · refine congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => endScalar k z) ?_
    have hσ' : (⇑χ.symm) ∘ (g ∘ Fin.rev) = c ∘ Fin.rev := rfl
    have hcol := BraidWord.colourStrands_closeUp_cutClosure
      (Coupon := NoCoupon (Fin M.numComponents)) (g := ⇑χ.symm) (g ∘ Fin.rev) _ hg.topColours_rev
        hW'
    have hev := SlicedTangle.eval_colourStrands (⇑χ.symm) (fun l => (ψ l).rep)
      (closeUp (cutClosure (Coupon := NoCoupon (Fin L.numComponents)) (g ∘ Fin.rev) _
        hg.topColours_rev))
    rw [hcol] at hev
    exact hev

/-- **A band slide keeps the weighted sum** when the weights of the component slid over absorb the
colours of the one that slides and all weights are the same on dual classes. -/
theorem weightedSum_eq_of_isBandedAlong {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents} {ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : A.IsBandedAlong B e i j ε ψ) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (W : Fin A.numComponents → SimpleClass C → k)
    (hdual : ∀ l s, W l (t s) = W l s)
    (hW : ∀ a, W i a ≠ 0 → Absorbs (fun t : SimpleClass C => t.rep) (W j) a.rep)
    {dA : SlicedTangle (Fin A.numComponents) (NoCoupon (Fin A.numComponents)) [] []}
    (hA : dA.IsNumberedDiagram)
    {dB : SlicedTangle (Fin B.numComponents) (NoCoupon (Fin B.numComponents)) [] []}
    (hB : dB.IsNumberedDiagram) :
    weightedSum W dA = weightedSum (W ∘ e.symm) dB := by
  obtain ⟨n, u, w, e₀, M, f, s, N, d, L, g, φ, hφ, r, e₁, r', e₂, χ, hAM, hBL, hχ, -, -, hcl, hfj,
    hfi, hs, hN, hd, hC, hlab, hfr⟩ := h.exists_word
  obtain ⟨dM, hM⟩ := M.exists_isNumberedDiagram
  obtain ⟨dL, hL⟩ := (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).exists_isNumberedDiagram
  have hij : e₁ i ≠ e₁ j := e₁.injective.ne h.1
  have hsrc : weightedSum W dA = weightedSum (W ∘ e₁.symm) dM := by
    rw [← weightedSum_redirect t ht W r (fun l _ => hdual l) dA,
      ← weightedSum_eq_of_isIsotopicVia hAM (W ∘ e₁.symm) (hA.redirect r) hM]
    exact congrArg (fun W' => weightedSum W' _)
      (funext fun l => congrArg W (e₁.symm_apply_apply l).symm)
  have htgt : weightedSum (W ∘ e.symm) dB = weightedSum ((W ∘ e₁.symm) ∘ χ.symm) dL := by
    rw [← weightedSum_redirect t ht (W ∘ e.symm) r' (fun l _ => hdual _) dB,
      ← weightedSum_eq_of_isIsotopicVia hBL ((W ∘ e₁.symm) ∘ χ.symm) (hB.redirect r') hL]
    refine congrArg (fun W' => weightedSum W' _) (funext fun l => ?_)
    obtain ⟨l, rfl⟩ := e.surjective l
    show W (e.symm (e l)) = W (e₁.symm (χ.symm (e₂ (e l))))
    rw [hχ, χ.symm_apply_apply, e₁.symm_apply_apply, e.symm_apply_apply]
  rw [hsrc, htgt]
  exact weightedSum_eq_of_slide hij hcl hfj hfi hs hN hd hC hlab hfr (W ∘ e₁.symm)
    (by simpa using hW) hM hL

end HandleCalculus

end
