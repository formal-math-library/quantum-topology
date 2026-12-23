/-
A coupon turned round is carried onto the drawing of the turned coupon.
-/
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Arc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Coupon

/-!
# A coupon turned round

The turned coupon with the plain arc is carried onto the turned coupon with a drawn upper turn
by a diffeomorphism supported in the block of the turn, and a coupon turned round is carried
onto it.

## Main results

* `BordismPresentation.ModularFunctor.exists_turned`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The block of the upper turn undone. -/
private def unblock (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  placing 0 2 (-4) 8 z

/-- The block of the upper turn as a diffeomorphism of space. -/
private def blockDiffeo : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun := turnBlock
  invFun := unblock
  left_inv z := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [unblock, placing, turnBlock] <;> ring
  right_inv z := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [unblock, placing, turnBlock] <;> ring
  contMDiff_toFun := (show ContDiff ℝ ∞ turnBlock by unfold turnBlock; fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ unblock by unfold unblock placing; fun_prop).contMDiff

/-- An affine placing with positive factors keeps the orientation. -/
private theorem det3_placing_pos (a e : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (z : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (placing a b e k) z (1, 0, 0)) (fderiv ℝ (placing a b e k) z (0, 1, 0))
      (fderiv ℝ (placing a b e k) z (0, 0, 1)) := by
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have h : HasFDerivAt (placing a b e k) _ z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      (((h2.const_mul b).const_add a).prodMk ((h3.const_mul k).const_add e))
  rw [h.fderiv]
  simp [det3, hb, hk]

variable {C : Type u} [Category.{v} C]

/-- The image of the block of the upper turn misses the rest of the turned coupon. -/
private theorem turnedRest_off [MonoidalCategory C] [RightRigidCategory C] {q p : C}
    (g : p ⟶ qᘁ) :
    (∀ z ∈ (turnedRest g).1, z.1.2.2 ≤ 1 / 2 ∨ 1 / 2 ≤ z.1.2.1) ∧
      ∀ w ∈ (turnedRest g).2, ∀ x, (w.1 x).2.2 ≤ 1 / 2 := by
  refine ⟨fun z hz => ?_, fun w hw x => ?_⟩
  · rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨v, hv, a, ha, b, hb, e, rfl⟩ := hz
      rw [turnCurve_first hv.2]
      exact Or.inl hv.2
    · obtain ⟨v, hv, a, ha, b, hb, e, rfl⟩ := hz
      rw [turnCurve_middle ⟨hv.1, hv.2.trans (by norm_num)⟩]
      exact Or.inl (by show 9 / 8 - v ≤ 1 / 2; linarith [hv.1])
    · obtain ⟨v, hv, a, ha, b, hb, e, rfl⟩ := hz
      rcases le_total v (7 / 8) with h | h
      · rw [turnCurve_middle ⟨by linarith [hv.1], h⟩]
        exact Or.inl (by show 9 / 8 - v ≤ 1 / 2; linarith [hv.1])
      rcases le_total v 1 with h' | h'
      · have := arcHeight_nonneg (s := 8 * v - 7) ⟨by linarith, by linarith⟩
        rw [turnCurve_lower ⟨h, h'⟩]
        exact Or.inl (by show 1 / 4 - arcHeight (8 * v - 7) / 8 ≤ 1 / 2; linarith)
      · rw [turnCurve_last h']
        refine Or.inr ?_
        show 1 / 2 ≤ 7 / 8 - turnStep (8 * v - 11) / 8 - turnStep (8 * v - 9) / 4
        linarith [smoothStep_le_one (1 / 3) (2 / 3) (8 * v - 11),
          smoothStep_le_one (1 / 3) (2 / 3) (8 * v - 9), show turnStep (8 * v - 11) =
            smoothStep (1 / 3) (2 / 3) (8 * v - 11) from rfl, show turnStep (8 * v - 9) =
            smoothStep (1 / 3) (2 / 3) (8 * v - 9) from rfl]
    · exact hz.elim
  · rcases hw with ((hw | hw) | hw) | hw
    · exact hw.elim
    · exact hw.elim
    · exact hw.elim
    · obtain rfl := hw
      obtain ⟨⟨u, t⟩, -, ht⟩ := x
      show 7 / 24 + t / 24 ≤ 1 / 2
      linarith [ht.2]

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A coupon turned round is carried onto a drawing** of the turned coupon whose upper turn
has the value of the twist, the braiding and the evaluation. -/
theorem exists_turned (hθ : TensorCat.IsRibbon θ) {q p : C} (g : p ⟶ qᘁ) :
    ∃ (R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit)
      (Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), R.IsTangle ∧
        (RibbonDiagramB.eval θ R : q ⊗ (qᘁ : C) ⟶ 𝟙_ C) =
          (θ.hom.app q ▷ (qᘁ : C)) ≫ (β_ q (qᘁ : C)).hom ≫ ε_ q (qᘁ : C) ∧
        IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Φ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
          (fderiv ℝ Φ x (0, 0, 1))) ∧
        (turnedExpr g R).figure =
          ((RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map turnRound).map
            Φ := by
  obtain ⟨D, Θ, K₁, hD, hK₁, hK₁o, hfix₁, hdet₁, hfig₁, hval⟩ := exists_drawn_revCap hθ q
  obtain ⟨Φ, K, hK, hKo, hfix, hdet, hfig⟩ := exists_turned_plain g
  let Ψ := (blockDiffeo.symm.trans Θ).trans blockDiffeo
  have dB : Differentiable ℝ turnBlock := by unfold turnBlock; fun_prop
  have dU : Differentiable ℝ unblock := by unfold unblock placing; fun_prop
  have dΘ : Differentiable ℝ Θ := Θ.contMDiff.contDiff.differentiable (by simp)
  have dΦ : Differentiable ℝ Φ := Φ.contMDiff.contDiff.differentiable (by simp)
  have dΨ : Differentiable ℝ Ψ := Ψ.contMDiff.contDiff.differentiable (by simp)
  have hK' : IsCompact (turnBlock '' K₁) := hK₁.image dB.continuous
  have hin : ∀ z ∈ turnBlock '' K₁, z ∈ openCube ∧ z.2.1 < 1 / 2 ∧ 1 / 2 < z.2.2 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hx, hy⟩, ht⟩ := hK₁o hz
    simp only [openCube, openSquare, turnBlock, mem_Ioo, mem_prod, mem_ofPred_eq] at hx hy ht ⊢
    exact ⟨⟨⟨hx, by linarith [hy.1], by linarith [hy.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩,
      by linarith [hy.2], by linarith [ht.1]⟩
  have hfix' : ∀ x ∉ turnBlock '' K₁, Ψ x = x := fun x hx => by
    show turnBlock (Θ (unblock x)) = x
    rw [hfix₁ (unblock x) fun h => hx ⟨_, h, blockDiffeo.apply_symm_apply x⟩]
    exact blockDiffeo.apply_symm_apply x
  have hdet' : ∀ x, 0 < det3 (fderiv ℝ Ψ x (1, 0, 0)) (fderiv ℝ Ψ x (0, 1, 0))
      (fderiv ℝ Ψ x (0, 0, 1)) := fun x =>
    Pushdown.det3_fderiv_comp_pos dB (dΘ.comp dU) x
      (Pushdown.det3_fderiv_comp_pos dΘ dU x
        (det3_placing_pos _ _ (by norm_num) (by norm_num) x) (hdet₁ _))
      (turnBlock_eq_placing ▸ det3_placing_pos _ _ (by norm_num) (by norm_num) _)
  have hrest : (turnedRest g).map Ψ = turnedRest g := by
    obtain ⟨o1, o2⟩ := turnedRest_off g
    refine Figure.map_eq_self (fun z hz => ?_) fun w hw x => hfix' _ fun h => ?_
    · have hn : z.1 ∉ turnBlock '' K₁ := fun h => by
        obtain ⟨-, h1, h2⟩ := hin _ h
        rcases o1 z hz with h' | h' <;> linarith
      have e : (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 z.1] _root_.id :=
        eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds hn) hfix'
      exact ⟨hfix' _ hn, by rw [e.fderiv_eq, fderiv_id]⟩
    · obtain ⟨-, -, h2⟩ := hin _ h
      linarith [o2 w hw x]
  refine ⟨D, Φ.trans Ψ, K ∪ turnBlock '' K₁, hD, hval, hK.union hK',
    union_subset hKo fun z hz => (hin z hz).1, fun x hx => ?_, fun x =>
      Pushdown.det3_fderiv_comp_pos dΨ dΦ x (hdet x) (hdet' _), ?_⟩
  · show Ψ (Φ x) = x
    rw [hfix x fun h => hx (Or.inl h), hfix' x fun h => hx (Or.inr h)]
  show _ = Figure.map (Ψ ∘ Φ) _
  rw [← Figure.map_map dΦ dΨ, hfig, turnedFigure_eq, Figure.map_sup, hrest,
    ← map_turnBlock_arc, Figure.map_map dB dΨ,
    show Ψ ∘ turnBlock = turnBlock ∘ Θ from funext fun z =>
      congrArg (fun y => turnBlock (Θ y)) (blockDiffeo.symm_apply_apply z),
    ← Figure.map_map dΘ dB, ← hfig₁, figure_turnedExpr]

end BordismPresentation.ModularFunctor

end
