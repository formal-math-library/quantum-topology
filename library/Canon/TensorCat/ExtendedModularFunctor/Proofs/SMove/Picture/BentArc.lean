/-
An arc with one extremum and a coupon beside it, given on its domains in a slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ArcSlab
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentCoupon
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CupSlab

/-!
# Bent arcs in a slab

The ribbons and the square of a slab with a cup, or a cap, and a coupon beside the extremum are
given over parameter intervals.  The signs that make a diagram a bent coupon are the same on
these data and on the diagram of the unit slab built from them.

## Main definitions

* `BordismPresentation.ModularFunctor.IsBentArc`: the signs on the given curves and square.

## Main results

* `BordismPresentation.ModularFunctor.IsBentArc.isBentCoupon`: the arc diagram is a bent coupon.
* `BordismPresentation.ModularFunctor.IsBentArc.end_lt`: the order of its two ends on the face.
* `BordismPresentation.ModularFunctor.map_figure_arcDiagram`: its figure on the given domains.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter TensorCat
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The signs of an arc with a coupon beside its extremum: ribbon `0` is on the base `!top`, turns
once in height at `m`, with the coupon on the right of the turn; ribbon `1` is on the base `top`
and rises; neither comes back over the end at the coupon; the square leans so that flattening
keeps it injective.  Compare `IsBentCoupon`. -/
structure IsBentArc (top : Bool) (a b : Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ)
    (Q : ℝ × ℝ → ℝ × ℝ × ℝ) (m : ℝ) : Prop where
  square_centred : ∀ q ∈ unitSquare, (Q q).1 = 1 / 2
  attached₀ : γ 0 (arcParam (a 0) (b 0) (!top)) = Q (1 / 2, level (!top))
  attached₁ : γ 1 (arcParam (a 1) (b 1) (!top)) = Q (1 / 2, level top)
  turn_mem : m ∈ Ioo (a 0) (b 0)
  turns : ∀ t ∈ Icc (a 0) (b 0), t ≠ m → 0 < outward top * (t - m) * (deriv (γ 0) t).2.2
  across_turn : outward top * (deriv (γ 0) m).2.1 < 0
  beside : ∀ t ∈ Icc (a 0) (b 0), t ≠ m →
    0 < outward top * (t - m) * ((γ 0 m).2.1 - (γ 0 t).2.1)
  before₀ : ∀ t ∈ Icc (a 0) (b 0), outward top * (t - m) ≤ 0 →
    (γ 0 t).2.1 ≤ (γ 0 (arcParam (a 0) (b 0) (!top))).2.1
  rises₁ : ∀ t ∈ Icc (a 1) (b 1), 0 < (deriv (γ 1) t).2.2
  after₁ : ∀ t ∈ Icc (a 1) (b 1), (γ 1 (arcParam (a 1) (b 1) (!top))).2.1 ≤ (γ 1 t).2.1
  square : ∀ q ∈ unitSquare, 0 < (fderiv ℝ Q q (1, 0)).2.1 ∧
    0 ≤ outward top * (fderiv ℝ Q q (0, 1)).2.1 ∧ outward top * (fderiv ℝ Q q (1, 0)).2.2 ≤ 0

variable {C : Type u} [Category.{v} C] {top : Bool} {lo : Fin 2} {l₀ l₁ m : ℝ}
  {a b : Fin 2 → ℝ} {γ μ σ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ} {Q κ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The last two coordinates of a velocity of a ribbon moved to the unit slab. -/
theorem IsSlabArc.coords_deriv (h : IsSlabArc top lo l₀ l₁ a b γ μ Q)
    (hσ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i =ᶠ[𝓝 s] fun s =>
      heightMap (fun T => (T - l₀) / (l₁ - l₀)) (γ i (a i + (b i - a i) * s)))
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (σ i) s).2.1 = (b i - a i) * (deriv (γ i) (a i + (b i - a i) * s)).2.1 ∧
      (deriv (σ i) s).2.2 =
        (b i - a i) / (l₁ - l₀) * (deriv (γ i) (a i + (b i - a i) * s)).2.2 := by
  have ht : a i + (b i - a i) * s ∈ Icc (a i) (b i) :=
    ⟨by nlinarith [h.interval i, hs.1], by nlinarith [h.interval i, hs.2]⟩
  obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
  have hd : DifferentiableAt ℝ (fun T : ℝ => (T - l₀) / (l₁ - l₀))
      (γ i (a i + (b i - a i) * s)).2.2 := by fun_prop
  have hH : ContDiff ℝ ∞ (heightMap fun T => (T - l₀) / (l₁ - l₀)) :=
    contDiff_heightMap ((contDiff_id.sub contDiff_const).div_const _)
  have hc := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (((hg.contDiffAt (hU.mem_nhds (hUs ht))).differentiableAt (by simp)).hasDerivAt.scomp s
      (((hasDerivAt_id' s).const_mul (b i - a i)).const_add (a i)))
  rw [(hc.congr_of_eventuallyEq (hσ i s hs)).deriv]
  erw [fderiv_heightMap hd]
  simp only [map_smul, mul_one, heightLin_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
    deriv_div_const, deriv_sub_const, deriv_id'']
  exact ⟨trivial, by ring⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The diagram of a bent arc is a bent coupon.** -/
theorem IsBentArc.isBentCoupon (hb : IsBentArc top a b γ Q m)
    (h : IsSlabArc top lo l₀ l₁ a b γ μ Q) (hlo : lo = if top then 0 else 1) {y : Fin 2 → ℝ}
    (hd : IsArcData top lo y σ ν κ)
    (hσ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i =ᶠ[𝓝 s] fun s =>
      heightMap (fun T => (T - l₀) / (l₁ - l₀)) (γ i (a i + (b i - a i) * s)))
    (hν : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (ν i s).1 = 1)
    (hκ : ∀ q ∈ unitSquare, κ =ᶠ[𝓝 q] heightMap (fun T => (T - l₀) / (l₁ - l₀)) ∘ Q)
    (col : Fin 2 → C)
    (g : (arcGraph top lo).baseColour col 0 false ⟶ (arcGraph top lo).baseColour col 0 true) :
    IsBentCoupon (arcDiagram hd col g) top (0 : Fin 1) (0 : Fin 2) (1 : Fin 2)
      ((m - a 0) / (b 0 - a 0)) := by
  have hw : 0 < (l₁ - l₀)⁻¹ := inv_pos.2 (sub_pos.2 h.height)
  have hba : ∀ i, 0 < b i - a i := fun i => sub_pos.2 (h.interval i)
  have hφ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, a i + (b i - a i) * s ∈ Icc (a i) (b i) :=
    fun i s hs => ⟨by nlinarith [hba i, hs.1], by nlinarith [hba i, hs.2]⟩
  have hφl : ∀ i t, a i + (b i - a i) * level t = arcParam (a i) (b i) t := fun i t => by
    cases t <;> simp [level, arcParam]
  have hφm : a 0 + (b 0 - a 0) * ((m - a 0) / (b 0 - a 0)) = m := by
    field_simp [(hba 0).ne']
    ring
  have hμ' : (m - a 0) / (b 0 - a 0) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hb.turn_mem.1) (hba 0),
      (div_lt_one (hba 0)).2 (by linarith [hb.turn_mem.2])⟩
  have hsub : ∀ s, a 0 + (b 0 - a 0) * s - m = (b 0 - a 0) * (s - (m - a 0) / (b 0 - a 0)) :=
    fun s => by
      field_simp [(hba 0).ne']
      ring
  have hv : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i s =
      heightMap (fun T => (T - l₀) / (l₁ - l₀)) (γ i (a i + (b i - a i) * s)) := fun i s hs =>
    (hσ i s hs).eq_of_nhds
  have hy : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (σ i s).2.1 = (γ i (a i + (b i - a i) * s)).2.1 :=
    fun i s hs => by rw [hv i s hs]; rfl
  have hl : ∀ i t, (σ i (level t)).2.1 = (γ i (arcParam (a i) (b i) t)).2.1 := fun i t => by
    rw [hy i _ (level_mem_Icc t), hφl]
  have hq : ∀ t, ((1 / 2 : ℝ), level t) ∈ unitSquare := fun t =>
    middle_mem_unitSquare (level_mem_Icc t)
  have hQd : ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ κ q v).2.1 = (fderiv ℝ Q q v).2.1 ∧
      (fderiv ℝ κ q v).2.2 = (l₁ - l₀)⁻¹ * (fderiv ℝ Q q v).2.2 := fun q hq v => by
    obtain ⟨V, hV, hVs, hQ⟩ := h.smooth_square
    have hH : ContDiff ℝ ∞ (heightMap fun T => (T - l₀) / (l₁ - l₀)) :=
      contDiff_heightMap ((contDiff_id.sub contDiff_const).div_const _)
    rw [(hκ q hq).fderiv_eq, fderiv_comp q (hH.differentiable (by simp) _)
      ((hQ.contDiffAt (hV.mem_nhds (hVs hq))).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
    erw [fderiv_heightMap (show DifferentiableAt ℝ (fun T : ℝ => (T - l₀) / (l₁ - l₀))
      (Q q).2.2 by fun_prop)]
    simp [heightLin_apply, div_eq_inv_mul]
  refine ⟨fun c => Subsingleton.elim (α := Fin 1) c 0, ?_, fun _ => rfl, ?_, ?_, ?_, ?_,
    hd.strand_centred, ?_, fun r s hs => (hν r s hs).symm ▸ one_pos, hμ', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact fun r => Fin.exists_fin_two.1 ⟨r, rfl⟩
  · subst hlo
    cases top <;> rfl
  · subst hlo
    cases top <;> rfl
  · show σ 0 _ = κ _
    rw [hv 0 _ (level_mem_Icc _), hφl, hb.attached₀, (hκ _ (hq _)).eq_of_nhds]
    rfl
  · show σ 1 _ = κ _
    rw [hv 1 _ (level_mem_Icc _), hφl, hb.attached₁, (hκ _ (hq _)).eq_of_nhds]
    rfl
  · intro q hq
    show (κ q).1 = _
    rw [(hκ q hq).eq_of_nhds]
    exact hb.square_centred q hq
  · intro s hs hne
    show 0 < outward top * _ * (deriv (σ 0) s).2.2
    have hne' : a 0 + (b 0 - a 0) * s ≠ m := fun e => hne (by
      rw [← e]
      field_simp [(hba 0).ne']
      ring)
    have := mul_pos hw (hb.turns _ (hφ 0 s hs) hne')
    rw [hsub] at this
    rw [(h.coords_deriv hσ 0 hs).2]
    exact lt_of_lt_of_eq this (by ring)
  · show outward top * (deriv (σ 0) _).2.1 < 0
    rw [(h.coords_deriv hσ 0 (Ioo_subset_Icc_self hμ')).1, hφm, mul_left_comm]
    exact mul_neg_of_pos_of_neg (hba 0) hb.across_turn
  · intro s hs hne
    show 0 < outward top * _ * ((σ 0 _).2.1 - (σ 0 s).2.1)
    have hne' : a 0 + (b 0 - a 0) * s ≠ m := fun e => hne (by
      rw [← e]
      field_simp [(hba 0).ne']
      ring)
    have := hb.beside _ (hφ 0 s hs) hne'
    rw [hsub] at this
    rw [hy 0 s hs, hy 0 _ (Ioo_subset_Icc_self hμ'), hφm]
    exact (pos_iff_pos_of_mul_pos
      (show 0 < (b 0 - a 0) * (outward top * (s - (m - a 0) / (b 0 - a 0)) *
        ((γ 0 m).2.1 - (γ 0 (a 0 + (b 0 - a 0) * s)).2.1)) by linarith)).1 (hba 0)
  · intro s hs hside
    show (σ 0 s).2.1 ≤ (σ 0 _).2.1
    rw [hy 0 s hs, hl]
    refine hb.before₀ _ (hφ 0 s hs) ?_
    rw [hsub, mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hba 0).le hside
  · intro s hs
    show 0 < (deriv (σ 1) s).2.2
    rw [(h.coords_deriv hσ 1 hs).2]
    exact mul_pos (div_pos (hba 1) (sub_pos.2 h.height)) (hb.rises₁ _ (hφ 1 s hs))
  · intro s hs
    show (σ 1 _).2.1 ≤ (σ 1 s).2.1
    rw [hy 1 s hs, hl]
    exact hb.after₁ _ (hφ 1 s hs)
  · intro q hq
    show 0 < (fderiv ℝ κ q (1, 0)).2.1 ∧ 0 ≤ outward top * (fderiv ℝ κ q (0, 1)).2.1 ∧
      outward top * (fderiv ℝ κ q (1, 0)).2.2 ≤ 0
    rw [(hQd q hq _).1, (hQd q hq _).1, (hQd q hq _).2, mul_left_comm]
    exact ⟨(hb.square q hq).1, (hb.square q hq).2.1,
      mul_nonpos_of_nonneg_of_nonpos hw.le (hb.square q hq).2.2⟩

/-- A bent arc ends on the face to the left of the coupon with ribbon `0`, to the right with
ribbon `1`. -/
theorem IsBentArc.end_lt (hb : IsBentArc top a b γ Q m)
    (h : IsSlabArc top lo l₀ l₁ a b γ μ Q) (hlo : lo = if top then 0 else 1) {y : Fin 2 → ℝ}
    (hd : IsArcData top lo y σ ν κ)
    (hσ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i =ᶠ[𝓝 s] fun s =>
      heightMap (fun T => (T - l₀) / (l₁ - l₀)) (γ i (a i + (b i - a i) * s)))
    (hν : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (ν i s).1 = 1)
    (hκ : ∀ q ∈ unitSquare, κ =ᶠ[𝓝 q] heightMap (fun T => (T - l₀) / (l₁ - l₀)) ∘ Q)
    (col : Fin 2 → C)
    (g : (arcGraph top lo).baseColour col 0 false ⟶ (arcGraph top lo).baseColour col 0 true) :
    y 0 < y 1 := by
  have hB := hb.isBentCoupon h hlo hd hσ hν hκ col g
  have hy : ∀ i, (σ i (level top)).2.1 = y i := fun i => by rw [(hd.vertical i).1]
  have h0 : (σ 0 (level top)).2.1 < (σ 0 ((m - a 0) / (b 0 - a 0))).2.1 := by
    have : 0 < outward top * (level top - (m - a 0) / (b 0 - a 0)) *
        ((σ 0 ((m - a 0) / (b 0 - a 0))).2.1 - (σ 0 (level top)).2.1) :=
      hB.beside _ (level_mem_Icc top) (hB.turn_ne _)
    obtain ⟨h0, h1⟩ := hB.turn_mem
    cases top <;> simp only [outward, level, if_true, if_false, Bool.false_eq_true] at this ⊢ <;>
      nlinarith
  have h1 := hB.after₁ _ (level_mem_Icc top)
  rw [hB.attached₁] at h1
  have h2 := hB.turn_lt_column (level_mem_Icc top)
  rw [← hy, ← hy]
  exact h0.trans (h2.trans_le h1)

/-- The image of the figure of an arc diagram from its description on the domains. -/
theorem map_figure_arcDiagram {y : Fin 2 → ℝ} (hd : IsArcData top lo y σ ν κ) (col : Fin 2 → C)
    (g : (arcGraph top lo).baseColour col 0 false ⟶ (arcGraph top lo).baseColour col 0 true)
    (hc : ∀ i, (curveFigure (σ i) (ν i) 1 (col i)).map (heightMap fun T => l₀ + (l₁ - l₀) * T) =
      curveFigureOn (Icc (a i) (b i)) (γ i) (μ i) 1 (col i))
    (hq : ∀ q ∈ unitSquare, heightMap (fun T => l₀ + (l₁ - l₀) * T) (κ q) = Q q) :
    (arcDiagram hd col g).figure.map (heightMap fun T => l₀ + (l₁ - l₀) * T) =
      curveFigureOn (Icc (a 0) (b 0)) (γ 0) (μ 0) 1 (col 0) ⊔
        curveFigureOn (Icc (a 1) (b 1)) (γ 1) (μ 1) 1 (col 1) ⊔
          (∅, {(unitSquare.domRestrict Q, Arrow.mk g)}) := by
  rw [figure_arcDiagram hd col g, ← hc 0, ← hc 1]
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, image_iUnion, Prod.fst_sup, sup_eq_union, union_empty]
    exact Set.ext fun z => by simp [Fin.exists_fin_two]
  · simp only [Figure.map, image_singleton, Prod.snd_sup, curveFigureOn_snd, curveFigure,
      image_empty, sup_eq_union, empty_union]
    congr 2
    exact funext fun q => hq q.1 q.2

end BordismPresentation.ModularFunctor

end
