import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldHeight
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.DegenerateValues
import Canon.TangleGeneral.Values.Proofs.Forced.Members

/-!
# Degenerate values of folded functions

Where the turns of the curve may be moved out of the span of the last intervals, these may become
the whole span, and the value of the folded function is degenerate in the last direction up to
paths.  Where the curve misses the span over all of the second direction, its intervals may become
whole, and the value is degenerate in that direction.

## Main definitions

* `TangleGeneral.Values.SolidGrid.wholeAlong G s`: the intervals of a direction made whole.

## Main results

* `TangleGeneral.Values.IsFoldModel.wholeAlong`: growing intervals keep the models.
* `TangleGeneral.Values.isDegenerateBox_fold`, `isIdleEdge_fold`: **degenerate values.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge
open CobordismGeneral.Values (consIndex)
open CobordismLow.Local (pairIndex)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}

/-- **The intervals of a direction made whole**: each is the span. -/
def SolidGrid.wholeAlong (G : SolidGrid E K) (s : Fin 3) : SolidGrid E K where
  lo r y := if r = s then G.lo r 0 else G.lo r y
  hi r y := if r = s then G.hi r (Fin.last _) else G.hi r y
  contDiff_lo r y := by split_ifs <;> exact G.contDiff_lo r _
  contDiff_hi r y := by split_ifs <;> exact G.contDiff_hi r _
  lo_lt_hi r y p := by
    split_ifs
    · exact (G.lo_lt_hi r 0 p).trans_le (G.monotone_hi r p (Fin.le_last _))
    · exact G.lo_lt_hi r y p
  monotone_lo r p y y' h := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact G.monotone_lo r p h
  monotone_hi r p y y' h := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact G.monotone_hi r p h

/-- Intervals growing to the whole span of a direction. -/
abbrev SolidGrid.growAlong (G : SolidGrid ℝ K) (s : Fin 3) : SolidGrid ℝ K :=
  G.mix (G.wholeAlong s) Real.smoothTransition Real.smoothTransition.contDiff
    fun x ↦ ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

variable {G : SolidGrid ℝ K}

/-- Growing intervals keep the spans, stay within them and are fixed in the other directions. -/
theorem growAlong_bounds (G : SolidGrid ℝ K) (s r : Fin 3) (y : Fin ((K r).len + 1)) (p : ℝ) :
    ((G.growAlong s).lo r 0 p = G.lo r 0 p ∧
      (G.growAlong s).hi r (Fin.last _) p = G.hi r (Fin.last _) p) ∧
    ((G.growAlong s).interval r y p ⊆ Icc (G.lo r 0 p) (G.hi r (Fin.last _) p)) ∧
    (r ≠ s → (G.growAlong s).interval r y p = G.interval r y p) := by
  have h₁ := G.monotone_lo r p (Fin.zero_le y)
  have h₂ := G.monotone_hi r p (Fin.le_last y)
  have h₀ := Real.smoothTransition.nonneg p
  have h₁' := Real.smoothTransition.le_one p
  dsimp only at h₁ h₂
  refine ⟨?_, fun x hx ↦ ?_, fun hr ↦ ?_⟩
  · simp only [SolidGrid.growAlong, SolidGrid.mix, SolidGrid.wholeAlong]
    constructor <;> split_ifs <;> ring
  · simp only [SolidGrid.growAlong, SolidGrid.mix, SolidGrid.wholeAlong, mem_Icc] at hx ⊢
    split_ifs at hx <;> constructor <;> nlinarith [hx.1, hx.2]
  · simp only [SolidGrid.interval, SolidGrid.growAlong, SolidGrid.mix, SolidGrid.wholeAlong,
      if_neg hr]
    ring_nf

/-- **Growing intervals keep the models**, at a parameter where the turns miss the span of the
last direction, for that one, or the curve misses it over all of the second, for that one. -/
theorem IsFoldModel.wholeAlong {a : ℝ → ℝ} {m : ℝ × ℝ → ℝ} (h : IsFoldModel G a m)
    (hG : ∀ r y x x', G.lo r y x = G.lo r y x' ∧ G.hi r y x = G.hi r y x') {s : Fin 3}
    (hs : s ≠ 0) (p : ℝ) (hrows : s = 1 → ∀ x ∈ G.span 1 p, m (x, p) ∉ G.span 2 p)
    (hturns : s = 2 → ∀ x ∈ G.span 1 p, deriv (fun X ↦ m (X, p)) x = 0 →
      m (x, p) ∉ Icc (G.lo 2 0 p) (G.hi 2 (Fin.last _) p)) :
    IsFoldModel (G.growAlong s) (fun _ ↦ a p) fun x ↦ m (x.1, p) := by
  have hspan : ∀ r x, (G.growAlong s).span r x = G.span r p := fun r x ↦ by
    obtain ⟨e₁, e₂⟩ := (growAlong_bounds G s r 0 x).1
    rw [SolidGrid.span, e₁, e₂, (hG r 0 x p).1, (hG r _ x p).2]
  have hbox : ∀ x, ∀ z ∈ (G.growAlong s).box x, z ∈ G.box p := fun x z hz r ↦ hspan _ x ▸ hz r
  have hinterval : ∀ r y x, r ≠ s → (G.growAlong s).interval r y x = G.interval r y p :=
    fun r y x hr ↦ by
      rw [(growAlong_bounds G s r y x).2.2 hr, SolidGrid.interval, (hG r y x p).1, (hG r y x p).2]
  have hsub : ∀ r y x, (G.growAlong s).interval r y x ⊆
      Icc (G.lo r 0 p) (G.hi r (Fin.last _) p) := fun r y x ↦ by
    rw [← (hG r 0 x p).1, ← (hG r _ x p).2]
    exact (growAlong_bounds G s r y x).2.1
  refine ⟨contDiff_const, h.smooth_curve.comp (contDiff_fst.prodMk contDiff_const), fun x ↦ ?_,
    fun x z hz ↦ h.bound p z (hbox x z hz), fun y x z hz hy ↦ ?_, fun y x X hX hy ↦ ?_,
    fun y x X hX hd ↦ ?_, fun x X hX hd hm ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := (growAlong_bounds G s 2 0 x).1
    rw [e₁, e₂, (hG 2 0 x p).1, (hG 2 _ x p).2]
    exact h.window p
  · rw [hspan]
    exact h.outside y p z (hbox x z hz) (hinterval 0 y x hs.symm ▸ hy)
  · rw [hspan] at hX ⊢
    by_cases hs1 : s = 1
    · exact hrows hs1 X hX
    · exact h.rows y p X hX (hinterval 1 y x (Ne.symm hs1) ▸ hy)
  · rw [hspan] at hX
    by_cases hs2 : s = 2
    · exact fun hy ↦ hturns hs2 X hX hd (hsub 2 y x hy)
    · rw [hinterval 2 y x (Ne.symm hs2)]
      exact h.turns y p X hX hd
  · rw [hspan] at hX hm
    exact h.exchange p X hX hd hm

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {P : Fin 2 → SimplexCategory} {t : Faces P}
  {a₀ : ℝ} {m₀ : ℝ → ℝ} {G₀ : SolidGrid ℝ ((consIndex (.mk 1) 2).obj P)}

/-- **Degenerate values at a face.**  When the curve moves through allowed models to one after
which the intervals of a direction may grow to the whole span, the value is degenerate in that
direction up to paths. -/
theorem exists_degenerate_fold (hτ : τ.AllowsFolds)
    (hm : IsShapeModel τ (consIndex (.mk 1) 2) t G₀ (foldHeight (fun _ ↦ a₀) fun x ↦ m₀ x.1))
    {k k' : Fin 2 → SimplexCategory} (f : op P ⟶ op k) (hf : labelledFace f ∈ t)
    (θ : k ⟶ k') (θ' : k' ⟶ k) (s : Fin 3) (hs : s ≠ 0)
    (hid : ∀ r, r ≠ s → ∀ y, (((consIndex (.mk 1) 2).map θ' r).toOrderHom
      (((consIndex (.mk 1) 2).map θ r).toOrderHom y)) = y)
    (hG : ∀ r y x x', G₀.lo r y x = G₀.lo r y x' ∧ G₀.hi r y x = G₀.hi r y x') {m : ℝ × ℝ → ℝ}
    (h₀ : ∀ X, m (X, 0) = m₀ X)
    (hdef : IsFoldModel (G₀.reindex ((consIndex (.mk 1) 2).map f.unop)) (fun _ ↦ a₀)
      fun x ↦ m (x.1, Real.smoothTransition x.2))
    (hrows : s = 1 → ∀ x ∈ (G₀.reindex ((consIndex (.mk 1) 2).map f.unop)).span 1 1,
      m (x, 1) ∉ (G₀.reindex ((consIndex (.mk 1) 2).map f.unop)).span 2 1)
    (hturns : s = 2 → ∀ x ∈ (G₀.reindex ((consIndex (.mk 1) 2).map f.unop)).span 1 1,
      deriv (fun X ↦ m (X, 1)) x = 0 →
      m (x, 1) ∉ Icc ((G₀.reindex ((consIndex (.mk 1) 2).map f.unop)).lo 2 0 1)
        ((G₀.reindex ((consIndex (.mk 1) 2).map f.unop)).hi 2 (Fin.last _) 1)) :
    ∃ z : (((consIndex (.mk 1) 2).op ⋙ Z).obj (op k')) _⦋0⦌,
      SSet.π₀.mk (show (((consIndex (.mk 1) 2).op ⋙ Z).obj (op k)) _⦋0⦌ from
          (hm.faceValues f hf).app (op ⦋0⦌) fun _ ↦ (0 : ℝ)) =
        SSet.π₀.mk ((((consIndex (.mk 1) 2).op ⋙ Z).map θ.op).app (op ⦋0⦌) z) := by
  set G := G₀.reindex ((consIndex (.mk 1) 2).map f.unop)
  have hG' : ∀ r y x x', G.lo r y x = G.lo r y x' ∧ G.hi r y x = G.hi r y x' := fun r _ ↦ hG r _
  have h₁ := Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))
  have h₀' := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
  have hw : IsFoldModel (G.growAlong s) (fun _ ↦ a₀) fun x ↦ m (x.1, 1) := by
    have := hdef.wholeAlong hG' hs 1 (by simpa [h₁] using hrows) (by simpa [h₁] using hturns)
    simpa [h₁] using this
  have hwm := hw.isSolidModel
  have hwa := hw.allowed hτ
  refine ⟨(τ.value (hwm.reindex ((consIndex (.mk 1) 2).map θ')) (τ.allowed_reindex hwa _)).app
    (op ⦋0⦌) fun _ ↦ (1 : ℝ), ?_⟩
  have hb : SSet.π₀.mk ((τ.value (hm f hf).1 (hm f hf).2).app (op ⦋0⦌) fun _ ↦ (0 : ℝ)) =
      SSet.π₀.mk ((τ.value hwm hwa).app (op ⦋0⦌) fun _ ↦ (0 : ℝ)) := by
    refine (congrArg SSet.π₀.mk (τ.value_app_eq (hm f hf).1 (hm f hf).2 hdef.isSolidModel
      (hdef.allowed hτ) (0 : ℝ) (0 : ℝ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun z ↦ ?_)).trans
      ((τ.π₀_mk_value_app hdef.isSolidModel (hdef.allowed hτ) 0 1).trans
        (congrArg SSet.π₀.mk (τ.value_app_eq _ _ hwm hwa (1 : ℝ) (0 : ℝ) (fun r y ↦ ?_)
          (fun r y ↦ ?_) fun z ↦ ?_)))
    · simp [foldHeight, h₀', h₀]
    · simp only [SolidGrid.growAlong, SolidGrid.mix, h₀', sub_zero, one_mul, zero_mul, add_zero]
      exact (hG' r y 1 0).1
    · simp only [SolidGrid.growAlong, SolidGrid.mix, h₀', sub_zero, one_mul, zero_mul, add_zero]
      exact (hG' r y 1 0).2
    · simp [foldHeight, h₁]
  refine hb.trans ((τ.π₀_mk_value_app hwm hwa 0 1).trans (congrArg SSet.π₀.mk ?_))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (τ.value_map (hwm.reindex _) (τ.allowed_reindex hwa _) ((consIndex (.mk 1) 2).map θ))
      (op ⦋0⦌)) (fun _ ↦ (1 : ℝ))).symm
  refine τ.value_app_eq _ _ _ _ _ _ (fun r y ↦ ?_) (fun r y ↦ ?_) fun _ ↦ rfl <;>
    simp only [SolidGrid.reindex, SolidGrid.growAlong, SolidGrid.mix, SolidGrid.wholeAlong, h₁,
      sub_self, zero_mul, one_mul, zero_add]
  all_goals
    rcases eq_or_ne r s with rfl | hr
    · simp
    · simp only [if_neg hr]
      rw [hid r hr y]

variable {t : Faces pairIndex} {G₀ : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex)}
  (hτ : τ.AllowsFolds)
  (hm : IsShapeModel τ (consIndex (.mk 1) 2) t G₀ (foldHeight (fun _ ↦ a₀) fun x ↦ m₀ x.1))
  (hG : ∀ r y x x', G₀.lo r y x = G₀.lo r y x' ∧ G₀.hi r y x = G₀.hi r y x')
include hτ hm hG

/-- **A box where the turns may leave the span is degenerate in the second direction.** -/
theorem isDegenerateBox_fold (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : CobordismLow.Local.face
      (d := CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1))
      (CobordismLow.DimensionTwo.DualPart.pairFace α β) ∈ t) {m : ℝ × ℝ → ℝ}
    (h₀ : ∀ X, m (X, 0) = m₀ X)
    (hdef : IsFoldModel (G₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)) (fun _ ↦ a₀)
      fun x ↦ m (x.1, Real.smoothTransition x.2))
    (hturns : ∀ x ∈ (G₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)).span 1 1,
      deriv (fun X ↦ m (X, 1)) x = 0 →
      m (x, 1) ∉ Icc (G₀.lo 2 (β.toOrderHom 0) 1) (G₀.hi 2 (β.toOrderHom 1) 1)) :
    IsDegenerateBox (X := edgePlane Z) (hm.memberMap 0) α β h :=
  exists_degenerate_fold hτ hm (pairMap α β) h
    ((cellIndexFunctor 1 2).map ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))
    ((cellIndexFunctor 1 2).map ((𝟙 ⦋1⦌, SimplexCategory.δ (0 : Fin 2)) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))) 2 (by decide)
    (fun r hr y ↦ by
      fin_cases r
      exacts [rfl, rfl, absurd rfl hr])
    hG h₀ hdef (fun e ↦ absurd e (by decide)) fun _ ↦ hturns

/-- **An edge over which the curve misses the span is idle.** -/
theorem isIdleEdge_fold (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) (h)
    (hdef : IsFoldModel (G₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)) (fun _ ↦ a₀)
      fun x ↦ m₀ x.1)
    (hrows : ∀ x ∈ (G₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)).span 1 1,
      m₀ x ∉ (G₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)).span 2 1) :
    IsIdleEdge (Y := edgePlane Z) (pairValue (mapSpace.ofHom (hm.memberMap 0)) α β h) :=
  exists_degenerate_fold hτ hm (pairMap α β) h
    ((cellIndexFunctor 1 2).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))
    ((cellIndexFunctor 1 2).map ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) 1 (by decide)
    (fun r hr y ↦ by
      fin_cases r
      exacts [rfl, absurd rfl hr, rfl])
    hG (m := fun x ↦ m₀ x.1) (fun _ ↦ rfl) hdef (fun _ ↦ hrows) fun e ↦ absurd e (by decide)

end TangleGeneral.Values

end
