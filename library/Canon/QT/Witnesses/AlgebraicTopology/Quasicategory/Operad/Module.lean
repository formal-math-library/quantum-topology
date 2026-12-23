import Canon.AlgebraicTopology.Quasicategory.Operad.Module

open CategoryTheory Simplicial Opposite SimplexCategory

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Module

/-- Maps of `Assoc^⊗` with increasing fibres agree once their maps of `Fin∗` agree. -/
theorem assHom_ext_of_sorted {p r : ℕ} (f g : Ass.Hom p r) (h : f.toFinPointed = g.toFinPointed)
    (hf : ∀ j, (f.fibre j).Pairwise (· < ·)) (hg : ∀ j, (g.fibre j).Pairwise (· < ·)) : f = g :=
  Ass.Hom.ext h (funext fun j => List.Perm.eq_of_sortedLE
    ((hf j).imp le_of_lt).sortedLE ((hg j).imp le_of_lt).sortedLE
    ((List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
      rw [f.mem_fibre, g.mem_fibre, h]))

/-- The right cone `α⁺ : [m + 1] → [n + 1]` of `α : [m] → [n]`, `m + 1 ↦ n + 1`. -/
def coneFun {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last _) fun i => (α i).castSucc

@[simp] theorem coneFun_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    coneFun α (Fin.last _) = Fin.last _ := by simp [coneFun]

@[simp] theorem coneFun_castSucc {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    coneFun α i.castSucc = (α i).castSucc := by simp [coneFun]

/-- `α⁺` as an order map. -/
def coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := coneFun α
  monotone' x y h := by
    induction y using Fin.lastCases with
    | last => rw [coneFun_last]; exact Fin.le_last _
    | cast j =>
      induction x using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        rw [coneFun_castSucc, coneFun_castSucc, Fin.castSucc_le_castSucc_iff]
        exact α.monotone (Fin.castSucc_le_castSucc_iff.1 h)

@[simp] theorem coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    coneHom α (Fin.last _) = Fin.last _ := coneFun_last α

@[simp] theorem coneHom_castSucc {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    coneHom α i.castSucc = (α i).castSucc := coneFun_castSucc α i

/-- The right cone `[n] ↦ [n + 1]` as a functor `Δ ⥤ Δ`. -/
def rightCone : SimplexCategory ⥤ SimplexCategory where
  obj x := ⦋x.len + 1⦌
  map f := mkHom (coneHom f.toOrderHom)
  map_id x := by
    ext i : 3
    change coneHom _ i = i
    induction i using Fin.lastCases <;> simp
  map_comp f g := by
    ext i : 3
    change coneHom _ i = coneHom _ (coneHom _ i)
    induction i using Fin.lastCases <;> simp

/-- On `i ≤ n + 1`, the cut thresholds of `α⁺` and `α` agree. -/
theorem cutThreshold_coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ)
    (hi : i ≤ n + 1) : cutThreshold (coneHom α) i = cutThreshold α i := by
  unfold cutThreshold
  refine Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_ : _ = Finset.map Fin.castSuccEmb
    (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < i))) (Finset.card_map _)
  induction x using Fin.lastCases with
  | last =>
    simp only [coneHom_last, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro h; omega
    · rintro ⟨y, -, hy⟩; exact absurd hy (Fin.castSucc_ne_last y)
  | cast j =>
    simp only [coneHom_castSucc, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]

/-- A cut threshold is at most `m + 1`. -/
theorem cutThreshold_le {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) :
    cutThreshold α i ≤ m + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The threshold at `n + 1` is everything. -/
theorem cutThreshold_top {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutThreshold α (n + 1) = m + 1 := by
  unfold cutThreshold
  rw [Finset.filter_true_of_mem fun x _ => (α x).isLt, Finset.card_univ, Fintype.card_fin]

/-- `LCut(α)` on points, in values. -/
theorem cutMap_coneHom_val {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 1)) :
    (cutMap (coneHom α) k).map Fin.val =
      if cutThreshold α (k.val + 1) = 0 then none else some (cutThreshold α (k.val + 1) - 1) := by
  have h1 := cutThreshold_coneHom α (k.val + 1) (by omega)
  have h2 := cutThreshold_le α (k.val + 1)
  unfold cutMap
  split_ifs with h h' h' <;> simp_all; omega

/-- `LCut(α)` sends the module point to the module point. -/
theorem cutMap_coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutMap (coneHom α) (Fin.last n) = some (Fin.last m) := by
  refine Option.map_injective Fin.val_injective ?_
  rw [cutMap_coneHom_val, Fin.val_last, cutThreshold_top]
  simp

/-- The colouring of the fibres of `LCut(α)`: `a ⋯ a` over `j < m`, `a ⋯ a m` over `m`. -/
theorem cone_colouring {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    ∃ k, ((List.finRange (n + 1)).filter fun x => decide (cutMap (coneHom α) x = some j)).map
        (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else .a) =
      List.replicate k .a ++
        if (if j = Fin.last m then LM.Color.m else .a) = .m then [.m] else [] := by
  rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map,
    List.map_map]
  refine ⟨_, congrArg₂ _ ((List.map_congr_left fun x hx => ?_).trans List.map_const') ?_⟩
  · exact (if_neg (Fin.castSucc_ne_last x) : _ = LM.Color.a)
  · rw [List.filter_singleton, cutMap_coneHom_last]
    by_cases hj : j = Fin.last _
    · simp [hj]
    · simp [hj, Ne.symm hj]

/-- The colouring of the fibres of `LCut(α)`. -/
theorem lcut_colouring {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (j : Fin (b.unop.len + 1)) :
    LM.IsColouring (LM.tuple a.unop.len).col ((LM.tuple b.unop.len).col j)
      ((cutFunctor.map (rightCone.map f.unop).op : Ass.Hom _ _).fibre j) :=
  cone_colouring f.unop.toOrderHom j

/-- `LCut : Δᵒᵖ → LM^⊗`, `[n] ↦ (a, …, a, m)`, `LCut(α) = Cut(α⁺)`. -/
def lcut : SimplexCategoryᵒᵖ ⥤ LM where
  obj a := LM.tuple a.unop.len
  map f := ⟨cutFunctor.map (rightCone.map f.unop).op, lcut_colouring f⟩
  map_id a := LM.Hom.ext (by
    change cutFunctor.map (rightCone.map (𝟙 a.unop)).op = 𝟙 _
    rw [rightCone.map_id, op_id, cutFunctor.map_id])
  map_comp f g := LM.Hom.ext (by
    change cutFunctor.map (rightCone.map (g.unop ≫ f.unop)).op =
      cutFunctor.map (rightCone.map f.unop).op ≫ cutFunctor.map (rightCone.map g.unop).op
    rw [rightCone.map_comp, op_comp, cutFunctor.map_comp])

/-- `θ : ⟨n + 1⟩ → ⟨n⟩`, the module point `n + 1 ↦ ∗`, `k ↦ k`. -/
def thetaFun (n : ℕ) (k : Fin (n + 1)) : Option (Fin n) :=
  if h : k.val < n then some ⟨k.val, h⟩ else none

/-- `θ` as a map of `Assoc^⊗` (singleton fibres). -/
def thetaAss (n : ℕ) : Ass.Hom (n + 1) n :=
  ⟨FinPointed.ofPartial (thetaFun n), fun j => [j.castSucc], fun _ => List.nodup_singleton _,
    fun i j => by
      change i ∈ [j.castSucc] ↔ thetaFun n i = some j
      unfold thetaFun
      split_ifs with h
      · simp [Fin.ext_iff]
      · simp only [List.mem_singleton, iff_false]
        rintro rfl; exact h j.isLt⟩

/-- `γ_[n] = θ : LCut([n]) → Cut([n])`. -/
def gammaApp (n : ℕ) : LM.tuple n ⟶ (⟨n, fun _ => .a⟩ : LM) :=
  ⟨thetaAss n, fun j => ⟨1, by
    change List.map (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else LM.Color.a)
      [j.castSucc] = List.replicate 1 LM.Color.a ++
        if LM.Color.a = LM.Color.m then [LM.Color.m] else []
    simp [Fin.castSucc_ne_last]⟩⟩

/-- `θ` is natural: `LCut(α) ≫ θ = θ ≫ Cut(α)` in `Assoc^⊗`. -/
theorem theta_natural {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    @CategoryStruct.comp Assoc _ (n + 1) (m + 1) m (cutFunctor.map (mkHom (coneHom α)).op)
        (thetaAss m) =
      @CategoryStruct.comp Assoc _ (n + 1) n m (thetaAss n) (cutFunctor.map (mkHom α).op) := by
  refine assHom_ext_of_sorted _ _
    (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (fun j => ?_) (fun j => ?_)
  · cases o with
    | none => rfl
    | some k =>
      change (cutMap (coneHom α) k).bind (thetaFun m) = (thetaFun n k).bind (cutMap α)
      induction k using Fin.lastCases with
      | last =>
        rw [cutMap_coneHom_last]
        simp [thetaFun]
      | cast k =>
        have hk : thetaFun n k.castSucc = some k := by simp [thetaFun]
        have hv := cutMap_coneHom_val α k.castSucc
        have hle := cutThreshold_le α (k.val + 1)
        rw [hk]
        change _ = cutMap α k
        simp only [Fin.val_castSucc] at hv
        cases hc : cutMap (coneHom α) k.castSucc with
        | none =>
          rw [hc] at hv
          split_ifs at hv with h0
          · unfold cutMap
            rw [dif_neg (by omega)]
            rfl
          · simp at hv
        | some x =>
          rw [hc] at hv
          split_ifs at hv with h0
          · simp at hv
          · simp only [Option.map_some, Option.some.injEq] at hv
            change thetaFun m x = cutMap α k
            unfold thetaFun cutMap
            split_ifs with h1 h2 h2
            · exact congrArg some (Fin.ext (by simp; omega))
            · omega
            · omega
            · rfl
  · change (List.flatMap _ [j.castSucc]).Pairwise _
    rw [List.flatMap_singleton]
    exact ((List.sortedLT_finRange _).pairwise).filter _
  · change (List.flatMap (fun k : Fin n => [k.castSucc])
      (List.filter _ (List.finRange n))).Pairwise _
    refine List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_singleton _ _,
      (((List.sortedLT_finRange _).pairwise).filter _).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
    rw [List.mem_singleton] at hx hy
    subst hx hy
    exact Fin.castSucc_lt_castSucc_iff.2 hj

/-- `γ : LCut → Cut`, `γ_[n] = θ`. -/
def gamma : lcut ⟶ cutFunctor ⋙ Ass.toLM where
  app a := gammaApp a.unop.len
  naturality _ _ f := LM.Hom.ext (theta_natural f.unop.toOrderHom)

/-- Lurie's approximation `γ : LCut → Cut` to `LM^⊗`: `LCut([n]) = (a, …, a, m)`, `LCut(α)` the
cut map of the right cone `α⁺`, `γ_[n] = θ` (HA Construction 4.2.2.6, Remark 4.2.2.8). -/
def cutApproximation : LM.CutApproximation where
  lcut := lcut
  lcut_obj _ := rfl
  lcut_map α k := cutMap_coneHom_val α.unop.toOrderHom k
  lcut_sorted _ _ := ((List.sortedLT_finRange _).pairwise).filter _
  γ := gamma
  γ_app a k := by
    change (thetaFun _ k).map Fin.val = _
    unfold thetaFun
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · exact absurd (lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) h2) h1

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Module
