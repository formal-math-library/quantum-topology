import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.HoledDisc

/-!
# A redundant curve

A curve off a family of disjoint curves containing a maximal cut system, one side of which in the
complement of the system holds no curve of the family, multiplies the value by the factor when it is
added to the family.

## Main results

* `CodeValue.IsCurveValue.snoc_boundsDisc`: a curve bounding any disc;
* `CodeValue.IsCurveValue.snoc_lower`: an innermost redundant lower curve.
-/

noncomputable section

open Set Function Metric Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]
  {k : Type u} [Field k] {E : CodeValue k} {g l m : ℕ}
  {o : ManifoldOrientation (𝓡 2) F} {b : Fin m → SimpleClosedCurve (𝓡 2) F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A member of a family may be put last. -/
theorem exists_equiv_snoc_succAbove (a : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F)
    (j : Fin (l + 1)) :
    ∃ σ : Fin (l + 1) ≃ Fin (l + 1), a = Fin.snoc (a ∘ j.succAbove) (a j) ∘ σ :=
  ⟨(finSuccEquiv' j).trans (finSuccEquiv' (Fin.last l)).symm, funext fun q => by
    rcases Fin.eq_self_or_eq_succAbove j q with rfl | ⟨q, rfl⟩ <;> simp⟩

/-- A further curve bounding a disc multiplies the value by the factor, whatever curves
of the family lie in the disc. -/
theorem IsCurveValue.snoc_boundsDisc {a : Fin l → SimpleClosedCurve (𝓡 2) F}
    {c : SimpleClosedCurve (𝓡 2) F} {z : k} (h : IsCurveValue E o a b z)
    (hd : c.BoundsDisc) (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hc : ∀ j, Disjoint (a j).range c.range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hcb : ∀ i, c.IsTransverse (b i))
    (hA : ContainsCutSystem a) (hB : ContainsCutSystem b) :
    IsCurveValue E o (Fin.snoc a c) b (E.lowerFactor * z) := by
  classical
  obtain ⟨D, hD, hDc⟩ := hd.exists_isDiscMap
  clear hd
  -- induction on the curves meeting the disc
  generalize hN : {j | ((a j).range ∩ D '' closedBall 0 1).Nonempty}.ncard = N
  induction N using Nat.strong_induction_on generalizing l a c D z with
  | _ N ih =>
    by_cases hfree : ∀ j, Disjoint (D '' closedBall 0 1) (a j).range
    · exact h.snoc_disc hA hB ha hb hab hcb hD hDc hfree
    simp only [not_forall, not_disjoint_iff] at hfree
    obtain ⟨j, y, hyD, hyj⟩ := hfree
    obtain rfl | ⟨l, rfl⟩ : l = 0 ∨ ∃ l', l = l' + 1 :=
      l.eq_zero_or_pos.imp_right fun h => ⟨l - 1, by omega⟩
    · exact j.elim0
    -- this curve bounds a disc inside
    have hopen : IsOpen (D '' ball 0 1) := hD.isOpen_image_ball
      (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
    have hin : (a j).range ⊆ D '' ball 0 1 := by
      refine (isPreconnected_range (a j).contMDiff_toFun.continuous).subset_left_of_subset_union
        hopen hD.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun w hw => ?_) ?_
      · refine or_iff_not_imp_right.2 fun hw' => ?_
        obtain ⟨v, hv, rfl⟩ := not_not.1 hw'
        rw [← ball_union_sphere] at hv
        exact hv.elim (mem_image_of_mem D) fun hv =>
          (disjoint_left.1 (hc j) hw (hDc.le (mem_image_of_mem D hv))).elim
      · obtain ⟨v, hv, rfl⟩ := hyD
        rw [← ball_union_sphere] at hv
        exact ⟨_, hyj, hv.elim (mem_image_of_mem D) fun hv =>
          (disjoint_left.1 (hc j) hyj (hDc.le (mem_image_of_mem D hv))).elim⟩
    obtain ⟨G, hG, hGj, hGD⟩ := SimpleClosedCurve.exists_isDiscMap_of_subset_disc hD hin
    have hGc : Disjoint (G '' closedBall 0 1) c.range := disjoint_left.2 fun w hw hwc => by
      obtain ⟨v, hv, rfl⟩ := hGD hw
      obtain ⟨u, hu, huv⟩ := hDc.ge hwc
      rw [hD.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hv) huv] at hu
      exact (mem_ball.1 hv).ne hu
    set a₀ := a ∘ j.succAbove with ha₀def
    have ha₀ : Pairwise fun i i' => Disjoint (a₀ i).range (a₀ i').range := fun i i' hne =>
      ha (Fin.succAbove_right_injective.ne hne)
    have hab₀ : ∀ i q, (a₀ q).IsTransverse (b i) := fun i q => hab i _
    have haj : ∀ q, Disjoint (a₀ q).range (a j).range := fun q => ha (Fin.succAbove_ne j q)
    -- fewer curves meet the inner disc, or the outer one without this curve
    set J := {i | ((a i).range ∩ D '' closedBall 0 1).Nonempty}
    have hjJ : j ∈ J := ⟨y, hyj, hyD⟩
    have hJN : ∀ (s : Set (Fin l)), (∀ q ∈ s, j.succAbove q ∈ J) → s.ncard < N := fun s hs => by
      rw [← hN, ← ncard_image_of_injective s Fin.succAbove_right_injective]
      refine ncard_lt_ncard ⟨image_subset_iff.2 hs, fun h' => ?_⟩ (toFinite _)
      obtain ⟨q, -, hq⟩ := h' hjJ
      exact Fin.succAbove_ne j q hq
    have hGJ : ∀ q, ((a₀ q).range ∩ G '' closedBall 0 1).Nonempty → j.succAbove q ∈ J :=
      fun q ⟨w, hw, hwG⟩ => ⟨w, hw, image_mono ball_subset_closedBall (hGD hwG)⟩
    have hA₀ : ContainsCutSystem a₀ :=
      hA.comp_succAbove o (SimpleClosedCurve.boundsDisc_of_isDiscMap hG hGj)
    obtain ⟨z₀, hz₀⟩ := exists_isCurveValue (E := E) o ha₀ hb hab₀
    -- the family is that without the curve, and the curve
    obtain ⟨σ, hσ⟩ := exists_equiv_snoc_succAbove a j
    have hza : z = E.lowerFactor * z₀ := h.unique (by
      have := (ih _ (hJN _ hGJ) hz₀ ha₀ haj hab₀ (fun i => hab i j) hA₀
        G hG hGj rfl).comp_equiv σ
        (Equiv.refl _)
      rwa [← hσ, Equiv.coe_refl, comp_id] at this)
    have h₁ := ih _ (hJN _ fun q hq => hq) hz₀ ha₀ (fun q => hc _) hab₀ hcb hA₀ D hD
      hDc rfl
    have hcount : {q | (((Fin.snoc a₀ c : Fin (l + 1) → SimpleClosedCurve (𝓡 2) F) q).range ∩
        G '' closedBall 0 1).Nonempty}.ncard < N := by
      refine lt_of_le_of_lt (le_of_eq ?_)
        (hJN {q | ((a₀ q).range ∩ G '' closedBall 0 1).Nonempty} hGJ)
      rw [← ncard_image_of_injective _ (Fin.castSucc_injective l)]
      congr 1
      ext q
      cases q using Fin.lastCases with
      | last => simp [disjoint_iff_inter_eq_empty.1 hGc.symm]
      | cast q => simp [a₀]
    have h₂ := ih _ hcount h₁ (pairwise_disjoint_snoc ha₀ fun q => hc _)
      (fun q => by cases q using Fin.lastCases <;> simp [haj, (hc j).symm])
      (isTransverse_snoc hab₀ hcb) (fun i => hab i j) (containsCutSystem_snoc hA₀ c) G hG hGj rfl
    rw [← hza] at h₂
    obtain ⟨τ, hτ⟩ := exists_equiv_snoc_succAbove (Fin.snoc a c) j.castSucc
    have hrest : (Fin.snoc a c : Fin (l + 2) → SimpleClosedCurve (𝓡 2) F) ∘ j.castSucc.succAbove =
        Fin.snoc a₀ c := funext fun q => by
      cases q using Fin.lastCases with
      | last => simp
      | cast q => simp [a₀, Fin.castSucc_succAbove_castSucc]
    rw [hrest, Fin.snoc_castSucc] at hτ
    have h₃ := h₂.comp_equiv τ (Equiv.refl _)
    rwa [← hτ, Equiv.coe_refl, comp_id] at h₃

/-- An innermost redundant lower curve multiplies the value by the factor: it is off a
family containing a maximal cut system, and one of its sides in the complement of the system
misses the family. -/
theorem IsCurveValue.snoc_lower (x : CutVertex g F) {a : Fin l → SimpleClosedCurve (𝓡 2) F}
    {e : Fin g → Fin l} (hx : ∀ i, a (e i) = x.curve i)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range) {c : SimpleClosedCurve (𝓡 2) F}
    (hc : ∀ j, Disjoint (a j).range c.range) {p : F}
    (hp : p ∈ (⋃ i, (x.curve i).range)ᶜ \ c.range)
    (hW : ∀ j, Disjoint (connectedComponentIn ((⋃ i, (x.curve i).range)ᶜ \ c.range) p) (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hcb : ∀ i, c.IsTransverse (b i))
    (hB : ContainsCutSystem b) {z : k}
    (h : IsCurveValue E o a b z) :
    IsCurveValue E o (Fin.snoc a c) b (E.lowerFactor * z) := by
  have hA := x.containsCutSystem_of_eq hx
  by_cases hcd : c.BoundsDisc
  · exact h.snoc_boundsDisc hcd ha hc hb hab hcb hA hB
  obtain ⟨n, idx, hchart⟩ := x.exists_sideChart o (fun i => hx i ▸ hc (e i)) hcd hp
  have hR := rowRadius_pos n
  obtain ⟨f, hfl, hfi, hfo, hfout, hfouti, hfin⟩ := hchart (rowHole n) (rowRadius n)
    (2 * rowRadius n) hR (by linarith) rowHole_separated.1 rowHole_separated.2
  exact h.snoc_holedDisc hA hB ha hb hab hcb hc (idx := e ∘ idx) hfl hfi
    (fun y hy => ⟨fun j hj => disjoint_left.1 (hW j) (hfo (mem_image_of_mem f hy)) hj,
      (connectedComponentIn_subset _ _ (hfo (mem_image_of_mem f hy))).2⟩)
    hfout hfouti (fun i => by rw [(hfin i).1, comp_apply, hx]) (fun i => (hfin i).2)

end Canon.CodeValue

end
