/-
The parts of the edge of a piece with onto germs.
-/
import Canon.KnotFloer.Proofs.Fibred.GermCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small

/-!
# Onto germs and the parts of the edge

The germ along `R₋` together with `R₋` is deformed in the piece onto `R₋`, pushing along the
fibres of a collar and, in the band, across the sutures.  So when the small germs are onto in the
open side, both parts of the edge are path connected and onto in the piece on fundamental
groupoids.

## Main results

* `FarFloer.FibredDetection.isGroupoidOnto_parts_of_isGermOnto`
* `FarFloer.FibredDetection.IsGroupoidOnto.isPathConnected`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

/-- If `G` is onto in `B`, each point of `R` is joined to `G` inside `G ∪ R`, and `G ∪ R` is moved
inside `B` into `R` by a family of maps fixing `R`, then `R` is onto in `B`. -/
theorem IsGroupoidOnto.of_deformation {X : Type*} [TopologicalSpace X] {G R B : Set X}
    (h : IsGroupoidOnto G B) (hRB : R ⊆ B) (D : I × X → X)
    (hD : ContinuousOn D (univ ×ˢ (G ∪ R))) (hD0 : ∀ x ∈ G ∪ R, D (0, x) = x)
    (hDB : ∀ u, ∀ x ∈ G ∪ R, D (u, x) ∈ B) (hD1 : ∀ x ∈ G ∪ R, D (1, x) ∈ R)
    (hDR : ∀ u, ∀ x ∈ R, D (u, x) = x)
    (hjoin : ∀ x ∈ R, ∃ a ∈ G, ∃ τ : Path x a, ∀ t, τ t ∈ G ∪ R) : IsGroupoidOnto R B where
  subset := hRB
  joined b hb := by
    obtain ⟨a, ha, ξ, hξ⟩ := h.joined b hb
    let τ : Path a (D (1, a)) :=
      { toFun := fun u => D (u, a)
        continuous_toFun := hD.comp_continuous (by fun_prop) fun u => ⟨mem_univ _, Or.inl ha⟩
        source' := hD0 a (Or.inl ha)
        target' := rfl }
    exact ⟨_, hD1 a (Or.inl ha), ξ.trans τ,
      Path.trans_mem hξ fun u => hDB u a (Or.inl ha)⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨g, hg, τ, hτ⟩ := hjoin a ha
    obtain ⟨g', hg', τ', hτ'⟩ := hjoin a' ha'
    have hGB : G ∪ R ⊆ B := union_subset h.subset hRB
    have hτB := fun t => hGB (hτ t)
    have hτB' := fun t => hGB (hτ' t)
    obtain ⟨q, hq, hpq⟩ := h.onto hg hg' (τ.symm.trans (p.trans τ'))
      (Path.trans_mem (Path.symm_mem hτB) (Path.trans_mem hp hτB'))
    set r := τ.trans (q.trans τ'.symm) with hr_def
    have hr : ∀ t, r t ∈ G ∪ R :=
      Path.trans_mem hτ (Path.trans_mem (fun t => Or.inl (hq t)) (Path.symm_mem hτ'))
    have hpr : p.HomotopicIn B r := by
      refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl hτB).hcomp
        (hpq.hcomp (Path.HomotopicIn.refl (Path.symm_mem hτB'))))
      have hs₁ := Path.symm_mem hτB
      have hs₂ := Path.symm_mem hτB'
      have hpτ := Path.trans_mem hp hτB'
      have hm := Path.trans_mem hs₁ hpτ
      refine ⟨hp, Path.trans_mem hτB (Path.trans_mem hm hs₂), ?_⟩
      rw [Path.subtypeMk_trans τ _ hτB (Path.trans_mem hm hs₂),
        Path.subtypeMk_trans _ τ'.symm hm hs₂, Path.subtypeMk_trans τ.symm _ hs₁ hpτ,
        Path.subtypeMk_trans p τ' hp hτB', Path.subtypeMk_symm τ hτB,
        Path.subtypeMk_symm τ' hτB', ← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
      simp [← Path.Homotopic.Quotient.trans_assoc]
    let s : Path a a' :=
      { toFun := fun t => D (1, r t)
        continuous_toFun := hD.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hr t⟩
        source' := by simp [hDR _ a ha]
        target' := by simp [hDR _ a' ha'] }
    refine ⟨s, fun t => hD1 _ (hr t), hpr.trans ?_⟩
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun z => D (z.1, r z.2)
        continuous_toFun := hD.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, hr z.2⟩
        map_zero_left := fun t => hD0 _ (hr t)
        map_one_left := fun t => rfl
        prop' := fun u t ht => ?_ } fun z => hDB _ _ (hr z.2)
    rcases ht with rfl | rfl
    · show D (u, r 0) = r 0
      rw [r.source]
      exact hDR u a ha
    · show D (u, r 1) = r 1
      rw [r.target]
      exact hDR u a' ha'

/-- A set that is onto on fundamental groupoids in a path connected one is path connected. -/
theorem IsGroupoidOnto.isPathConnected {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : IsGroupoidOnto A B) (hB : IsPathConnected B) :
    IsPathConnected A := by
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨a, ha, -⟩ := h.joined b hb
  refine ⟨a, ha, fun {y} hy => ?_⟩
  have hJ := hB.joinedIn a (h.subset ha) y (h.subset hy)
  obtain ⟨q, hq, -⟩ := h.onto ha hy hJ.somePath hJ.somePath_mem
  exact ⟨q, hq⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Next to the edge the points with small sign are moved within the piece into `R₋`, fixing it. -/
theorem eventually_exists_deformation_rMinus (P : Piece N) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ D : I × N → N,
      ContinuousOn D (univ ×ˢ (sideGerm P.height P.sign η ∪ P.rMinus)) ∧
      (∀ x ∈ sideGerm P.height P.sign η ∪ P.rMinus, D (0, x) = x) ∧
      (∀ u, ∀ x ∈ sideGerm P.height P.sign η ∪ P.rMinus, D (u, x) ∈ P.side) ∧
      (∀ x ∈ sideGerm P.height P.sign η ∪ P.rMinus, D (1, x) ∈ P.rMinus) ∧
      ∀ u, ∀ x ∈ P.rMinus, D (u, x) = x := by
  classical
  obtain ⟨ε, r, c, U, hε, hU, hEU, hr, hrE, hrid, hc, hc0, hch, hcr⟩ := exists_collar P
  have hdiff : ContinuousOn (fun x => P.sign (r x) - P.sign x) U :=
    (P.continuous_sign.comp_continuousOn hr).sub P.continuous_sign.continuousOn
  obtain ⟨δ, hδ, hδU⟩ := P.isCompactSide.exists_pos_sub
    (hdiff.isOpen_inter_preimage hU (isOpen_Iio (a := (1 / 2 : ℝ))))
    fun y hy => ⟨hEU hy, by simp [hrid y hy]⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with η hη
  obtain ⟨hη0, hη'⟩ := hη
  rw [lt_min_iff] at hη'
  set K := sideGerm P.height P.sign η ∪ P.rMinus
  have hK : ∀ x ∈ K, 0 ≤ P.height x ∧ x ∈ U ∧ P.sign (r x) ≤ 1 := fun x hx => by
    have hb : 0 ≤ P.height x ∧ P.height x ≤ η ∧ P.sign x ≤ η := by
      rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact ⟨h1.le, h2.le, h3.le⟩
      · exact ⟨h1.ge, h1.le.trans hη0.le, h2.trans hη0.le⟩
    obtain ⟨hxU, hxd⟩ := (hδU η hη0.le hη'.1.le).2 ⟨hb.1, hb.2.1⟩
    exact ⟨hb.1, hxU, by linarith [show P.sign (r x) - P.sign x < 1 / 2 from hxd, hb.2.2, hη'.2]⟩
  -- in the edge: across the sutures along the band
  obtain ⟨e, hes, -⟩ := P.exists_band
  let B : Set N := {x | P.height x = 0 ∧ |P.sign x| ≤ 1}
  have hmem : ∀ (u : I) (y : B),
      min (P.sign y) ((1 - u) * max (P.sign y) 0) ∈ Icc (-1 : ℝ) 1 := fun u y =>
    ⟨le_min (abs_le.1 y.2.2).1 (le_trans (by norm_num)
      (mul_nonneg (sub_nonneg.2 u.2.2) (le_max_right _ _))),
      min_le_of_left_le (abs_le.1 y.2.2).2⟩
  let f : I × B → B := fun p => e ((e.symm p.2).1, ⟨_, hmem p.1 p.2⟩)
  have hfc : Continuous f := by
    refine e.continuous.comp (((e.symm.continuous.comp continuous_snd).fst).prodMk
      (Continuous.subtype_mk ?_ _))
    have hs : Continuous fun p : I × B => P.sign p.2 :=
      P.continuous_sign.comp (continuous_subtype_val.comp continuous_snd)
    exact hs.min ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hs.max continuous_const))
  have hfs : ∀ u y, P.sign (f (u, y) : N) = min (P.sign y) ((1 - u) * max (P.sign y) 0) :=
    fun u y => hes _
  have hfix : ∀ u y, min (P.sign (y : B)) ((1 - (u : I)) * max (P.sign (y : B)) 0) = P.sign y →
      f (u, y) = y := fun u y h => by
    have h2 := (congrArg (fun z : B => P.sign z) (e.apply_symm_apply y)).symm.trans
      (hes (e.symm y))
    have h3 : ((e.symm y).1, ⟨_, hmem u y⟩) = e.symm y :=
      Prod.ext rfl (Subtype.ext (h.trans h2))
    exact (congrArg e h3).trans (e.apply_symm_apply y)
  let ψ : I × N → N := fun p => if h : p.2 ∈ B then f (p.1, ⟨p.2, h⟩) else p.2
  set T := {x | P.height x = 0 ∧ P.sign x ≤ 1}
  have hψB : ∀ u y (hy : y ∈ B), ψ (u, y) = f (u, ⟨y, hy⟩) := fun u y hy => dif_pos hy
  have hψlow : ∀ u, ∀ y ∈ T, P.sign y ≤ 0 → ψ (u, y) = y := fun u y hy hy0 => by
    by_cases hB : y ∈ B
    · rw [hψB u y hB, hfix u ⟨y, hB⟩]
      exact min_eq_left (hy0.trans_eq (by simp [max_eq_right hy0]))
    · exact dif_neg hB
  have hψ0 : ∀ y ∈ T, ψ (0, y) = y := fun y hy => by
    rcases le_total (P.sign y) 0 with h | h
    · exact hψlow 0 y hy h
    · rw [hψB 0 y ⟨hy.1, abs_le.2 ⟨by linarith, hy.2⟩⟩, hfix]
      simp [h]
  have hψT : ∀ u, ∀ y ∈ T, ψ (u, y) ∈ P.edge := fun u y hy => by
    by_cases hB : y ∈ B
    · rw [hψB u y hB]
      exact (f _).2.1
    · rw [show ψ (u, y) = y from dif_neg hB]
      exact hy.1
  have hψ1 : ∀ y ∈ T, P.sign (ψ (1, y)) ≤ 0 := fun y hy => by
    by_cases hB : y ∈ B
    · rw [hψB 1 y hB, hfs]
      simp
    · rw [show ψ (1, y) = y from dif_neg hB]
      by_contra! hlt
      exact hB ⟨hy.1, abs_le.2 ⟨by linarith, hy.2⟩⟩
  have hψc : ContinuousOn ψ (univ ×ˢ T) := by
    have hsplit : (univ : Set I) ×ˢ T = (univ ×ˢ B) ∪ (univ ×ˢ (T ∩ {x | P.sign x ≤ -1})) := by
      ext ⟨u, x⟩
      simp only [mem_prod, mem_univ, true_and, mem_union, mem_inter_iff, mem_ofPred_eq, T, B,
        abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        exact (le_total (-1) (P.sign x)).imp (fun h => ⟨h1, h, h2⟩) fun h => ⟨⟨h1, h2⟩, h⟩
      · rintro (⟨h1, -, h3⟩ | ⟨⟨h1, h2⟩, -⟩) <;> exact ⟨h1, by assumption⟩
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod ?_) (isClosed_univ.prod ?_)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Continuous fun p : ↥((univ : Set I) ×ˢ B) => (f (p.1.1, ⟨p.1.2, p.2.2⟩) : N) :=
        continuous_subtype_val.comp (hfc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
      exact this.congr fun p => (hψB _ _ p.2.2).symm
    · exact continuousOn_snd.congr fun p hp =>
        hψlow p.1 p.2 hp.2.1 ((show P.sign p.2 ≤ -1 from hp.2.2).trans (by norm_num))
    · exact (isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_le P.continuous_sign.abs continuous_const)
    · exact ((isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_le P.continuous_sign continuous_const)).inter
          (isClosed_le P.continuous_sign continuous_const)
  have hrT : ∀ x ∈ K, r x ∈ T := fun x hx => ⟨hrE (hK x hx).2.1, (hK x hx).2.2⟩
  have ht : ∀ (u : I), ∀ x ∈ K,
      0 ≤ (1 - (u : ℝ)) * P.height x ∧ (1 - (u : ℝ)) * P.height x ∈ Ioo (-ε) ε := fun u x hx => by
    have h1 := mul_nonneg (sub_nonneg.2 u.2.2) (hK x hx).1
    have h2 := mul_le_of_le_one_left (hK x hx).1 (sub_le_self (1 : ℝ) u.2.1)
    exact ⟨h1, by linarith, h2.trans_lt (hcr x (hK x hx).2.1).1.2⟩
  refine ⟨fun p => c (ψ (p.1, r p.2), (1 - p.1) * P.height p.2), ?_, fun x hx => ?_,
    fun u x hx => ?_, fun x hx => ?_, fun u x hx => ?_⟩
  · refine hc.comp (ContinuousOn.prodMk (hψc.comp (continuousOn_fst.prodMk
        (hr.comp continuousOn_snd fun p hp => (hK _ hp.2).2.1))
          fun p hp => ⟨mem_univ _, hrT _ hp.2⟩)
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (P.continuous_height.comp continuous_snd)).continuousOn))
      fun p hp => ⟨hψT _ _ (hrT _ hp.2), (ht p.1 _ hp.2).2⟩
  · simp only [hψ0 _ (hrT x hx), Icc.coe_zero, sub_zero, one_mul]
    exact (hcr x (hK x hx).2.1).2
  · show 0 ≤ P.height (c _)
    rw [(hch _ (hψT _ _ (hrT x hx)) _ (ht u x hx).2).1]
    exact (ht u x hx).1
  · simp only [Icc.coe_one, sub_self, zero_mul]
    rw [hc0 _ (hψT _ _ (hrT x hx))]
    exact ⟨hψT _ _ (hrT x hx), hψ1 _ (hrT x hx)⟩
  · have hxK : x ∈ K := Or.inr hx
    simp only [show P.height x = 0 from hx.1, mul_zero, hrid x hx.1]
    rw [hψlow u x ⟨hx.1, hx.2.trans zero_le_one⟩ hx.2, hc0 x hx.1]

/-- **Parts of the edge from germs.**  If the small germs along the edge are onto in the open
side, both parts of the edge are onto in the piece on fundamental groupoids. -/
theorem isGroupoidOnto_parts_of_isGermOnto (P : Piece N) (hg : IsGermOnto P.height P.sign) :
    IsGroupoidOnto P.rMinus P.side ∧ IsGroupoidOnto P.rPlus P.side := by
  have key : ∀ Q : Piece N, IsGermOnto Q.height Q.sign → IsGroupoidOnto Q.rMinus Q.side := by
    intro Q hQ
    obtain ⟨η, ⟨hQη, -⟩, ⟨D, hD, hD0, hDB, hD1, hDR⟩, hη⟩ :=
      (hQ.and ((eventually_exists_deformation_rMinus Q).and self_mem_nhdsWithin)).exists
    obtain ⟨Φ, hΦ, hΦ0, hΦB, hΦA, hΦ1, hΦR⟩ := exists_push_side Q (show 0 < η from hη)
    have hopen : {x | 0 < Q.height x} ⊆ Q.side := fun x (hx : 0 < Q.height x) => hx.le
    refine (hQη.trans (IsGroupoidEquiv.of_push hopen Φ hΦ hΦ0 hΦB hΦA hΦ1).toIsGroupoidOnto
      ).of_deformation (fun x hx => hx.1.ge) D hD hD0 hDB hD1 hDR fun x hx => ?_
    have hxs : x ∈ Q.side := hx.1.ge
    refine ⟨Φ (1, x), (hΦR 1 x hx).resolve_right fun h => (hΦ1 x hxs).ne' h.1,
      { toFun := fun u => Φ (u, x)
        continuous_toFun := hΦ.comp_continuous (by fun_prop) fun u => ⟨mem_univ _, hxs⟩
        source' := hΦ0 x hxs
        target' := rfl }, fun u => hΦR u x hx⟩
  refine ⟨key P hg, ?_⟩
  have h := key P.neg hg.neg
  have hR : P.neg.rMinus = P.rPlus := by
    ext x
    simp [Piece.rPlus, Piece.rMinus, Piece.neg]
  rwa [hR] at h

omit [T2Space N] [SigmaCompactSpace N] in
/-- The sides of a piece are path connected. -/
theorem isPathConnected_side (P : Piece N) : IsPathConnected P.side := by
  have := P.isCompactSide.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace P.side := this
  have : ConnectedSpace P.side := isConnected_iff_connectedSpace.1 P.isConnected
  exact isPathConnected_iff_pathConnectedSpace.2 PathConnectedSpace.of_locallyPathConnectedSpace

end FarFloer.FibredDetection

end
