import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Cycle
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Prism
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# Relative fundamental chains of bordisms

A bordism has a relative fundamental chain with boundary any given fundamental cycles of its
boundary, with the sign `(-1)^d` for boundaries of positive dimension `d`: chains with the local
classes away from the boundary are glued to prisms over the given cycles in the collars.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon.Bordism

open FiniteGauge

section General

variable {m : ℕ} {X Y : ClosedOrientedManifold (m + 1)}

/-- A bordism has a relative fundamental chain with the given fundamental cycles as boundary, up
to the sign `(-1)^(m+1)`. -/
theorem exists_isFundamentalCycle_boundary_eq_zsmul (W : Bordism X Y)
    {zX : singularChains X.carrier (m + 1)} (hX : IsFundamentalCycle X.orientation zX)
    {zY : singularChains Y.carrier (m + 1)} (hY : IsFundamentalCycle Y.orientation zY) :
    ∃ c : singularChains W.carrier (m + 2), IsFundamentalCycle W.orientation c ∧
      singularBoundary W.carrier (m + 1) c =
        (-1 : ℤ) ^ (m + 1) •
          (pushChain (outInclusion W) (m + 1) zY - pushChain (inInclusion W) (m + 1) zX) := by
  obtain ⟨pX, hpX, hpXl⟩ := X.exists_collarPrism hX
  obtain ⟨pY, hpY, hpYl⟩ := Y.exists_collarPrism hY
  let inC : C(X.Collar, W.carrier) := ⟨W.inCollar, W.isOpenEmbedding_inCollar.continuous⟩
  let outC : C(Y.Collar, W.carrier) := ⟨W.outCollar, W.isOpenEmbedding_outCollar.continuous⟩
  set t := (-1 : ℤ) ^ (m + 1) •
    (pushChain (outInclusion W) (m + 1) zY - pushChain (inInclusion W) (m + 1) zX) with ht
  set A := W.away (1 / 2)
  set B := W.collars '' {p | Manifold.halfLineCoord p.2 ≤ 1}
  set b := pushChain inC (m + 2) pX - pushChain outC (m + 2) pY with hb
  have hin : ∀ p, W.collars (Sum.inl p.1, p.2) = inC p := fun _ ↦ rfl
  have hout : ∀ p, W.collars (Sum.inr p.1, p.2) = outC p := fun _ ↦ rfl
  have htA : t ∈ chainsWithin Aᶜ (m + 1) := by
    refine zsmul_mem ?_ _
    refine sub_mem (pushChain_mem _ (fun y ↦ ?_) _) (pushChain_mem _ (fun x ↦ ?_) _)
    · exact notMem_compl_iff.2 ⟨(Sum.inr y, 0), by simp, rfl⟩
    · exact notMem_compl_iff.2 ⟨(Sum.inl x, 0), by simp, rfl⟩
  have hbB : singularBoundary W.carrier (m + 1) b - t ∈ chainsWithin Bᶜ (m + 1) := by
    have e : singularBoundary W.carrier (m + 1) b - t = (-1 : ℤ) ^ (m + 1) •
        (pushChain (inC.comp ((ContinuousMap.id _).prodMk
          (ContinuousMap.const _ (Manifold.halfLineMk 2)))) (m + 1) zX -
        pushChain (outC.comp ((ContinuousMap.id _).prodMk
          (ContinuousMap.const _ (Manifold.halfLineMk 2)))) (m + 1) zY) := by
      have hi₀ : inC.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
          inInclusion W := rfl
      have ho₀ : outC.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
          outInclusion W := rfl
      rw [hb, map_sub, ← pushChain_singularBoundary, ← pushChain_singularBoundary, hpX, hpY,
        map_zsmul, map_zsmul, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp,
        ← pushChain_comp, ← pushChain_comp,
        hi₀, ho₀, ht]
      simp only [zsmul_sub]
      abel
    rw [e]
    refine zsmul_mem ?_ _
    refine sub_mem (pushChain_mem _ (fun x ↦ ?_) _) (pushChain_mem _ (fun y ↦ ?_) _)
    · rintro ⟨q, hq, he⟩
      rw [W.isOpenEmbedding_collars.injective (he.trans (hin (x, _)).symm)] at hq
      norm_num at hq
    · rintro ⟨q, hq, he⟩
      rw [W.isOpenEmbedding_collars.injective (he.trans (hout (y, _)).symm)] at hq
      norm_num at hq
  have hbl : ∀ q, 0 < Manifold.halfLineCoord q.2 → Manifold.halfLineCoord q.2 ≤ 1 →
      (collarModel (m + 1)).IsInteriorPoint (W.collars q) →
      HasLocalOrientationClass W.orientation (W.collars q) b := by
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin 1)) =
        m + 1 + 1 := by simp
    rintro ⟨x | y, h⟩ h₀ h₁ hint
    · have hd := W.isLocalDiffeomorph_inCollar (x, h)
      have hcl := (hpXl (x, h) ⟨h₀, h₁⟩).pushChain (f := inC) (o' := W.orientation) hE
        ((hd.isInteriorPoint_iff (by simp)).2 hint) hint (hd.mdifferentiableAt (by simp))
        (W.isOrientationPreserving_inCollar (x, h))
        fun q hq ↦ W.isOpenEmbedding_inCollar.injective hq
      refine hcl.congr ?_
      rw [hb, sub_sub_cancel_left]
      exact (isNullAway_of_mem (pushChain_mem outC (B := {inC (x, h)}ᶜ)
        (fun q (hq : outC q = inC (x, h)) ↦
        disjoint_left.1 W.disjoint_collars ⟨(x, h), rfl⟩ ⟨q, hq⟩) _)).neg
    · have hd := W.isLocalDiffeomorph_outCollar (y, h)
      have hcl := ((hpYl (y, h) ⟨h₀, h₁⟩).pushChain (f := outC) (o' := -W.orientation) hE
        ((hd.isInteriorPoint_iff (by simp)).2 hint) hint (hd.mdifferentiableAt (by simp))
        (W.isOrientationReversing_outCollar (y, h))
        fun q hq ↦ W.isOpenEmbedding_outCollar.injective hq).neg
      rw [neg_neg] at hcl
      refine hcl.congr ?_
      rw [hb, sub_neg_eq_add, sub_add_cancel]
      exact isNullAway_of_mem (pushChain_mem inC (B := {outC (y, h)}ᶜ)
        (fun q (hq : inC q = outC (y, h)) ↦
        disjoint_left.1 W.disjoint_collars ⟨q, hq⟩ ⟨(y, h), rfl⟩) _)
  have hAi : ∀ x ∈ A, (collarModel (m + 1)).IsInteriorPoint x :=
    fun x ↦ W.isInteriorPoint_of_mem_away (by norm_num)
  obtain ⟨a, ha, hal⟩ :=
    exists_isCycleAway_hasLocalClasses W.orientation (finrank_collarModel (m + 1))
      (W.isClosed_away (1 / 2)).isCompact hAi
  have hABl : ∀ x ∈ A ∩ B, IsNullAway {x} (a - b) := by
    rintro x ⟨hxA, ⟨q, hq, rfl⟩⟩
    have h₂ : 1 / 2 ≤ Manifold.halfLineCoord q.2 := not_lt.1 fun h ↦ hxA ⟨q, h, rfl⟩
    exact (hal _ hxA).isNullAway_sub (hAi _ hxA) (hbl q (by linarith) hq (hAi _ hxA))
  obtain ⟨c, hc, hca, hcb⟩ := exists_glue_of_isTopExact (W.isClosed_away _)
    (W.isClosed_image_Icc 1)
    (W.isTopExact_of_isInteriorPoint
      ((W.isClosed_away _).isCompact.inter_right (W.isClosed_image_Icc 1)) fun x hx ↦ hAi x hx.1)
    (sub_mem (isCycleAway_succ.1 ha) htA) hbB hABl
  have hAB : A ∪ B = univ := eq_univ_of_forall fun x ↦ (em (x ∈ A)).imp id fun hx ↦ by
    obtain ⟨q, hq, rfl⟩ := not_not.1 hx
    exact ⟨q, (show Manifold.halfLineCoord q.2 < 1 / 2 from hq).le.trans (by norm_num), rfl⟩
  rw [hAB, compl_univ, chainsWithin_empty, AddSubgroup.mem_bot, sub_eq_zero] at hc
  refine ⟨c, isFundamentalCycle_iff.2 ⟨?_, fun x hx ↦ ?_⟩, hc⟩
  · show singularBoundary W.carrier (m + 1) c ∈
      chainsWithin ((collarModel (m + 1)).boundary W.carrier) (m + 1)
    rw [hc, ht, W.boundary_eq]
    exact zsmul_mem (sub_mem (pushChain_mem _ (fun y ↦ by exact Or.inr ⟨(y, 0), rfl, rfl⟩) _)
      (pushChain_mem _ (fun z ↦ by exact Or.inl ⟨(z, 0), rfl, rfl⟩) _)) _
  · by_cases hxA : x ∈ A
    · exact (hal x hxA).congr (hca x hxA)
    · obtain ⟨q, hq, rfl⟩ : x ∈ B := (hAB.ge (mem_univ x)).resolve_left hxA
      refine (hbl q ?_ hq hx).congr (hcb _ ⟨q, hq, rfl⟩)
      refine (Manifold.halfLineCoord_nonneg q.2).lt_of_ne fun h₀ ↦
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx ?_
      show W.collars q ∈ (collarModel (m + 1)).boundary W.carrier
      rw [W.boundary_eq]
      obtain ⟨z | z, h⟩ := q <;> obtain rfl := Manifold.halfLineCoord_eq_zero.1 h₀.symm
      · exact Or.inl ⟨(z, 0), rfl, rfl⟩
      · exact Or.inr ⟨(z, 0), rfl, rfl⟩

end General

section Surfaces

variable {X Y : ClosedOrientedManifold 2}

/-- A bordism between surfaces has a relative fundamental chain with the given fundamental
cycles as boundary. -/
theorem exists_isFundamentalCycle_boundary_eq (W : Bordism X Y)
    {zX : singularChains X.carrier 2} (hX : IsFundamentalCycle X.orientation zX)
    {zY : singularChains Y.carrier 2} (hY : IsFundamentalCycle Y.orientation zY) :
    ∃ c : singularChains W.carrier 3, IsFundamentalCycle W.orientation c ∧
      singularBoundary W.carrier 2 c =
        pushChain (outInclusion W) 2 zY - pushChain (inInclusion W) 2 zX := by
  obtain ⟨c, hc, e⟩ := W.exists_isFundamentalCycle_boundary_eq_zsmul hX hY
  exact ⟨c, hc, e.trans (by norm_num)⟩

end Surfaces

end Canon.Bordism

end
