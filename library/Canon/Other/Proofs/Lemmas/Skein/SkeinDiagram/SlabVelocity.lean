import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabMove

/-!
# The velocities of the moved strands

Inside the slab a moved strand runs in the direction of the scaled strand of the family, and on
and outside the two levels its velocity does not change.

## Main results

* `Canon.SkeinDiagram.exists_velocity_slabBand`, `Canon.SkeinDiagram.velocity_slabBand_eq_self`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Z' : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ} {δ a b : ℝ}
  {U : SkeinDiagram X' Z'}

omit [FiniteDimensional ℝ E] in
/-- Where a family parametrised by height is on a face, it has the same velocity at all times. -/
lemma IsDiagramFamily.velocity_end_fixed [T2Space S] (hf : IsDiagramFamily T loop edge coupon)
    (hn : IsHeightParametrised edge δ) {σ : (hf.member 0).graph.Strand} {u : ℝ}
    (hu : u ∈ (hf.member 0).graph.domain σ)
    (hface : ((hf.member 0).graph.curve σ u).2 = 0 ∨ ((hf.member 0).graph.curve σ u).2 = 1)
    (s : ℝ) :
    ((hf.member s).graph.velocity σ u : E × ℝ) = (hf.member 0).graph.velocity σ u ∧
      (hf.member s).graph.curve σ u = (hf.member 0).graph.curve σ u := by
  obtain ⟨i, bb, rfl, rfl, -⟩ := (hf.member 0).exists_free_of_height_eq hu hface
  obtain ⟨j, hj⟩ := hf.end_fixed i bb rfl hface
  refine ⟨?_, Prod.ext ((hj s).2.1.trans (hj 0).2.1.symm) ((hj s).1.trans (hj 0).1.symm)⟩
  obtain ⟨-, -, -, r, -, hv⟩ := (hj s).2
  obtain ⟨-, -, -, r', -, hv'⟩ := (hj 0).2
  refine Prod.ext ((congrArg Prod.fst hv).trans (congrArg Prod.fst hv').symm) ?_
  refine (velocity_snd (T := hf.member s) (Sum.inr i) hu).trans (Eq.trans ?_
    (velocity_snd (T := hf.member 0) (Sum.inr i) hu).symm)
  refine Filter.EventuallyEq.derivWithin_eq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Icc_mem_nhds (sub_lt_self ((bb : ℕ) : ℝ) hn.1) (lt_add_of_pos_right _ hn.1))] with x hx hx'
    have hd : |x - ((bb : ℕ) : ℝ)| ≤ δ :=
      abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    exact (hn.2.2 i bb _ rfl hface s x hx hd).trans (hn.2.2 i bb _ rfl hface 0 x hx hd).symm
  · exact (hj s).1.trans (hj 0).1.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The velocity of a scaled curve. -/
lemma mfderivWithin_slabScale_comp {c : ℝ → S × ℝ} {D : Set ℝ} {u : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) c D u) (hD : UniqueDiffWithinAt ℝ D u) :
    (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (slabScale a b ∘ c) D u (1 : ℝ) : E × ℝ) =
      ((mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) c D u (1 : ℝ) : E × ℝ).1,
        (b - a) * (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) c D u (1 : ℝ) : E × ℝ).2) := by
  rw [mfderiv_comp_mfderivWithin u (contMDiff_slabScale.mdifferentiableAt (by simp)) hc
    hD.uniqueMDiffWithinAt]
  exact mfderiv_slabScale (c u) (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) c D u (1 : ℝ))

variable (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
include hf h

omit [FiniteDimensional ℝ E] in
/-- At first the velocities are those of the diagram. -/
lemma velocity_slabBand_zero {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e) :
    (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b e (0, u)).proj)
        (U.graph.domain e) t (1 : ℝ) : E × ℝ) = U.graph.velocity e t := by
  rw [mfderivWithin_congr (f₁ := fun u => (slabBand hf U a b e (0, u)).proj)
    (f := U.graph.curve e) (fun u hu => congrArg Bundle.TotalSpace.proj (slabBand_zero hf h hu))
    (congrArg Bundle.TotalSpace.proj (slabBand_zero hf h ht))]
  rfl

omit [FiniteDimensional ℝ E] in
/-- On and outside the levels the velocities stay. -/
theorem velocity_slabBand_eq_self [T2Space S] (hn : IsHeightParametrised edge δ)
    {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e)
    (hh : (U.graph.curve e t).2 ∉ Ioo a b) (s : ℝ) :
    (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b e (s, u)).proj)
        (U.graph.domain e) t (1 : ℝ) : E × ℝ) = U.graph.velocity e t := by
  by_cases hI : (U.graph.curve e t).2 ∈ Icc a b
  swap
  · rw [Filter.EventuallyEq.mfderivWithin_eq_of_mem (f := U.graph.curve e) ?_ ht]
    · rfl
    filter_upwards [(continuous_snd.continuousAt.comp_continuousWithinAt
      ((U.graph.contMDiffOn_curve e) t ht).continuousWithinAt).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hI), self_mem_nhdsWithin] with u hu hud
    exact congrArg Bundle.TotalSpace.proj (slabBand_eq_self hf h hud hu s)
  obtain ⟨i, bb, h₀, j, Φ, w, -, -, -, hΦ, hout, hw, hw₀, hev⟩ :=
    exists_param_level hf h hn ht (by
      rcases hI.1.eq_or_lt with h' | h'
      · exact .inl h'.symm
      · exact .inr (hI.2.eq_or_lt.resolve_right fun h'' => hh ⟨h', h''⟩))
  obtain ⟨hδ, -, -⟩ := id hn
  set g : ℝ → ℝ → S × ℝ := fun r x => slabScale a b (Φ (r, x)).proj
  have hgd : ∀ r, MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (g r) (Iic δ) (w t) := fun r => by
    have hincl : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : ℝ => (r, x) :=
      (contDiff_prodMk_right r).contMDiff
    have hs : ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (g r) (Iic δ) :=
      contMDiff_slabScale.comp_contMDiffOn ((Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
        (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).comp_contMDiffOn
          (hΦ.comp hincl.contMDiffOn fun x hx => ⟨mem_univ _, hx⟩))
    exact (hs (w t) (hev.self_of_nhdsWithin ht).1).mdifferentiableWithinAt (by simp)
  have hvel : ∀ r, (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b e (r, u)).proj)
      (U.graph.domain e) t (1 : ℝ) : E × ℝ) = derivWithin w (U.graph.domain e) t •
        (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (g r) (Iic δ) (w t) (1 : ℝ) : E × ℝ) := fun r => by
    refine mfderivWithin_curve_of_eventuallyEq (hgd r)
      ((contMDiffWithinAt_iff_contDiffWithinAt.1 hw).differentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (U.graph.uniqueMDiffOn_domain e t ht)) ht ?_
    filter_upwards [hev] with u hu
    exact ⟨hu.1, congrArg Bundle.TotalSpace.proj (hu.2 r)⟩
  have hline : ∀ r, (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (g r) (Iic δ) (w t) (1 : ℝ) : E × ℝ) =
      mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (g 0) (Iic 0) (w t) (1 : ℝ) := fun r => by
    have hsub : Iic (0 : ℝ) ⊆ Iic δ := Iic_subset_Iic.2 hδ.le
    have hu0 : UniqueMDiffWithinAt 𝓘(ℝ) (Iic (0 : ℝ)) (w t) :=
      (uniqueDiffOn_Iic 0).uniqueMDiffOn _ (by rw [hw₀]; exact self_mem_Iic)
    rw [← mfderivWithin_subset hsub hu0 (hgd r)]
    have heq : ∀ x ∈ Iic (0 : ℝ), g r x = g 0 x := fun x hx => by
      simp only [g, hout r x hx, hout 0 x hx]
    rw [mfderivWithin_congr heq (heq _ (by rw [hw₀]; exact self_mem_Iic))]
    rfl
  exact (hvel s).trans ((congrArg (derivWithin w (U.graph.domain e) t • ·)
    ((hline s).trans (hline 0).symm)).trans ((hvel 0).symm.trans (velocity_slabBand_zero hf h ht)))

omit [FiniteDimensional ℝ E] in
/-- In the slab a moved strand runs along the scaled strand of the family. -/
theorem exists_velocity_slabBand [T2Space S] (hn : IsHeightParametrised edge δ)
    {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e)
    (hh : (U.graph.curve e t).2 ∈ Icc a b) :
    ∃ σ, ∃ u ∈ (hf.member 0).graph.domain σ,
      slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t ∧
        (hf.member 0).graph.strandColour σ = U.graph.strandColour e ∧
        ∀ s, ∃ d : ℝ, 0 < d ∧
          (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun x => (slabBand hf U a b e (s, x)).proj)
              (U.graph.domain e) t (1 : ℝ) : E × ℝ) =
            d • (((hf.member s).graph.velocity σ u : E × ℝ).1,
              (b - a) * ((hf.member s).graph.velocity σ u : E × ℝ).2) := by
  obtain ⟨σ, u, hu, hb, hcol, r, hr, hv⟩ := h.exists_strand ht hh
  have hc : slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t :=
    congrArg Bundle.TotalSpace.proj hb
  rw [show (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) ((hf.member 0).graph.curve σ u)
    ((hf.member 0).graph.velocity σ u) : E × ℝ) = _ from mfderiv_slabScale _ _] at hv
  refine ⟨σ, u, hu, hc, hcol, fun s => ?_⟩
  by_cases hi : (U.graph.curve e t).2 ∈ Ioo a b
  swap
  · refine ⟨r, hr, ?_⟩
    rw [velocity_slabBand_eq_self hf h hn ht hi s, hv]
    have hface : ((hf.member 0).graph.curve σ u).2 = 0 ∨ ((hf.member 0).graph.curve σ u).2 = 1 := by
      have hI := (slabScale_snd_mem_Icc_iff h.lt _).1 (hc.symm ▸ hh)
      have hni := fun hm => hi (hc ▸ (slabScale_snd_mem_Ioo_iff h.lt _).2 hm)
      rcases hI.1.eq_or_lt with h' | h'
      · exact .inl h'.symm
      · exact .inr (hI.2.eq_or_lt.resolve_right fun h'' => hni ⟨h', h''⟩)
    rw [(hf.velocity_end_fixed hn hu hface s).1]
    rfl
  obtain ⟨v, hv₀, hvs, hev⟩ := exists_param_inner hf h ht hi hu hc
  set d := derivWithin v (U.graph.domain e) t
  have hvel : ∀ s', (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun x => (slabBand hf U a b e (s', x)).proj)
      (U.graph.domain e) t (1 : ℝ) : E × ℝ) = d • (((hf.member s').graph.velocity σ u : E × ℝ).1,
        (b - a) * ((hf.member s').graph.velocity σ u : E × ℝ).2) := fun s' => by
    have hu' : u ∈ (hf.member s').graph.domain σ := hu
    have hcm : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) ((hf.member s').graph.curve σ)
        ((hf.member s').graph.domain σ) u :=
      (((hf.member s').graph.contMDiffOn_curve σ) u hu').mdifferentiableWithinAt (by simp)
    have hD := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
      ((hf.member s').graph.uniqueMDiffOn_domain σ u hu')
    have hg : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ))
        (slabScale a b ∘ (hf.member s').graph.curve σ) ((hf.member s').graph.domain σ) (v t) :=
      hv₀.symm ▸ (contMDiff_slabScale.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt u
        hcm
    rw [mfderivWithin_curve_of_eventuallyEq hg
      ((contMDiffWithinAt_iff_contDiffWithinAt.1 hvs).differentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (U.graph.uniqueMDiffOn_domain e t ht)) ht ?_,
      hv₀, mfderivWithin_slabScale_comp hcm hD]
    · rfl
    filter_upwards [hev] with x hx
    exact ⟨hx.1, (congrArg Bundle.TotalSpace.proj (slabBand_eq hf h hx.1 hx.2 s') :)⟩
  refine ⟨d, ?_, hvel s⟩
  have h0 := (hvel 0).symm.trans ((velocity_slabBand_zero hf h ht).trans hv)
  suffices d = r from this ▸ hr
  refine smul_left_injective ℝ (fun he => ?_) h0
  have hne := ((hf.member 0).graph.linearIndependent_band σ hu).ne_zero 0
  refine hne (Prod.ext (congrArg Prod.fst he :) ?_)
  exact (mul_eq_zero.1 (congrArg Prod.snd he :)).resolve_left (sub_ne_zero.2 h.lt.ne')

end Canon.SkeinDiagram

end
