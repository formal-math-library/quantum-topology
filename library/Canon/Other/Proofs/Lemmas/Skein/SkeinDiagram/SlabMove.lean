import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Incidence
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Junction
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabCopy

/-!
# Moving the part of a diagram in a slab

When the part of a diagram in a slab is the first member of a family, the strands and coupons of
the diagram move with the family inside the slab and stand still outside. When the family is
parametrised by height near the faces the moved strands are smooth, also at the two levels.

## Main definitions

* `Canon.SkeinDiagram.slabBand`, `Canon.SkeinDiagram.slabCoupon`.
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

open scoped Classical in
/-- The strands of `U` moved by the family in the slab. -/
def slabBand (hf : IsDiagramFamily T loop edge coupon) (U : SkeinDiagram X' Z') (a b : ℝ)
    (e : U.graph.Strand) (p : ℝ × ℝ) : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) :=
  if h : ∃ x : (hf.member 0).graph.Strand × ℝ, x.2 ∈ (hf.member 0).graph.domain x.1 ∧
      slabScale a b ((hf.member 0).graph.curve x.1 x.2) = U.graph.curve e p.2 then
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b)
      ((hf.member p.1).graph.band h.choose.1 h.choose.2)
  else U.graph.band e p.2

open scoped Classical in
/-- The coupons of `U` moved by the family in the slab. -/
def slabCoupon (hf : IsDiagramFamily T loop edge coupon) (U : SkeinDiagram X' Z') (a b : ℝ)
    (c : Fin U.graph.numCoupons) (p : ℝ × (ℝ × ℝ)) : S × ℝ :=
  if h : ∃ c₀, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      U.graph.coupon c q = slabScale a b ((hf.member 0).graph.coupon c₀ q) then
    slabScale a b (coupon h.choose p)
  else U.graph.coupon c p.2

variable (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
include hf

omit [FiniteDimensional ℝ E] in
/-- The strands of the family are smooth in time and parameter. -/
lemma contMDiffOn_member_band (σ : (hf.member 0).graph.Strand) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞
      (fun p : ℝ × ℝ => (hf.member p.1).graph.band σ p.2)
      (univ ×ˢ (hf.member 0).graph.domain σ) := by
  rcases σ with i | i
  exacts [(hf.smooth_loop i).contMDiffOn, hf.smooth_edge i]

omit [FiniteDimensional ℝ E] in
/-- Parameters of one point of the family at one time give one point at all times. -/
lemma band_member_eq {σ σ' : (hf.member 0).graph.Strand} {u u' : ℝ}
    (hu : u ∈ (hf.member 0).graph.domain σ) (hu' : u' ∈ (hf.member 0).graph.domain σ') {s₀ : ℝ}
    (he : (hf.member s₀).graph.curve σ u = (hf.member s₀).graph.curve σ' u') (s : ℝ) :
    (hf.member s).graph.band σ u = (hf.member s).graph.band σ' u' := by
  obtain ⟨rfl, k, rfl, hk, -⟩ := (hf.member s₀).graph.exists_shift_of_curve_eq hu hu' he
  rcases σ with i | i
  · exact ((hf.member s).graph.band_inl_add_int i u k).symm
  · rw [hk i rfl, Int.cast_zero, add_zero]

include h

omit [FiniteDimensional ℝ E] in
/-- Over a point of the family the diagram moves as its image. -/
lemma slabBand_eq {σ : (hf.member 0).graph.Strand} {u : ℝ}
    (hu : u ∈ (hf.member 0).graph.domain σ) {e : U.graph.Strand} {t : ℝ}
    (he : slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t) (s : ℝ) :
    slabBand hf U a b e (s, t) = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b)
      ((hf.member s).graph.band σ u) := by
  have hex : ∃ x : (hf.member 0).graph.Strand × ℝ, x.2 ∈ (hf.member 0).graph.domain x.1 ∧
      slabScale a b ((hf.member 0).graph.curve x.1 x.2) = U.graph.curve e t := ⟨(σ, u), hu, he⟩
  rw [slabBand, dif_pos hex]
  exact congrArg _ (band_member_eq hf hex.choose_spec.1 hu
    (slabScale_injective h.lt (hex.choose_spec.2.trans he.symm)) s)

omit [FiniteDimensional ℝ E] in
/-- Outside the slab the diagram stands still. -/
lemma slabBand_eq_self {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e)
    (hh : (U.graph.curve e t).2 ∉ Icc a b) (s : ℝ) :
    slabBand hf U a b e (s, t) = U.graph.band e t := by
  rw [slabBand, dif_neg fun ⟨x, hx, he⟩ => hh ((h.mem_iff_exists ht).2 ⟨x.1, x.2, hx, he⟩)]

omit [FiniteDimensional ℝ E] in
/-- At first nothing has moved. -/
lemma slabBand_zero {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e) :
    slabBand hf U a b e (0, t) = U.graph.band e t := by
  by_cases hh : (U.graph.curve e t).2 ∈ Icc a b
  · obtain ⟨σ, u, hu, hb, -⟩ := h.exists_strand ht hh
    rw [slabBand_eq hf h hu (congrArg Bundle.TotalSpace.proj hb), hb]
  · exact slabBand_eq_self hf h ht hh 0

omit [FiniteDimensional ℝ E] in
/-- Points inside the slab stay inside, the others stand still. -/
lemma slabBand_cases [T2Space S] {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e) (s : ℝ) :
    ((U.graph.curve e t).2 ∈ Ioo a b ∧ (slabBand hf U a b e (s, t)).proj.2 ∈ Ioo a b) ∨
      ((U.graph.curve e t).2 ∉ Ioo a b ∧ slabBand hf U a b e (s, t) = U.graph.band e t) := by
  by_cases hh : (U.graph.curve e t).2 ∈ Icc a b
  swap
  · exact .inr ⟨fun hm => hh (Ioo_subset_Icc_self hm), slabBand_eq_self hf h ht hh s⟩
  obtain ⟨σ, u, hu, hb, -⟩ := h.exists_strand ht hh
  have hc : slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t :=
    congrArg Bundle.TotalSpace.proj hb
  rw [slabBand_eq hf h hu hc, ← hc]
  by_cases hi : ((hf.member 0).graph.curve σ u).2 ∈ Ioo (0 : ℝ) 1
  · exact .inl ⟨(slabScale_snd_mem_Ioo_iff h.lt _).2 hi,
      (slabScale_snd_mem_Ioo_iff h.lt _).2 ((hf.height_curve_mem_iff σ hu s).2 hi)⟩
  refine .inr ⟨fun hm => hi ((slabScale_snd_mem_Ioo_iff h.lt _).1 hm), ?_⟩
  obtain ⟨η, hη⟩ := (hf.member 0).collar
  have hm := IsCollarWidth.height_mem (T := hf.member 0) hη σ hu
  have hface : ((hf.member 0).graph.curve σ u).2 = 0 ∨ ((hf.member 0).graph.curve σ u).2 = 1 := by
    rcases hm.1.eq_or_lt with h' | h'
    · exact .inl h'.symm
    · exact .inr (hm.2.eq_or_lt.resolve_right fun h'' => hi ⟨h', h''⟩)
  obtain ⟨i, bb, rfl, rfl, -⟩ := (hf.member 0).exists_free_of_height_eq hu hface
  obtain ⟨j, hj⟩ := hf.end_fixed i bb rfl hface
  rw [← hb]
  refine congrArg _ (Bundle.TotalSpace.ext
    (Prod.ext ((hj s).2.1.trans (hj 0).2.1.symm) ((hj s).1.trans (hj 0).1.symm)) (heq_of_eq ?_))
  exact (hj s).2.2.1.trans (hj 0).2.2.1.symm

omit [FiniteDimensional ℝ E] in
/-- Near a point inside the slab the diagram moves with one strand of the family. -/
lemma exists_param_inner [T2Space S] {e : U.graph.Strand} {t₀ : ℝ} (ht₀ : t₀ ∈ U.graph.domain e)
    (hh : (U.graph.curve e t₀).2 ∈ Ioo a b) {σ : (hf.member 0).graph.Strand} {u₀ : ℝ}
    (hu₀ : u₀ ∈ (hf.member 0).graph.domain σ)
    (hc : slabScale a b ((hf.member 0).graph.curve σ u₀) = U.graph.curve e t₀) :
    ∃ v : ℝ → ℝ, v t₀ = u₀ ∧ ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ v (U.graph.domain e) t₀ ∧
      ∀ᶠ t in 𝓝[U.graph.domain e] t₀, v t ∈ (hf.member 0).graph.domain σ ∧
        slabScale a b ((hf.member 0).graph.curve σ (v t)) = U.graph.curve e t := by
  obtain ⟨L, N, hN, hxN, hL, hLev, huniq⟩ :=
    (hf.member 0).graph.exists_localParameter σ hu₀
  set back : S × ℝ → S × ℝ := fun z => (z.1, (z.2 - a) / (b - a))
  have hback : ∀ z, back (slabScale a b z) = z := slabScale_leftInverse h.lt
  have hbacks : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ back := contMDiff_slabUnscale
  have hcont := (U.graph.contMDiffOn_curve e) t₀ ht₀
  have hmem : back (U.graph.curve e t₀) ∈ N := by rw [← hc, hback]; exact hxN
  refine ⟨fun t => L (back (U.graph.curve e t)), ?_,
    (hL.contMDiffAt (hN.mem_nhds hmem)).comp_contMDiffWithinAt t₀
      (hbacks.contMDiffAt.comp_contMDiffWithinAt t₀ hcont), ?_⟩
  · show L (back (U.graph.curve e t₀)) = u₀
    rw [← hc, hback]
    exact hLev.self_of_nhdsWithin hu₀
  filter_upwards [self_mem_nhdsWithin,
    (hbacks.continuous.continuousAt.comp_continuousWithinAt hcont.continuousWithinAt).eventually
      (hN.mem_nhds hmem),
    (continuous_snd.continuousAt.comp_continuousWithinAt hcont.continuousWithinAt).eventually
      (isOpen_Ioo.mem_nhds hh)] with t ht hN' hI
  obtain ⟨σ', u', hu', hb', -⟩ := h.exists_strand ht (Ioo_subset_Icc_self hI)
  have hc' : slabScale a b ((hf.member 0).graph.curve σ' u') = U.graph.curve e t :=
    congrArg Bundle.TotalSpace.proj hb'
  simp only [Function.comp_apply, ← hc', hback] at hN' ⊢
  obtain ⟨rfl, hd, hbd⟩ := huniq σ' u' hu' hN'
  exact ⟨hd, congrArg (slabScale a b) (congrArg Bundle.TotalSpace.proj hbd)⟩

omit [FiniteDimensional ℝ E] in
/-- Near a point on a level of the slab the diagram moves with a continued arc of the family. -/
lemma exists_param_level [T2Space S] (hn : IsHeightParametrised edge δ) {e : U.graph.Strand}
    {t₀ : ℝ} (ht₀ : t₀ ∈ U.graph.domain e) (hh : (U.graph.curve e t₀).2 = a ∨
      (U.graph.curve e t₀).2 = b) :
    ∃ (i : Fin T.graph.numEdges) (bb : Fin 2) (h₀ : ℝ) (j : Fin (if h₀ = 0 then X else Y).size)
      (Φ : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) (w : ℝ → ℝ),
      slabScale a b ((hf.member 0).graph.curve (Sum.inr i) ((bb : ℕ) : ℝ)) = U.graph.curve e t₀ ∧
      (edge i (0, ((bb : ℕ) : ℝ))).proj.2 = h₀ ∧ (h₀ = 0 ∨ h₀ = 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ Φ (univ ×ˢ Iic δ) ∧
      (∀ s, ∀ r ≤ (0 : ℝ), Φ (s, r) = ⟨(((if h₀ = 0 then X else Y).point j).proj,
        h₀ + (1 - 2 * h₀) * r), ((((if h₀ = 0 then X else Y).point j).2 : E), (0 : ℝ))⟩) ∧
      ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ w (U.graph.domain e) t₀ ∧ w t₀ = 0 ∧
      ∀ᶠ t in 𝓝[U.graph.domain e] t₀, w t ≤ δ ∧ ∀ s,
        slabBand hf U a b e (s, t) =
          tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (Φ (s, w t)) := by
  have hab := h.lt
  have hIcc : (U.graph.curve e t₀).2 ∈ Icc a b := by
    rcases hh with hh | hh <;> rw [hh] <;> constructor <;> linarith
  obtain ⟨σ, u₀, hu₀, hb, -⟩ := h.exists_strand ht₀ hIcc
  have hc : slabScale a b ((hf.member 0).graph.curve σ u₀) = U.graph.curve e t₀ :=
    congrArg Bundle.TotalSpace.proj hb
  have hface : ((hf.member 0).graph.curve σ u₀).2 = 0 ∨ ((hf.member 0).graph.curve σ u₀).2 = 1 := by
    have := congrArg Prod.snd hc
    simp only [slabScale] at this
    rcases hh with hh | hh <;> rw [hh] at this
    · exact .inl (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith))
    · exact .inr (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith))
  obtain ⟨i, bb, rfl, rfl, -⟩ := (hf.member 0).exists_free_of_height_eq hu₀ hface
  set h₀ := (edge i (0, ((bb : ℕ) : ℝ))).proj.2 with hh₀def
  have hh₀ : h₀ = 0 ∨ h₀ = 1 := hface
  set Z := if h₀ = 0 then X else Y with hZ
  obtain ⟨j, Φ, hend, hΦ, hΦin, hΦout⟩ := hf.exists_extension hn i bb hh₀def.symm hh₀
  obtain ⟨L, N, hN, hxN, hL, hLev, huniq⟩ :=
    (hf.member 0).graph.exists_localParameter (Sum.inr i) hu₀
  set back : S × ℝ → S × ℝ := fun z => (z.1, (z.2 - a) / (b - a))
  have hback : ∀ z, back (slabScale a b z) = z := slabScale_leftInverse h.lt
  have hbacks : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ back := contMDiff_slabUnscale
  have hcont := (U.graph.contMDiffOn_curve e) t₀ ht₀
  have hmem : back (U.graph.curve e t₀) ∈ N := by rw [← hc, hback]; exact hxN
  set y : ℝ → ℝ := fun t => (back (U.graph.curve e t)).2
  set w : ℝ → ℝ := fun t => (1 - 2 * h₀) * (y t - h₀) with hwdef
  have hwsm : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ w (U.graph.domain e) t₀ :=
    (show ContDiff ℝ ∞ fun r : ℝ => (1 - 2 * h₀) * (r - h₀) by fun_prop
      ).contMDiff.contMDiffAt.comp_contMDiffWithinAt t₀
        (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt t₀
          (hbacks.contMDiffAt.comp_contMDiffWithinAt t₀ hcont))
  have hy₀ : y t₀ = h₀ := by
    show (back (U.graph.curve e t₀)).2 = h₀
    rw [← hc, hback]
    rfl
  have hw₀ : w t₀ = 0 := by simp [hwdef, hy₀]
  refine ⟨i, bb, h₀, j, Φ, w, hc, rfl, hh₀, hΦ, hΦout, hwsm, hw₀, ?_⟩
  obtain ⟨ε, hε, hnear⟩ := h.exists_band_eq_of_near
  have hsq : (1 - 2 * h₀) * (1 - 2 * h₀) = 1 := by rcases hh₀ with h' | h' <;> rw [h'] <;> norm_num
  have hp₀ : (U.graph.curve e t₀).1 = (Z.point j).proj := by
    rw [← hc]
    exact congrArg Prod.fst (hend 0).1
  have hother : ∀ᶠ t in 𝓝[U.graph.domain e] t₀,
      (U.graph.curve e t).1 ∉ (fun k => (Z.point k).proj) '' {k | k ≠ j} := by
    refine (continuous_fst.continuousAt.comp_continuousWithinAt
      hcont.continuousWithinAt).eventually ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨k, hk, he⟩
    exact hk (Z.injective_proj (he.trans hp₀))
  have hLto : ContinuousWithinAt (fun t => L (back (U.graph.curve e t))) (U.graph.domain e) t₀ :=
    ((hL.contMDiffAt (hN.mem_nhds hmem)).comp_contMDiffWithinAt t₀
      (hbacks.contMDiffAt.comp_contMDiffWithinAt t₀ hcont)).continuousWithinAt
  have hL₀ : L (back (U.graph.curve e t₀)) = ((bb : ℕ) : ℝ) := by
    rw [← hc, hback]; exact hLev.self_of_nhdsWithin hu₀
  obtain ⟨hδ, -, hnorm⟩ := id hn
  filter_upwards [self_mem_nhdsWithin, hother,
    (hbacks.continuous.continuousAt.comp_continuousWithinAt hcont.continuousWithinAt).eventually
      (hN.mem_nhds hmem),
    hwsm.continuousWithinAt.eventually (show Ioo (-δ) δ ∈ 𝓝 (w t₀) from
      hw₀ ▸ Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ),
    hwsm.continuousWithinAt.eventually (show Ioo (-(ε / (b - a))) (1 / 2) ∈ 𝓝 (w t₀) from
      hw₀ ▸ Ioo_mem_nhds (neg_lt_zero.2 (div_pos hε (sub_pos.2 hab))) (by norm_num)),
    hLto.eventually (show Ioo (((bb : ℕ) : ℝ) - δ) (((bb : ℕ) : ℝ) + δ) ∈
        𝓝 (L (back (U.graph.curve e t₀))) from hL₀ ▸ Ioo_mem_nhds (by linarith) (by linarith))]
    with t ht hoth hN' hwδ hwε hLδ
  refine ⟨hwδ.2.le, fun s => ?_⟩
  have hyw : y t = h₀ + (1 - 2 * h₀) * w t := by
    rw [show (1 - 2 * h₀) * w t = (1 - 2 * h₀) * (1 - 2 * h₀) * (y t - h₀) by rw [hwdef]; ring, hsq]
    ring
  have hcy : (U.graph.curve e t).2 = a + (b - a) * y t := by
    simp only [y, back]
    field_simp [sub_ne_zero.2 hab.ne']
    ring
  by_cases hin : (U.graph.curve e t).2 ∈ Icc a b
  · obtain ⟨σ', u', hu', hb', -⟩ := h.exists_strand ht hin
    have hc' : slabScale a b ((hf.member 0).graph.curve σ' u') = U.graph.curve e t :=
      congrArg Bundle.TotalSpace.proj hb'
    simp only [Function.comp_apply, ← hc', hback] at hN' hLδ
    obtain ⟨rfl, hd, hbd⟩ := huniq σ' u' hu' hN'
    set u := L ((hf.member 0).graph.curve (Sum.inr i) u')
    have hcu : (hf.member 0).graph.curve (Sum.inr i) u = (hf.member 0).graph.curve (Sum.inr i) u' :=
      congrArg Bundle.TotalSpace.proj hbd
    have hdist : |u - ((bb : ℕ) : ℝ)| ≤ δ := abs_le.2 ⟨by linarith [hLδ.1], by linarith [hLδ.2]⟩
    have hgt := hnorm i bb h₀ rfl hh₀ 0 u hd hdist
    have hyt : y t = (edge i (0, u)).proj.2 := by
      show (back (U.graph.curve e t)).2 = _
      rw [← hc', hback, ← hcu]
      rfl
    have hwt : w t = |u - ((bb : ℕ) : ℝ)| := by
      rw [show w t = (1 - 2 * h₀) * (y t - h₀) from rfl, hyt, hgt,
        show (1 - 2 * h₀) * (h₀ + (1 - 2 * h₀) * |u - ((bb : ℕ) : ℝ)| - h₀) =
          (1 - 2 * h₀) * (1 - 2 * h₀) * |u - ((bb : ℕ) : ℝ)| by ring, hsq, one_mul]
    rw [slabBand_eq hf h hu' hc', hΦin s (w t) ⟨hwt ▸ abs_nonneg _, hwt ▸ hdist⟩]
    refine congrArg _ ((band_member_eq hf hd hu' hcu s).symm.trans ?_)
    show edge i (s, u) = edge i (s, _)
    have hd' : u ∈ Icc (0 : ℝ) 1 := hd
    congr 2
    rw [hwt]
    fin_cases bb
    · simp [abs_of_nonneg hd'.1]
    · simp [abs_of_nonpos (sub_nonpos.2 hd'.2)]
      ring
  · have hw0 : w t < 0 := by
      by_contra hwn
      push Not at hwn
      refine hin ?_
      rw [hcy, hyw]
      rcases hh₀ with h' | h' <;> rw [h'] <;>
        constructor <;> nlinarith [hwε.2, sub_pos.2 hab, hwn]
    have hεw : -ε < (b - a) * w t := by
      have := mul_lt_mul_of_pos_left hwε.1 (sub_pos.2 hab)
      rwa [mul_neg, mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne')] at this
    have hwab : (b - a) * w t < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hab) hw0
    obtain ⟨k, hk, hkb⟩ : ∃ k, (U.graph.curve e t).1 = (Z.point k).proj ∧ U.graph.band e t =
        (⟨((Z.point k).proj, (U.graph.curve e t).2), (((Z.point k).2 : E), (0 : ℝ))⟩ :
          TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) := by
      rcases hh₀ with h' | h'
      · rw [hZ, if_pos h']
        refine (hnear e t ht).1 ?_
        rw [hcy, hyw, h']
        constructor <;> linarith
      · rw [hZ, if_neg (by rw [h']; norm_num)]
        refine (hnear e t ht).2 ?_
        rw [hcy, hyw, h']
        constructor <;> linarith
    obtain rfl : k = j := not_not.1 fun hkj => hoth ⟨k, hkj, hk.symm⟩
    rw [slabBand_eq_self hf h ht hin, hkb, hΦout s (w t) hw0.le, tangentMap_slabScale]
    refine Bundle.TotalSpace.ext (Prod.ext rfl ?_) (heq_of_eq (Prod.ext rfl ?_))
    · show (U.graph.curve e t).2 = a + (b - a) * (h₀ + (1 - 2 * h₀) * w t)
      rw [← hyw, hcy]
    · show (0 : ℝ) = (b - a) * 0
      rw [mul_zero]

omit [FiniteDimensional ℝ E] in
/-- The moved strands are smooth. -/
theorem contMDiffOn_slabBand [T2Space S] (hn : IsHeightParametrised edge δ)
    (e : U.graph.Strand) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (slabBand hf U a b e)
      (univ ×ˢ U.graph.domain e) := by
  rintro ⟨s, t₀⟩ ⟨-, ht₀⟩
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[univ ×ˢ U.graph.domain e] (s, t₀))
      (𝓝[U.graph.domain e] t₀) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.2
  have hlift : ∀ {v : ℝ → ℝ}, ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ v (U.graph.domain e) t₀ →
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, v p.2))
        (univ ×ˢ U.graph.domain e) (s, t₀) := fun hv =>
    (contDiffWithinAt_fst.prodMk ((contMDiffWithinAt_iff_contDiffWithinAt.1 hv).comp (s, t₀)
      contDiffWithinAt_snd fun p hp => hp.2)).contMDiffWithinAt
  have hΛ : ContMDiff (I.prod 𝓘(ℝ)).tangent (I.prod 𝓘(ℝ)).tangent ∞
      (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale (S := S) a b)) :=
    contMDiff_slabScale.contMDiff_tangentMap (by simp)
  by_cases hh : (U.graph.curve e t₀).2 ∈ Icc a b
  swap
  · refine ((U.graph.contMDiffOn_band e t₀ ht₀).comp (s, t₀)
      ((contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Prod.snd) (s, t₀)).contMDiffWithinAt
      fun p hp => hp.2).congr_of_eventuallyEq ?_
      (slabBand_eq_self hf h ht₀ hh s)
    filter_upwards [hsnd.eventually (((continuous_snd.continuousAt.comp_continuousWithinAt
        ((U.graph.contMDiffOn_curve e) t₀ ht₀).continuousWithinAt).eventually
          (isClosed_Icc.isOpen_compl.mem_nhds hh)).and self_mem_nhdsWithin)] with p hp
    exact slabBand_eq_self hf h hp.2 hp.1 p.1
  by_cases hi : (U.graph.curve e t₀).2 ∈ Ioo a b
  · obtain ⟨σ, u₀, hu₀, hb, -⟩ := h.exists_strand ht₀ hh
    obtain ⟨v, -, hv, hev⟩ :=
      exists_param_inner hf h ht₀ hi hu₀ (congrArg Bundle.TotalSpace.proj hb)
    obtain ⟨hv₀, he₀⟩ := hev.self_of_nhdsWithin ht₀
    set A := {p : ℝ × ℝ | p.2 ∈ U.graph.domain e ∧ v p.2 ∈ (hf.member 0).graph.domain σ}
    have hAsub : A ⊆ univ ×ˢ U.graph.domain e := fun p hp => ⟨mem_univ _, hp.1⟩
    have hA : A ∈ 𝓝[univ ×ˢ U.graph.domain e] (s, t₀) := by
      filter_upwards [self_mem_nhdsWithin, hsnd.eventually hev] with p hp hp' using ⟨hp.2, hp'.1⟩
    refine ((hΛ.contMDiffAt.comp_contMDiffWithinAt (s, t₀)
      (((contMDiffOn_member_band hf σ) (s, v t₀) ⟨mem_univ _, hv₀⟩).comp (s, t₀)
        ((hlift hv).mono hAsub) fun p hp =>
          (⟨mem_univ _, hp.2⟩ : (p.1, v p.2) ∈ univ ×ˢ (hf.member 0).graph.domain σ))
      ).congr_of_eventuallyEq ?_
      (slabBand_eq hf h hv₀ he₀ s)).mono_of_mem_nhdsWithin hA
    have hev' : ∀ᶠ p in 𝓝[A] (s, t₀), v p.2 ∈ (hf.member 0).graph.domain σ ∧
        slabScale a b ((hf.member 0).graph.curve σ (v p.2)) = U.graph.curve e p.2 :=
      (hsnd.eventually hev).filter_mono (nhdsWithin_mono _ hAsub)
    filter_upwards [hev'] with p hp
    exact slabBand_eq hf h hp.1 hp.2 p.1
  obtain ⟨i, bb, h₀, j, Φ, w, -, -, -, hΦ, -, hw, hw₀, hev⟩ :=
    exists_param_level hf h hn ht₀ (by
      rcases hh.1.eq_or_lt with h' | h'
      · exact .inl h'.symm
      · exact .inr (hh.2.eq_or_lt.resolve_right fun h'' => hi ⟨h', h''⟩))
  obtain ⟨hwδ, heq⟩ := hev.self_of_nhdsWithin ht₀
  set A := {p : ℝ × ℝ | p.2 ∈ U.graph.domain e ∧ w p.2 ≤ δ}
  have hAsub : A ⊆ univ ×ˢ U.graph.domain e := fun p hp => ⟨mem_univ _, hp.1⟩
  have hA : A ∈ 𝓝[univ ×ˢ U.graph.domain e] (s, t₀) := by
    filter_upwards [self_mem_nhdsWithin, hsnd.eventually hev] with p hp hp' using ⟨hp.2, hp'.1⟩
  refine ((hΛ.contMDiffAt.comp_contMDiffWithinAt (s, t₀)
    ((hΦ (s, w t₀) ⟨mem_univ _, hwδ⟩).comp (s, t₀)
      ((hlift hw).mono hAsub) fun p hp =>
        (⟨mem_univ _, hp.2⟩ : (p.1, w p.2) ∈ univ ×ˢ Iic δ))).congr_of_eventuallyEq ?_
    (heq s)).mono_of_mem_nhdsWithin hA
  have hev' : ∀ᶠ p in 𝓝[A] (s, t₀), w p.2 ≤ δ ∧ ∀ r, slabBand hf U a b e (r, p.2) =
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (Φ (r, w p.2)) :=
    (hsnd.eventually hev).filter_mono (nhdsWithin_mono _ hAsub)
  filter_upwards [hev'] with p hp
  exact hp.2 p.1

end Canon.SkeinDiagram

end
