import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Graphs with one picture in a region

Two ribbon graphs with one picture in a region have the same points, framed strands and coupons
there, and, if the region is open, the same free ends: a free end of either is a free end of the
other, at the same place of the arc, with the same framing and colour and the same direction.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strand_of_restrict_eq`, `exists_coupon_of_restrict_eq`,
  `mem_image_of_restrict_eq`;
* `Canon.EmbeddedRibbonGraph.exists_free_end_of_restrict_eq`;
* `Canon.EmbeddedRibbonGraph.exists_endEquiv_of_restrict_eq`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

open Skein (RibbonPicture RibbonPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {G T : EmbeddedRibbonGraph κ Coupon I M} {U : Set M}

omit [T2Space M] in
/-- A function with values in the unit interval and positive derivative within the parameters of
a strand takes an end value only at the same end of an arc. -/
private lemma eq_end_of_derivWithin_pos {ψ : ℝ → ℝ} {e : G.Strand} {t : ℝ} (b : Fin 2)
    (ht : t ∈ G.domain e) (hψ : DifferentiableWithinAt ℝ ψ (G.domain e) t)
    (hpos : 0 < derivWithin ψ (G.domain e) t) (hend : ψ t = ((b : ℕ) : ℝ))
    (hev : ∀ᶠ t' in 𝓝[G.domain e] t, ψ t' ∈ Icc (0 : ℝ) 1) :
    ∃ i, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) := by
  set side : Set ℝ := if b = 0 then Iio t else Ioi t with hside
  have hts : t ∉ side := by rw [hside]; split_ifs <;> simp
  have hnot : ∀ᶠ t' in 𝓝[G.domain e ∩ side] t, False := by
    filter_upwards [nhdsWithin_mono t (fun y (hy : y ∈ G.domain e ∩ side) =>
        (⟨hy.1, fun h : y = t => hts (h ▸ hy.2)⟩ : y ∈ G.domain e \ {t}))
        ((hasDerivWithinAt_iff_tendsto_slope.1 hψ.hasDerivWithinAt).eventually
          (Ioi_mem_nhds hpos)),
      nhdsWithin_mono t inter_subset_left hev,
      self_mem_nhdsWithin] with t' hs hI ht'
    have hs' : 0 < slope ψ t t' := hs
    rw [slope_def_field, hend] at hs'
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
    · have ht0 : t' < t := by simpa [hside] using ht'.2
      refine hs'.not_ge (div_nonpos_of_nonneg_of_nonpos ?_ (by linarith))
      simpa using hI.1
    · have ht1 : t < t' := by simpa [hside] using ht'.2
      refine hs'.not_ge (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
      simpa using hI.2
  have hmem : G.domain e ∩ side ∉ {A : Set ℝ | t ∈ closure A} := fun h =>
    (mem_closure_iff_nhdsWithin_neBot.1 h).ne (eventually_false_iff_eq_bot.1 hnot)
  rcases e with i | i
  · refine (hmem ?_).elim
    show t ∈ closure (univ ∩ side)
    rw [hside]
    split_ifs <;> simp
  refine ⟨i, rfl, ?_⟩
  change t ∈ Icc (0 : ℝ) 1 at ht
  by_contra hne
  refine hmem ?_
  show t ∈ closure (Icc (0 : ℝ) 1 ∩ side)
  rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
  · have h0 : 0 < t := ht.1.lt_of_ne' (by simpa using hne)
    rw [hside, if_pos rfl]
    refine closure_mono (show Ioo 0 t ⊆ Icc 0 1 ∩ Iio t from fun y hy =>
      ⟨⟨hy.1.le, hy.2.le.trans ht.2⟩, hy.2⟩) ?_
    rw [closure_Ioo h0.ne]
    exact right_mem_Icc.2 h0.le
  · have h1 : t < 1 := ht.2.lt_of_ne (by simpa using hne)
    rw [hside, if_neg (by decide)]
    refine closure_mono (show Ioo t 1 ⊆ Icc 0 1 ∩ Ioi t from fun y hy =>
      ⟨⟨ht.1.trans hy.1.le, hy.2.le⟩, hy.1⟩) ?_
    rw [closure_Ioo h1.ne]
    exact left_mem_Icc.2 h1.le

variable (h : (RibbonPicture.ofGraph G).restrict U = (RibbonPicture.ofGraph T).restrict U)

include h

omit [T2Space M] in
/-- A strand point in a region where two graphs have one picture is one of a strand of both, with
one framing, colour and direction. -/
theorem exists_strand_of_restrict_eq (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e)
    (hm : G.curve e t ∈ U) :
    ∃ (e' : T.Strand) (t' : ℝ), t' ∈ T.domain e' ∧ T.band e' t' = G.band e t ∧
      T.curve e' t' = G.curve e t ∧ T.strandColour e' = G.strandColour e ∧
      ∃ c : ℝ, 0 < c ∧ (G.velocity e t : E) = c • T.velocity e' t' := by
  obtain ⟨⟨e', t', ht', c, hc, hq⟩, -⟩ := (congrArg RibbonPicture.ribbons h).subset
    (show ((G.band e t, ⟨G.curve e t, (1 : ℝ) • G.velocity e t⟩, G.strandColour e) :
      RibbonPoint κ I M) ∈ _ from ⟨⟨_, t, ht, 1, one_pos, rfl⟩, hm⟩)
  have hb : T.band e' t' = G.band e t := (congrArg (fun d : RibbonPoint κ I M => d.1) hq).symm
  exact ⟨e', t', ht', hb, congrArg Bundle.TotalSpace.proj hb,
    (congrArg (fun d : RibbonPoint κ I M => d.2.2) hq).symm, c, hc,
    (one_smul ℝ (G.velocity e t : E)).symm.trans
      (congrArg (fun d : RibbonPoint κ I M => (d.2.1.2 : E)) hq)⟩

omit [T2Space M] in
/-- A coupon that meets a region where two graphs have one picture is a coupon of both. -/
theorem exists_coupon_of_restrict_eq (c : Fin G.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hm : G.coupon c p ∈ U) :
    ∃ c', T.label c' = G.label c ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c' q = G.coupon c q := by
  obtain ⟨⟨c', hc'⟩, -⟩ := (congrArg RibbonPicture.coupons h).subset
    (show ((fun x : Icc (0 : ℝ × ℝ) 1 => G.coupon c x), G.label c) ∈ _ from
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩)
  exact ⟨c', congrArg Prod.snd hc', fun q hq => congrFun (congrArg Prod.fst hc') ⟨q, hq⟩⟩

omit [T2Space M] in
/-- Graphs with one picture in a region cover the same points there. -/
theorem mem_image_of_restrict_eq {z : M} (hz : z ∈ G.image) (hm : z ∈ U) : z ∈ T.image := by
  rcases hz with hz | hz
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨e', t', ht', -, hc, -⟩ := exists_strand_of_restrict_eq h e ht hm
    exact .inl (mem_iUnion.2 ⟨e', t', ht', hc⟩)
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨c', -, hc'⟩ := exists_coupon_of_restrict_eq h c hp hm
    exact .inr (mem_iUnion.2 ⟨c', p, hp, hc' p hp⟩)

variable (hU : IsOpen U)

include hU
/-- **A free end in an open set where two graphs have one picture is a free end of both**, with
one framing, colour and direction. -/
theorem exists_free_end_of_restrict_eq {j : Fin T.numEdges} {b : Fin 2} {m : Fin T.numEnds}
    (he : T.endpoint (j, b) = Sum.inr m) (hm : (T.edge j ((b : ℕ) : ℝ)).proj ∈ U) :
    ∃ i k, G.endpoint (i, b) = Sum.inr k ∧ G.edge i ((b : ℕ) : ℝ) = T.edge j ((b : ℕ) : ℝ) ∧
      G.edgeColour i = T.edgeColour j ∧
      ∃ c : ℝ, 0 < c ∧ (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E) =
        c • T.velocity (Sum.inr j) ((b : ℕ) : ℝ) := by
  set p : ℝ := ((b : ℕ) : ℝ)
  have hp : p ∈ T.domain (Sum.inr j) := by
    show p ∈ Icc (0 : ℝ) 1
    fin_cases b <;> simp [p]
  obtain ⟨e, t, ht, hband', hcurve, hcol, c, hc, hv⟩ :=
    exists_strand_of_restrict_eq h.symm (Sum.inr j) hp hm
  -- near the end the strand of one runs along that of the other
  obtain ⟨L, N, hN, hpN, hL, hLp, honly⟩ := T.exists_localParameter (Sum.inr j) hp
  have hgc := (G.contMDiffOn_curve e) t ht
  set ψ : ℝ → ℝ := fun u => L (G.curve e u)
  have hψt : ψ t = p := by
    show L (G.curve e t) = p
    rw [hcurve]
    exact hLp.self_of_nhdsWithin hp
  have hψ : DifferentiableWithinAt ℝ ψ (G.domain e) t :=
    ((hL.contMDiffAt (hN.mem_nhds (hcurve.symm ▸ hpN))).comp_contMDiffWithinAt t
      hgc).contDiffWithinAt.differentiableWithinAt (by simp)
  have hev : ∀ᶠ u in 𝓝[G.domain e] t,
      ψ u ∈ Icc (0 : ℝ) 1 ∧ G.curve e u = T.curve (Sum.inr j) (ψ u) := by
    filter_upwards [hgc.continuousWithinAt.preimage_mem_nhdsWithin
      ((hU.inter hN).mem_nhds ⟨hcurve.symm ▸ hm, hcurve.symm ▸ hpN⟩), self_mem_nhdsWithin]
      with u hu hud
    obtain ⟨e', t', ht', -, hcu, -⟩ := exists_strand_of_restrict_eq h e hud hu.1
    obtain ⟨-, h1, h2⟩ := honly e' t' ht' (hcu.symm ▸ hu.2)
    rw [hcu] at h1 h2
    exact ⟨h1, hcu.symm.trans (congrArg Bundle.TotalSpace.proj h2).symm⟩
  have hvel : (G.velocity e t : E) =
      derivWithin ψ (G.domain e) t • (T.velocity (Sum.inr j) p : E) := by
    have := mfderivWithin_curve_of_eventuallyEq (I := I) (γ := G.curve e) (g := T.curve (Sum.inr j))
      (T := Icc 0 1) (((T.contMDiffOn_curve (Sum.inr j)) _ (hψt ▸ hp)).mdifferentiableWithinAt
        (by simp)) hψ (G.uniqueMDiffOn_domain e t ht).uniqueDiffWithinAt ht hev
    rw [hψt] at this
    exact this
  have hd : derivWithin ψ (G.domain e) t = c⁻¹ := by
    refine smul_left_injective ℝ ((T.linearIndependent_band _ hp).ne_zero (0 : Fin 2)) ?_
    show derivWithin ψ (G.domain e) t • (T.velocity (Sum.inr j) p : E) = c⁻¹ • _
    rw [← hvel]
    show (G.velocity e t : E) = c⁻¹ • (T.velocity (Sum.inr j) p : E)
    rw [hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  obtain ⟨i, rfl, rfl⟩ := eq_end_of_derivWithin_pos b ht hψ (hd ▸ inv_pos.2 hc) hψt
    (hev.mono fun u hu => hu.1)
  rcases hk : G.endpoint (i, b) with ⟨q, r⟩ | k
  swap
  · exact ⟨i, k, hk, hband', hcol, c⁻¹, inv_pos.2 hc, hd ▸ hvel⟩
  -- a coupon of one at the end would be one of the other
  have hcq : G.coupon q ((G.label q).portPoint r) = T.curve (Sum.inr j) p :=
    ((G.attached i b q r hk).2.2.1).symm.trans hcurve
  have hr : (G.label q).portPoint r ∈ Icc (0 : ℝ × ℝ) 1 :=
    Skein.RibbonLinking.portPoint_mem _ r
  obtain ⟨q', -, hq'⟩ := exists_coupon_of_restrict_eq h q hr (hcq.symm ▸ hm)
  exact absurd ⟨_, hr, (hq' _ hr).trans hcq⟩ (T.end_notMem_coupon j b m he q')

/-- **Graphs with one picture in an open set that holds all free ends of both have the same free
ends**, with the same framings, colours and directions. -/
theorem exists_endEquiv_of_restrict_eq
    (hG : ∀ i b k, G.endpoint (i, b) = Sum.inr k → (G.edge i ((b : ℕ) : ℝ)).proj ∈ U)
    (hT : ∀ j b m, T.endpoint (j, b) = Sum.inr m → (T.edge j ((b : ℕ) : ℝ)).proj ∈ U) :
    ∃ σ : Fin G.numEnds ≃ Fin T.numEnds, ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      ∃ j, T.endpoint (j, b) = Sum.inr (σ k) ∧
        T.edge j ((b : ℕ) : ℝ) = G.edge i ((b : ℕ) : ℝ) ∧ T.edgeColour j = G.edgeColour i ∧
        ∃ c : ℝ, 0 < c ∧ (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E) =
          c • T.velocity (Sum.inr j) ((b : ℕ) : ℝ) := by
  have hends : ∀ (X : EmbeddedRibbonGraph κ Coupon I M) k,
      ∃ i b, X.endpoint (i, b) = Sum.inr k := fun X k =>
    ⟨_, _, (Prod.eta (X.endpoint.symm (Sum.inr k))).symm ▸ X.endpoint.apply_symm_apply _⟩
  -- the place of a free end determines it
  have huniq : ∀ (X : EmbeddedRibbonGraph κ Coupon I M) {i i' : Fin X.numEdges} {b b' : Fin 2}
      {k k'}, X.endpoint (i, b) = Sum.inr k → X.endpoint (i', b') = Sum.inr k' →
      (X.edge i ((b : ℕ) : ℝ)).proj = (X.edge i' ((b' : ℕ) : ℝ)).proj → k = k' := by
    intro X i i' b b' k k' hk hk' heq
    have hmem : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by
      fin_cases b <;> simp
    obtain ⟨rfl, hbb⟩ := Prod.mk.inj (X.injOn_edge (x₁ := (i, ((b : ℕ) : ℝ)))
      (x₂ := (i', ((b' : ℕ) : ℝ))) (hmem b) (hmem b') heq)
    obtain rfl : b = b' := Fin.ext (by exact_mod_cast hbb)
    exact Sum.inr_injective (hk.symm.trans hk')
  choose i b hib using hends G
  choose j m hjm hband hcol c hc hvel using fun k =>
    exists_free_end_of_restrict_eq h.symm hU (hib k) (hG _ _ _ (hib k))
  have hbij : Bijective m := by
    refine ⟨fun k k' hkk => huniq G (hib k) (hib k') ?_, fun n => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (T.endpoint.injective
        ((hjm k).trans ((congrArg Sum.inr hkk).trans (hjm k').symm)))
      rw [← congrArg Bundle.TotalSpace.proj (hband k), ← congrArg Bundle.TotalSpace.proj (hband k'),
        h1, h2]
    · obtain ⟨j', b', hn⟩ := hends T n
      obtain ⟨i', k, hk, hbk, -⟩ := exists_free_end_of_restrict_eq h hU hn (hT _ _ _ hn)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (G.endpoint.injective (hk.trans (hib k).symm))
      exact ⟨k, huniq T (hjm k) hn (congrArg Bundle.TotalSpace.proj ((hband k).trans hbk))⟩
  refine ⟨Equiv.ofBijective m hbij, fun i' b' k hk => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (G.endpoint.injective (hk.trans (hib k).symm))
  refine ⟨j k, hjm k, hband k, hcol k, (c k)⁻¹, inv_pos.2 (hc k), ?_⟩
  rw [hvel k, smul_smul, inv_mul_cancel₀ (hc k).ne', one_smul]

end Canon.EmbeddedRibbonGraph

end
