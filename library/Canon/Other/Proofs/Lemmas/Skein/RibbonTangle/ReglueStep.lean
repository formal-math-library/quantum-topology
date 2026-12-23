import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Reglue

/-!
# An isotopy of a tangle cut out of a closed graph is an isotopy of the graph

When a tangle cut out of a closed graph is moved to another relative to its free ends, the graph
is isotopic to one out of which the other tangle is cut and which is the same outside the image
of the cube.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

namespace RibbonPicture

/-- A picture consists of its parts in a region and outside it. -/
lemma restrict_compl_union_restrict (P : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.restrict Uᶜ).union (P.restrict U) = P := by
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
  · exact ⟨fun h => h.elim (·.1) (·.1),
      fun h => (em (d.framed.proj ∈ U)).elim (fun hU => .inr ⟨h, hU⟩) fun hU => .inl ⟨h, hU⟩⟩
  · refine ⟨fun h => h.elim (·.1) (·.1), fun h => ?_⟩
    let q : Icc (0 : ℝ × ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
    exact (em (c.1 q ∈ U)).elim (fun hU => .inr ⟨h, q, hU⟩) fun hU => .inl ⟨h, q, hU⟩

end RibbonPicture

namespace RibbonTangle.IsCutOut

variable [IsManifold I ∞ M] {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {G G' : Tangle κ Coupon} (h : IsCutOut φ T G) (m : Motion G G')
include h

/-- The differential of a moved coupon over one of the tangle. -/
lemma differential_movedCoupon {c : Fin T.1.numCoupons} {c₀ : Fin G.numCoupons}
    (hc : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q)) (s : ℝ) (p w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) I (fun p => m.movedCoupon φ T c (s, p)) p w : E) =
      mfderiv (𝓡 3) I φ (m.coupon c₀ (s, p))
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => m.coupon c₀ (s, p)) p w) := by
  have he : (fun p => m.movedCoupon φ T c (s, p)) = φ ∘ fun p => m.coupon c₀ (s, p) :=
    funext fun p => h.movedCoupon_eq m hc (s, p)
  rw [he]
  exact DFunLike.congr_fun (mfderiv_comp p (h.smooth.mdifferentiable (by simp) _)
    ((m.contMDiff_coupon_slice c₀ s).mdifferentiableAt (by simp))) w

/-- Every end of the moved graph is attached. -/
lemma isAttached_movedPieces (s : ℝ) (q : Fin T.1.numEdges × Fin 2) :
    (m.movedPieces φ T s).IsAttached q := by
  obtain ⟨i, b⟩ := q
  obtain ⟨⟨c, p⟩, hp⟩ := T.1.exists_endpoint_eq_inl T.2 (i, b)
  refine ⟨⟨c, p⟩, ?_⟩
  exact (h.movedBand_eq_movedCoupon_iff m (e := Sum.inr i) (arcEnd_mem_Icc b)
    ((T.1.label c).portPoint_mem p) s).2 (T.1.attached i b c p hp).2.2.1

/-- The moved pieces are those of a closed graph. -/
lemma isValid_movedPieces [T2Space M] (s : ℝ) : (m.movedPieces φ T s).IsValid where
  isFramedLinkBand :=
    { smooth := fun i => contMDiffOn_univ.1 (h.contMDiffOn_movedBand_slice m (Sum.inl i) s)
      periodic := fun i t => h.movedBand_eq_of_curve_eq m (e := Sum.inl i) (e' := Sum.inl i)
        (mem_univ (t + 1)) (mem_univ t) (congrArg Bundle.TotalSpace.proj
          (show T.1.band (Sum.inl i) (t + 1) = T.1.band (Sum.inl i) t from
            T.1.isFramedLinkBand.periodic i t)) s
      injective := fun i j a b hab => T.1.isFramedLinkBand.injective i j a b
        (h.curve_eq_of_movedBand_eq m (e := Sum.inl i) (e' := Sum.inl j) (mem_univ a) (mem_univ b)
          hab)
      independent := fun i t => by
        have := h.independent_movedBand m (e := Sum.inl i) (mem_univ t) s
        rw [show T.1.domain (Sum.inl i) = univ from rfl] at this
        simp only [mfderivWithin_univ] at this
        exact this }
  smooth_edge i := h.contMDiffOn_movedBand_slice m (Sum.inr i) s
  independent_edge i t ht := h.independent_movedBand m (e := Sum.inr i) ht s
  smooth_coupon c := (h.contMDiff_movedCoupon m c).comp (contDiff_prodMk_right s).contMDiff
  immersed_coupon c p hp := by
    show Injective (differential 𝓘(ℝ, ℝ × ℝ) I (fun p => m.movedCoupon φ T c (s, p)) p)
    rcases h.coupon_cases c with ⟨c₀, -, hc⟩ | hc
    · intro v w hvw
      exact (m.isValid_pieces s).immersed_coupon c₀ p hp (h.immersive _
        ((h.differential_movedCoupon m hc s p v).symm.trans
          (hvw.trans (h.differential_movedCoupon m hc s p w))))
    · rw [funext fun p => h.movedCoupon_eq_self m hc (s, p)]
      exact T.1.immersed_coupon c p hp
  injOn_edge x hx y hy hxy := T.1.injOn_edge hx hy
    (h.curve_eq_of_movedBand_eq m (e := Sum.inr x.1) (e' := Sum.inr y.1) hx hy hxy)
  injOn_coupon x hx y hy hxy := T.1.injOn_coupon hx hy
    (h.coupon_eq_of_movedCoupon_eq m hx hy hxy)
  loop_ne_edge i j a t ht hne := T.1.loop_ne_edge i j a t ht
    (h.curve_eq_of_movedBand_eq m (e := Sum.inl i) (e' := Sum.inr j) (mem_univ a) ht hne)
  loop_notMem_coupon i a c := by
    rintro ⟨p, hp, hne⟩
    exact T.1.loop_notMem_coupon i a c ⟨p, hp, ((h.movedBand_eq_movedCoupon_iff m
      (e := Sum.inl i) (mem_univ a) hp s).1 hne.symm).symm⟩
  edge_notMem_coupon i t ht c := by
    rintro ⟨p, hp, hne⟩
    exact T.1.edge_notMem_coupon i t ht c ⟨p, hp, ((h.movedBand_eq_movedCoupon_iff m
      (e := Sum.inr i) (Ioo_subset_Icc_self ht) hp s).1 hne.symm).symm⟩
  free_notMem q hq := absurd (h.isAttached_movedPieces m s q) hq
  port_used := by
    rintro ⟨c, p⟩
    obtain ⟨⟨i, b⟩, hq⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, p⟩)
    exact ⟨(i, b), (h.movedBand_eq_movedCoupon_iff m (e := Sum.inr i) (arcEnd_mem_Icc b)
      ((T.1.label c).portPoint_mem p) s).2 (T.1.attached i b c p hq).2.2.1⟩
  attached i b c p hp := by
    change Fin T.1.numEdges at i
    change Fin T.1.numCoupons at c
    change (T.1.label c).Port at p
    have hb : ((b : ℕ) : ℝ) ∈ T.1.domain (Sum.inr i) := arcEnd_mem_Icc b
    have hmem := (T.1.label c).portPoint_mem p
    have hat : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) = T.1.coupon c ((T.1.label c).portPoint p) :=
      (h.movedBand_eq_movedCoupon_iff m hb hmem s).1 hp
    obtain ⟨i', b', q, hi, hbb, hq, hpq⟩ := T.1.exists_port_of_curve_eq_coupon hb hmem hat
    obtain rfl : i = i' := Sum.inr_injective hi
    obtain rfl : b = b' := Fin.ext (Nat.cast_injective hbb)
    obtain rfl : p = q := (T.1.label c).portPoint_injective hpq
    obtain ⟨hcol, hdir, -, a, e, hsgn, hae, hv, hfr⟩ := T.1.attached i b c p hq
    refine ⟨hcol, hdir, ?_⟩
    show ∃ a e : ℝ, 0 < (if ((T.1.label c).portEnd p).2 then a else -a) ∧ a * e < 0 ∧
      (mfderivWithin 𝓘(ℝ) I (fun u => (m.movedBand φ T (Sum.inr i) (s, u)).proj)
        (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E) =
        a • differential 𝓘(ℝ, ℝ × ℝ) I (fun p => m.movedCoupon φ T c (s, p))
          ((T.1.label c).portPoint p) (0, 1) ∧
      ((m.movedBand φ T (Sum.inr i) (s, ((b : ℕ) : ℝ))).2 : E) =
        e • differential 𝓘(ℝ, ℝ × ℝ) I (fun p => m.movedCoupon φ T c (s, p))
          ((T.1.label c).portPoint p) (1, 0)
    rcases h.coupon_cases c with ⟨c₀, hlab, hc⟩ | hc
    · have hn : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) ∈ φ '' modelBox :=
        hat ▸ (hc _ hmem).symm ▸ mem_image_of_mem φ (h.coupon_mem c₀ _ hmem)
      obtain ⟨σ, u, hu, heq⟩ := h.covered _ _ hb hn
      have hGc : G.curve σ u = G.coupon c₀ ((T.1.label c).portPoint p) :=
        h.injective (heq.trans (hat.trans (hc _ hmem)))
      have hmc := (m.band_proj_eq_coupon_iff s hu hmem).2 hGc
      obtain ⟨j, b', q, rfl, rfl, hq', hpq'⟩ := (m.tangleAt s).exists_port_of_curve_eq_coupon
        (e := σ) (c := c₀) ((m.domain_tangleAt s σ).symm ▸ hu) hmem
        ((m.curve_tangleAt s σ _).trans hmc)
      change Fin G.numEdges at j
      obtain ⟨-, -, -, a', e', hsgn', hae', hv', hfr'⟩ := (m.tangleAt s).attached j b' c₀ q hq'
      have hend : (T.1.label c).portEnd p = (G.label c₀).portEnd q :=
        (by rintro _ rfl p q hpq; exact congrArg _ ((G.label c₀).portPoint_injective hpq) :
          ∀ a, a = G.label c₀ → ∀ (p : a.Port) (q : (G.label c₀).Port),
            a.portPoint p = (G.label c₀).portPoint q → a.portEnd p = (G.label c₀).portEnd q)
          _ hlab p q hpq'
      obtain ⟨d, hd, hvel⟩ := h.exists_velocity_movedBand m hu hb heq s
      set x := (T.1.label c).portPoint p
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (m.coupon c₀ (s, x))
      have hdc : ∀ w, (differential 𝓘(ℝ, ℝ × ℝ) I (fun p => m.movedCoupon φ T c (s, p)) x w : E) =
          L (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => m.coupon c₀ (s, p)) x w) :=
        h.differential_movedCoupon m hc s x
      refine ⟨d⁻¹ * a', e', ?_, ?_, ?_, ?_⟩
      · rw [hend]
        change 0 < (if ((G.label c₀).portEnd q).2 then a' else -a') at hsgn'
        split_ifs at hsgn' ⊢
        exacts [mul_pos (inv_pos.2 hd) hsgn', by
          rw [← mul_neg]; exact mul_pos (inv_pos.2 hd) hsgn']
      · rw [mul_assoc]
        exact mul_neg_of_pos_of_neg (inv_pos.2 hd) hae'
      · rw [hdc]
        set X : E := mfderivWithin 𝓘(ℝ) I (fun u => (m.movedBand φ T (Sum.inr i) (s, u)).proj)
          (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ)
        have hX : d • X = L ((m.tangleAt s).velocity (Sum.inr j) ((b' : ℕ) : ℝ)) := by
          have := hvel
          rw [hmc] at this
          exact this
        have hY : d • X = a' • L (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => m.coupon c₀ (s, p))
            x (0, 1)) := by
          rw [hX, ← map_smul, hpq']
          exact congrArg L hv'
        rw [mul_smul, ← hY, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      · rw [hdc, h.movedBand_eq m hu heq]
        have hL : differential (𝓡 3) I φ (m.band (Sum.inr j) (s, ((b' : ℕ) : ℝ))).proj = L :=
          congrArg (differential (𝓡 3) I φ) hmc
        refine (congrArg (fun f : Space →L[ℝ] E =>
          f (m.band (Sum.inr j) (s, ((b' : ℕ) : ℝ))).2) hL).trans ?_
        rw [← map_smul, hpq']
        exact congrArg L hfr'
    · have hn : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) ∉ φ '' modelBox := hat ▸ hc _ hmem
      have hev : (fun u => (m.movedBand φ T (Sum.inr i) (s, u)).proj)
          =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] T.1.curve (Sum.inr i) := by
        filter_upwards [h.eventually_movedBand_eq_self m hb hn] with u hu
        exact congrArg Bundle.TotalSpace.proj (hu s)
      have hd := DFunLike.congr_fun (hev.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := I)
        (congrArg Bundle.TotalSpace.proj (h.movedBand_eq_self m hb hn s))) (1 : ℝ)
      rw [funext fun p => h.movedCoupon_eq_self m hc (s, p), h.movedBand_eq_self m hb hn]
      exact ⟨a, e, hsgn, hae, hd.trans hv, hfr⟩

/-- A motion of a tangle cut out of a closed graph moves the graph by an isotopy to one out of
which the last tangle is cut and which is the same outside the image of the cube. -/
theorem exists_step [T2Space M] (m : Motion G G') :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧ IsCutOut φ T' G' ∧
      (RibbonPicture.ofGraph T'.1).restrict (φ '' modelBox)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ := by
  set T' := (h.isValid_movedPieces m 1).toClosed (h.isAttached_movedPieces m 1)
  have hband : ∀ (e : T.1.Strand) t, T'.1.band e t = m.movedBand φ T e (1, t) := fun e t => by
    rcases e with i | i <;> rfl
  have hdom : ∀ e : T.1.Strand, T'.1.domain e = T.1.domain e := fun e => by
    rcases e with i | i <;> rfl
  have hcol : ∀ e : T.1.Strand, T'.1.strandColour e = T.1.strandColour e := fun e => by
    rcases e with i | i <;> rfl
  have hcurve : ∀ (e : T.1.Strand) t, T'.1.curve e t = (m.movedBand φ T e (1, t)).proj :=
    fun e t => congrArg Bundle.TotalSpace.proj (hband e t)
  refine ⟨T', ?_, ?_, ?_⟩
  · refine .rel _ _ ⟨fun i => m.movedBand φ T (Sum.inl i), fun i => m.movedBand φ T (Sum.inr i),
      m.movedCoupon φ T, fun i => ?_, fun i => h.contMDiffOn_movedBand m (Sum.inr i),
      h.contMDiff_movedCoupon m, fun s => ⟨(h.isValid_movedPieces m s).toClosed
        (h.isAttached_movedPieces m s), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun i t => h.movedBand_zero m (e := Sum.inl i) (mem_univ t),
      fun i t ht => h.movedBand_zero m (e := Sum.inr i) ht, fun c p hp => ?_,
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
    · have := h.contMDiffOn_movedBand m (Sum.inl i)
      rw [show T.1.domain (Sum.inl i) = univ from rfl, univ_prod_univ] at this
      exact contMDiffOn_univ.1 this
    · rcases h.coupon_cases c with ⟨c₀, -, hc⟩ | hc
      · rw [h.movedCoupon_eq m hc, m.coupon_zero c₀ p hp, hc p hp]
      · rw [h.movedCoupon_eq_self m hc]
  · obtain ⟨eL, eE, eC, hκl, hκ, hlab, hl, he, hc, hfree⟩ := m.exists_equiv_one
    let ψ : G.Strand ≃ G'.Strand := eL.sumCongr eE
    have hψd : ∀ σ, G'.domain (ψ σ) = G.domain σ := fun σ => by rcases σ with i | i <;> rfl
    have hψb : ∀ σ, ∀ u ∈ G.domain σ, G'.band (ψ σ) u = m.band σ (1, u) := fun σ u hu => by
      rcases σ with i | i
      exacts [hl i u, he i u hu]
    have hψc : ∀ σ, G'.strandColour (ψ σ) = G.strandColour σ := fun σ => by
      rcases σ with i | i
      exacts [hκl i, hκ i]
    have hψf : ∀ σ u, IsFreeParam G' (ψ σ) u ↔ IsFreeParam G σ u := fun σ u => by
      constructor
      · rintro ⟨i, b, hi, hu, hb⟩
        obtain ⟨i, rfl⟩ := eE.surjective i
        exact ⟨i, b, ψ.injective (hi.trans rfl), hu, (hfree i b).1 hb⟩
      · rintro ⟨i, b, rfl, hu, hb⟩
        exact ⟨eE i, b, rfl, hu, (hfree i b).2 hb⟩
    have hG' : ∀ σ, ∀ u ∈ G.domain σ, G'.curve (ψ σ) u = (m.band σ (1, u)).proj :=
      fun σ u hu => congrArg Bundle.TotalSpace.proj (hψb σ u hu)
    refine ⟨h.smooth, h.injective, h.immersive, fun σ' u hu => ?_, fun σ' u hu => ?_,
      fun c' p hp => ?_, fun σ' => ?_, fun c' => ?_, fun e t ht hn => ?_, fun c p hp hn => ?_⟩
    · obtain ⟨σ, rfl⟩ := ψ.surjective σ'
      rw [hψd] at hu
      rw [hψf, hG' σ u hu]
      exact (em (IsFreeParam G σ u)).symm.imp_left fun hf => m.band_proj_mem hu hf 1
    · obtain ⟨σ, rfl⟩ := ψ.surjective σ'
      rw [hψf] at hu
      obtain ⟨i, b, rfl, rfl, hb⟩ := hu
      have hf : IsFreeParam G (Sum.inr i) ((b : ℕ) : ℝ) := ⟨i, b, rfl, rfl, hb⟩
      rw [hG' _ _ (arcEnd_mem_Icc b), m.band_free hf 1]
      exact h.free_notMem _ _ hf
    · obtain ⟨c, rfl⟩ := eC.surjective c'
      rw [hc c p hp]
      exact m.coupon_mem c 1 p hp
    · obtain ⟨σ, rfl⟩ := ψ.surjective σ'
      obtain ⟨e, θ, hθ, hθ', hce, hall⟩ := h.band_eq σ
      refine ⟨e, θ, hθ, hθ', by rw [hcol, hce, hψc], fun u hu => ?_⟩
      rw [hψd] at hu
      rw [hdom, hband, hψb σ u hu]
      exact ⟨(hall u hu).1, h.movedBand_eq m hu
        (congrArg Bundle.TotalSpace.proj (hall u hu).2).symm 1⟩
    · obtain ⟨c₀, rfl⟩ := eC.surjective c'
      obtain ⟨c, hlc, hall⟩ := h.coupon_eq c₀
      refine ⟨c, hlc.trans (hlab c₀).symm, fun p hp => ?_⟩
      rw [hc c₀ p hp]
      exact h.movedCoupon_eq m hall (1, p)
    · change T.1.Strand at e
      rw [hdom] at ht
      rw [hcurve] at hn ⊢
      obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht ((h.proj_movedBand_mem_iff m ht 1).1 hn)
      refine ⟨ψ σ, u, (hψd σ).symm ▸ hu, ?_⟩
      rw [hG' σ u hu, h.movedBand_eq m hu heq]
      rfl
    · rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
      · exact ⟨eC c₀, p, hp, (congrArg φ (hc c₀ p hp)).trans (h.movedCoupon_eq m hall (1, p)).symm⟩
      · exact absurd ((h.movedCoupon_eq_self m hall (1, p)) ▸ hn) (hall p hp)
  · refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_)
    · have hstatic : ∀ e : T.1.Strand, ∀ t ∈ T.1.domain e, T.1.curve e t ∉ φ '' modelBox → ∀ r : ℝ,
          ((T'.1.band e t, ⟨T'.1.curve e t, r • T'.1.velocity e t⟩, T'.1.strandColour e) :
              RibbonPoint κ I M) =
            (T.1.band e t, ⟨T.1.curve e t, r • T.1.velocity e t⟩, T.1.strandColour e) := by
        intro e t ht hn r
        have hb := (hband e t).trans (h.movedBand_eq_self m ht hn 1)
        have hev : T'.1.curve e =ᶠ[𝓝[T.1.domain e] t] T.1.curve e := by
          filter_upwards [h.eventually_movedBand_eq_self m ht hn] with u hu
          exact (hcurve e u).trans (congrArg Bundle.TotalSpace.proj (hu 1))
        have h0 : T'.1.curve e t = T.1.curve e t := congrArg Bundle.TotalSpace.proj hb
        have hv : (T'.1.velocity e t : E) = T.1.velocity e t := by
          show (mfderivWithin 𝓘(ℝ) I (T'.1.curve e) (T'.1.domain e) t (1 : ℝ) : E) = _
          rw [hdom]
          exact DFunLike.congr_fun (hev.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := I) h0) (1 : ℝ)
        exact Prod.ext hb
          (Prod.ext (Bundle.TotalSpace.ext h0 (heq_of_eq (congrArg (r • ·) hv))) (hcol e))
      constructor
      · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hx⟩
        change T.1.Strand at e
        rw [hdom] at ht
        have hn : T.1.curve e t ∉ φ '' modelBox := fun hm => hx
          (show T'.1.curve e t ∈ _ from (hcurve e t).symm ▸ (h.proj_movedBand_mem_iff m ht 1).2 hm)
        exact ⟨⟨e, t, ht, r, hr, hstatic e t ht hn r⟩, hx⟩
      · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hx⟩
        exact ⟨⟨e, t, (hdom e).symm ▸ ht, r, hr, (hstatic e t ht hx r).symm⟩, hx⟩
    · constructor
      · rintro ⟨⟨c, rfl⟩, p, hp⟩
        change Fin T.1.numCoupons at c
        rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
        · exact absurd (show m.movedCoupon φ T c (1, p.1) ∈ _ by
            rw [h.movedCoupon_eq m hall]
            exact mem_image_of_mem φ (m.coupon_mem c₀ 1 p.1 p.2)) hp
        · refine ⟨⟨c, ?_⟩, p, hp⟩
          exact Prod.ext (funext fun q => (h.movedCoupon_eq_self m hall (1, q.1)).symm) rfl
      · rintro ⟨⟨c, rfl⟩, p, hp⟩
        rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
        · exact absurd (show T.1.coupon c p.1 ∈ _ by
            rw [hall p.1 p.2]; exact mem_image_of_mem φ (h.coupon_mem c₀ p.1 p.2)) hp
        · refine ⟨⟨c, ?_⟩, p, hp⟩
          exact Prod.ext (funext fun q => h.movedCoupon_eq_self m hall (1, q.1)) rfl

omit m

/-- Over a point of the tangle the band, colour and direction of the graph are their images. -/
lemma exists_velocity_eq {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (heq : φ (G.curve σ u) = T.1.curve e t) :
    ∃ d : ℝ, 0 < d ∧ T.1.band e t = tangentMap (𝓡 3) I φ (G.band σ u) ∧
      T.1.strandColour e = G.strandColour σ ∧
      (d • (T.1.velocity e t : E) : E) =
        mfderiv (𝓡 3) I φ (G.curve σ u) (G.velocity σ u) := by
  obtain ⟨θ, hθ, hθ', rfl, hcol, hall⟩ := h.exists_param hu ht heq
  exact ⟨deriv θ u, hθ' u, (hall u hu).2, hcol, smul_mfderivWithin_param
    (h.smooth.mdifferentiable
        (by simp)) (hθ.differentiable (by simp) u).hasDerivAt hu (G.uniqueMDiffOn_domain σ u hu)
    (fun x hx => (hall x hx).1)
    ((T.1.contMDiffOn_curve e _ ht).mdifferentiableWithinAt (by simp))
    ((G.contMDiffOn_curve σ u hu).mdifferentiableWithinAt (by simp))
    fun x hx => congrArg Bundle.TotalSpace.proj (hall x hx).2⟩

/-- The part of the picture in the image of the cube is the image of the picture of the tangle
in the cube. -/
theorem restrict_ofGraph_eq :
    (RibbonPicture.ofGraph T.1).restrict (φ '' modelBox) =
      ((RibbonPicture.ofGraph G).restrict modelBox).map φ := by
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hx⟩
    obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht hx
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨_, ⟨⟨σ, u, hu, r * d⁻¹, by positivity, rfl⟩, ?_⟩, ?_⟩
    · exact (h.mem_or_free σ u hu).resolve_right ((h.mem_image_iff hu heq).1 hx)
    · refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
      show L ((r * d⁻¹) • G.velocity σ u) = r • (T.1.velocity e t : E)
      have hv' : (d • (T.1.velocity e t : E) : E) = L (G.velocity σ u) := hv
      rw [map_smul, ← hv', smul_smul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  · rintro ⟨_, ⟨⟨σ, u, hu, r, hr, rfl⟩, hx⟩, rfl⟩
    obtain ⟨e, θ, -, -, -, hall⟩ := h.band_eq σ
    obtain ⟨ht, hbe⟩ := hall u hu
    have heq : φ (G.curve σ u) = T.1.curve e (θ u) :=
      (congrArg Bundle.TotalSpace.proj hbe).symm
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨⟨e, _, ht, r * d, by positivity, ?_⟩, mem_image_of_mem φ hx⟩
    refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
    let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
    show L (r • G.velocity σ u) = (r * d) • (T.1.velocity e (θ u) : E)
    have hv' : (d • (T.1.velocity e (θ u) : E) : E) = L (G.velocity σ u) := hv
    rw [map_smul, ← hv', smul_smul]
  · rintro ⟨⟨c, rfl⟩, p, hp⟩
    rcases h.coupon_cases c with ⟨c₀, hlab, hall⟩ | hall
    · refine ⟨_, ⟨⟨c₀, rfl⟩, p, h.coupon_mem c₀ p.1 p.2⟩, ?_⟩
      exact Prod.ext (funext fun q => (hall q.1 q.2).symm) hlab.symm
    · exact absurd hp (hall p.1 p.2)
  · rintro ⟨_, ⟨⟨c₀, rfl⟩, p, hp⟩, rfl⟩
    obtain ⟨c, hlab, hall⟩ := h.coupon_eq c₀
    exact ⟨⟨c, Prod.ext (funext fun q => hall q.1 q.2) hlab⟩, p, mem_image_of_mem φ hp⟩

/-- The part of the picture outside the image of the cube misses that image. -/
lemma disjoint_points_restrict_compl :
    Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ).points (φ '' modelBox) := by
  rw [disjoint_left]
  rintro x (⟨d, hd, rfl⟩ | hx)
  · exact hd.2
  simp only [mem_iUnion] at hx
  obtain ⟨_, ⟨⟨c, rfl⟩, p, hp⟩, q, rfl⟩ := hx
  intro hq
  rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
  · exact hp (show T.1.coupon c p.1 ∈ _ by
      rw [hall p.1 p.2]; exact mem_image_of_mem φ (h.coupon_mem c₀ p.1 p.2))
  · exact hall q.1 q.2 hq

end RibbonTangle.IsCutOut

namespace RibbonTangle

variable [IsManifold I ∞ M] [T2Space M] {φ : Space → M}

/-- An isotopy of a cut out tangle relative to its free ends gives an isotopy of the graph that
changes nothing outside the image of the cube. -/
theorem IsCutOut.exists_reglue {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {G G' : Tangle κ Coupon} (h : IsCutOut φ T G) (hG : RelIsotopic G G') :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧ IsCutOut φ T' G' ∧
      (RibbonPicture.ofGraph T'.1).restrict (φ '' modelBox)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ := by
  let Moves (G G' : Tangle κ Coupon) : Prop :=
    ∀ T : ClosedEmbeddedRibbonGraph κ Coupon I M, IsCutOut φ T G →
      ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧ IsCutOut φ T' G' ∧
        (RibbonPicture.ofGraph T'.1).restrict (φ '' modelBox)ᶜ =
          (RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ
  suffices Moves G G' ∧ Moves G' G from this.1 T h
  clear h
  induction hG with
  | rel a b hab =>
    obtain ⟨m⟩ := hab
    obtain ⟨m'⟩ := m.nonempty_symm
    exact ⟨fun _ h => h.exists_step m, fun _ h => h.exists_step m'⟩
  | refl a => exact ⟨fun T h => ⟨T, .refl _, h, rfl⟩, fun T h => ⟨T, .refl _, h, rfl⟩⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨fun T h => ?_, fun T h => ?_⟩
    · obtain ⟨T₁, h₁, hc₁, e₁⟩ := ih.1 T h
      obtain ⟨T₂, h₂, hc₂, e₂⟩ := ih'.1 T₁ hc₁
      exact ⟨T₂, .trans _ _ _ h₁ h₂, hc₂, e₂.trans e₁⟩
    · obtain ⟨T₁, h₁, hc₁, e₁⟩ := ih'.2 T h
      obtain ⟨T₂, h₂, hc₂, e₂⟩ := ih.2 T₁ hc₁
      exact ⟨T₂, .trans _ _ _ h₁ h₂, hc₂, e₂.trans e₁⟩

/-- An isotopy of a cut out tangle relative to its free ends carries the graph to one whose
picture is the old one outside the image of the cube and the image of the new tangle inside. -/
theorem IsCutOut.exists_glued {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {G G' : Tangle κ Coupon} (h : IsCutOut φ T G) (hG : RelIsotopic G G') :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧
      Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ).points (φ '' modelBox) ∧
      RibbonPicture.ofGraph T'.1 =
        ((RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ).union
          (((RibbonPicture.ofGraph G').restrict modelBox).map φ) := by
  obtain ⟨T', hiso, hcut, hout⟩ := h.exists_reglue hG
  refine ⟨T', hiso, h.disjoint_points_restrict_compl, ?_⟩
  rw [← hout, ← hcut.restrict_ofGraph_eq, RibbonPicture.restrict_compl_union_restrict]

end RibbonTangle

end Canon.Skein

end
