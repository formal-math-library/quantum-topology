import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reframe
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Unit framings of a bundle over a disc

Scaling the framing by positive factors is an isotopy. So a bundle over the disc is isotopic,
also beside another graph, to a bundle with the same cores and coupons, carried onto it by the
identity, whose framing vectors in the cylinder have length one.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_unitFramed`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A bundle over the disc is isotopic, beside any graph off it, to one on the same points whose
framing in the cylinder is plus or minus the first unit vector. -/
theorem ClosedEmbeddedRibbonGraph.exists_unitFramed
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {R : ℝ}
    {s : List (TangleEnd κ)} (h : T.1.IsDiscBundle R s) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      T'.1.image = T.1.image ∧ EmbeddedRibbonGraph.IsCarriedBy id T.1 T'.1 ∧
      T'.1.IsDiscBundle R s ∧
      (∀ a, ∀ u ∈ T'.1.domain a, T'.1.curve a u ∈ bundleCylinder R →
        ∃ b : ℝ, |b| = 1 ∧
          ((T'.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1) ∧
      ∀ (C : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hd : Disjoint T.1.image C.1.image) (hd' : Disjoint T'.1.image C.1.image),
        IsIsotopic (T.union C hd) (T'.union C hd') ∧
          IsIsotopic (C.union T hd.symm) (C.union T' hd'.symm) := by
  -- a cut-off which is one on the cylinder and vanishes on the coupons
  have hcyl : IsClosed (bundleCylinder R) :=
    (isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|) continuous_const)
  have hcoup : IsClosed (⋃ c, T.1.coupon c '' Icc (0 : ℝ × ℝ) 1) :=
    isClosed_iUnion_of_finite fun c =>
      (isCompact_Icc.image (T.1.smooth_coupon c).continuous).isClosed
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hcoup hcyl
    (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact h.coupon_notMem c p hp hx')
  -- the framing vectors
  set v : T.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3) := fun a t => (T.1.band a t).2
  have hindep : ∀ a, ∀ t ∈ T.1.domain a, LinearIndependent ℝ ![T.1.velocity a t, v a t] := by
    rintro (i | i) t ht
    · have := T.1.isFramedLinkBand.independent i t
      rw [EmbeddedRibbonGraph.velocity,
        show T.1.domain (.inl i) = univ from rfl, mfderivWithin_univ]
      exact this
    · exact T.1.independent_edge i t ht
  have hne : ∀ a, ∀ t ∈ T.1.domain a, 0 < ‖v a t‖ := fun a t ht =>
    norm_pos_iff.2 ((hindep a t ht).ne_zero 1)
  have hvs : ∀ a, ContDiffOn ℝ ∞ (v a) (T.1.domain a) := by
    have hq : ContMDiff (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun b : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => b.2 :=
      contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 3)) (𝓡 3)
    rintro (i | i)
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp (T.1.isFramedLinkBand.smooth i)).contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (T.1.smooth_edge i))
  have hcs : ∀ a, ContDiffOn ℝ ∞ (T.1.curve a) (T.1.domain a) := by
    have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
        fun b : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => b.proj :=
      Bundle.contMDiff_proj _
    rintro (i | i)
    · exact contMDiffOn_iff_contDiffOn.1 (hp.comp (T.1.isFramedLinkBand.smooth i)).contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.1 (hp.comp_contMDiffOn (T.1.smooth_edge i))
  -- the factors
  set c : ℝ → T.1.Strand → ℝ → ℝ := fun τ a t =>
    1 + Real.smoothTransition τ * φ (T.1.curve a t) * (‖v a t‖ - 1)
  have hc : ∀ τ a, ∀ t ∈ T.1.domain a, 0 < c τ a t := fun τ a t ht => by
    have h0 := Real.smoothTransition.nonneg τ
    have h1 := Real.smoothTransition.le_one τ
    obtain ⟨h2, h3⟩ := hφ (T.1.curve a t)
    have h4 := mul_le_one₀ h1 h2 h3
    have h5 := mul_nonneg h0 h2
    have h6 := hne a t ht
    rcases h4.lt_or_eq with h7 | h7
    · nlinarith [mul_nonneg h5 h6.le]
    · simp only [c, h7, one_mul]; linarith
  set W : ℝ → T.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ a t => (c τ a t)⁻¹ • v a t
  have hs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 a p.2) (univ ×ˢ T.1.domain a) := by
    intro a
    have hm : MapsTo Prod.snd (univ ×ˢ T.1.domain a : Set (ℝ × ℝ)) (T.1.domain a) :=
      fun p hp => hp.2
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ (T.1.curve a p.2)) (univ ×ˢ T.1.domain a) :=
      φ.contMDiff.contDiff.comp_contDiffOn ((hcs a).comp contDiff_snd.contDiffOn hm)
    have h2 := (hvs a).comp contDiff_snd.contDiffOn hm
    have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ‖v a p.2‖) (univ ×ˢ T.1.domain a) :=
      h2.norm ℝ fun p hp => norm_pos_iff.1 (hne a p.2 hp.2)
    exact ((contDiffOn_const.add (((Real.smoothTransition.contDiff.comp
      contDiff_fst).contDiffOn.mul h1).mul (h3.sub contDiffOn_const))).inv
        fun p hp => (hc p.1 a p.2 hp.2).ne').smul h2
  have hW : ∀ τ, T.1.IsFramingField (W τ) := fun τ =>
    { smooth := fun a => (hs a).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun t ht => ⟨mem_univ _, ht⟩
      periodic := fun i t => by
        have hb := T.1.isFramedLinkBand.periodic i t
        show (c τ (.inl i) (t + 1))⁻¹ • v (.inl i) (t + 1) = (c τ (.inl i) t)⁻¹ • v (.inl i) t
        simp only [c, v, EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band, Sum.elim_inl]
        rw [hb]
      independent := fun a t ht => by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (hindep a t ht) x (y * (c τ a t)⁻¹)
          (by rw [← smul_smul]; exact hxy)
        exact ⟨hx, (mul_eq_zero.1 hy).resolve_right (inv_ne_zero (hc τ a t ht).ne')⟩
      ends := fun i b => by
        have hend : φ (T.1.curve (.inr i) (b : ℕ)) = 0 := by
          obtain ⟨k, p, hp, hkp⟩ := T.1.exists_coupon_of_end T.2 i
            (x := ((b : ℕ) : ℝ)) (by fin_cases b <;> simp)
          exact hφ0 (mem_iUnion.2 ⟨k, p, hp, hkp.symm⟩)
        show (c τ (.inr i) (b : ℕ))⁻¹ • v (.inr i) (b : ℕ) = _
        simp [c, hend]
        rfl }
  have h0 : ∀ a, ∀ t ∈ T.1.domain a, W 0 a t = (T.1.band a t).2 := fun a t _ => by
    simp only [W, c, Real.smoothTransition.zero, zero_mul, add_zero, inv_one]
    exact one_smul ℝ _
  have hbs : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
      (fun p : ℝ × ℝ => (⟨T.1.curve a p.2, W p.1 a p.2⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (univ ×ˢ T.1.domain a) := fun a p hp => by
    have hb : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (T.1.band a) (T.1.domain a) := by
      rcases a with i | i
      exacts [(T.1.isFramedLinkBand.smooth i).contMDiffOn, T.1.smooth_edge i]
    exact contMDiffWithinAt_framedPoint ((hb p.2 hp.2).comp p
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun _ hq => hq.2) (hs a p hp)
  have hd0 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (differential (𝓡 3) (𝓡 3) id x w : EuclideanSpace ℝ (Fin 3)) = w := fun x w => by
    rw [differential, mfderiv_id]
    rfl
  have hcar : EmbeddedRibbonGraph.IsCarriedBy id T.1 (T.reframe (hW 1)).1 := by
    refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun c => ⟨id, contDiff_id, bijOn_id _, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun i => ⟨CircleReparam.id, fun p => ⟨T.1.curve (.inl i) p.2, W p.1 (.inl i) p.2⟩,
        ⟨fun _ _ => rfl, (hbs (.inl i)).mono (prod_mono (subset_univ _) subset_rfl),
          fun u _ t ht => ⟨rfl, (hW u).independent (.inl i) t ht⟩,
          fun t ht => ⟨(h0 (.inl i) t ht).trans (hd0 _ _).symm, rfl⟩, fun _ _ _ h => h.elim⟩,
        fun u t => ?_⟩,
      fun i => ⟨IntervalReparam.id, fun p => ⟨T.1.curve (.inr i) p.2, W p.1 (.inr i) p.2⟩,
        fun _ _ => rfl, (hbs (.inr i)).mono (prod_mono (subset_univ _) subset_rfl),
        fun u _ t ht => ⟨rfl, (hW u).independent (.inr i) t ht⟩,
        fun t ht => ⟨(h0 (.inr i) t ht).trans (hd0 _ _).symm, rfl⟩,
        fun u _ t ht => ⟨1, one_pos, ?_⟩⟩⟩
    · show (⟨(T.1.loop i (t + 1)).proj, W u (.inl i) (t + 1)⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = _
      rw [(hW u).periodic i t, T.1.isFramedLinkBand.periodic i t]
      rfl
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases ht with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
      refine Eq.trans ?_ (one_smul ℝ _).symm
      exact ((hW u).ends i b).trans ((hW 0).ends i b).symm
  refine ⟨T.reframe (hW 1), T.1.image_reframe (hW 1), hcar, ?_, fun a u hu hmem => ?_,
    fun C hd hd' => ?_⟩
  · refine ⟨h.one_lt, h.coupon_notMem, fun (a : T.1.Strand) u hu hmem => ?_, fun j z hz => ?_⟩
    · rw [show (T.reframe (hW 1)).1.curve a u = T.1.curve a u from
        T.1.curve_reframe (hW 1) a u] at hmem ⊢
      obtain ⟨j, e0, e1, hcol, x, b, hxb, hx, hvel, hband⟩ := h.exists_place a u hu hmem
      refine ⟨j, e0, e1, by rcases a with i | i <;> exact hcol, x, (c 1 a u)⁻¹ * b, ?_, hx,
        (T.1.velocity_reframe (hW 1) a u).trans hvel, ?_⟩
      · rw [mul_left_comm]
        exact mul_neg_of_pos_of_neg (inv_pos.2 (hc 1 a u hu)) hxb
      · refine (congrArg (fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
          (z.2 : EuclideanSpace ℝ (Fin 3))) (T.1.band_reframe (hW 1) a u)).trans ?_
        show (c 1 a u)⁻¹ • v a u = _
        exact (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (c 1 a u)⁻¹ • z) hband).trans
          (smul_smul _ _ _)
    · obtain ⟨a, u, hu, hau⟩ := h.exists_param j z hz
      exact ⟨a, u, hu, (T.1.curve_reframe (hW 1) a u).trans hau⟩
  · change T.1.Strand at a
    rw [show (T.reframe (hW 1)).1.curve a u = T.1.curve a u from
      T.1.curve_reframe (hW 1) a u] at hmem
    have hu' : u ∈ T.1.domain a := by rcases a with i | i <;> exact hu
    obtain ⟨j, -, -, -, x, b, hxb, -, -, hband⟩ := h.exists_place a u hu' hmem
    have hb : |b| = ‖v a u‖ := by
      simp [v, show v a u = b • EuclideanSpace.single 0 1 from hband, norm_smul]
    have hc1 : c 1 a u = |b| := by
      simp [c, hφ1 hmem, Real.smoothTransition.one, hb]
    refine ⟨|b|⁻¹ * b, ?_, ?_⟩
    · rw [abs_mul, abs_inv, abs_abs,
        inv_mul_cancel₀ (abs_ne_zero.2 fun h0 => by simp [h0] at hxb)]
    · refine (congrArg (fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (z.2 : EuclideanSpace ℝ (Fin 3))) (T.1.band_reframe (hW 1) a u)).trans ?_
      show (c 1 a u)⁻¹ • v a u = _
      rw [hc1]
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => |b|⁻¹ • z) hband).trans
        (smul_smul _ _ _)
  have hstep : IsIsotopic (T.union C hd) ((T.reframe (hW 1)).union C hd') :=
    .rel _ _ (isotopyStep_reframe_family_union T C hW hs h0 hd hd')
  exact ⟨hstep, ((Relation.EqvGen.rel _ _ (IsotopyStep.of_hasPieces
    (EmbeddedRibbonGraph.hasPieces_union_comm _ _ hd.symm))).trans _ _ _ hstep).trans _ _ _
    (.rel _ _ (IsotopyStep.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm _ _ hd')))⟩

end Canon
