import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabIncidence
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabVelocity

/-!
# The moved pieces form a ribbon graph

At every time the strands and coupons of a diagram moved in a slab by a family parametrised by
height are the pieces of a ribbon graph.

## Main results

* `Canon.SkeinDiagram.isValid_slabPieces`.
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

/-- The moved pieces of `U` at a time. -/
abbrev slabPieces (hf : IsDiagramFamily T loop edge coupon) (U : SkeinDiagram X' Z') (a b s : ℝ) :
    RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
  ⟨U.graph.numLoops, U.graph.numEdges, U.graph.numCoupons,
    fun i t => slabBand hf U a b (Sum.inl i) (s, t),
    fun i t => slabBand hf U a b (Sum.inr i) (s, t),
    fun c p => slabCoupon hf U a b c (s, p), U.graph.loopColour, U.graph.edgeColour,
    U.graph.label⟩

variable (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
include hf h

omit [FiniteDimensional ℝ E] in
/-- The velocity and the framing of a moved strand are independent. -/
lemma linearIndependent_slabBand [T2Space S] (hn : IsHeightParametrised edge δ)
    {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e) (s : ℝ) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ))
      (fun u => (slabBand hf U a b e (s, u)).proj) (U.graph.domain e) t (1 : ℝ) : E × ℝ),
      ((slabBand hf U a b e (s, t)).2 : E × ℝ)] := by
  by_cases hh : (U.graph.curve e t).2 ∈ Icc a b
  · obtain ⟨σ, u, hu, hc, -, hd⟩ := exists_velocity_slabBand hf h hn ht hh
    obtain ⟨d, hd0, hv⟩ := hd s
    have hfr : ((slabBand hf U a b e (s, t)).2 : E × ℝ) =
        ((((hf.member s).graph.band σ u).2 : E × ℝ).1,
          (b - a) * (((hf.member s).graph.band σ u).2 : E × ℝ).2) := by
      rw [slabBand_eq hf h hu hc s, tangentMap_slabScale]
    rw [hv, hfr]
    have hba : b - a ≠ 0 := sub_ne_zero.2 h.lt.ne'
    have key : ∀ X F : E × ℝ, LinearIndependent ℝ ![X, F] →
        LinearIndependent ℝ ![d • (X.1, (b - a) * X.2), (F.1, (b - a) * F.2)] := by
      intro X F hXF
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have h1 : x • d • X.1 + y • F.1 = 0 := congrArg Prod.fst hxy
      have h2 : x * (d * ((b - a) * X.2)) + y * ((b - a) * F.2) = 0 := congrArg Prod.snd hxy
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hXF (x * d) y (Prod.ext
        (by rw [← smul_smul] at *; exact h1)
        (mul_left_cancel₀ hba (show (b - a) * (x * d * X.2 + y * F.2) = (b - a) * 0 by
          linear_combination h2)))
      exact ⟨(mul_eq_zero.1 hx).resolve_right hd0.ne', hy⟩
    exact key _ _ ((hf.member s).graph.linearIndependent_band σ (t := u) hu)
  · rw [velocity_slabBand_eq_self hf h hn ht (fun hm => hh (Ioo_subset_Icc_self hm)) s,
      slabBand_eq_self hf h ht hh s]
    exact U.graph.linearIndependent_band e ht

omit h in
omit [FiniteDimensional ℝ E] in
/-- The differential of a moved coupon inside the slab. -/
lemma differential_slabScale_coupon (c₀ : Fin T.graph.numCoupons) (s : ℝ) (p v : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q => slabScale a b (coupon c₀ (s, q))) p v :
        E × ℝ) =
      ((differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q => coupon c₀ (s, q)) p v : E × ℝ).1,
        (b - a) *
          (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q => coupon c₀ (s, q)) p v : E × ℝ).2) := by
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (slabScale a b ∘ fun q => coupon c₀ (s, q)) p v :
    E × ℝ) = _
  exact (DFunLike.congr_fun (mfderiv_comp p (contMDiff_slabScale.mdifferentiableAt (by simp))
    (((hf.smooth_coupon c₀).comp (contDiff_prodMk_right s).contMDiff).mdifferentiableAt
      (by simp))) v).trans (mfderiv_slabScale _ _)

omit [FiniteDimensional ℝ E] in
/-- An end at a place of a moved coupon has the direction and framing of the place. -/
lemma exists_attached_slabBand [T2Space S] (hn : IsHeightParametrised edge δ)
    (i : Fin U.graph.numEdges) (bb : Fin 2) (c : Fin U.graph.numCoupons)
    (p : (U.graph.label c).Port)
    (he : U.graph.curve (Sum.inr i) ((bb : ℕ) : ℝ) =
      U.graph.coupon c ((U.graph.label c).portPoint p)) (s : ℝ) :
    ∃ x y : ℝ, 0 < (if ((U.graph.label c).portEnd p).2 then x else -x) ∧ x * y < 0 ∧
      (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b (Sum.inr i) (s, u)).proj)
          (Icc 0 1) ((bb : ℕ) : ℝ) (1 : ℝ) : E × ℝ) =
        x • (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q => slabCoupon hf U a b c (s, q))
          ((U.graph.label c).portPoint p) (0, 1) : E × ℝ) ∧
      ((slabBand hf U a b (Sum.inr i) (s, ((bb : ℕ) : ℝ))).2 : E × ℝ) =
        y • (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q => slabCoupon hf U a b c (s, q))
          ((U.graph.label c).portPoint p) (1, 0) : E × ℝ) := by
  have hb : ((bb : ℕ) : ℝ) ∈ U.graph.domain (Sum.inr i) := arcEnd_mem_Icc bb
  have hq := (U.graph.label c).portPoint_mem p
  rcases slabCoupon_cases hf h c with ⟨c₀, hlab, hU, hcp⟩ | ⟨hout, hcp⟩
  · have hfun : (fun q => slabCoupon hf U a b c (s, q)) =
        fun q => slabScale a b (coupon c₀ (s, q)) := funext fun q => hcp (s, q)
    obtain ⟨σ, u, hu, hc, -, hd⟩ := exists_velocity_slabBand hf h hn hb (by
      rw [he, hU _ hq]
      exact Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀ 0 hq))
    obtain ⟨d, hd0, hv⟩ := hd s
    have hs := hf.curve_eq_coupon (s₀ := 0) hu hq
      (slabScale_injective h.lt (hc.trans (he.trans (hU _ hq)))) s
    obtain ⟨q', hq'e, hq'p⟩ :=
      (by rintro A rfl p; exact ⟨p, rfl, rfl⟩ : ∀ A, A = T.graph.label c₀ →
        ∀ p : A.Port, ∃ q' : (T.graph.label c₀).Port,
          A.portEnd p = (T.graph.label c₀).portEnd q' ∧
            A.portPoint p = (T.graph.label c₀).portPoint q') _ hlab p
    obtain ⟨i₀, b₀, q, rfl, rfl, hend, hpq⟩ :=
      (hf.member s).graph.exists_port_of_curve_eq_coupon (e := σ) (t := u) hu (c := c₀) hq hs
    obtain rfl : q' = q := (T.graph.label c₀).portPoint_injective (hq'p.symm.trans hpq)
    obtain ⟨-, -, -, x, y, hsgn, hxy, hvel, hfr⟩ := (hf.member s).graph.attached i₀ b₀ c₀ q' hend
    refine ⟨d * x, y, ?_, by nlinarith, ?_, ?_⟩
    · rw [hq'e]
      have hsgn' : 0 < if ((T.graph.label c₀).portEnd q').2 then x else -x := hsgn
      split_ifs at hsgn' ⊢
      exacts [mul_pos hd0 hsgn', by rw [← mul_neg]; exact mul_pos hd0 hsgn']
    · rw [hfun, differential_slabScale_coupon hf c₀ s, hq'p]
      have hvel' : ((hf.member s).graph.velocity (Sum.inr i₀) ((b₀ : ℕ) : ℝ) : E × ℝ) =
          x • (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun r => coupon c₀ (s, r))
            ((T.graph.label c₀).portPoint q') (0, 1) : E × ℝ) := hvel
      refine Eq.trans hv ?_
      rw [hvel']
      exact Prod.ext (by simp [smul_smul]) (by simp; ring)
    · rw [hfun, differential_slabScale_coupon hf c₀ s, hq'p, slabBand_eq hf h hu hc s,
        tangentMap_slabScale]
      have hfr' : (((hf.member s).graph.band (Sum.inr i₀) ((b₀ : ℕ) : ℝ)).2 : E × ℝ) =
          y • (differential 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun r => coupon c₀ (s, r))
            ((T.graph.label c₀).portPoint q') (1, 0) : E × ℝ) := hfr
      show ((((hf.member s).graph.band (Sum.inr i₀) ((b₀ : ℕ) : ℝ)).2 : E × ℝ).1,
        (b - a) * (((hf.member s).graph.band (Sum.inr i₀) ((b₀ : ℕ) : ℝ)).2 : E × ℝ).2) = _
      rw [hfr']
      exact Prod.ext rfl (by simp; ring)
  · have hfun : (fun q => slabCoupon hf U a b c (s, q)) = U.graph.coupon c :=
      funext fun q => hcp (s, q)
    have hni : (U.graph.curve (Sum.inr i) ((bb : ℕ) : ℝ)).2 ∉ Icc a b := he ▸ hout _ hq
    obtain ⟨i', b', q, hi', hb', hend, hpq⟩ :=
      U.graph.exists_port_of_curve_eq_coupon hb (c := c) hq he
    cases hi'
    obtain rfl : bb = b' := Fin.ext (Nat.cast_injective hb')
    obtain rfl : p = q := (U.graph.label c).portPoint_injective hpq
    obtain ⟨-, -, -, x, y, hsgn, hxy, hvel, hfr⟩ := U.graph.attached i bb c p hend
    rw [hfun, slabBand_eq_self hf h hb hni]
    exact ⟨x, y, hsgn, hxy,
      (velocity_slabBand_eq_self hf h hn hb (fun hm => hni (Ioo_subset_Icc_self hm)) s).trans hvel,
      hfr⟩

omit [FiniteDimensional ℝ E] in
/-- The moved pieces form a ribbon graph at every time. -/
theorem isValid_slabPieces [T2Space S] (hn : IsHeightParametrised edge δ) (s : ℝ) :
    (slabPieces hf U a b s).IsValid := by
  let P₀ : RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
    ⟨U.graph.numLoops, U.graph.numEdges, U.graph.numCoupons, U.graph.loop, U.graph.edge,
      U.graph.coupon, U.graph.loopColour, U.graph.edgeColour, U.graph.label⟩
  have hV : P₀.IsValid := U.graph.isValid_pieces (P := P₀) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    U.graph.smooth_coupon fun _ => rfl
  have hL : ∀ (i : Fin U.graph.numLoops) (t : ℝ), t ∈ U.graph.domain (Sum.inl i) :=
    fun _ t => mem_univ t
  have hE : ∀ (i : Fin U.graph.numEdges) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      t ∈ U.graph.domain (Sum.inr i) := fun _ {_} ht => ht
  have hat : ∀ q x, (slabPieces hf U a b s).endPoint q = (slabPieces hf U a b s).portAt x ↔
      P₀.endPoint q = P₀.portAt x := fun q x =>
    slabBand_eq_slabCoupon_iff hf h (hE q.1 (arcEnd_mem_Icc q.2)) x.1
      ((U.graph.label x.1).portPoint_mem x.2) s
  have hincl : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (s, t) :=
    (contDiff_prodMk_right s).contMDiff
  exact
  { isFramedLinkBand :=
      ⟨fun i => contMDiffOn_univ.1 ((contMDiffOn_slabBand hf h hn (Sum.inl i)).comp
          hincl.contMDiffOn fun t _ => ⟨mem_univ _, hL i t⟩),
        fun i => periodic_slabBand hf h i s,
        fun i j t t' he => U.graph.isFramedLinkBand.injective i j t t'
          ((slabBand_proj_eq_iff hf h (hL i t) (hL j t') s).1 he),
        fun i t => by
          simp only [curveVelocity, ← mfderivWithin_univ]
          exact linearIndependent_slabBand hf h hn (hL i t) s⟩
    smooth_edge := fun i => (contMDiffOn_slabBand hf h hn (Sum.inr i)).comp hincl.contMDiffOn
      fun t ht => ⟨mem_univ _, hE i ht⟩
    independent_edge := fun i t ht => linearIndependent_slabBand hf h hn (hE i ht) s
    smooth_coupon := fun c => by
      rcases slabCoupon_cases hf h c with ⟨c₀, -, -, hc⟩ | ⟨-, hc⟩
      · exact (contMDiff_slabScale.comp ((hf.smooth_coupon c₀).comp
          (contDiff_prodMk_right s).contMDiff)).congr fun q => hc (s, q)
      · exact (U.graph.smooth_coupon c).congr fun q => hc (s, q)
    immersed_coupon := fun c p hp => by
      rcases slabCoupon_cases hf h c with ⟨c₀, -, -, hc⟩ | ⟨-, hc⟩
      · rw [show (slabPieces hf U a b s).coupon c = fun q => slabScale a b (coupon c₀ (s, q)) from
          funext fun q => hc (s, q)]
        intro v w hvw
        refine (hf.member s).graph.immersed_coupon c₀ p hp ?_
        have h1 := (differential_slabScale_coupon hf c₀ s p v).symm.trans
          ((show _ = _ from hvw).trans (differential_slabScale_coupon hf c₀ s p w))
        exact Prod.ext (congrArg Prod.fst h1 :)
          (mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (congrArg Prod.snd h1 :))
      · rw [show (slabPieces hf U a b s).coupon c = U.graph.coupon c from
          funext fun q => hc (s, q)]
        exact U.graph.immersed_coupon c p hp
    injOn_edge := fun x hx y hy he =>
      U.graph.injOn_edge hx hy ((slabBand_proj_eq_iff hf h (hE x.1 hx) (hE y.1 hy) s).1 he)
    injOn_coupon := fun x hx y hy he =>
      U.graph.injOn_coupon hx hy ((slabCoupon_eq_iff hf h hx hy s).1 he)
    loop_ne_edge := fun i j t t' ht' he => U.graph.loop_ne_edge i j t t' ht'
      ((slabBand_proj_eq_iff hf h (hL i t) (hE j ht') s).1 he)
    loop_notMem_coupon := fun i t c => fun ⟨q, hq, he⟩ => U.graph.loop_notMem_coupon i t c
      ⟨q, hq, ((slabBand_eq_slabCoupon_iff hf h (hL i t) c hq s).1 he.symm).symm⟩
    edge_notMem_coupon := fun i t ht c => fun ⟨q, hq, he⟩ => U.graph.edge_notMem_coupon i t ht c
      ⟨q, hq, ((slabBand_eq_slabCoupon_iff hf h (hE i (Ioo_subset_Icc_self ht)) c hq s).1
        he.symm).symm⟩
    free_notMem := fun q hfree c => fun ⟨r, hr, he⟩ =>
      hV.free_notMem q (fun hx => hfree (Exists.imp (fun x => (hat q x).2) hx)) c
        ⟨r, hr, ((slabBand_eq_slabCoupon_iff hf h (hE q.1 (arcEnd_mem_Icc q.2)) c hr s).1
          he.symm).symm⟩
    port_used := fun x => (hV.port_used x).imp fun q hq => (hat q x).2 hq
    attached := fun i bb c p he => by
      have he' := (hat (i, bb) ⟨c, p⟩).1 he
      obtain ⟨hcol, hdir, -⟩ := hV.attached i bb c p he'
      exact ⟨hcol, hdir, exists_attached_slabBand hf h hn i bb c p he' s⟩ }

end Canon.SkeinDiagram

end
