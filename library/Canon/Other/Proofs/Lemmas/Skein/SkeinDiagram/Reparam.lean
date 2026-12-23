import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Skein.SkeinCategory

/-!
# Ribbon diagrams with other parameters

An increasing change of parameter for each strand, of degree one for a closed strand and of the
unit interval for an arc, gives a diagram with the same picture.

## Main results

* `Canon.SkeinDiagram.exists_reparam`.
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
  {X Y : SkeinObject V I S}

omit [FiniteDimensional ℝ E] in
/-- The strands of a diagram run with increasing changes of parameter are those of a diagram with
the same picture. -/
theorem exists_reparam (W : SkeinDiagram X Y) (φ : Fin W.graph.numLoops → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ1 : ∀ i t, φ i (t + 1) = φ i t + 1)
    (hφd : ∀ i t, 0 < deriv (φ i) t) (ψ : Fin W.graph.numEdges → ℝ → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) (Icc 0 1)) (h01 : ∀ i, ψ i 0 = 0 ∧ ψ i 1 = 1)
    (hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (ψ i) (Icc 0 1) t) :
    ∃ W' : SkeinDiagram X Y, W'.picture = W.picture ∧ W'.graph.HasPieces W.graph
      (fun i t => W.graph.loop i (φ i t)) (fun i t => W.graph.edge i (ψ i t))
      W.graph.coupon := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hmono : ∀ i, StrictMonoOn (ψ i) (Icc 0 1) := fun i => by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hψ i).continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
    exact hpos i u (Ioo_subset_Icc_self hu)
  have hm : ∀ i, MapsTo (ψ i) (Icc 0 1) (Icc 0 1) := fun i t ht =>
    ⟨(h01 i).1 ▸ (hmono i).monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      (h01 i).2 ▸ (hmono i).monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hsurj : ∀ i, SurjOn (ψ i) (Icc 0 1) (Icc 0 1) := fun i => by
    have := intermediate_value_Icc zero_le_one (hψ i).continuousOn
    rwa [(h01 i).1, (h01 i).2] at this
  have hm' : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ψ i t ∈ Ioo (0 : ℝ) 1 := fun i t ht =>
    ⟨(h01 i).1 ▸ hmono i (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
      (h01 i).2 ▸ hmono i (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hend : ∀ i (b : Fin 2), ψ i ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := fun i b => by
    fin_cases b
    · simpa using (h01 i).1
    · simpa using (h01 i).2
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (W.graph.edge i (ψ i u)).proj) (Icc 0 1) t
        (1 : ℝ) : E × ℝ) = derivWithin (ψ i) (Icc 0 1) t •
          (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (W.graph.edge i u).proj) (Icc 0 1) (ψ i t)
            (1 : ℝ) : E × ℝ) := fun i t ht =>
    mfderivWithin_curve_reparam (γ := fun u => (W.graph.edge i u).proj)
      (((W.graph.contMDiffOn_curve (Sum.inr i)) _ (hm i ht)).mdifferentiableWithinAt (by simp))
      ((hψ i).differentiableOn (by simp) t ht) (hm i) (hI t ht)
  have hvel' : ∀ i t, (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (W.graph.loop i (φ i u)).proj)
      univ t (1 : ℝ) : E × ℝ) = deriv (φ i) t •
        (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (W.graph.loop i u).proj) univ (φ i t)
          (1 : ℝ) : E × ℝ) := fun i t => by
    rw [← derivWithin_univ]
    exact mfderivWithin_curve_reparam (γ := fun u => (W.graph.loop i u).proj)
      (((W.graph.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp)
        _).mdifferentiableWithinAt)
      (((hφ i).differentiable (by simp) t).differentiableWithinAt) (mapsTo_univ _ _)
      uniqueDiffWithinAt_univ
  let P : RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
    ⟨W.graph.numLoops, W.graph.numEdges, W.graph.numCoupons, fun i t => W.graph.loop i (φ i t),
      fun i t => W.graph.edge i (ψ i t), W.graph.coupon, W.graph.loopColour, W.graph.edgeColour,
      W.graph.label⟩
  let P₀ : RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
    ⟨W.graph.numLoops, W.graph.numEdges, W.graph.numCoupons, W.graph.loop, W.graph.edge,
      W.graph.coupon, W.graph.loopColour, W.graph.edgeColour, W.graph.label⟩
  have hV : P₀.IsValid := W.graph.isValid_pieces (P := P₀) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    W.graph.smooth_coupon fun _ => rfl
  have hat : ∀ q : Fin W.graph.numEdges × Fin 2, P.endPoint q = P₀.endPoint q := fun q => by
    show (W.graph.edge q.1 (ψ q.1 _)).proj = _
    rw [hend]
    rfl
  have hP : P.IsValid :=
    { isFramedLinkBand := W.graph.isFramedLinkBand.reparam (σ := id) Function.injective_id hφ
        (fun i t => (hφd i t).ne') (d := fun _ => 1) (fun _ => .inl rfl) hφ1
      smooth_edge := fun i =>
        (W.graph.smooth_edge i).comp (hψ i).contMDiffOn (hm i)
      independent_edge := fun i t ht => by
        rw [hvel i t ht]
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        rw [smul_smul] at hab
        obtain ⟨ha, hb⟩ :=
          LinearIndependent.pair_iff.1 (W.graph.independent_edge i _ (hm i ht)) _ _ hab
        exact ⟨(mul_eq_zero.1 ha).resolve_right (hpos i t ht).ne', hb⟩
      smooth_coupon := W.graph.smooth_coupon
      immersed_coupon := W.graph.immersed_coupon
      injOn_edge := fun x hx y hy h => by
        have := W.graph.injOn_edge (x₁ := (x.1, ψ x.1 x.2)) (x₂ := (y.1, ψ y.1 y.2)) (hm _ hx)
          (hm _ hy) h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
        dsimp only at h1 h2
        obtain ⟨i, t⟩ := x
        obtain ⟨j, t'⟩ := y
        subst h1
        exact Prod.ext rfl ((hmono i).injOn hx hy h2)
      injOn_coupon := W.graph.injOn_coupon
      loop_ne_edge := fun i j s t ht => W.graph.loop_ne_edge i j _ _ (hm j ht)
      loop_notMem_coupon := fun i s => W.graph.loop_notMem_coupon i (φ i s)
      edge_notMem_coupon := fun i t ht c => W.graph.edge_notMem_coupon i _ (hm' i t ht) c
      free_notMem := fun q hq c => hat q ▸ hV.free_notMem q
        (fun hx => hq (Exists.imp (fun _ h => (hat q).trans h) hx)) c
      port_used := fun x => (hV.port_used x).imp fun q hq => (hat q).trans hq
      attached := fun i b c p h => by
        obtain ⟨hc, hd, a, e, hsgn, hae, hv, hf⟩ :=
          hV.attached i b c p ((hat (i, b)).symm.trans h)
        have hb := arcEnd_mem_Icc b
        set d := derivWithin (ψ i) (Icc 0 1) ((b : ℕ) : ℝ) with hddef
        have hd0 : 0 < d := hpos i _ hb
        refine ⟨hc, hd, d * a, e, ?_, by nlinarith, ?_, ?_⟩
        · split_ifs at hsgn ⊢
          exacts [mul_pos hd0 hsgn, by rw [← mul_neg]; exact mul_pos hd0 hsgn]
        · rw [hvel i _ hb, hend, mul_smul]
          exact congrArg (d • ·) hv
        · show ((W.graph.edge i (ψ i _)).2 : E × ℝ) = _
          rw [hend]
          exact hf }
  have hpic : RibbonPicture.ofGraph hP.toGraph = W.picture := by
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      rcases e with i | i
      · refine ⟨Sum.inl i, φ i t, mem_univ _, r * deriv (φ i) t, mul_pos hr (hφd i t), ?_⟩
        show ((W.graph.loop i (φ i t), ⟨_, r • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ))
          (fun u => (W.graph.loop i (φ i u)).proj) univ t (1 : ℝ) : E × ℝ)⟩,
          W.graph.loopColour i) : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) = _
        rw [hvel' i t, smul_smul]
        rfl
      · refine ⟨Sum.inr i, ψ i t, hm i ht, r * derivWithin (ψ i) (Icc 0 1) t,
          mul_pos hr (hpos i t ht), ?_⟩
        show ((W.graph.edge i (ψ i t), ⟨_, r • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ))
          (fun u => (W.graph.edge i (ψ i u)).proj) (Icc 0 1) t (1 : ℝ) : E × ℝ)⟩,
          W.graph.edgeColour i) : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) = _
        rw [hvel i t ht, smul_smul]
        rfl
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      rcases e with i | i
      · set k : ℤ := ⌊t - φ i 0⌋ with hk
        obtain ⟨t', -, ht'⟩ := intermediate_value_Icc zero_le_one (hφ i).continuous.continuousOn
          (show t - k ∈ Icc (φ i 0) (φ i 1) by
            have h1 := hφ1 i 0
            rw [zero_add] at h1
            constructor <;> linarith [Int.floor_le (t - φ i 0), Int.lt_floor_add_one (t - φ i 0)])
        have hb : W.graph.loop i (φ i t') = W.graph.loop i t := by
          rw [ht', sub_eq_add_neg, ← Int.cast_neg]
          exact W.graph.band_inl_add_int i t (-k)
        have hv : (r • W.graph.velocity (Sum.inl i) t : E × ℝ) =
            (r * (deriv (φ i) t')⁻¹) • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ))
              (fun u => (W.graph.loop i (φ i u)).proj) univ t' (1 : ℝ) : E × ℝ) := by
          rw [hvel' i t', smul_smul, mul_assoc, inv_mul_cancel₀ (hφd i t').ne', mul_one,
            W.graph.velocity_eq_of_curve_eq (e' := Sum.inl i) (t' := φ i t') ht (mem_univ _)
              (congrArg (fun b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) => b.proj) hb).symm]
          rfl
        refine ⟨Sum.inl i, t', mem_univ _, r * (deriv (φ i) t')⁻¹,
          mul_pos hr (inv_pos.2 (hφd i t')), ?_⟩
        exact Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext
          (congrArg (fun b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) => b.proj) hb).symm
          (heq_of_eq hv)) rfl)
      · obtain ⟨t', ht', rfl⟩ := hsurj i ht
        refine ⟨Sum.inr i, t', ht', r * (derivWithin (ψ i) (Icc 0 1) t')⁻¹,
          mul_pos hr (inv_pos.2 (hpos i t' ht')), ?_⟩
        have hv : (r • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (W.graph.edge i u).proj)
            (Icc 0 1) (ψ i t') (1 : ℝ) : E × ℝ) : E × ℝ) =
            (r * (derivWithin (ψ i) (Icc 0 1) t')⁻¹) • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ))
              (fun u => (W.graph.edge i (ψ i u)).proj) (Icc 0 1) t' (1 : ℝ) : E × ℝ) := by
          rw [hvel i t' ht', smul_smul, mul_assoc, inv_mul_cancel₀ (hpos i t' ht').ne', mul_one]
        exact congrArg (fun v : E × ℝ => ((W.graph.edge i (ψ i t'),
          ⟨(W.graph.edge i (ψ i t')).proj, v⟩, W.graph.edgeColour i) :
            RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ))) hv
  refine ⟨⟨hP.toGraph, fun i b e h => ?_, hpic ▸ W.collar⟩, hpic, Equiv.refl _, Equiv.refl _,
    Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  obtain ⟨k, hk⟩ := (W.graph.not_isAttached_iff (P := P₀) (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) i b).1
    fun hx => hP.not_isAttached h (Exists.imp (fun _ h' => (hat (i, b)).trans h') hx)
  change Fin W.graph.numEdges at i
  have hfree := W.free_end i b k hk
  show (W.graph.edge i (ψ i _)).proj.2 = 0 ∨ (W.graph.edge i (ψ i _)).proj.2 = 1
  simpa only [hend i b] using hfree

end Canon.SkeinDiagram

end
