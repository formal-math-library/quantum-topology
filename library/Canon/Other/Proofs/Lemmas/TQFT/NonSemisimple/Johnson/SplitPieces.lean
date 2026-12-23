import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyPoints
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ClosedExample
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitHalf
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPiece
import Mathlib.Topology.Separation.Connected

/-!
# The state and the test cut off by a split triple

The sublevel and the superlevel of a split triple, with the parts of the graph in them and the
restrictions of a class relative to the base points on the level, are a state and a test of the
surface.

## Main results

* `Canon.ColouredTriple.IsSplit.exists_class`;
* `Canon.ColouredTriple.IsSplit.exists_isSplitState`,
  `Canon.ColouredTriple.IsSplit.exists_isSplitTest`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}

namespace IsSplit

variable (h : X.IsSplit S f e)

include h

/-- A homomorphism on the first homology of the complement is given by a relative class. -/
theorem exists_class : ∃ c : X.LevelClass S e, RelativeCohomologyOne.toHomologyHom c = X.omega := by
  have _ := h.contMDiff_fun
  refine RelativeCohomologyOne.surjective_toHomologyHom (fun t ht htc a ha b hb => ?_) _
  have hfin : (Subtype.val '' t).Finite :=
    ((finite_range S.basePoint).image e).subset (image_subset_iff.2 ht)
  have hsub : (Subtype.val '' t).Subsingleton := not_nontrivial_iff.1 fun hn =>
    (htc.image _ continuous_subtype_val.continuousOn).infinite_of_nontrivial hn hfin
  exact Subtype.ext (hsub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb))

/-- The level has a collar along which the function has the sign of the parameter. -/
theorem exists_collar :
    ∃ δ > 0, ∃ c : S.surface.carrier × ℝ → X.manifold.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧ Injective c ∧ (∀ y, c (y, 0) = e y) ∧
      (∀ q, f (c q) = collarHeight δ q.2) ∧ (∀ x, f x = 0 → ∃ y, c (y, 0) = x) ∧
      IsOrientationPreserving (S.surface.orientation.prod ManifoldOrientation.real)
        X.manifold.orientation c := by
  obtain ⟨δ, hδ, c, hc, hci, hce, hh⟩ := exists_levelCollar (n := 2) h.contMDiff_fun
    h.contMDiff_param h.injective_param h.injective_differential h.range_param
    h.differential_ne_zero
  refine ⟨δ, hδ, c, hc, hci, hce, hh, fun x hx => ?_,
    isOrientationPreserving_levelCollar (n := 2) hδ h.contMDiff_fun hc hce hh h.outward⟩
  obtain ⟨y, hy⟩ := h.range_param.superset hx
  exact ⟨y, (hce y).trans hy⟩

/-- On the level a relative class with the values of the triple restricts to that of the
surface. -/
theorem map_levelClass {c : X.LevelClass S e}
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    {j : C(S.Punctured, ↥X.graph.imageᶜ)} (hj : ∀ y, (j y : X.manifold.carrier) = e y)
    (hm : MapsTo j S.baseSet (Subtype.val ⁻¹' (e '' range S.basePoint))) :
    RelativeCohomologyOne.map j hm c = S.omega :=
  RelativeCohomologyOne.injective_toHomologyHom_of_joined S.eq_of_joined <|
    AddMonoidHom.ext fun a => (RelativeCohomologyOne.toHomologyHom_map j hm c a).trans
      (by rw [hc]; exact h.omega_param j hj a)

end IsSplit

/-- What lies below a level and is connected there is connected in a manifold mapped onto the
sublevel. -/
theorem preimage_connectedComponentIn_subset {W M : Type} [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace M] [T2Space M] {j : W → M} (hj : Continuous j) (hi : Injective j) (x : W) :
    j ⁻¹' connectedComponentIn (range j) (j x) ⊆ connectedComponent x := by
  refine IsPreconnected.subset_connectedComponent ?_
    (mem_connectedComponentIn (mem_range_self x))
  rw [← (hj.isClosedEmbedding hi).isInducing.isPreconnected_image,
    image_preimage_eq_of_subset (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- A state of the surface on the sublevel of a split triple exists. -/
theorem IsSplit.exists_isSplitState [Nonempty S.surface.carrier] (h : X.IsSplit S f e)
    {c : X.LevelClass S e} (hc : RelativeCohomologyOne.toHomologyHom c = X.omega) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) S)
      (j : W.Carrier → X.manifold.carrier), X.IsSplitState S f e c W j := by
  obtain ⟨δ, hδ, col, hcol, hcoli, hce, hh, hzero, ho⟩ := h.exists_collar
  obtain ⟨P, hP, hPout⟩ := exists_sublevelPiece (S := S.surface) (M := X.manifold) hδ
    h.contMDiff_fun.continuous hcol hcoli hh hzero ho
  set ψ := closedBordismDiffeomorph 2 X.manifold
  let B : Bordism (DecoratedSurface.empty r).surface S.surface := P.toBordism
  let j : B.carrier → X.manifold.carrier := pieceInclusion P
  have hjs : ContMDiff (collarModel 2) (𝓡 3) ∞ j := contMDiff_pieceInclusion P
  have hji : Injective j := injective_pieceInclusion P
  have hjb : ∀ q, Bijective (differential (collarModel 2) (𝓡 3) j q) :=
    bijective_differential_pieceInclusion P
  have hjo : IsOrientationPreserving B.orientation X.manifold.orientation j :=
    isOrientationPreserving_pieceInclusion P
  have hjr : range j = {x | f x ≤ 0} := range_pieceInclusion P hP
  have hjf : ∀ y, j (B.outFace y) = e y := fun y => by
    show ψ.symm (P.outMap (y, 0)) = e y
    rw [hPout, ψ.symm_apply_apply, hce]
  have hbd : (collarModel 2).boundary B.carrier = range B.outFace := by
    rw [B.boundary_eq]
    ext x
    refine ⟨?_, fun ⟨y, hy⟩ => .inr ⟨(y, 0), rfl, hy⟩⟩
    rintro (⟨p, -⟩ | ⟨⟨y, z⟩, (rfl : z = 0), rfl⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.1
    · exact ⟨y, rfl⟩
  have : Nonempty B.carrier := ⟨B.outFace (Classical.arbitrary _)⟩
  obtain ⟨G, E, hends, hGbd, hGimg, hGc, hGs, hGmer⟩ := exists_halfGraph (g := f)
    h.contMDiff_fun h.contMDiff_param h.injective_param h.range_param h.image_inter
    h.coupon_ne_zero (fun i s t ht hst => ⟨(h.crossing i s t ht hst).1,
      right_ne_zero_of_mul (h.crossing i s t ht hst).2.1.ne', (h.crossing i s t ht hst).2.2⟩)
    h.isCompatible hjs hji hjb hjo hjr B.contMDiff_outFace hjf hbd
  have hmem : ∀ p, j p ∈ X.graph.image → p ∈ G.image := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := hGimg.superset ⟨hp, hjr.subset ⟨p, rfl⟩⟩
    exact hji hqp ▸ hq
  let k : C(↥G.imageᶜ, ↥X.graph.imageᶜ) := ⟨fun p => ⟨j p.1, fun hp => p.2 (hmem _ hp)⟩,
    (hjs.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k
      (Subtype.val ⁻¹' (B.inFace '' range (DecoratedSurface.empty r).basePoint ∪
        B.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' (e '' range S.basePoint)) := by
    rintro p (⟨_, ⟨i, -⟩, -⟩ | ⟨y, hy, hyp⟩)
    · exact i.elim0
    · exact ⟨y, hy, (hjf y).symm.trans (congrArg j hyp)⟩
  have hval : ∀ γ : C(Circle, ↥G.imageᶜ),
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map k hk c)
        (loopHomologyClass γ) = X.omega (loopHomologyClass (k.comp γ)) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, hc, singularHomologyMap_loopHomologyClass]
  have hnp : Fin (DecoratedSurface.empty r).numPoints → False := fun i => i.elim0
  let W : DecoratedCobordism (DecoratedSurface.empty r) S := {
    bordism := B
    weight := 0
    graph := G
    endEquiv := E.trans ⟨Sum.inr, Sum.elim (fun i => (hnp i).elim) id, fun _ => rfl,
      fun x => match x with
        | .inl i => (hnp i).elim
        | .inr _ => rfl⟩
    isMarkedEnd := fun i b n hn => by
      obtain ⟨hm, s, t, ht, hst, hb⟩ := hends i b n hn
      refine ⟨hm, ?_⟩
      have hd := (h.crossing (E n) s t ht hst).2.1
      rcases Bool.eq_false_or_eq_true (S.sign (E n)) with hs | hs <;>
        rw [hs] at hd ⊢ <;> simp at hd ⊢
      · exact hb.2 hd
      · exact fun h0 => lt_asymm hd (hb.1 h0)
    image_inter_boundary := hGbd.trans (by
      rw [show (DecoratedSurface.empty r).points = ∅ from eq_empty_of_forall_notMem
        fun _ ⟨i, _⟩ => hnp i, image_empty, empty_union])
    omega := RelativeCohomologyOne.map k hk c
    omega_inFace := fun _ _ _ => DecoratedCobordism.ClosedExample.eq_of_empty _ _
    omega_outFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact h.map_levelClass hc (fun y => (congrArg j (hφe y)).trans (hjf y)) _
    omega_meridian := fun s γ hγ => by
      rw [hval]
      exact hGmer k (fun _ => rfl) s γ hγ
    admissible := fun x _ => by
      have hsub : ∀ q, j q ∈ connectedComponentIn {p | f p ≤ 0} (j x) →
          q ∈ connectedComponent x := fun q hq =>
        preimage_connectedComponentIn_subset hjs.continuous hji x (by rwa [mem_preimage, hjr])
      rcases h.admissible (j x) (hjr.subset ⟨x, rfl⟩) with
        ⟨s, hs, t, ht, hmc⟩ | ⟨γ, hγ, hne⟩
      · have hle : X.graph.curve s t ∈ {p | f p ≤ 0} := connectedComponentIn_subset _ _ hmc
        obtain ⟨s', t', ht', -, hq⟩ := hGs.superset ⟨s, t, ht, hle, rfl⟩
        have hcs : X.graph.strandColour s = G.strandColour s' := congrArg Prod.fst hq
        refine .inl ⟨s', hcs ▸ hs, ?_⟩
        have hm : G.curve s' t' ∈ connectedComponent x := hsub _ (by
          rw [← show X.graph.curve s t = j (G.curve s' t') from
            congrArg (fun q => (q.2.1).proj) hq]
          exact hmc)
        have hdc : IsPreconnected (G.domain s') ∧ (0 : ℝ) ∈ G.domain s' := by
          rcases s' with i | i
          exacts [⟨isPreconnected_univ, mem_univ _⟩,
            ⟨isPreconnected_Icc, left_mem_Icc.2 zero_le_one⟩]
        rw [connectedComponent_eq hm]
        exact (hdc.1.image _ (G.contMDiffOn_curve s').continuousOn).subset_connectedComponent
          ⟨t', ht', rfl⟩ ⟨0, hdc.2, rfl⟩
      · have hr : ∀ w, (γ w : X.manifold.carrier) ∈ range j := fun w =>
          hjr.superset (connectedComponentIn_subset {p | f p ≤ 0} _ (hγ w))
        choose q hq using hr
        have hqc : Continuous q :=
          (hjs.continuous.isClosedEmbedding hji).isInducing.continuous_iff.2
          ((continuous_subtype_val.comp γ.continuous).congr fun w => (hq w).symm)
        have hqG : ∀ w, q w ∉ G.image := fun w hw =>
          (γ w).2 ((hGimg.subset ⟨q w, hw, hq w⟩).1)
        refine .inr ⟨⟨fun w => ⟨q w, hqG w⟩, hqc.subtype_mk _⟩,
          hsub (q 1) (by rw [hq]; exact hγ 1), fun m hm => hne m ?_⟩
        rw [hval] at hm
        refine Eq.trans (congrArg (fun δ => X.omega (loopHomologyClass δ)) ?_) hm
        exact ContinuousMap.ext fun w => Subtype.ext (hq w).symm }
  refine ⟨W, j, rfl, hjs, hji, hjo, hjr, hjf, hGimg, hGc, hGs, fun k' hk' hk'j => ?_⟩
  exact RelativeCohomologyOne.map_congr
    (ContinuousMap.ext fun p => Subtype.ext (hk'j p)) hk' hk c

/-- A test of the surface on the superlevel of a split triple exists. -/
theorem IsSplit.exists_isSplitTest [Nonempty S.surface.carrier]
    [ConnectedSpace X.manifold.carrier] (h : X.IsSplit S f e)
    {c : X.LevelClass S e} (hc : RelativeCohomologyOne.toHomologyHom c = X.omega) :
    ∃ (N : DecoratedCobordism S (DecoratedSurface.empty r))
      (j : N.Carrier → X.manifold.carrier), X.IsSplitTest S f e c N j := by
  obtain ⟨δ, hδ, col, hcol, hcoli, hce, hh, hzero, ho⟩ := h.exists_collar
  obtain ⟨P, hP, hPin⟩ := exists_superlevelPiece (S := S.surface) (M := X.manifold) hδ
    h.contMDiff_fun.continuous hcol hcoli hh hzero ho
  let B : Bordism S.surface (DecoratedSurface.empty r).surface := P.toBordism
  let j : B.carrier → X.manifold.carrier := pieceInclusion P
  have hjs : ContMDiff (collarModel 2) (𝓡 3) ∞ j := contMDiff_pieceInclusion P
  have hji : Injective j := injective_pieceInclusion P
  have hjb : ∀ q, Bijective (differential (collarModel 2) (𝓡 3) j q) :=
    bijective_differential_pieceInclusion P
  have hjo : IsOrientationPreserving B.orientation X.manifold.orientation j :=
    isOrientationPreserving_pieceInclusion P
  have hjr : range j = {x | 0 ≤ f x} := range_pieceInclusion P hP
  have hjf : ∀ y, j (B.inFace y) = e y := fun y => by
    show (closedBordismDiffeomorph 2 X.manifold).symm (P.inMap (y, 0)) = e y
    rw [hPin]
    exact ((closedBordismDiffeomorph 2 X.manifold).symm_apply_apply _).trans (hce y)
  have hbd : (collarModel 2).boundary B.carrier = range B.inFace := by
    rw [B.boundary_eq]
    ext x
    refine ⟨?_, fun ⟨y, hy⟩ => .inl ⟨(y, 0), rfl, hy⟩⟩
    rintro (⟨⟨y, z⟩, (rfl : z = 0), rfl⟩ | ⟨p, -⟩)
    · exact ⟨y, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.1
  have : Nonempty B.carrier := ⟨B.inFace (Classical.arbitrary _)⟩
  have hneg : ∀ x v, differential (𝓡 3) 𝓘(ℝ, ℝ) (-f) x v =
      -(differential (𝓡 3) 𝓘(ℝ, ℝ) f x v : ℝ) := fun x v => by
    rw [differential, mfderiv_neg]
    rfl
  have hzero' : (-f) ⁻¹' {0} = f ⁻¹' {0} := by ext x; simp
  have hsub : {x | (-f) x ≤ 0} = {x | 0 ≤ f x} := by ext x; simp
  obtain ⟨G, E, hends, hGbd, hGimg, hGc, hGs, hGmer⟩ := exists_halfGraph (g := -f)
    h.contMDiff_fun.neg h.contMDiff_param h.injective_param (hzero'.symm ▸ h.range_param)
    (hzero'.symm ▸ h.image_inter) (fun k q hq => neg_ne_zero.2 (h.coupon_ne_zero k q hq))
    (fun i s t ht hst => ⟨(h.crossing i s t ht hst).1,
      by rw [hneg]; exact neg_ne_zero.2 (right_ne_zero_of_mul (h.crossing i s t ht hst).2.1.ne'),
      (h.crossing i s t ht hst).2.2⟩)
    h.isCompatible hjs hji hjb hjo (hjr.trans hsub.symm) B.contMDiff_inFace hjf hbd
  rw [hsub] at hGimg hGc hGs
  have hmem : ∀ p, j p ∈ X.graph.image → p ∈ G.image := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := hGimg.superset ⟨hp, hjr.subset ⟨p, rfl⟩⟩
    exact hji hqp ▸ hq
  let k : C(↥G.imageᶜ, ↥X.graph.imageᶜ) := ⟨fun p => ⟨j p.1, fun hp => p.2 (hmem _ hp)⟩,
    (hjs.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k
      (Subtype.val ⁻¹' (B.inFace '' range S.basePoint ∪
        B.outFace '' range (DecoratedSurface.empty r).basePoint))
      (Subtype.val ⁻¹' (e '' range S.basePoint)) := by
    rintro p (⟨y, hy, hyp⟩ | ⟨_, ⟨i, -⟩, -⟩)
    · exact ⟨y, hy, (hjf y).symm.trans (congrArg j hyp)⟩
    · exact i.elim0
  have hval : ∀ γ : C(Circle, ↥G.imageᶜ),
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map k hk c)
        (loopHomologyClass γ) = X.omega (loopHomologyClass (k.comp γ)) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, hc, singularHomologyMap_loopHomologyClass]
  have hnp : Fin (DecoratedSurface.empty r).numPoints → False := fun i => i.elim0
  let N : DecoratedCobordism S (DecoratedSurface.empty r) := {
    bordism := B
    weight := 0
    graph := G
    endEquiv := E.trans ⟨Sum.inl, Sum.elim id (fun i => (hnp i).elim), fun _ => rfl,
      fun x => match x with
        | .inl _ => rfl
        | .inr i => (hnp i).elim⟩
    isMarkedEnd := fun i b n hn => by
      obtain ⟨hm, s, t, ht, hst, hb⟩ := hends i b n hn
      refine ⟨hm, ?_⟩
      have hd := (h.crossing (E n) s t ht hst).2.1
      rw [hneg] at hb
      rcases Bool.eq_false_or_eq_true (S.sign (E n)) with hs | hs <;>
        rw [hs] at hd ⊢ <;> simp at hd hb ⊢
      · rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
        · exact absurd (hb.1 rfl) (not_lt.2 hd.le)
        · rfl
      · intro h1
        exact absurd ((hb.2 hd).symm.trans h1) (by decide)
    image_inter_boundary := hGbd.trans (by
      rw [show (DecoratedSurface.empty r).points = ∅ from eq_empty_of_forall_notMem
        fun _ ⟨i, _⟩ => hnp i, image_empty, union_empty])
    omega := RelativeCohomologyOne.map k hk c
    omega_inFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact h.map_levelClass hc (fun y => (congrArg j (hφe y)).trans (hjf y)) _
    omega_outFace := fun _ _ _ => DecoratedCobordism.ClosedExample.eq_of_empty _ _
    omega_meridian := fun s γ hγ => by
      rw [hval]
      exact hGmer k (fun _ => rfl) s γ hγ
    admissible := fun x hx => by
      exfalso
      have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.manifold.carrier
      have hpos : j '' connectedComponent x ⊆ {p | 0 < f p} := by
        rintro _ ⟨p, hp, rfl⟩
        refine lt_of_le_of_ne (show 0 ≤ f (j p) from hjr.subset ⟨p, rfl⟩) fun h0 => ?_
        obtain ⟨y, hy⟩ := h.range_param.superset h0.symm
        exact disjoint_left.1 hx hp ⟨y, hji ((hjf y).trans hy)⟩
      have hop : IsOpen (j '' connectedComponent x) := by
        have heq : j '' connectedComponent x = connectedComponentIn {p | 0 < f p} (j x) := by
          refine subset_antisymm ((isPreconnected_connectedComponent.image _
            hjs.continuous.continuousOn).subset_connectedComponentIn
              ⟨x, mem_connectedComponent, rfl⟩ hpos) fun p hp => ?_
          have hsubr : ∀ q ∈ connectedComponentIn {p | 0 < f p} (j x), q ∈ range j := fun q hq =>
            hjr.superset (show 0 ≤ f q from
              le_of_lt (show 0 < f q from connectedComponentIn_subset {p | 0 < f p} _ hq))
          obtain ⟨q, rfl⟩ := hsubr p hp
          refine ⟨q, preimage_connectedComponentIn_subset hjs.continuous hji x ?_, rfl⟩
          exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn (hpos ⟨x, mem_connectedComponent, rfl⟩)) hsubr) hp
        rw [heq]
        exact (isOpen_lt continuous_const h.contMDiff_fun.continuous).connectedComponentIn
      have hcl : IsClosed (j '' connectedComponent x) :=
        (isClosed_connectedComponent.isCompact.image hjs.continuous).isClosed
      have huniv : j '' connectedComponent x = univ :=
        IsClopen.eq_univ ⟨hcl, hop⟩ ⟨_, x, mem_connectedComponent, rfl⟩
      obtain ⟨q, hq, hqe⟩ := huniv.superset (mem_univ (e (Classical.arbitrary _)))
      exact disjoint_left.1 hx hq ⟨_, (hji (hqe.trans (hjf _).symm)).symm⟩ }
  exact ⟨N, j, rfl, hjs, hji, hjo, hjr, hjf, hGimg, hGc, hGs, fun k' hk' hk'j =>
    RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext (hk'j p)) hk' hk c⟩

end Canon.ColouredTriple

end
