import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Preimage
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepMember
import Mathlib.Analysis.Convex.Topology

/-!
# Inverse images of a family of tangles

A family of tangles admissible at the cuts, whose breaks move smoothly with the parameter, lifts to
smooth families of tangles in the pieces that are inverse images of the members.

## Main results

* `Canon.Skein.exists_preimage_family`: the families.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- Tangles in the pieces over a tangle that has an inverse image are one themselves when they
contain everything over the points off the cuts. -/
theorem isPreimage_of_subset {T : Tangle S.punctured} {β' B : ∀ k, Tangle (G.piece k).punctured}
    (h' : G.IsPreimage T β') (hsub : ∀ k, (B k).support ⊆ G.framedProj k ⁻¹' T.support)
    (hoff : ∀ k z, G.framedProj k z ∈ T.support → G.proj k z.proj.1 ∈ G.offCut →
      z ∈ (B k).support) :
    G.IsPreimage T B := by
  intro k
  refine (hsub k).antisymm fun z hz => ?_
  by_cases hzc : G.proj k z.proj.1 ∈ G.offCut
  · exact hoff k z hz hzc
  -- inner points of the inverse image are off the cuts and dense in it
  have hin : ∀ w : FramedPoint (G.piece k).punctured,
      (𝓡∂ 2).IsInteriorPoint w.proj.1 → G.proj k w.proj.1 ∈ G.offCut := fun w hw => by
    by_contra hn
    obtain ⟨c, hc⟩ : ∃ c, (G.proj k w.proj.1 : S.carrier) ∈ (G.cutArc c).inner := by
      simpa [SurfaceGluing.offCut] using hn
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, w.proj.1⟩ rfl))
  rcases (h' k).symm.subset hz with h | h
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact absurd (hin _ ((β' k).isTangleBand.loop_interior i t)) hzc
  obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 h
  have hU : IsClosed (⋃ c, (B k).componentImage c) :=
    isClosed_iUnion_of_finite fun c => (B k).isClosed_componentImage c
  have hmem : (β' k).arcCurve i r ∈ ⋃ c, (B k).componentImage c := by
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    refine hU.closure_subset_iff.2 ?_ (((β' k).contMDiffOn_arcCurve i).continuousOn.mono
      hcl.le |>.image_closure ⟨r, hcl.ge hr, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.2 (Tangle.exists_componentImage_of_mem_support (hoff k ((β' k).arc i s)
      ((h' k).subset (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (Ioo_subset_Icc_self hs)⟩)))
      (hin _ ((β' k).isTangleBand.arc_interior i s hs))))
  obtain ⟨q, hq, hqr⟩ : ∃ q ∈ (B k).support, q.proj = ((β' k).arc i r).proj := by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hmem
    rcases c with l | l
    · obtain ⟨t, ht⟩ := hc
      exact ⟨_, .inl (mem_iUnion.2 ⟨l, mem_range_self t⟩), ht⟩
    · obtain ⟨t, ht, ht'⟩ := hc
      exact ⟨_, .inr (mem_iUnion.2 ⟨l, mem_image_of_mem _ ht⟩), ht'⟩
  rw [← G.framedProj_injective_at hqr
    (T.eq_of_mem_support (hsub k hq) hz (congrArg (G.thickProj k) hqr))]
  exact hq

/-- A time equal to a time of a strand is one. -/
lemma SameTime.mem_times {n m : ℕ} {c c' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameTime c s c' s')
    (hs : s' ∈ times c') : s ∈ times c := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  rcases c with i | i
  · trivial
  · simpa [hk rfl] using hs

variable {ι : Type*} {b : ι → LevelBand S.punctured} {n m : ℕ}
  {Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint S.punctured}

/-- A family admissible at the cuts whose segments move smoothly over an open interval of
parameters has smooth families of inverse images there. -/
theorem exists_preimage_family (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)
    (hΓ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c u => Γ c (x, u))
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c u => Γ c (x, u))
    {x₀ : ℝ} {V : Set ℝ} (hV : IsOpen V) (hVc : Convex ℝ V) (hx₀ : x₀ ∈ V)
    {P : Segment (cutBreaks G (hT x₀).tangle) → ℝ × ℝ → ℝ}
    (hP : ∀ j, ContDiffOn ℝ ∞ (P j) (V ×ˢ univ))
    (hnone : ∀ x ∈ V, ∀ i, cutBreaks G (hT x).tangle (.inl i) = ∅ ↔
      cutBreaks G (hT x₀).tangle (.inl i) = ∅)
    (hseg : ∀ x ∈ V, ∃ e : Segment (cutBreaks G (hT x₀).tangle) ≃
        Segment (cutBreaks G (hT x).tangle),
      ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, SameTime j.strand (P j (x, u)) (e j).strand ((e j).time u)) :
    ∃ (N M : Fin G.numPieces → ℕ)
      (D : ∀ k, Fin (N k) ⊕ Fin (M k) → ℝ × ℝ → FramedPoint (G.piece k).punctured),
      (∀ k c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (D k c) (V ×ˢ times c)) ∧
      ∀ x ∈ V, ∃ hD : ∀ k, IsTangle fun c u => D k c (x, u),
        G.IsPreimage (hT x).tangle fun k => (hD k).tangle := by
  classical
  have hadm' : ∀ x, IsAdmissible b (fun _ => 0) (hT x).tangle.strands := fun x => by
    rw [(hT x).strands_tangle]
    exact hadm x
  have hK := fun x => isBreaks_cutBreaks hb hcuts (hadm' x)
  have := (hK x₀).finite_segment
  choose e he using hseg
  have hpt : ∀ x (hx : x ∈ V) j, ∀ u ∈ Icc (0 : ℝ) 1,
      P j (x, u) ∈ times j.strand ∧ Γ j.strand (x, P j (x, u)) =
        (hT x).tangle.strands (e x hx j).strand ((e x hx j).time u) := fun x hx j u hu => by
    refine ⟨(he x hx j u hu).mem_times
      ((e x hx j).Icc_subset_times (hK x) ((e x hx j).time_mem_Icc (hK x) hu)), ?_⟩
    rw [(hT x).strands_tangle]
    exact ((hT x).eq_of_sameTime (he x hx j u hu)).symm
  -- the segments and the loops off the cuts, lifted with the parameter
  have hsl : ∀ j : Segment (cutBreaks G (hT x₀).tangle), ∃ k,
      ∃ a : ℝ × ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ a (V ×ˢ Icc 0 1) ∧
      ∀ p ∈ V ×ˢ Icc (0 : ℝ) 1, G.framedProj k (a p) = Γ j.strand (p.1, P j p) := fun j => by
    refine G.exists_framed_lift (hV.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one))
      (prod_mono_right Ioo_subset_Icc_self) ?_ (hVc.prod (convex_Ioo 0 1))
      ⟨(x₀, 1 / 2), hx₀, by norm_num⟩ (w := fun p => Γ j.strand (p.1, P j p)) ?_ ?_
    · rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact prod_mono_left subset_closure
    · exact (hΓ _).comp ((contDiffOn_fst.prodMk ((hP j).mono (prod_mono_right (subset_univ _)))
        ).contMDiffOn) fun p hp => mk_mem_prod (mem_univ p.1) (hpt p.1 hp.1 j p.2 hp.2).1
    · intro p hp
      rw [(hpt p.1 hp.1 j p.2 (Ioo_subset_Icc_self hp.2)).2]
      exact strandPos_time_mem_offCut (hK p.1) (e p.1 hp.1 j) hp.2
  choose κ a₀ has₀ ha₀ using hsl
  have hll : ∀ i : {i // cutBreaks G (hT x₀).tangle (.inl i) = ∅}, ∃ k,
      ∃ a : ℝ × ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ a (V ×ˢ univ) ∧
      ∀ p ∈ V ×ˢ (univ : Set ℝ), G.framedProj k (a p) = Γ (.inl i.1) p := fun i => by
    refine G.exists_framed_lift (K := V ×ˢ univ) (O := V ×ˢ univ)
      (hV.uniqueDiffOn.prod uniqueDiffOn_univ) subset_rfl subset_closure
      (hVc.prod convex_univ) ⟨(x₀, 0), hx₀, trivial⟩
      ((hΓ (.inl i.1)).mono (prod_mono (subset_univ _) subset_rfl)) fun p hp => ?_
    by_contra h
    exact (((hnone p.1 hp.1 i.1).2 i.2).subset (.inl ⟨trivial, h⟩) : p.2 ∈ (∅ : Set ℝ))
  choose κ' l₀ hls₀ hl₀ using hll
  have hA : ∀ k, ∀ j : {j // κ j = k}, ∃ a : ℝ × ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ a (V ×ˢ Icc 0 1) ∧
      ∀ p ∈ V ×ˢ Icc (0 : ℝ) 1, G.framedProj k (a p) = Γ j.1.strand (p.1, P j.1 p) := by
    rintro k ⟨j, rfl⟩
    exact ⟨a₀ j, has₀ j, ha₀ j⟩
  choose A hAs hA using hA
  have hL : ∀ k, ∀ i : {i // κ' i = k}, ∃ a : ℝ × ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ a (V ×ˢ univ) ∧
      ∀ p ∈ V ×ˢ (univ : Set ℝ), G.framedProj k (a p) = Γ (.inl i.1.1) p := by
    rintro k ⟨i, rfl⟩
    exact ⟨l₀ i, hls₀ i, hl₀ i⟩
  choose L hLs hL using hL
  let eA := fun k => Finite.equivFin {j // κ j = k}
  let eL := fun k => Finite.equivFin {i // κ' i = k}
  refine ⟨fun k => Nat.card {i // κ' i = k}, fun k => Nat.card {j // κ j = k},
    fun k => Sum.elim (fun i => L k ((eL k).symm i)) fun i => A k ((eA k).symm i), ?_,
    fun x hx => ?_⟩
  · rintro k (i | i)
    exacts [hLs _ _, hAs _ _]
  have hmem : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → (x, u) ∈ V ×ˢ Icc (0 : ℝ) 1 := fun hu => ⟨hx, hu⟩
  have hLx : ∀ k i t, G.framedProj k (L k i (x, t)) = (hT x).tangle.loop i.1.1 t := fun k i t =>
    hL k i (x, t) ⟨hx, trivial⟩
  -- a lift of a loop off the cuts is the loop of that piece over it
  have hloop : ∀ k (i : {i // κ' i = k}), Periodic (fun t => L k i (x, t)) 1 ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (L k i (x, t)).proj.1) ∧
      ∀ t, LinearIndependent ℝ
        ![curveVelocity thickeningModel (fun u => (L k i (x, u)).proj) t, (L k i (x, t)).2] := by
    intro k i
    obtain ⟨k', a, -, hper, haf, hai, hav⟩ :=
      exists_loop_lift (T := (hT x).tangle) ((hnone x hx i.1.1).2 i.1.2)
    have hp : ∀ t, G.proj k' (a t).proj.1 = G.proj k (L k i (x, t)).proj.1 ∧
        G.proj k' (a t).proj.1 ∈ G.offCut := fun t => by
      have h1 := congrArg (fun p : FramedPoint S.punctured => p.proj.1) (haf t)
      refine ⟨h1.trans (congrArg (fun p : FramedPoint S.punctured => p.proj.1) (hLx k i t)).symm,
        ?_⟩
      rw [show G.proj k' (a t).proj.1 = strandPos (hT x).tangle (.inl i.1.1) t from h1]
      by_contra h
      exact (((hnone x hx i.1.1).2 i.1.2).subset (.inl ⟨trivial, h⟩) : t ∈ (∅ : Set ℝ))
    obtain rfl : k' = k := congrArg Sigma.fst
      (G.eq_of_proj_eq (x := ⟨k', (a 0).proj.1⟩) (y := ⟨k, _⟩) (hp 0).1 (hp 0).2)
    have he : (fun t => L k' i (x, t)) = a := funext fun t =>
      G.framedProj_injective_at
        (Prod.ext (SurfaceGluing.eq_of_proj_eq_same (hp t).1 (hp t).2).symm
          ((congrArg (fun p : FramedPoint S.punctured => p.proj.2) (hLx k' i t)).trans
            (congrArg (fun p : FramedPoint S.punctured => p.proj.2) (haf t)).symm :))
        ((hLx k' i t).trans (haf t).symm)
    subst he
    exact ⟨hper, hai, hav⟩
  have hD : ∀ k, IsTangle fun c u => Sum.elim (fun i => L k ((eL k).symm i))
      (fun i => A k ((eA k).symm i)) c (x, u) := fun k => by
    exact isTangleBand_of_lifts hb hcuts hedge (hadm' x)
      (seg := fun i => e x hx ((eA k).symm i).1)
      ((e x hx).injective.comp (Subtype.val_injective.comp (eA k).symm.injective))
      (fun i => (hAs k ((eA k).symm i)).comp
        ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn) fun u hu => hmem hu)
      (fun i u hu => (hA k _ (x, u) (hmem hu)).trans (hpt x hx _ u hu).2)
      (loop := fun i => ((eL k).symm i).1.1)
      (fun i i' h => (eL k).symm.injective (Subtype.ext (Subtype.ext h)))
      (fun i => (hnone x hx _).2 ((eL k).symm i).1.2)
      (fun i => contMDiffOn_univ.1 ((hLs k ((eL k).symm i)).comp
        ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn) fun u _ => ⟨hx, trivial⟩))
      (fun i => (hloop k ((eL k).symm i)).1) (fun i t => hLx k _ t)
      (fun i => (hloop k ((eL k).symm i)).2.1) fun i => (hloop k ((eL k).symm i)).2.2
  refine ⟨hD, ?_⟩
  obtain ⟨β', hβ', -⟩ := exists_segmentPreimage_of_isAdmissible hb hcuts hedge (hadm' x)
  refine isPreimage_of_subset hβ' (fun k => ?_) fun k z hz hzc => ?_
  · rintro _ (h | h)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      show G.framedProj k (L k ((eL k).symm i) (x, t)) ∈ (hT x).tangle.support
      rw [hLx]
      exact .inl (mem_iUnion.2 ⟨_, mem_range_self t⟩)
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
      show G.framedProj k (A k ((eA k).symm i) (x, u)) ∈ (hT x).tangle.support
      rw [hA _ _ _ (hmem hu), (hpt x hx _ u hu).2]
      exact strands_mem_support ((e x hx _).Icc_subset_times (hK x)
        ((e x hx _).time_mem_Icc (hK x) hu))
  obtain ⟨c, t, ht, hct⟩ := exists_of_mem_support hz
  have hsame : ∀ {q : FramedPoint (G.piece k).punctured},
      G.framedProj k q = G.framedProj k z → q = z := fun {q} hq =>
    G.framedProj_injective_at (Prod.ext (SurfaceGluing.eq_of_proj_eq_same
      (congrArg (fun p : FramedPoint S.punctured => p.proj.1) hq.symm :) hzc).symm
      (congrArg (fun p : FramedPoint S.punctured => p.proj.2) hq :)) hq
  have hpiece : ∀ {k'} {q : FramedPoint (G.piece k').punctured},
      G.framedProj k' q = G.framedProj k z → k' = k := fun {k' q} hq =>
    (congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨k, z.proj.1⟩) (y := ⟨k', q.proj.1⟩)
      (congrArg (fun p : FramedPoint S.punctured => p.proj.1) hq.symm :) hzc)).symm
  by_cases hne : (cutBreaks G (hT x).tangle c).Nonempty
  · obtain ⟨j', u, hu, hst, -⟩ := (hK x).exists_segment hne ht
    set j := (e x hx).symm j'
    have hw : Γ j.strand (x, P j (x, u)) = G.framedProj k z := by
      rw [(hpt x hx j u hu).2, Equiv.apply_symm_apply, ← hct]
      exact ((hT x).tangle.isTangle_strands.eq_of_sameTime hst).symm
    have hk : κ j = k := hpiece ((ha₀ j (x, u) (hmem hu)).trans hw)
    refine .inr (mem_iUnion.2 ⟨eA k ⟨j, hk⟩, u, hu, ?_⟩)
    show A k ((eA k).symm (eA k ⟨j, hk⟩)) (x, u) = z
    rw [Equiv.symm_apply_apply]
    exact hsame ((hA k ⟨j, hk⟩ (x, u) (hmem hu)).trans hw)
  · rcases c with i | i
    · have hi := (hnone x hx i).1 (not_nonempty_iff_eq_empty.1 hne)
      have hk : κ' ⟨i, hi⟩ = k := hpiece ((hl₀ ⟨i, hi⟩ (x, t) ⟨hx, trivial⟩).trans hct)
      refine .inl (mem_iUnion.2 ⟨eL k ⟨⟨i, hi⟩, hk⟩, t, ?_⟩)
      show L k ((eL k).symm (eL k ⟨⟨i, hi⟩, hk⟩)) (x, t) = z
      rw [Equiv.symm_apply_apply]
      exact hsame ((hLx k _ t).trans hct)
    · exact absurd ⟨0, ((hK x).mem_ends i).1⟩ hne

end Canon.Skein

end
