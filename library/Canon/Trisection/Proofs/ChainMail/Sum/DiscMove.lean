/-
The disc theorem away from a compact set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# The disc theorem away from a compact set

In a connected oriented three-manifold two families of disjoint topological discs that avoid a
compact set with connected complement, discs with one index having the same orientation,
correspond under an orientation preserving homeomorphism that does not move the points near the
compact set.

## Main results

* `HandleCalculus.exists_homeomorph_eqOn_discs_off`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Canon (ManifoldOrientation IsTopologicallyOrientationPreserving standardOrientation
  PreservesOrientationAt euclideanOrientation)
open Canon.Smoothing (HandleStraightens)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- Homeomorphisms that each move one of finitely many sets within itself and fix the others and
one further set combine into one fixing that set. -/
private theorem exists_homeomorph_eqOn_each_off
    {k : Type*} [Finite k] (C : k → Set M)
    {A : Set M} (f : k → M ≃ₜ M)
    (ho : ∀ s, ∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o (f s))
    (hmaps : ∀ s, MapsTo (f s) (C s) (C s)) (hfix : ∀ s t, t ≠ s → EqOn (f s) id (C t))
    (hA : ∀ s, EqOn (f s) id A) :
    ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      (∀ s, EqOn q (f s) (C s)) ∧ EqOn q id A := by
  obtain ⟨q, hq, hqs⟩ := Canon.exists_homeomorph_eqOn_each
    (fun s : Option k => s.elim A C) (fun s => s.elim (Homeomorph.refl M) f)
    (fun
      | none => fun o => Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
          mdifferentiable_id (Canon.isOrientationPreserving_id o)
      | some s => ho s)
    (fun
      | none => fun x hx => hx
      | some s => hmaps s)
    (fun
      | none => fun _ _ _ _ => rfl
      | some s => fun
        | none => fun _ => hA s
        | some t => fun h => hfix s t fun e => h (congrArg some e))
  exact ⟨q, hq, fun s => hqs (some s), hqs none⟩

/-- The discs of a family are squeezed into their images without moving a closed set off them. -/
private theorem exists_homeomorph_squeeze_off [ConnectedSpace M]
    {k : Type*} [Finite k] {i : k → E3 → M}
    (hi : ∀ s, IsOpenEmbedding (i s))
    (hd : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    {A : Set M} (hA : IsClosed A) (hAd : ∀ s, Disjoint (i s '' closedBall 0 1) A)
    {ε : k → ℝ} (hε : ∀ s, 0 < ε s) (hε1 : ∀ s, ε s ≤ 1) :
    ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      (∀ s, ∀ v ∈ closedBall (0 : E3) 1, q (i s v) = i s (ε s • v)) ∧ EqOn q id A := by
  choose f ho hf hfix using fun s => Canon.exists_homeomorph_squeeze (hi s)
    (A := A ∪ ⋃ (t) (_ : t ≠ s), i t '' closedBall 0 1)
    (hA.union (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_closedBall (0 : E3) 1).image (hi t).continuous).isClosed))
    ((hAd s).union_right (disjoint_iUnion₂_right.2 fun t ht => hd ht.symm)) (hε s) (hε1 s)
  obtain ⟨q, hq, hqs, hqA⟩ := exists_homeomorph_eqOn_each_off (fun s => i s '' closedBall 0 1) f
    ho (fun s x hx => by
      obtain ⟨v, hv, rfl⟩ := hx
      rw [hf s v hv]
      refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg (hε s).le]
      exact mul_le_one₀ (hε1 s) (norm_nonneg _) (mem_closedBall_zero_iff.1 hv))
    (fun s t hst x hx => hfix s (.inr (mem_iUnion₂.2 ⟨t, hst, hx⟩)))
    fun s x hx => hfix s (.inl hx)
  exact ⟨q, hq, fun s v hv => (hqs s (mem_image_of_mem _ hv)).trans (hf s v hv), hqA⟩

/-- The centres of the discs of a family are made regular without moving a set off them. -/
private theorem exists_homeomorph_centres_off [ConnectedSpace M] (H : HandleStraightens 0)
    {k : Type*} [Finite k] {i : k → E3 → M} (hi : ∀ s, IsOpenEmbedding (i s))
    (hd : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    {A : Set M} (hAd : ∀ s, Disjoint (i s '' closedBall 0 1) A) :
    ∃ h : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) ∧
      (∀ s, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ i s) 0) ∧ EqOn h id A := by
  choose f hf hfd using fun s => Canon.exists_homeomorph_regular_centre H (hi s)
  obtain ⟨h, ho, hh, hA⟩ := exists_homeomorph_eqOn_each_off (fun s => i s '' closedBall 0 1) f
    (fun s o => Canon.isTopologicallyOrientationPreserving_of_fixed_off_disc (hi s) (hf s) o)
    (fun s x hx => by_contra fun h => by
      rw [(f s).injective (hf s _ h)] at h
      exact h hx)
    (fun s t hst x hx => hf s x (disjoint_left.1 (hd hst) hx))
    fun s x hx => hf s x (disjoint_right.1 (hAd s) hx)
  refine ⟨h, ho, fun s => (hfd s).congr_of_eventuallyEq ?_, hA⟩
  filter_upwards [closedBall_mem_nhds (0 : E3) one_pos] with v hv
  exact hh s (mem_image_of_mem _ hv)

/-- Germs of discs in an open connected part are moved to one another by a homeomorphism supported
in a compact subset of the part. -/
private theorem exists_homeomorph_germs (o : ManifoldOrientation (𝓡 3) M)
    (V : TopologicalSpace.Opens M) (hV : IsPreconnected (V : Set M)) (hVne : (V : Set M).Nonempty)
    {k : Type*} [Finite k] {i j : k → E3 → M} (hiV : ∀ s v, i s v ∈ V) (hjV : ∀ s v, j s v ∈ V)
    (hi : ∀ s, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (i s) 0)
    (hj : ∀ s, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (j s) 0)
    (hio : ∀ s, PreservesOrientationAt (standardOrientation 3) o (i s) 0)
    (hjo : ∀ s, PreservesOrientationAt (standardOrientation 3) o (j s) 0)
    (hid : Injective fun s => i s 0) (hjd : Injective fun s => j s 0) :
    ∃ (G : M ≃ₜ M) (S : Set M), IsCompact S ∧ S ⊆ V ∧ EqOn G id Sᶜ ∧
      (∀ x ∈ V, Canon.IsTopologicallyOrientationPreservingAt o o G x) ∧
      ∀ s, ∀ᶠ v in 𝓝 (0 : E3), G (i s v) = j s v := by
  have : ConnectedSpace V := Subtype.connectedSpace ⟨hVne, hV⟩
  let i' : k → E3 → V := fun s v => ⟨i s v, hiV s v⟩
  let j' : k → E3 → V := fun s v => ⟨j s v, hjV s v⟩
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : V → M) :=
    V.isLocalDiffeomorph_val
  have hl : ∀ {f : E3 → M} (hf : ∀ v, f v ∈ V), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v => (⟨f v, hf v⟩ : V)) 0 := fun hf h =>
    (hval _).of_comp (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      h.contMDiffAt.continuousAt) h
  have ho : ∀ {f : E3 → M} (hf : ∀ v, f v ∈ V), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 →
      PreservesOrientationAt (standardOrientation 3) o f 0 →
      PreservesOrientationAt (standardOrientation 3) (o.restrict V)
        (fun v => (⟨f v, hf v⟩ : V)) 0 := fun {f} hf h hp => by
    have hb := Canon.bijective_differential (hl hf h) (by simp)
    refine (Canon.preservesOrientationAt_or_neg hb).resolve_right fun hn => ?_
    have hc : PreservesOrientationAt (standardOrientation 3) (-o) f 0 :=
      PreservesOrientationAt.comp (g := (Subtype.val : V → M))
        (Canon.preservesOrientationAt_neg_neg_iff.2
          (ManifoldOrientation.isOrientationPreserving_restrict o V _)) hn
        ((hval _).mdifferentiableAt (by simp)) ((hl hf h).mdifferentiableAt (by simp))
    exact hp.not_neg hc
  obtain ⟨g, ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, S, hS, hΦS⟩, hgs⟩ :=
    Canon.exists_isCompactlyIsotopicToId_germs (n := 3) (o := o.restrict V)
      (p := euclideanOrientation 3) (j := i') (j' := j') (by norm_num)
      (fun s => hl _ (hi s)) (fun s => hl _ (hj s)) (fun s => ho _ (hi s) (hio s))
      (fun s => ho _ (hj s) (hjo s)) (fun s t e => hid (congrArg Subtype.val e))
      (fun s t e => hjd (congrArg Subtype.val e))
  obtain ⟨G, hG, hGout⟩ := Canon.exists_homeomorph_extend (Y := M)
    V.isOpen.isOpenEmbedding_subtypeVal (Φ 1).toHomeomorph hS fun x hx => hΦS 1 x hx
  have hgo : Canon.IsOrientationPreserving (o.restrict V) (o.restrict V) g :=
    Canon.IsCompactlyIsotopicToId.isOrientationPreserving
      ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, S, hS, hΦS⟩
  refine ⟨G, Subtype.val '' S, hS.image continuous_subtype_val, fun _ ⟨x, _, e⟩ => e ▸ x.2,
    fun x hx => hGout x hx, fun x hx => ?_, fun s => ?_⟩
  · have hd : MDifferentiableAt (𝓡 3) (𝓡 3) g ⟨x, hx⟩ :=
      hΦ1 ▸ (Φ 1).contMDiff.mdifferentiableAt (by simp)
    have hp : PreservesOrientationAt (o.restrict V) o (fun y : V => G y) ⟨x, hx⟩ := by
      refine (PreservesOrientationAt.comp (g := (Subtype.val : V → M))
        (ManifoldOrientation.isOrientationPreserving_restrict o V _) (hgo _)
        ((hval _).mdifferentiableAt (by simp)) hd).congr
          (Eventually.of_forall fun y => ?_)
      show G (y : M) = ((g y : V) : M)
      rw [hG y, ← hΦ1]
      rfl
    refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff (f := G) ⟨x, hx⟩).1 ?_
    have hm : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y : V => G y) ⟨x, hx⟩ :=
      (((hval _).mdifferentiableAt (by simp)).comp _ hd).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by
          show G (y : M) = ((g y : V) : M)
          rw [hG y, ← hΦ1]
          rfl)
    refine Canon.PreservesOrientationAt.isTopologicallyOrientationPreservingAt hp
      (G.continuous.comp continuous_subtype_val) hm ?_
    refine Canon.bijective_differential (n := ∞) ?_ (by simp)
    refine (((Φ 1).isLocalDiffeomorph ⟨x, hx⟩).comp (g := (Subtype.val : V → M))
      (hg := hval _)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show G (y : M) = (((Φ 1) y : V) : M)
    rw [hG y]
    rfl
  · filter_upwards [hgs s] with v hv
    show G (((i' s v) : V) : M) = j s v
    rw [hG]
    exact congrArg Subtype.val ((congrFun hΦ1 (i' s v)).trans hv)

/-- **The disc theorem away from a compact set.** -/
theorem exists_homeomorph_eqOn_discs_off [ConnectedSpace M] (o : ManifoldOrientation (𝓡 3) M)
    {A : Set M} (hA : IsCompact A) (hAc : IsPreconnected Aᶜ) {k : Type*} [Finite k]
    (i j : k → E3 → M) (hi : ∀ s, IsOpenEmbedding (i s)) (hj : ∀ s, IsOpenEmbedding (j s))
    (hor : ∀ s,
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) o (j s) ∨
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (j s))
    (hdi : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    (hdj : Pairwise fun s t => Disjoint (j s '' closedBall 0 1) (j t '' closedBall 0 1))
    (hAi : ∀ s, Disjoint (i s '' closedBall 0 1) A)
    (hAj : ∀ s, Disjoint (j s '' closedBall 0 1) A) :
    ∃ e : M ≃ₜ M, IsTopologicallyOrientationPreserving o o e ∧
      (∀ s, EqOn (e ∘ i s) (j s) (closedBall 0 1)) ∧ ∀ x ∈ A, e =ᶠ[𝓝 x] id := by
  classical
  have H : HandleStraightens 0 := Canon.Smoothing.handleStraightens_zero
  rcases eq_empty_or_nonempty A with rfl | hAne
  · obtain ⟨e, he, hed⟩ := Canon.exists_homeomorph_eqOn_discs H o i j hi hj hor hdi hdj
    exact ⟨e, he, hed, fun x hx => absurd hx (notMem_empty x)⟩
  rcases isEmpty_or_nonempty k with hk | ⟨⟨s₀⟩⟩
  · exact ⟨Homeomorph.refl M, Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      mdifferentiable_id (Canon.isOrientationPreserving_id o), isEmptyElim,
      fun x _ => Eventually.of_forall fun _ => rfl⟩
  -- a closed neighbourhood of the set off all discs
  have := ChartedSpace.locallyCompactSpace E3 M
  set Z : Set M := (⋃ s, i s '' closedBall 0 1) ∪ ⋃ s, j s '' closedBall 0 1
  have hZ : IsCompact Z := (isCompact_iUnion fun s =>
    (isCompact_closedBall _ _).image (hi s).continuous).union (isCompact_iUnion fun s =>
      (isCompact_closedBall _ _).image (hj s).continuous)
  obtain ⟨A', hA', hAA', hA'Z⟩ := exists_compact_between hA hZ.isClosed.isOpen_compl
    fun x hx hxZ => hxZ.elim
      (fun h => by obtain ⟨s, hs⟩ := mem_iUnion.1 h; exact disjoint_left.1 (hAi s) hs hx)
      fun h => by obtain ⟨s, hs⟩ := mem_iUnion.1 h; exact disjoint_left.1 (hAj s) hs hx
  have hA'i : ∀ s, Disjoint (i s '' closedBall 0 1) A' := fun s => disjoint_left.2 fun x hx hx' =>
    hA'Z hx' (.inl (mem_iUnion.2 ⟨s, hx⟩))
  have hA'j : ∀ s, Disjoint (j s '' closedBall 0 1) A' := fun s => disjoint_left.2 fun x hx hx' =>
    hA'Z hx' (.inr (mem_iUnion.2 ⟨s, hx⟩))
  obtain ⟨a, hao, had, haA⟩ := exists_homeomorph_centres_off H hi hdi hA'i
  obtain ⟨b, hbo, hbd, hbA⟩ := exists_homeomorph_centres_off H hj hdj hA'j
  -- the germs, read on a small ball and turned to be positive
  have hgerm : ∀ s, ∃ R : E3 ≃ₗᵢ[ℝ] E3,
      PreservesOrientationAt (standardOrientation 3) o (a ∘ i s ∘ R) 0 ∧
        PreservesOrientationAt (standardOrientation 3) o (b ∘ j s ∘ R) 0 := fun s => by
    have hsmooth : ∀ {h : M ≃ₜ M} {f : E3 → M} {o' : ManifoldOrientation (𝓡 3) M},
        (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) →
        IsTopologicallyOrientationPreserving (standardOrientation 3) o' f →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
        PreservesOrientationAt (standardOrientation 3) o' (h ∘ f) 0 := fun hh hf hl =>
      ((hh _).homeomorph_comp hf).preservesOrientation (hl.mdifferentiableAt (by simp))
        (Canon.bijective_differential hl (by simp))
    rcases hor s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨.refl ℝ E3, hsmooth hao h₁ (had s), hsmooth hbo h₂ (hbd s)⟩
    · refine ⟨Canon.PuncturedSum.reflect 2, ?_⟩
      have hR := (Canon.PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph
      have aux : ∀ {f : E3 → M}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 →
          PreservesOrientationAt (standardOrientation 3) (-o) f 0 →
          PreservesOrientationAt (standardOrientation 3) o (f ∘ Canon.PuncturedSum.reflect 2) 0 :=
        fun {f} hl hp => by
        have h0 : Canon.PuncturedSum.reflect 2 (0 : E3) = 0 := map_zero _
        exact PreservesOrientationAt.comp (g := f) (o' := -standardOrientation 3)
          (by rw [h0]; exact Canon.preservesOrientationAt_neg_left_iff.2 hp)
          (Canon.isOrientationPreserving_reflect 2 0)
          (by rw [h0]; exact hl.mdifferentiableAt (by simp))
          (((Canon.PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
            0).mdifferentiableAt (by simp))
      exact ⟨aux (had s) (hsmooth hao h₁ (had s)), aux (hbd s) (hsmooth hbo h₂ (hbd s))⟩
  choose R hRa hRb using hgerm
  let V : TopologicalSpace.Opens M := ⟨Aᶜ, hA.isClosed.isOpen_compl⟩
  have hnb : ∀ {f : k → E3 → M} (h : M ≃ₜ M) (hf : ∀ s, IsOpenEmbedding (f s)),
      (∀ s, Disjoint (f s '' closedBall 0 1) A) → EqOn h id A →
      ∀ s v, h (f s (R s (OpenPartialHomeomorph.univBall (0 : E3) 1 v))) ∈ V := by
    intro f h hf hd hh s v hm
    have hv : R s (OpenPartialHomeomorph.univBall (0 : E3) 1 v) ∈ closedBall (0 : E3) 1 := by
      have h := (OpenPartialHomeomorph.univBall (0 : E3) 1).map_source (x := v)
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      rw [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff] at h
      rw [mem_closedBall_zero_iff, (R s).norm_map]
      exact h.le
    refine disjoint_left.1 (hd s) (mem_image_of_mem _ hv) ?_
    have hm' : h (h (f s (R s (OpenPartialHomeomorph.univBall (0 : E3) 1 v)))) =
        h (f s (R s (OpenPartialHomeomorph.univBall (0 : E3) 1 v))) := hh hm
    rwa [h.injective hm'] at hm
  set u : E3 → E3 := ⇑(OpenPartialHomeomorph.univBall (0 : E3) 1) with hu
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hud : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u 0 :=
    Canon.isLocalDiffeomorphAt_univBall one_pos 0
  have huo : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) u 0 :=
    Canon.isOrientationPreserving_univBall one_pos 0
  have hl : ∀ {h : M ≃ₜ M} {f : E3 → M} (R : E3 ≃ₗᵢ[ℝ] E3),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v => h (f (R (u v)))) 0 := fun {h f} R hh =>
    hud.comp (g := h ∘ f ∘ R) (hg := by
      rw [hu0]
      exact (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h ∘ f)
        (hg := by
          show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) (R 0)
          rwa [map_zero]))
  have hp : ∀ {h : M ≃ₜ M} {f : E3 → M} (R : E3 ≃ₗᵢ[ℝ] E3),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
      PreservesOrientationAt (standardOrientation 3) o (h ∘ f ∘ R) 0 →
      PreservesOrientationAt (standardOrientation 3) o (fun v => h (f (R (u v)))) 0 :=
    fun {h f} R hh hp => by
      refine PreservesOrientationAt.comp (g := h ∘ f ∘ R) (by rw [hu0]; exact hp) huo ?_
        (hud.mdifferentiableAt (by simp))
      rw [hu0]
      exact ((R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h ∘ f)
        (hg := by
          show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) (R 0)
          rwa [map_zero])).mdifferentiableAt (by simp)
  have hc : ∀ {f : k → E3 → M} (h : M ≃ₜ M),
      Pairwise (fun s t => Disjoint (f s '' closedBall 0 1) (f t '' closedBall 0 1)) →
      Injective fun s => h (f s (R s (u 0))) := fun h hd s t e => by
    by_contra hne
    refine disjoint_left.1 (hd hne) ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      ⟨0, mem_closedBall_self zero_le_one, (h.injective ?_).symm⟩
    simpa [hu0] using e
  obtain ⟨G, S, hS, hSV, hGfix, hGo, hG⟩ := exists_homeomorph_germs o V hAc
    ⟨i s₀ 0, disjoint_left.1 (hAi s₀) (mem_image_of_mem _ (mem_closedBall_self zero_le_one))⟩
    (hnb a hi hAi fun x hx => haA (interior_subset (hAA' hx)))
    (hnb b hj hAj fun x hx => hbA (interior_subset (hAA' hx)))
    (fun s => hl (R s) (had s)) (fun s => hl (R s) (hbd s))
    (fun s => hp (R s) (had s) (hRa s)) (fun s => hp (R s) (hbd s) (hRb s)) (hc a hdi) (hc b hdj)
  have hGo' : IsTopologicallyOrientationPreserving o o G :=
    Canon.isTopologicallyOrientationPreserving_of_at G.continuous G.injective
      (hGo (i s₀ 0) (disjoint_left.1 (hAi s₀)
        (mem_image_of_mem _ (mem_closedBall_self zero_le_one))))
  let e₀ : M ≃ₜ M := (a.trans G).trans b.symm
  have hnear : ∀ s, ∀ᶠ v in 𝓝 (0 : E3), e₀ (i s v) = j s v := by
    intro s
    set U := OpenPartialHomeomorph.univBall (0 : E3) (1 : ℝ)
    have ht : Tendsto (fun v => U.symm ((R s).symm v)) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : E3) ∈ U.target := by
        rw [OpenPartialHomeomorph.univBall_target _ one_pos]
        exact mem_ball_self one_pos
      have h1 : U.symm 0 = 0 := by
        conv_lhs => rw [← hu0]
        exact U.left_inv (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      exact ((U.continuousAt_symm h0).tendsto.mono_right (by rw [h1])).comp
        ((R s).symm.continuous.tendsto' 0 0 (map_zero _))
    filter_upwards [ht.eventually (hG s), (R s).symm.continuous.tendsto' 0 0 (map_zero _)
      (ball_mem_nhds (0 : E3) one_pos)] with v hv hv1
    show b.symm (G (a (i s v))) = j s v
    have e' : R s (u (U.symm ((R s).symm v))) = v := by
      rw [show u (U.symm ((R s).symm v)) = (R s).symm v from U.right_inv (by
        rw [OpenPartialHomeomorph.univBall_target _ one_pos]; exact hv1),
        (R s).apply_symm_apply]
    rw [e'] at hv
    rw [hv, b.symm_apply_apply]
  choose ε hε hε1 hεeq using fun s => show ∃ ε, 0 < ε ∧ ε ≤ 1 ∧
      ∀ v ∈ closedBall (0 : E3) ε, e₀ (i s v) = j s v by
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hnear s)
    exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
      fun v hv => hsub (closedBall_subset_closedBall (min_le_left _ _) hv)⟩
  obtain ⟨q, hqo, hq, hqA⟩ := exists_homeomorph_squeeze_off hi hdi hA'.isClosed hA'i hε hε1
  obtain ⟨q', hq'o, hq', hq'A⟩ := exists_homeomorph_squeeze_off hj hdj hA'.isClosed hA'j hε hε1
  refine ⟨(q.trans e₀).trans q'.symm, (hq'o o).homeomorph_symm.homeomorph_trans
    (((hbo o).homeomorph_symm.homeomorph_trans (hGo'.homeomorph_trans (hao o))).homeomorph_trans
      (hqo o)), fun s v hv => ?_, fun x hx => ?_⟩
  · show q'.symm (e₀ (q (i s v))) = j s v
    have hmem : ε s • v ∈ closedBall (0 : E3) (ε s) := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (hε s).le]
      exact mul_le_of_le_one_right (hε s).le hv
    rw [q'.symm_apply_eq, hq s v hv, hq' s v hv]
    exact hεeq s _ hmem
  · filter_upwards [isOpen_interior.mem_nhds (hAA' hx),
      hS.isClosed.isOpen_compl.mem_nhds (fun h => hSV h hx)] with y hy hyS
    show q'.symm (b.symm (G (a (q y)))) = y
    rw [hqA (interior_subset hy), id, haA (interior_subset hy), id, hGfix hyS, id,
      b.symm_apply_eq.2 (show y = b y from (hbA (interior_subset hy)).symm),
      q'.symm_apply_eq.2 (show y = q' y from (hq'A (interior_subset hy)).symm)]

end HandleCalculus

end
