import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.JunctionPoint
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Split

/-!
# The two sides of an arrangement cut along a set

An arrangement is cut along an open set and finitely many points of its boundary when each circle,
arc and square lies on one side, arcs of the inner side ending in the set or at one of the points.
Two such arrangements whose pictures agree near the points have the same sides there.

## Main definitions

* `Canon.Skein.RibbonArrangement.IsCutAlong`.

## Main results

* `Canon.Skein.RibbonArrangement.IsJoinable.exists_isCutAlong`.
* `Canon.Skein.RibbonArrangement.exists_matching_junctions`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Arcs running along two curves that differ by a change of parameter have a common end. -/
lemma hasEndAs_of_common_curve {γ γ' g g' : ℝ → TangentBundle I M} {b : Fin 2}
    {α α' F G : ℝ → ℝ} (hα' : ContDiff ℝ ∞ α') (hα'd : ∀ x, 0 < deriv α' x)
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ x, 0 < deriv F x) (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ x, 0 < deriv G x) (hb : α' ((b : ℕ) : ℝ) = 0) (hF0 : F 0 = 0)
    (hG0 : G 0 = ((b : ℕ) : ℝ))
    (hγ' : γ' =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] fun u => g' (α' u))
    (hγ : γ =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] fun u => g (α u))
    (hgF : ∀ᶠ u in 𝓝 (0 : ℝ), g' u = g (F u)) (hαG : ∀ᶠ y in 𝓝 (0 : ℝ), α (G y) = y) :
    HasEndAs γ' γ b := by
  set ρ : ℝ → ℝ := fun u => G (F (α' u))
  have hρ : ContDiff ℝ ∞ ρ := hG.comp (hF.comp hα')
  have hρ' : ∀ x, 0 < deriv ρ x := fun x => by
    have h1 := ((hG.differentiable (by simp) _).hasDerivAt.comp x
      (((hF.differentiable (by simp) _).hasDerivAt).comp x
        (hα'.differentiable (by simp) x).hasDerivAt)).deriv
    rw [show deriv ρ x = _ from h1]
    exact mul_pos (hG' _) (mul_pos (hF' _) (hα'd x))
  have hρb : ρ ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by simp only [ρ, hb, hF0, hG0]
  refine ⟨ρ, hρ, hρ', hρb, ?_⟩
  have h0 : Tendsto α' (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)) (𝓝 0) :=
    (hα'.continuous.tendsto' _ _ hb).mono_left nhdsWithin_le_nhds
  filter_upwards [hγ', h0.eventually hgF,
    (tendsto_nhdsWithin_end hρ.continuous (strictMono_of_deriv_pos hρ') hρb).eventually hγ,
    ((hF.continuous.tendsto' 0 0 hF0).comp h0).eventually hαG] with u h1 h2 h3 h4
  rw [h1, h2, h3]
  exact congrArg g h4.symm

namespace RibbonArrangement

variable (A : RibbonArrangement κ Coupon I M)

/-- The middle of the arc lies in the set. -/
def ArcIn (U : Set M) (k : A.Arc) : Prop := (A.arc k (1 / 2)).proj ∈ U

/-- The origin of the circle lies in the set. -/
def LoopIn (U : Set M) (i : A.Loop) : Prop := (A.loop i 0).proj ∈ U

/-- The corner of the square lies in the set. -/
def SquareIn (U : Set M) (c : A.Square) : Prop := A.square c 0 ∈ U

/-- The arrangement is cut along the set `U` and the points `X`: every piece is on one side, and
the inner arcs end in `U` or at points of `X`. -/
structure IsCutAlong (U X : Set M) : Prop where
  disjoint : Disjoint X U
  loop_in : ∀ i, A.LoopIn U i → ∀ t, (A.loop i t).proj ∈ U
  loop_out : ∀ i, ¬A.LoopIn U i → ∀ t, (A.loop i t).proj ∉ U
  arc_in : ∀ k, A.ArcIn U k → ∀ t ∈ Ioo (0 : ℝ) 1, (A.arc k t).proj ∈ U
  end_in : ∀ k, A.ArcIn U k → ∀ b, A.endPoint (k, b) ∈ U ∪ X
  arc_out : ∀ k, ¬A.ArcIn U k → ∀ t ∈ Icc (0 : ℝ) 1, (A.arc k t).proj ∉ U
  square_in : ∀ c, A.SquareIn U c → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, A.square c p ∈ U
  square_out : ∀ c, ¬A.SquareIn U c → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, A.square c p ∉ U ∪ X
  inner_notMem : Disjoint A.innerPoints X
  paired : A.IsPairedIn X

variable {A}

/-- A continuous curve on a preconnected set that can leave an open set only at its excluded points
is on one side of it. -/
lemma mem_of_mem_of_closure {f : ℝ → M} {D : Set ℝ} {U P : Set M} (hD : IsPreconnected D)
    (hf : ContinuousOn f D) (hU : IsOpen U) (hP : ∀ t ∈ D, f t ∈ P)
    (hc : closure (P ∩ U) ∩ f '' D ⊆ U) {t₀ : ℝ} (ht₀ : t₀ ∈ D) (h₀ : f t₀ ∈ U) :
    ∀ t ∈ D, f t ∈ U := by
  have := isPreconnected_iff_preconnectedSpace.1 hD
  set S : Set D := {t | f t.1 ∈ U}
  have hcont : Continuous fun t : D => f t.1 := hf.domRestrict
  have hcl : IsClopen S := by
    refine ⟨isClosed_of_closure_subset fun t ht => hc ⟨?_, t.1, t.2, rfl⟩, hU.preimage hcont⟩
    exact closure_mono (t := P ∩ U) (image_subset_iff.2 fun s hs => ⟨hP _ s.2, hs⟩)
      (image_closure_subset_closure_image hcont (mem_image_of_mem _ ht))
  intro t ht
  exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨⟨t₀, ht₀⟩, h₀⟩) ⟨t, ht⟩

namespace IsJoinable

variable (hA : A.IsJoinable)
include hA

/-- An arrangement can be cut along a set that its points reach from inside only at finitely many
points, when every square is on one side. -/
theorem exists_isCutAlong {U : Set M} (hU : IsOpen U) (X : Finset M) (hX : Disjoint (X : Set M) U)
    (hc : closure (A.picture.ribbonSet ∩ U) ∩ A.picture.ribbonSet ⊆ U ∪ X)
    (hs : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, A.square c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, A.square c p ∉ U ∪ X)
    (hp : A.IsPairedIn X) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.picture = A.picture ∧
      (∀ S, A.IsPairedIn S → B.IsPairedIn S) ∧ B.IsCutAlong U X := by
  obtain ⟨B, hB, hpic, hpair, hsub⟩ := hA.exists_split X
  refine ⟨B, hB, hpic, hpair, ?_⟩
  rw [← hpic] at hc
  have hdisj : Disjoint B.innerPoints X :=
    disjoint_left.2 fun y hy hyX => (hsub hy).2 hyX
  have hmemL : ∀ i t, (B.loop i t).proj ∈ B.picture.ribbonSet := fun i t =>
    ⟨_, .inl (mem_iUnion.2 ⟨i, mem_framedPoints (mem_univ t)⟩), rfl⟩
  have hmemA : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (B.arc k t).proj ∈ B.picture.ribbonSet := fun k t ht =>
    ⟨_, .inr (mem_iUnion.2 ⟨k, mem_framedPoints ht⟩), rfl⟩
  have hloop : ∀ i s, (B.loop i s).proj ∈ U → ∀ t, (B.loop i t).proj ∈ U := fun i s hs' t => by
    refine mem_of_mem_of_closure (f := fun t => (B.loop i t).proj) isPreconnected_univ
      ((FiberBundle.continuous_proj _ _).comp_continuousOn (hB.loop_regular i).smooth.continuousOn)
      hU (fun t _ => hmemL i t) ?_ (mem_univ s) hs' t (mem_univ t)
    rintro x ⟨h1, t', -, rfl⟩
    exact (hc ⟨h1, hmemL i t'⟩).resolve_right fun h =>
      disjoint_left.1 hdisj (.inl (mem_iUnion.2 ⟨i, t', rfl⟩)) h
  have hcontA : ∀ k, ContinuousOn (fun t => (B.arc k t).proj) (Icc 0 1) := fun k =>
    (FiberBundle.continuous_proj _ _).comp_continuousOn (hB.arc_regular k).smooth.continuousOn
  have harc : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, (B.arc k s).proj ∈ U →
      ∀ t ∈ Ioo (0 : ℝ) 1, (B.arc k t).proj ∈ U := fun k s hs' hsU => by
    refine mem_of_mem_of_closure (f := fun t => (B.arc k t).proj) isPreconnected_Ioo
      ((hcontA k).mono Ioo_subset_Icc_self) hU
      (fun t ht => hmemA k t (Ioo_subset_Icc_self ht)) ?_ hs' hsU
    rintro x ⟨h1, t', ht', rfl⟩
    exact (hc ⟨h1, hmemA k t' (Ioo_subset_Icc_self ht')⟩).resolve_right fun h =>
      disjoint_left.1 hdisj (.inr (mem_iUnion.2 ⟨k, t', ht', rfl⟩)) h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hsq : B.picture.coupons = A.picture.coupons := by rw [hpic]
  have hs' : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, B.square c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, B.square c p ∉ U ∪ X := fun c => by
    obtain ⟨c', hc'⟩ := hsq.subset ⟨c, rfl⟩
    have e : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, A.square c' p = B.square c p := fun p hp' =>
      congrFun (congrArg Prod.fst hc') ⟨p, hp'⟩
    exact (hs c').imp (fun h p hp' => e p hp' ▸ h p hp') fun h p hp' => e p hp' ▸ h p hp'
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact
    { disjoint := hX
      loop_in := fun i h => hloop i 0 h
      loop_out := fun i h t ht => h (hloop i t ht 0)
      arc_in := fun k h => harc k _ hhalf h
      end_in := fun k h b => by
        refine hc ⟨?_, hmemA k _ (arcEnd_mem_Icc b)⟩
        refine closure_mono (t := B.picture.ribbonSet ∩ U) (image_subset_iff.2 fun t ht =>
            ⟨hmemA k t (Ioo_subset_Icc_self ht), harc k _ hhalf h t ht⟩)
          (((hcontA k).mono (closure_Ioo (zero_ne_one' ℝ)).subset).image_closure
            (mem_image_of_mem _ ?_))
        rw [closure_Ioo (zero_ne_one' ℝ)]
        exact arcEnd_mem_Icc b
      arc_out := fun k h t ht htU => by
        obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
          ((hcontA k t ht).preimage_mem_nhdsWithin (hU.mem_nhds htU))
        have : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo (zero_ne_one' ℝ)]
        obtain ⟨s, hsV, hs⟩ := mem_closure_iff_nhds.1 this V hV
        exact h (harc k s hs (hVU ⟨hsV, Ioo_subset_Icc_self hs⟩) _ hhalf)
      square_in := fun c h => (hs' c).resolve_right fun h' => h' 0 h0 (.inl h)
      square_out := fun c h => (hs' c).resolve_left fun h' => h (h' 0 h0)
      inner_notMem := hdisj
      paired := hpair _ hp }

end IsJoinable

variable {B : RibbonArrangement κ Coupon I M} {U X : Set M}

/-- Arcs with a common end are on one side. -/
lemma _root_.Canon.Skein.HasEndAs.arcIn_iff (hA : A.IsCutAlong U X) (hB : B.IsCutAlong U X)
    {k : A.Arc} {k' : B.Arc}
    {b : Fin 2} (h : HasEndAs (B.arc k') (A.arc k) b) : B.ArcIn U k' ↔ A.ArcIn U k := by
  obtain ⟨ρ, hρ, hρ', hb, he⟩ := h
  have hm := strictMono_of_deriv_pos hρ'
  have hI := arcEnd_mem_Icc b
  obtain ⟨t, ⟨het, htI, hne⟩, ht⟩ : ∃ t, (B.arc k' t = A.arc k (ρ t) ∧ ρ t ∈ Icc (0 : ℝ) 1 ∧
      |ρ t - ((b : ℕ) : ℝ)| < 1) ∧ t ∈ Ioo (0 : ℝ) 1 := by
    have hbot : (𝓝[Ioo (0 : ℝ) 1] ((b : ℕ) : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo (zero_ne_one' ℝ)])
    have hlim := tendsto_nhdsWithin_end hρ.continuous hm hb
    exact (((he.and ((hlim.eventually self_mem_nhdsWithin).and
      ((hlim.mono_right nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds _ one_pos)))
      ).filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and self_mem_nhdsWithin).exists
  have hρt : ρ t ∈ Ioo (0 : ℝ) 1 := by
    fin_cases b <;> simp at hb hne
    · exact ⟨hb ▸ hm ht.1, lt_of_abs_lt hne⟩
    · exact ⟨by linarith [(abs_lt.1 hne).1], hb ▸ hm ht.2⟩
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra hn
    exact hA.arc_out k hn _ htI (het ▸ hB.arc_in k' hk t ht)
  · by_contra hn
    exact hB.arc_out k' hn _ (Ioo_subset_Icc_self ht) (het ▸ hA.arc_in k hk _ hρt)

/-- A point of the picture among the points of a cut is a junction. -/
lemma IsCutAlong.exists_isJoint (hA : A.IsCutAlong U X) {x : M} (hx : x ∈ A.picture.ribbonSet)
    (hX : x ∈ X) : ∃ k l g α β, A.IsJoint k l g α β ∧ (g 0).proj = x := by
  refine exists_junction_at hA.paired hx hX (fun h => disjoint_left.1 hA.inner_notMem h hX)
    ?_
  rintro c ⟨p, hp, rfl⟩
  by_cases h : A.SquareIn U c
  · exact disjoint_left.1 hA.disjoint hX (hA.square_in c h p hp)
  · exact hA.square_out c h p hp (.inr hX)

/-- At a point of two cuts near which the pictures agree, the arcs of one arrangement have the
ends and colours of those of the other. -/
theorem exists_matching_junctions [T2Space M] (hA : A.IsJoinable) (hAc : A.IsCutAlong U X)
    (hBc : B.IsCutAlong U X) {x : M} (hX : x ∈ X) (hx : x ∈ A.picture.ribbonSet) {V : Set M}
    (hV : IsOpen V) (hxV : x ∈ V)
    (hagree : ∀ d : RibbonPoint κ I M,
      d.framed.proj ∈ V → (d ∈ A.picture.ribbons ↔ d ∈ B.picture.ribbons)) :
    ∃ (k l : A.Arc) (k' l' : B.Arc), A.IsJunction k l ∧ B.IsJunction k' l' ∧
      A.endPoint (k, 1) = x ∧ B.endPoint (k', 1) = x ∧
      HasEndAs (B.arc k') (A.arc k) 1 ∧ HasEndAs (B.arc l') (A.arc l) 0 ∧
      A.arcColour k = B.arcColour k' := by
  obtain ⟨k, l, g, α, β, h, hg⟩ := hAc.exists_isJoint hx hX
  obtain ⟨d, hd, hdx⟩ := hx
  have hd' : d ∈ B.picture.ribbons := (hagree d (by rwa [← hdx] at hxV)).1 hd
  obtain ⟨k', l', g', α', β', h', hg'⟩ := hBc.exists_isJoint ⟨d, hd', hdx⟩ hX
  obtain ⟨F, hF, hF', hF0, hgF, hcol⟩ := exists_common_curve hA h h' (hg'.trans hg.symm) hV
    (hg.symm ▸ hxV) fun d hd hdV => (hagree d hdV).2 hd
  refine ⟨k, l, k', l', ⟨g, α, β, h⟩, ⟨g', α', β', h'⟩, ?_, ?_, ?_, ?_, hcol⟩
  · show (A.arc k ((1 : ℕ) : ℝ)).proj = x
    rw [Nat.cast_one, h.left_apply, hg]
  · show (B.arc k' ((1 : ℕ) : ℝ)).proj = x
    rw [Nat.cast_one, h'.left_apply, hg']
  · obtain ⟨G, hG, hG', hG1, -, hαG⟩ := exists_increasing_inverse h.smooth_left h.deriv_left 1
    rw [h.left_one] at hG1 hαG
    exact hasEndAs_of_common_curve (b := 1) h'.smooth_left h'.deriv_left hF hF' hG hG'
      (by simpa using h'.left_one) hF0 (by simpa using hG1) (by simpa using h'.eq_left)
      (by simpa using h.eq_left) hgF hαG
  · obtain ⟨G, hG, hG', hG0, -, hβG⟩ := exists_increasing_inverse h.smooth_right h.deriv_right 0
    rw [h.right_zero] at hG0 hβG
    exact hasEndAs_of_common_curve (b := 0) h'.smooth_right h'.deriv_right hF hF' hG hG'
      (by simpa using h'.right_zero) hF0 (by simpa using hG0) (by simpa using h'.eq_right)
      (by simpa using h.eq_right) hgF hβG

end RibbonArrangement

end Canon.Skein

end
