/-
Trees onto which a convex body collapses.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeLift
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Flows
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Graphs

/-!
# Trees in a convex body

A convex body collapses onto a tree with at most three edges at a point that reaches the boundary
exactly in prescribed finitely many points, its leaves there; if there are two or more, it has a
flow with prescribed ends at them, opposite ones if there are two.  With at most three points the tree
is a star at an inner point.  Otherwise a hyperplane cuts off two of them: the part cut off
collapses onto the star on these two and a point of the cut, and the other part has one point
fewer to reach.

## Main results

* `HandleCalculus.Shadow.exists_tree_convexBody`: the trees.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Function Filter Topology Geometry Geometry.SimplicialComplex
open Canon (coneOver halfSpaceInter)
open Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A graph with leaves `R` has any smaller set of them as leaves. -/
theorem IsLeafedGraph.mono {Γ R R' : Set E} (h : IsLeafedGraph Γ R) (hR : R' ⊆ R) :
    IsLeafedGraph Γ R' :=
  ⟨h.1, hR.trans h.2.1, fun x hx =>
    (h.2.2 x hx).imp fun _ hD => ⟨hD.1, hD.2.1, hD.2.2.1, fun hx' => hD.2.2.2 (hR hx')⟩⟩

/-- A finite set is a compact polyhedron. -/
theorem isCompactPolyhedron_finset [FiniteDimensional ℝ E] (R : Finset E) :
    IsCompactPolyhedron (R : Set E) := by
  have : (R : Set E) = ⋃ r : R, convexHull ℝ {(r : E)} := by ext; simp
  rw [this]
  exact isCompactPolyhedron_iUnion fun r => isCompactPolyhedron_convexHull (finite_singleton _)

/-- The cone on a finite set consists of segments. -/
theorem mem_cone_finset {a y : E} {R : Finset E} (hR : R.Nonempty) :
    y ∈ insert a (coneOver a (R : Set E)) ↔ ∃ r ∈ R, y ∈ segment ℝ a r := by
  simp only [segment_eq_image', mem_image]
  constructor
  · rintro (rfl | ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩)
    · exact ⟨_, hR.choose_spec, 0, left_mem_Icc.2 zero_le_one, by simp⟩
    · exact ⟨r, hr, t, ht, rfl⟩
  · rintro ⟨r, hr, t, ht, rfl⟩
    exact Or.inr (Canon.add_smul_mem_coneOver (Finset.mem_coe.2 hr) ht)

/-- A star of at most three segments is a graph with the outer ends as leaves. -/
theorem isLeafedGraph_star [FiniteDimensional ℝ E] {a : E} {R : Finset E} (hR : R.Nonempty)
    (hR3 : R.card ≤ 3) (hr : IsRadialBase a (R : Set E)) :
    IsLeafedGraph (insert a (coneOver a (R : Set E))) (R : Set E) := by
  classical
  have hmem := fun y => mem_cone_finset (a := a) (y := y) hR
  have hne : ∀ r ∈ R, a ≠ r := fun r h e => hr.1 (e ▸ Finset.mem_coe.2 h)
  have hpoly : IsCompactPolyhedron (insert a (coneOver a (R : Set E))) := by
    have : insert a (coneOver a (R : Set E)) = ⋃ r : R, convexHull ℝ {a, (r : E)} := by
      ext y
      simp [hmem, convexHull_pair]
    rw [this]
    exact isCompactPolyhedron_iUnion fun r =>
      isCompactPolyhedron_convexHull ((finite_singleton _).insert a)
  refine ⟨hpoly, fun r hr' => (hmem r).2 ⟨r, hr', right_mem_segment ℝ a r⟩, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa
    have hinj : InjOn (fun r : E => r - x) (R : Set E) := fun r _ r' _ h => sub_left_injective h
    refine ⟨R.image (fun r => r - x), ⟨⟨?_, ?_⟩, ?_⟩, hR.image _,
      Finset.card_image_le.trans hR3, fun h => absurd h hr.1⟩
    · rw [Finset.coe_image]
      rintro ⟨r, hr', e⟩
      exact hne r hr' (sub_eq_zero.1 e).symm
    · rw [Finset.coe_image]
      rintro _ ⟨r, hr', rfl⟩ _ ⟨r', hr'', rfl⟩ t ht e
      simp only [sub_zero] at e
      rw [hr.2 r hr' r' hr'' t ht e]
    · obtain ⟨ε, hε, hεR⟩ : ∃ ε > 0, ∀ r ∈ R, ε ≤ ‖r - x‖ := by
        obtain ⟨r, hr', hmin⟩ := R.exists_min_image (fun r => ‖r - x‖) hR
        exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne r hr').symm), hmin⟩
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      simp only [hmem, segment_eq_image', rayStar, mem_image, Finset.coe_image, mem_ofPred_eq,
        exists_exists_and_eq_and, Finset.mem_coe, mem_Icc]
      constructor
      · rintro ⟨r, hr', t, ⟨ht, -⟩, e⟩
        exact ⟨r, hr', t, ht, e⟩
      · rintro ⟨r, hr', t, ht, rfl⟩
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht] at hy
        exact ⟨r, hr', t, ⟨ht, le_of_lt (by nlinarith [hεR r hr'])⟩, rfl⟩
  · obtain ⟨r, hr', hxr⟩ := (hmem x).1 hx
    have huniq : ∀ r' ∈ R, x ∈ segment ℝ a r' → r' = r := by
      intro r' hr'' hx'
      rw [segment_eq_image'] at hxr hx'
      obtain ⟨t, ht, e⟩ := hxr
      obtain ⟨t', ht', e'⟩ := hx'
      have hpos : ∀ {s : ℝ} {p : E}, s ∈ Icc (0 : ℝ) 1 → a + s • (p - a) = x → 0 < s :=
        fun {s p} hs es => hs.1.lt_of_ne fun h => hxa (by rw [← es, ← h]; simp)
      refine hr.2 r hr' r' hr'' (t / t') (div_pos (hpos ht e) (hpos ht' e')) ?_
      rw [div_eq_inv_mul, mul_smul, add_left_cancel (e.trans e'.symm),
        inv_smul_smul₀ (hpos ht' e').ne']
    obtain ⟨D, hD, hDne, hD3, hleaf⟩ := (isLeafedGraph_segment (hne r hr')).2.2 x hxr
    refine ⟨D, hD.congr ?_, hDne, hD3, fun hxR => hleaf (Or.inr (huniq x hxR
      (right_mem_segment ℝ a x)))⟩
    have hev : ∀ᶠ y in 𝓝 x, ∀ r' ∈ R, r' ≠ r → y ∉ segment ℝ a r' := by
      refine (Finset.eventually_all R).2 fun r' hr'' => ?_
      by_cases h : r' = r
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have hcl : IsClosed (segment ℝ a r') := by
          rw [← convexHull_pair]
          exact (((finite_singleton r').insert a).isCompact_convexHull (𝕜 := ℝ)).isClosed
        filter_upwards [hcl.isOpen_compl.mem_nhds fun hy => h (huniq r' hr'' hy)] with y hy _
          using hy
    filter_upwards [hev] with y hy
    rw [hmem]
    exact ⟨fun ⟨r', h1, h2⟩ => by_contra fun h => hy r' h1 (fun e => h (e ▸ h2)) h2,
      fun h => ⟨r, hr', h⟩⟩

/-- Some linear functional takes different values at finitely many points. -/
theorem exists_functional_injOn (R : Finset E) :
    ∃ f : E →L[ℝ] ℝ, InjOn f (R : Set E) := by
  classical
  suffices h : ∀ S : Finset E, (0 : E) ∉ S → ∃ f : E →L[ℝ] ℝ, ∀ v ∈ S, f v ≠ 0 by
    obtain ⟨f, hf⟩ := h (((R ×ˢ R).image fun p => p.1 - p.2).erase 0) (Finset.notMem_erase _ _)
    refine ⟨f, fun x hx y hy hxy => by_contra fun hne => ?_⟩
    refine hf (x - y) (Finset.mem_erase.2 ⟨sub_ne_zero.2 hne,
      Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩⟩) ?_
    rw [map_sub, hxy, sub_self]
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | @insert v S _ ih =>
    intro h0
    rw [Finset.mem_insert, not_or] at h0
    obtain ⟨f, hf⟩ := ih h0.2
    obtain ⟨g, hg⟩ : ∃ g : E →L[ℝ] ℝ, g v ≠ 0 := by
      by_contra h
      push Not at h
      exact h0.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) h).symm
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
      ((insert v S).image fun u => -f u / g u)
    refine ⟨f + ε • g, fun u hu h => ?_⟩
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    by_cases hgu : g u = 0
    · rcases Finset.mem_insert.1 hu with rfl | hu'
      · exact hg hgu
      · exact hf u hu' (by simpa [hgu] using h)
    · refine hε (Finset.mem_image.2 ⟨u, hu, ?_⟩)
      rw [div_eq_iff hgu]
      linarith

/-- A convex body collapses from an inner point onto the cone on a polyhedron in its boundary. -/
theorem polyhedronCollapses_halfSpaceInter [FiniteDimensional ℝ E] (L : Finset (E →ᴬ[ℝ] ℝ))
    {a : E} (hL : ∀ ℓ ∈ L, 0 < ℓ a) (hb : Bornology.IsBounded (halfSpaceInter L)) {P : Set E}
    (hP : IsCompactPolyhedron P) (hPK : ∀ p ∈ P, p ∈ halfSpaceInter L ∧ ∃ ℓ ∈ L, ℓ p = 0) :
    PolyhedronCollapses (halfSpaceInter L) (insert a (coneOver a P)) := by
  have hset : halfSpaceInter L = {x | (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ ∀ ℓ ∈ (∅ : Finset (E →ᴬ[ℝ] ℝ)),
      ℓ x = 0} := by ext; simp [halfSpaceInter]
  have h := polyhedronCollapses_convexBody L ∅ hL (by simp) (hset ▸ hb) hP
    fun p hp => ⟨(hPK p hp).1, by simp, (hPK p hp).2⟩
  rwa [← hset] at h

/-- Points of the boundary of a convex body are seen once from an inner point. -/
theorem isRadialBase_boundary {L : Finset (E →ᴬ[ℝ] ℝ)} {a : E} (hL : ∀ ℓ ∈ L, 0 < ℓ a)
    {P : Set E} (hPK : ∀ p ∈ P, p ∈ halfSpaceInter L ∧ ∃ ℓ ∈ L, ℓ p = 0) :
    IsRadialBase a P := by
  refine ⟨fun h => ?_, fun b hb b' hb' t ht he => ?_⟩
  · obtain ⟨ℓ, hℓ, h0⟩ := (hPK a h).2
    exact (hL ℓ hℓ).ne' h0
  have hline : ∀ ℓ : E →ᴬ[ℝ] ℝ, ℓ b' = (1 - t) * ℓ a + t * ℓ b := fun ℓ => by
    have he' : b' = AffineMap.lineMap a b t := by
      rw [AffineMap.lineMap_apply_module', ← he, sub_add_cancel]
    rw [he']
    exact ((ℓ : E →ᵃ[ℝ] ℝ).apply_lineMap a b t).trans (AffineMap.lineMap_apply_ring _ _ _)
  obtain ⟨ℓ, hℓ, h0⟩ := (hPK b hb).2
  obtain ⟨ℓ', hℓ', h0'⟩ := (hPK b' hb').2
  have h1 := (hPK b' hb').1 ℓ hℓ
  have h2 := (hPK b hb).1 ℓ' hℓ'
  rw [hline, h0] at h1
  rw [hline] at h0'
  have ht1 : t = 1 := by nlinarith [hL ℓ hℓ, hL ℓ' hℓ']
  rw [ht1, one_smul] at he
  exact sub_left_injective he

/-- Between an inner point and a point of a convex body all inequalities are strict. -/
theorem pos_lineMap {L : Finset (E →ᴬ[ℝ] ℝ)} {a p : E} (hL : ∀ ℓ ∈ L, 0 < ℓ a)
    (hp : p ∈ halfSpaceInter L) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∀ ℓ ∈ L, 0 < ℓ (AffineMap.lineMap a p t) := fun ℓ hℓ => by
  have := ((ℓ : E →ᵃ[ℝ] ℝ).apply_lineMap a p t).trans (AffineMap.lineMap_apply_ring _ _ _)
  rw [ContinuousAffineMap.coe_toAffineMap] at this
  rw [this]
  nlinarith [hL ℓ hℓ, hp ℓ hℓ, ht.1, ht.2, mul_nonneg ht.1 (hp ℓ hℓ)]

/-- A star of two or three segments has a flow with any ends at the outer points, opposite ones
if there are two. -/
theorem exists_isFlow_star [FiniteDimensional ℝ E] {a : E} {R : Finset E} (hR2 : 2 ≤ R.card)
    (hR3 : R.card ≤ 3) (hr : IsRadialBase a (R : Set E)) {p : E → ℝ}
    (hp : ∀ r ∈ R, p r = 0 ∨ p r = 1)
    (htwo : R.card = 2 → ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → p r + p r' = 1) :
    ∃ 𝒜, IsFlow (insert a (coneOver a (R : Set E))) (R : Set E) p 𝒜 := by
  classical
  have hne : R.Nonempty := Finset.card_pos.1 (by omega)
  have hra : ∀ r ∈ R, r ≠ a := fun r h e => hr.1 (e ▸ Finset.mem_coe.2 h)
  let d : E → E → ℝ := fun r y => ‖y - a‖ / ‖r - a‖
  let τ : E → E → ℝ := fun r y => if p r = 1 then d r y else 1 - d r y
  have hd : ∀ r ∈ R, ∀ t : ℝ, 0 ≤ t → d r (a + t • (r - a)) = t := fun r h t ht => by
    simp only [d, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hra r h)))
  have hseg : ∀ r ∈ R, ∀ y ∈ segment ℝ a r, d r y ∈ Icc (0 : ℝ) 1 ∧
      a + d r y • (r - a) = y := fun r h y hy => by
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    simp [hd r h t ht.1, ht.1, ht.2]
  have hτr : ∀ r ∈ R, τ r r = p r := fun r h => by
    have : d r r = 1 := by simpa using hd r h 1 zero_le_one
    rcases hp r h with e | e <;> simp [τ, e, this]
  have hτa : ∀ r ∈ R, τ r a = 1 - p r := fun r h => by
    have : d r a = 0 := by simp [d]
    rcases hp r h with e | e <;> simp [τ, e, this]
  have hmeet : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ y ∈ segment ℝ a r, y ∈ segment ℝ a r' → y = a := by
    intro r h r' h' hrr y hy hy'
    obtain ⟨h1, e⟩ := hseg r h y hy
    obtain ⟨h2, e'⟩ := hseg r' h' y hy'
    rcases h1.1.eq_or_lt with h0 | h0
    · rw [← e, ← h0, zero_smul, add_zero]
    rcases h2.1.eq_or_lt with h0' | h0'
    · rw [← e', ← h0', zero_smul, add_zero]
    refine absurd ?_ (Ne.symm hrr)
    refine hr.2 r h r' h' (d r y / d r' y) (div_pos h0 h0') ?_
    rw [div_eq_inv_mul, mul_smul, add_left_cancel (e.trans e'.symm), inv_smul_smul₀ h0'.ne']
  have hab : ∀ r ∈ R, ∀ r' ∈ R, (segment ℝ a r, τ r) = (segment ℝ a r', τ r') → r = r' :=
    fun r h r' h' e => by
      by_contra hrr
      refine hra r h (hmeet r h r' h' hrr r (right_mem_segment ℝ a r) ?_)
      exact (congrArg Prod.fst e : segment ℝ a r = segment ℝ a r').subset
        (right_mem_segment ℝ a r)
  refine ⟨R.image fun r => (segment ℝ a r, τ r), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.set_biUnion_finset_image]
    ext y
    simp [mem_cone_finset hne]
  all_goals simp only [Finset.forall_mem_image]
  · intro r _
    rw [← convexHull_pair]
    exact ((finite_singleton r).insert a).isCompact_convexHull (𝕜 := ℝ)
  · intro r _
    simp only [τ, d]
    split_ifs <;> fun_prop
  · intro r h y hy z hz e
    have : d r y = d r z := by
      simp only [τ] at e
      split_ifs at e
      exacts [e, sub_right_injective e]
    rw [← (hseg r h y hy).2, this, (hseg r h z hz).2]
  · intro r h
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨h0, h1⟩, -⟩ := hseg r h y hy
      simp only [τ]
      split_ifs <;> constructor <;> linarith
    · intro ht
      obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (if p r = 1 then s else 1 - s) = t := by
        split_ifs
        · exact ⟨t, ht, rfl⟩
        · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring⟩
      refine ⟨a + s • (r - a), ?_, ?_⟩
      · rw [segment_eq_image']
        exact mem_image_of_mem _ hs
      · simp only [τ, hd r h s hs.1, hst]
  · intro r h r' h' hne' y hy hy'
    obtain rfl := hmeet r h r' h' (fun e => hne' (by rw [e])) y hy hy'
    simp only [hτa r h]
    rcases hp r h with e | e <;> simp [e]
  · intro r h r' h' hne' y hy hy' hc
    have hrr : r ≠ r' := fun e => hne' (by rw [e])
    obtain rfl := hmeet r h r' h' hrr y hy hy'
    have hcard : R.card = 2 := le_antisymm ((Finset.card_le_card (fun z hz => by
      rcases hc hz (left_mem_segment ℝ y z) with e | e
      · rw [hab z hz r h e]; exact Finset.mem_insert_self _ _
      · rw [hab z hz r' h' e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans
        (Finset.card_le_two (a := r) (b := r'))) hR2
    simp only [hτa r h, hτa r' h']
    linarith [htwo hcard r h r' h' hrr]
  · intro y hy
    refine ⟨_, Finset.mem_image_of_mem _ hy, right_mem_segment ℝ a y, hτr y hy, hp y hy,
      fun c hc hyc => ?_⟩
    rename' c => r, hc => h
    by_contra hne'
    exact hra y hy (hmeet y hy r h (fun e => hne' (by rw [e])) y (right_mem_segment ℝ a y) hyc)
  · intro r h y hy hyR hend
    obtain ⟨-, e⟩ := hseg r h y hy
    have : d r y = 0 ∨ d r y = 1 := by
      simp only [τ] at hend
      split_ifs at hend
      · exact hend
      · rcases hend with e | e <;> [right; left] <;> linarith
    rcases this with h0 | h1
    · rw [h0, zero_smul, add_zero] at e
      obtain ⟨r', h', hr'⟩ := Finset.exists_mem_ne (by omega : 1 < R.card) r
      exact ⟨_, Finset.mem_image_of_mem _ h', fun e' => hr' (hab r' h' r h e'),
        e ▸ left_mem_segment ℝ a r'⟩
    · rw [h1, one_smul, add_sub_cancel] at e
      exact absurd (e ▸ Finset.mem_coe.2 h) hyR

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A convex body with inner points collapses onto a tree with at most three edges at a point
which meets the boundary exactly in given points, its leaves there. -/
theorem exists_tree_convexBody (R : Finset E) (L : Finset (E →ᴬ[ℝ] ℝ)) {a : E}
    (hL : ∀ ℓ ∈ L, 0 < ℓ a) (hb : Bornology.IsBounded (halfSpaceInter L))
    (hR : ∀ r ∈ R, r ∈ halfSpaceInter L ∧ ∃ ℓ ∈ L, ℓ r = 0) :
    ∃ Γ : Set E, IsLeafedGraph Γ (R : Set E) ∧ Γ ⊆ halfSpaceInter L ∧
      (∀ x ∈ Γ, x ∉ R → ∀ ℓ ∈ L, 0 < ℓ x) ∧ PolyhedronCollapses (halfSpaceInter L) Γ ∧
      ∀ p : E → ℝ, 2 ≤ R.card → (∀ r ∈ R, p r = 0 ∨ p r = 1) →
        (R.card = 2 → ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → p r + p r' = 1) →
          ∃ 𝒜, IsFlow Γ (R : Set E) p 𝒜 := by
  classical
  induction hn : R.card using Nat.strong_induction_on generalizing R L a with
  | _ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · -- a segment inside
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ ℓ ∈ L, ∀ y ∈ Metric.ball a ε, 0 < ℓ y := by
        have : ∀ᶠ y in 𝓝 a, ∀ ℓ ∈ L, 0 < ℓ y := (Finset.eventually_all L).2 fun ℓ hℓ =>
          ℓ.continuous.continuousAt.eventually (lt_mem_nhds (hL ℓ hℓ))
        obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
        exact ⟨ε, hε, fun ℓ hℓ y hy => h hy ℓ hℓ⟩
      set m : E := a + (ε / 2 / ‖u‖) • u with hm
      have hma : ‖m - a‖ = ε / 2 := by
        rw [hm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
      have ham : a ≠ m := fun e => by rw [← e, sub_self, norm_zero] at hma; linarith
      have hseg : ∀ y ∈ segment ℝ a m, y ∈ Metric.ball a ε := fun y hy => by
        refine (convex_ball a ε).segment_subset (Metric.mem_ball_self hε) ?_ hy
        rw [Metric.mem_ball, dist_eq_norm, hma]
        linarith
      -- the exit point of the ray through `m`
      have hcont : Continuous fun s : ℝ => a + s • (m - a) := by fun_prop
      obtain ⟨s, hs, hmax⟩ : ∃ s : ℝ, (1 ≤ s ∧ a + s • (m - a) ∈ halfSpaceInter L) ∧
          ∀ s', 1 ≤ s' → a + s' • (m - a) ∈ halfSpaceInter L → s' ≤ s := by
        have hS : IsCompact {s : ℝ | 1 ≤ s ∧ a + s • (m - a) ∈ halfSpaceInter L} := by
          refine Metric.isCompact_of_isClosed_isBounded (isClosed_Ici.inter
            ((Canon.isClosed_halfSpaceInter L).preimage hcont)) ?_
          refine (Metric.isBounded_Icc 1 ((C + ‖a‖) / (ε / 2))).subset fun s hs => ⟨hs.1, ?_⟩
          have h1 := hC _ hs.2
          have h2 : ‖s • (m - a)‖ ≤ ‖a + s • (m - a)‖ + ‖a‖ := by
            simpa using norm_sub_le (a + s • (m - a)) a
          rw [norm_smul, hma, Real.norm_of_nonneg (by linarith [hs.1])] at h2
          rw [le_div_iff₀ (by linarith)]
          linarith
        obtain ⟨s, hs, hmax⟩ := hS.exists_isGreatest ⟨1, le_rfl, fun ℓ hℓ => by
          rw [one_smul, add_sub_cancel]
          exact (hball ℓ hℓ m (hseg m (right_mem_segment ℝ a m))).le⟩
        exact ⟨s, hs, fun s' h h' => hmax ⟨h, h'⟩⟩
      set q : E := a + s • (m - a) with hq
      have hqsharp : ∃ ℓ ∈ L, ℓ q = 0 := by
        by_contra hcon
        push Not at hcon
        have hpos : ∀ᶠ s' in 𝓝 s, a + s' • (m - a) ∈ halfSpaceInter L := by
          have : ∀ᶠ y in 𝓝 q, ∀ ℓ ∈ L, 0 < ℓ y := (Finset.eventually_all L).2 fun ℓ hℓ =>
            ℓ.continuous.continuousAt.eventually
              (lt_mem_nhds ((hs.2 ℓ hℓ).lt_of_ne (hcon ℓ hℓ).symm))
          exact ((hcont.tendsto s).eventually this).mono fun _ h ℓ hℓ => (h ℓ hℓ).le
        obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hpos
        have := hmax (s + δ / 2) (by linarith [hs.1])
          (hδs (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith))
        linarith
      have hPK : ∀ p ∈ ({q} : Set E), p ∈ halfSpaceInter L ∧ ∃ ℓ ∈ L, ℓ p = 0 := by
        rintro p rfl
        exact ⟨hs.2, hqsharp⟩
      have h1 := polyhedronCollapses_halfSpaceInter L hL hb
        (by simpa using isCompactPolyhedron_finset {q}) hPK
      have hcone : ∀ v w : E, insert v (coneOver v ({w} : Set E)) = segment ℝ v w := fun v w => by
        ext y
        have := mem_cone_finset (a := v) (y := y) (Finset.singleton_nonempty w)
        simpa using this
      rw [hcone] at h1
      have hmq : m ∈ segment ℝ a q := by
        rw [segment_eq_image']
        refine ⟨s⁻¹, ⟨inv_nonneg.2 (by linarith [hs.1]), inv_le_one_of_one_le₀ hs.1⟩, ?_⟩
        simp [hq, smul_smul, inv_mul_cancel₀ (show s ≠ 0 by linarith [hs.1])]
      have hqm : q ≠ m := by
        rintro e
        obtain ⟨ℓ, hℓ, h0⟩ := hqsharp
        exact (hball ℓ hℓ m (hseg m (right_mem_segment ℝ a m))).ne' (e ▸ h0)
      have hradial : IsRadialBase m ({q} : Set E) :=
        ⟨by simpa using hqm.symm, fun b hb' b' hb'' _ _ _ => hb''.trans hb'.symm⟩
      have h2 : PolyhedronCollapses (segment ℝ m q) {m} := by
        have := polyhedronCollapses_cone (v := m) (P := ∅)
          (by simpa using isCompactPolyhedron_finset {q})
          (by simpa using isCompactPolyhedron_finset (∅ : Finset E)) (empty_subset _) hradial
        rwa [hcone, show insert m (coneOver m (∅ : Set E)) = {m} by simp [coneOver]] at this
      obtain ⟨TA, hTA, hTAs⟩ := (isLeafedGraph_segment ham).1
      have hunion : segment ℝ a q = segment ℝ m q ∪ segment ℝ a m := by
        refine Subset.antisymm (fun y hy => ?_) (union_subset
          ((convex_segment a q).segment_subset hmq (right_mem_segment ℝ a q))
          ((convex_segment a q).segment_subset (left_mem_segment ℝ a q) hmq))
        rw [segment_eq_image'] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        simp only [segment_eq_image', mem_union, mem_image, hq, add_sub_cancel_left, smul_smul]
        have hs0 : 0 < s := by linarith [hs.1]
        rcases le_total (t * s) 1 with h | h
        · exact Or.inr ⟨t * s, ⟨mul_nonneg ht.1 hs0.le, h⟩, rfl⟩
        · have hs1 : 0 < s - 1 := sub_pos.2 (hs.1.lt_of_ne fun h' => by
            exact hqm (by simp [hq, ← h']))
          refine Or.inl ⟨(t * s - 1) / (s - 1), ⟨div_nonneg (by linarith) hs1.le,
            (div_le_one hs1).2 (by nlinarith [ht.2])⟩, ?_⟩
          rw [show a + s • (m - a) - m = (s - 1) • (m - a) by module, smul_smul,
            div_mul_cancel₀ _ hs1.ne']
          module
      have hmeet : segment ℝ m q ∩ segment ℝ a m ⊆ ({m} : Set E) := by
        rintro y ⟨hy, hy'⟩
        rw [segment_eq_image'] at hy hy'
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨t', ht', e⟩ := hy'
        have hz : (t * (s - 1) + 1 - t') • (m - a) = 0 := by
          have hqm' : q - m = (s - 1) • (m - a) := by rw [hq, sub_smul, one_smul]; abel
          rw [hqm'] at e
          have := sub_eq_zero.2 e.symm
          rw [← this]
          module
        have hz' := (smul_eq_zero.1 hz).resolve_right (sub_ne_zero.2 ham.symm)
        have hs1 : 0 < s - 1 := sub_pos.2 (hs.1.lt_of_ne fun h => hqm (by simp [hq, ← h]))
        have : t = 0 := by nlinarith [ht.1, ht'.2]
        simp [this]
      have h3 := polyhedronCollapses_union h2 TA hTA (hTAs.symm ▸ hmeet)
      rw [hTAs, ← hunion, union_eq_self_of_subset_left
        (singleton_subset_iff.2 (right_mem_segment ℝ a m))] at h3
      refine ⟨segment ℝ a m, (isLeafedGraph_segment ham).mono (by simp), fun y hy ℓ hℓ =>
        (hball ℓ hℓ y (hseg y hy)).le, fun y hy _ ℓ hℓ => hball ℓ hℓ y (hseg y hy),
        polyhedronCollapses_trans h1 h3, fun p h => absurd h (by simp [← hn])⟩
    by_cases hsmall : R.card ≤ 3
    · -- a star
      refine ⟨_, isLeafedGraph_star hne hsmall (isRadialBase_boundary hL hR), ?_, ?_,
        polyhedronCollapses_halfSpaceInter L hL hb (isCompactPolyhedron_finset R) hR,
        fun p h2 hp htwo => exists_isFlow_star (by omega) hsmall (isRadialBase_boundary hL hR) hp (hn.symm ▸ htwo)⟩
      · intro y hy
        obtain ⟨r, hr, hy⟩ := (mem_cone_finset hne).1 hy
        exact (Canon.convex_halfSpaceInter L).segment_subset (fun ℓ hℓ => (hL ℓ hℓ).le)
          (hR r hr).1 hy
      · intro y hy hyR
        obtain ⟨r, hr, hy⟩ := (mem_cone_finset hne).1 hy
        rw [segment_eq_image_lineMap] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        refine pos_lineMap hL (hR r hr).1 ⟨ht.1, ht.2.lt_of_ne fun h => hyR ?_⟩
        rwa [h, AffineMap.lineMap_apply_one]
    -- two points are cut off
    obtain ⟨f, hf⟩ := exists_functional_injOn R
    obtain ⟨r, hr, hrmax⟩ := R.exists_max_image f hne
    have hR' : (R.erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hr]; omega
    obtain ⟨r', hr', hrmax'⟩ := (R.erase r).exists_max_image f hR'
    have hcard₀ : ((R.erase r).erase r').card = R.card - 2 := by
      rw [Finset.card_erase_of_mem hr', Finset.card_erase_of_mem hr]
      omega
    obtain ⟨r₀, hr₀, hrmax₀⟩ := ((R.erase r).erase r').exists_max_image f
      (Finset.card_pos.1 (by omega))
    set c : ℝ := (f r' + f r₀) / 2 with hc
    have hr'R := Finset.mem_of_mem_erase hr'
    have hr₀' := Finset.mem_of_mem_erase hr₀
    have hlt : f r₀ < f r' := (hrmax' r₀ hr₀').lt_of_ne fun e =>
      Finset.ne_of_mem_erase hr₀ (hf (Finset.mem_of_mem_erase hr₀') hr'R e)
    have hbig : c < f r' ∧ c < f r := ⟨by linarith, by linarith [hrmax r' hr'R]⟩
    have hlow : ∀ p ∈ (R.erase r).erase r', f p < c := fun p hp => by
      linarith [hrmax₀ p hp]
    -- inner points on both sides
    have hside : ∀ p ∈ R, ∀ U : Set ℝ, IsOpen U → f p ∈ U →
        ∃ y, (∀ ℓ ∈ L, 0 < ℓ y) ∧ f y ∈ U := by
      intro p hp U hU hpU
      have hcont : Tendsto (fun t : ℝ => f (AffineMap.lineMap a p t)) (𝓝[<] 1) (𝓝 (f p)) :=
        (Continuous.tendsto' (f.continuous.comp AffineMap.lineMap_continuous) 1 (f p)
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, htU, ht⟩ := ((hcont.eventually (hU.mem_nhds hpU)).and
        (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one))).exists
      exact ⟨_, pos_lineMap hL (hR p hp).1 ⟨ht.1.le, ht.2⟩, htU⟩
    obtain ⟨a₂, ha₂, hfa₂⟩ := hside r hr (Ioi c) isOpen_Ioi hbig.2
    obtain ⟨a₁, ha₁, hfa₁⟩ := hside r₀ (Finset.mem_of_mem_erase hr₀') (Iio c) isOpen_Iio
      (by simp only [mem_Iio]; linarith)
    rw [mem_Ioi] at hfa₂
    rw [mem_Iio] at hfa₁
    obtain ⟨b, hbL, hfb⟩ : ∃ b, (∀ ℓ ∈ L, 0 < ℓ b) ∧ f b = c := by
      set θ := (c - f a₁) / (f a₂ - f a₁) with hθdef
      have hθ : θ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩
      refine ⟨AffineMap.lineMap a₁ a₂ θ, pos_lineMap ha₁ (fun ℓ hℓ => (ha₂ ℓ hℓ).le) hθ, ?_⟩
      rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul, hθdef,
        div_mul_cancel₀ _ (by linarith : f a₂ - f a₁ ≠ 0), sub_add_cancel]
    let up : E →ᴬ[ℝ] ℝ := f.toContinuousAffineMap - ContinuousAffineMap.const ℝ E c
    let dn : E →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ E c - f.toContinuousAffineMap
    have hup : ∀ y, up y = f y - c := fun y => by simp [up]
    have hdn : ∀ y, dn y = c - f y := fun y => by simp [dn]
    have hmem₁ : ∀ y, y ∈ halfSpaceInter (insert dn L) ↔ y ∈ halfSpaceInter L ∧ f y ≤ c := by
      intro y; simp [halfSpaceInter, hdn, and_comm]
    have hmem₂ : ∀ y, y ∈ halfSpaceInter (insert up L) ↔ y ∈ halfSpaceInter L ∧ c ≤ f y := by
      intro y; simp [halfSpaceInter, hup, and_comm]
    have hb₁ : Bornology.IsBounded (halfSpaceInter (insert dn L)) :=
      hb.subset fun y hy => ((hmem₁ y).1 hy).1
    have hb₂ : Bornology.IsBounded (halfSpaceInter (insert up L)) :=
      hb.subset fun y hy => ((hmem₂ y).1 hy).1
    -- the tree of the lower part
    have hstrict₁ : ∀ ℓ ∈ insert dn L, 0 < ℓ a₁ := fun ℓ hℓ => by
      rcases Finset.mem_insert.1 hℓ with rfl | hℓ
      · rw [hdn]; linarith
      · exact ha₁ ℓ hℓ
    have hR₁ : ∀ p ∈ insert b ((R.erase r).erase r'),
        p ∈ halfSpaceInter (insert dn L) ∧ ∃ ℓ ∈ insert dn L, ℓ p = 0 := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨(hmem₁ p).2 ⟨fun ℓ hℓ => (hbL ℓ hℓ).le, hfb.le⟩, dn,
          Finset.mem_insert_self _ _, by rw [hdn, hfb, sub_self]⟩
      · obtain ⟨hpK, ℓ, hℓ, h0⟩ := hR p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        exact ⟨(hmem₁ p).2 ⟨hpK, (hlow p hp).le⟩, ℓ, Finset.mem_insert_of_mem hℓ, h0⟩
    have hbR : b ∉ R := fun h => by
      obtain ⟨ℓ, hℓ, h0⟩ := (hR b h).2
      exact (hbL ℓ hℓ).ne' h0
    have hcard₁ : (insert b ((R.erase r).erase r')).card < n := by
      rw [Finset.card_insert_of_notMem (fun h => hbR (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase h))), hcard₀]
      omega
    obtain ⟨Γ₁, hΓ₁, hΓ₁K, hΓ₁pos, hΓ₁c, hΓ₁flow⟩ :=
      ih _ hcard₁ (insert b ((R.erase r).erase r')) (insert dn L) hstrict₁ hb₁ hR₁ rfl
    -- the star of the upper part
    set S : Set E := {y | (∀ ℓ ∈ L, 0 ≤ ℓ y) ∧ ∀ ℓ ∈ ({up} : Finset (E →ᴬ[ℝ] ℝ)), ℓ y = 0}
      with hS
    have hmemS : ∀ y, y ∈ S ↔ y ∈ halfSpaceInter L ∧ f y = c := by
      intro y; simp [hS, halfSpaceInter, hup, sub_eq_zero]
    have hSb : Bornology.IsBounded S := hb.subset fun y hy => ((hmemS y).1 hy).1
    have hSc : PolyhedronCollapses S {b} := by
      have := polyhedronCollapses_convexBody L {up} (a := b) hbL (by simp [hup, hfb]) hSb
        (by simpa using isCompactPolyhedron_finset (∅ : Finset E)) (empty_subset _)
      rwa [show insert b (coneOver b (∅ : Set E)) = {b} by simp [coneOver]] at this
    obtain ⟨TS, hTS, hTSs⟩ : IsCompactPolyhedron S := by
      obtain ⟨T, T', hT, hTs, -, -⟩ := hSc
      exact ⟨T, hT, hTs⟩
    obtain ⟨TP, hTP, hTPs⟩ := isCompactPolyhedron_finset ({r, r'} : Finset E)
    have hB : ∀ p ∈ S ∪ TP.space,
        p ∈ halfSpaceInter (insert up L) ∧ ∃ ℓ ∈ insert up L, ℓ p = 0 := by
      rintro p (hp | hp)
      · obtain ⟨hpK, hpc⟩ := (hmemS p).1 hp
        exact ⟨(hmem₂ p).2 ⟨hpK, hpc.ge⟩, up, Finset.mem_insert_self _ _, by simp [hup, hpc]⟩
      · rw [hTPs, Finset.coe_pair] at hp
        have hp' : p ∈ R ∧ c ≤ f p := by
          rcases hp with rfl | rfl
          · exact ⟨hr, hbig.2.le⟩
          · exact ⟨hr'R, hbig.1.le⟩
        obtain ⟨hpK, ℓ, hℓ, h0⟩ := hR p hp'.1
        exact ⟨(hmem₂ p).2 ⟨hpK, hp'.2⟩, ℓ, Finset.mem_insert_of_mem hℓ, h0⟩
    have hstrict₂ : ∀ ℓ ∈ insert up L, 0 < ℓ a₂ := fun ℓ hℓ => by
      rcases Finset.mem_insert.1 hℓ with rfl | hℓ
      · rw [hup]; linarith
      · exact ha₂ ℓ hℓ
    have h1 := polyhedronCollapses_halfSpaceInter (insert up L) hstrict₂ hb₂
      (isCompactPolyhedron_union (X := S) ⟨TS, hTS, hTSs⟩ (Y := TP.space) ⟨TP, hTP, rfl⟩) hB
    have hST : S ∩ TP.space ⊆ {b} := by
      rintro p ⟨hp, hp'⟩
      rw [hTPs, Finset.coe_pair] at hp'
      have := ((hmemS p).1 hp).2
      rcases hp' with rfl | rfl <;> linarith
    have h2 := polyhedronCollapses_coneLift (polyhedronCollapses_union hSc TP hTP hST)
      (isRadialBase_boundary hstrict₂ hB)
    have hthree : ({b} ∪ TP.space : Set E) = ((({b, r, r'} : Finset E)) : Set E) := by
      ext p; simp [hTPs]; tauto
    rw [hthree] at h2
    set Q : Set E := insert a₂ (coneOver a₂ ((({b, r, r'} : Finset E)) : Set E)) with hQ
    have hne3 : ({b, r, r'} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hc3 : ({b, r, r'} : Finset E).card ≤ 3 := Finset.card_le_three
    have hR3 : ∀ p ∈ ((({b, r, r'} : Finset E)) : Set E),
        p ∈ halfSpaceInter (insert up L) ∧ ∃ ℓ ∈ insert up L, ℓ p = 0 := fun p hp =>
      hB p (by
        rw [← hthree] at hp
        exact hp.imp (fun h => (h : p = b) ▸ (hmemS b).2 ⟨fun ℓ hℓ => (hbL ℓ hℓ).le, hfb⟩) id)
    have hQg := isLeafedGraph_star hne3 hc3 (isRadialBase_boundary hstrict₂ hR3)
    have hQK : ∀ y ∈ Q, (y ∈ halfSpaceInter L ∧ c ≤ f y) ∧
        (y = b ∨ (y ∈ ({r, r'} : Finset E)) ∨ ((∀ ℓ ∈ L, 0 < ℓ y) ∧ c < f y)) := by
      intro y hy
      obtain ⟨p, hp, hy⟩ := (mem_cone_finset hne3).1 hy
      refine ⟨(hmem₂ y).1 ((Canon.convex_halfSpaceInter _).segment_subset
        (fun ℓ hℓ => (hstrict₂ ℓ hℓ).le) (hR3 p hp).1 hy), ?_⟩
      rw [segment_eq_image_lineMap] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rcases ht.2.eq_or_lt with rfl | ht'
      · rw [AffineMap.lineMap_apply_one]
        exact (Finset.mem_insert.1 hp).imp id Or.inl
      · have h := pos_lineMap hstrict₂ (hR3 p hp).1 ⟨ht.1, ht'⟩
        refine Or.inr (Or.inr ⟨fun ℓ hℓ => h ℓ (Finset.mem_insert_of_mem hℓ), ?_⟩)
        have := h up (Finset.mem_insert_self _ _)
        rw [hup] at this
        linarith
    -- gluing
    have hTP' : TP.space ⊆ Q := by
      rw [hQ, hTPs]
      intro p hp
      exact (mem_cone_finset hne3).2 ⟨p, Finset.mem_insert_of_mem hp, right_mem_segment ℝ _ p⟩
    have h12 := polyhedronCollapses_trans h1 h2
    obtain ⟨T₁, hT₁, hT₁s⟩ : IsCompactPolyhedron (halfSpaceInter (insert dn L)) :=
      isCompactPolyhedron_halfSpaceInter _ hb₁
    have h3 := polyhedronCollapses_union h12 T₁ hT₁ (by
      rintro p ⟨hp, hp'⟩
      rw [hT₁s, hmem₁] at hp'
      exact Or.inl (Or.inl ((hmemS p).2 ⟨hp'.1, le_antisymm hp'.2 ((hmem₂ p).1 hp).2⟩)))
    have hwhole : halfSpaceInter (insert up L) ∪ halfSpaceInter (insert dn L)
        = halfSpaceInter L := by
      ext p
      rw [mem_union, hmem₂, hmem₁]
      exact ⟨fun h => h.elim And.left And.left, fun h => (le_total c (f p)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hrest : S ∪ TP.space ∪ Q ∪ halfSpaceInter (insert dn L)
        = halfSpaceInter (insert dn L) ∪ Q := by
      ext p
      have h1 : p ∈ S → p ∈ halfSpaceInter (insert dn L) := fun h =>
        (hmem₁ p).2 ⟨((hmemS p).1 h).1, ((hmemS p).1 h).2.le⟩
      have h2 : p ∈ TP.space → p ∈ Q := fun h => hTP' h
      simp only [mem_union]
      tauto
    rw [hT₁s, hwhole, hrest] at h3
    obtain ⟨TQ, hTQ, hTQs⟩ := hQg.1
    have hbQ : b ∈ Q := (mem_cone_finset hne3).2 ⟨b, Finset.mem_insert_self _ _,
      right_mem_segment ℝ _ b⟩
    have hmeet : ∀ p ∈ halfSpaceInter (insert dn L), p ∈ Q → p = b := by
      intro p hp hp'
      have hle := ((hmem₁ p).1 hp).2
      rcases (hQK p hp').2 with h | h | h
      · exact h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> linarith
      · linarith [h.2]
    have hb₁Γ : b ∈ Γ₁ := hΓ₁.2.1 (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have h4 := polyhedronCollapses_union hΓ₁c TQ hTQ (by
      rintro p ⟨hp, hp'⟩
      rw [hTQs] at hp'
      exact hmeet p hp hp' ▸ hb₁Γ)
    rw [hTQs] at h4
    have hboth : ∀ p ∈ Γ₁ ∩ Q, p = b := fun p hp => hmeet p (hΓ₁K hp.1) hp.2
    refine ⟨Γ₁ ∪ Q, hΓ₁.union hQg ?_ ((finite_singleton b).subset hboth) ?_, ?_, ?_,
      polyhedronCollapses_trans h3 h4, fun p _ hp _ => ?_⟩
    · intro p hp
      rw [hboth p hp]
      exact ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _),
        Finset.mem_coe.2 (Finset.mem_insert_self _ _)⟩
    · intro p hp
      have hpb : p ≠ b := fun e => hbR (e ▸ hp)
      by_cases hpr : p ∈ ({r, r'} : Finset E)
      · refine Or.inr ⟨Finset.mem_coe.2 (Finset.mem_insert_of_mem hpr), fun h =>
          hpb (hboth p ⟨h, hTP' (hTPs.symm ▸ Finset.mem_coe.2 hpr)⟩)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpr
        have hp₁ : p ∈ insert b ((R.erase r).erase r') := Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨hpr.2, Finset.mem_erase.2 ⟨hpr.1, hp⟩⟩)
        exact Or.inl ⟨Finset.mem_coe.2 hp₁, fun h => hpb (hmeet p (hR₁ p hp₁).1 h)⟩
    · rintro p (hp | hp)
      · exact ((hmem₁ p).1 (hΓ₁K hp)).1
      · exact (hQK p hp).1.1
    · rintro p (hp | hp) hpR ℓ hℓ
      · by_cases hpb : p = b
        · exact hpb ▸ hbL ℓ hℓ
        · refine hΓ₁pos p hp (fun h => ?_) ℓ (Finset.mem_insert_of_mem hℓ)
          exact hpR (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            ((Finset.mem_insert.1 h).resolve_left hpb)))
      · rcases (hQK p hp).2 with rfl | h | h
        · exact hbL ℓ hℓ
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact absurd hr hpR
          · exact absurd hr'R hpR
        · exact h.1 ℓ hℓ
    · -- the flows, the cut point being passed downwards
      have hb' : ∀ {z}, z ∈ R → z ≠ b := fun hz e => hbR (e ▸ hz)
      have hrb : r ≠ b := hb' hr
      have hrb' : r' ≠ b := hb' hr'R
      have hrr' : r' ≠ r := Finset.ne_of_mem_erase hr'
      obtain ⟨𝒜, h𝒜⟩ := hΓ₁flow (update p b 1)
        (by rw [Finset.card_insert_of_notMem (fun h => hbR (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase h))), hcard₀]; omega)
        (fun z hz => by
          by_cases hzb : z = b
          · simp [hzb]
          · rw [update_of_ne hzb]
            exact hp z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              ((Finset.mem_insert.1 hz).resolve_left hzb))))
        (fun h => absurd h (by
          rw [Finset.card_insert_of_notMem (fun h => hbR (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase h))), hcard₀]; omega))
      have h3' : ({b, r, r'} : Finset E).card = 3 :=
        Finset.card_eq_three.2 ⟨b, r, r', hrb.symm, hrb'.symm, hrr'.symm, rfl⟩
      obtain ⟨ℬ, hℬ⟩ := exists_isFlow_star (R := ({b, r, r'} : Finset E)) (by omega) hc3 (isRadialBase_boundary hstrict₂ hR3)
        (p := update p b 0) (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simp
          · rw [update_of_ne hrb]; exact hp _ hr
          · rw [update_of_ne hrb']; exact hp _ hr'R)
        (fun h => absurd h (by omega))
      refine ⟨𝒜 ∪ ℬ, h𝒜.union hℬ (fun z hz => ?_) (fun z hz => ?_) ?_ (fun z hz => ?_)
        fun z hz => ?_⟩
      · rw [hboth z hz]
        exact ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _),
          Finset.mem_coe.2 (Finset.mem_insert_self _ _)⟩
      · rw [hboth z hz]; simp
      · ext z
        simp only [mem_union, Set.mem_sdiff, Finset.mem_coe]
        constructor
        · intro hz
          by_cases hzr : z ∈ ({r, r'} : Finset E)
          · exact Or.inr ⟨Finset.mem_insert_of_mem hzr, fun h =>
              hb' hz (hboth z ⟨h, hTP' (hTPs.symm ▸ Finset.mem_coe.2 hzr)⟩)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzr
            have hz₁ : z ∈ insert b ((R.erase r).erase r') := Finset.mem_insert_of_mem
              (Finset.mem_erase.2 ⟨hzr.2, Finset.mem_erase.2 ⟨hzr.1, hz⟩⟩)
            exact Or.inl ⟨hz₁, fun h => hb' hz (hmeet z (hR₁ z hz₁).1 h)⟩
        · rintro (⟨hz, hzQ⟩ | ⟨hz, hzΓ⟩)
          · rcases Finset.mem_insert.1 hz with rfl | hz
            · exact absurd hbQ hzQ
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            exacts [absurd hb₁Γ hzΓ, hr, hr'R]
      · exact (update_of_ne (fun e => hz.2 (by rw [e]; exact hbQ)) _ _).symm
      · exact (update_of_ne (fun e => hz.2 (by rw [e]; exact hb₁Γ)) _ _).symm

end HandleCalculus.Shadow
