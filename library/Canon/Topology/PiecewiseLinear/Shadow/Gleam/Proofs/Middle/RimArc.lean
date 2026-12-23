/-
The arc of an edge in the rim of a triangle.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.UnitInterval

/-!
# The arcs of edges in rims

In the rim of a triangle the chains through the centre of an edge form an arc of two segments,
which meets the chains through the centre of an end of the edge in one of its ends.

## Main results

* `HandleCalculus.lowEdgeChains_eq`: the three chains of such an arc.
* `HandleCalculus.exists_edgeArc`: its parametrisation between the two ends.
* `HandleCalculus.lowRim_inter_vertex`: the end at a vertex.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {σ e : Finset E} {v w : E}

/-- The chain set of a chain is the simplex on its centres. -/
theorem chainSet_coe_eq_convexHull {T : SimplicialComplex ℝ E} {d : Finset E → E}
    {C : Finset (Finset E)} (hC : IsFaceChain T C) :
    chainSet T d (↑C : Set (Finset E)) = convexHull ℝ (C.image d : Set E) := by
  refine Subset.antisymm (iUnion₂_subset fun D hD ↦ convexHull_mono ?_)
    (subset_biUnion_of_mem (u := fun D : Finset (Finset E) ↦ convexHull ℝ (D.image d : Set E))
      (show C ∈ {D : Finset (Finset E) | IsFaceChain T D ∧ ↑D ⊆ (↑C : Set (Finset E))} from
        ⟨hC, subset_rfl⟩))
  exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.coe_subset.1 hD.2))

variable (hσ : σ ∈ K.faces) (hσc : σ.card = 3) (hec : e.card = 2) (heσ : e ⊆ σ)
  (hev : e = {v, w})
include hσ hσc hec heσ hev

/-- The chains of the arc of an edge. -/
theorem lowEdgeChains_eq :
    ({a ∈ lowChains K c σ | c e ∈ a} ∩ (derived K c hc).faces : Set (Finset E)) =
      {{c σ, c e}, {c σ, c e, c {v}}, {c σ, c e, c {w}}} := by
  have he : e ∈ K.faces := K.down_closed hσ heσ (Finset.card_pos.1 (by omega))
  have hv : ({v} : Finset E) ∈ K.faces ∧ v ∈ e := by
    refine ⟨K.down_closed he ?_ (Finset.singleton_nonempty v), ?_⟩ <;> simp [hev]
  have hw : ({w} : Finset E) ∈ K.faces ∧ w ∈ e := by
    refine ⟨K.down_closed he ?_ (Finset.singleton_nonempty w), ?_⟩ <;> simp [hev]
  have hne : v ≠ w := fun h ↦ by subst h; simp [hev] at hec
  have hsub : ∀ τ ∈ K.faces, τ ⊆ σ → (τ ⊆ e ∨ e ⊆ τ) → τ = σ ∨ τ = e ∨ τ = {v} ∨ τ = {w} := by
    intro τ hτ hτσ h
    rcases h with h | h
    · have hne' := Finset.card_pos.2 (K.nonempty_of_mem_faces hτ)
      rcases (Finset.card_le_card h).lt_or_eq with hlt | heq
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (show τ.card = 1 by omega)
        have : u ∈ e := h (Finset.mem_singleton_self u)
        rw [hev, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp
      · exact .inr (.inl (Finset.eq_of_subset_of_card_le h heq.ge))
    · rcases (Finset.card_le_card h).lt_or_eq with hlt | heq
      · exact .inl (Finset.eq_of_subset_of_card_le hτσ (by omega))
      · exact .inr (.inl (Finset.eq_of_subset_of_card_le h heq.ge).symm)
  ext a
  simp only [mem_inter_iff, mem_ofPred_eq, lowChains, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨hσa, hlow⟩, hea⟩, ha⟩
    obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 ha
    obtain ⟨e', he', hee'⟩ := Finset.mem_image.1 hea
    obtain rfl := hc.injOn (hC.1 e' he') he hee'
    have hmem : ∀ x ∈ C.image c, x = c σ ∨ x = c e' ∨ x = c {v} ∨ x = c {w} := by
      intro x hx
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hx
      rcases hsub τ (hC.1 τ hτ) (hlow τ (hC.1 τ hτ) hx) (hC.2 τ hτ e' he') with h | h | h | h <;>
        simp [h]
    have hboth : ¬ (c {v} ∈ C.image c ∧ c {w} ∈ C.image c) := fun ⟨h₁, h₂⟩ ↦ by
      obtain ⟨a, ha', h₁⟩ := Finset.mem_image.1 h₁
      obtain ⟨b, hb', h₂⟩ := Finset.mem_image.1 h₂
      obtain rfl := hc.injOn (hC.1 a ha') hv.1 h₁
      obtain rfl := hc.injOn (hC.1 b hb') hw.1 h₂
      rcases hC.2 _ ha' _ hb' with h | h <;> simp [hne, hne.symm] at h
    by_cases h₁ : c {v} ∈ C.image c
    · refine .inr (.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) ?_))
      · rcases hmem x hx with h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · exact absurd ⟨h₁, h ▸ hx⟩ hboth
      · simp [Finset.insert_subset_iff, hσa, hea, h₁]
    by_cases h₂ : c {w} ∈ C.image c
    · refine .inr (.inr (Finset.Subset.antisymm (fun x hx ↦ ?_) ?_))
      · rcases hmem x hx with h | h | h | h
        · simp [h]
        · simp [h]
        · exact absurd ⟨h ▸ hx, h₂⟩ hboth
        · simp [h]
      · simp [Finset.insert_subset_iff, hσa, hea, h₂]
    refine .inl (Finset.Subset.antisymm (fun x hx ↦ ?_) ?_)
    · rcases hmem x hx with h | h | h | h
      · simp [h]
      · simp [h]
      · exact absurd (h ▸ hx) h₁
      · exact absurd (h ▸ hx) h₂
    · simp [Finset.insert_subset_iff, hσa, hea]
  · have hchain : ∀ u : E, u ∈ e → ({u} : Finset E) ∈ K.faces →
        ({c σ, c e, c {u}} : Finset E) ∈ (derived K c hc).faces := fun u hu hu' ↦
      mem_derived.2 ⟨{σ, e, {u}}, ⟨by simp [hσ, he, hu'], by
        simp [heσ, hu, heσ hu]⟩,
        Finset.insert_nonempty _ _, by simp [Finset.image_insert, Finset.image_singleton]⟩
    have hlow : ∀ u : E, u ∈ e → ({u} : Finset E) ∈ K.faces → ∀ τ ∈ K.faces,
        c τ ∈ ({c σ, c e, c {u}} : Finset E) → τ ⊆ σ := by
      intro u hu hu' τ hτ h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · rw [hc.injOn hτ hσ h]
      · rw [hc.injOn hτ he h]; exact heσ
      · rw [hc.injOn hτ hu' h]; exact Finset.singleton_subset_iff.2 (heσ hu)
    rintro (rfl | rfl | rfl)
    · refine ⟨⟨⟨by simp, fun τ hτ h ↦ hlow v hv.2 hv.1 τ hτ ?_⟩, by simp⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h <;> simp [h]
      · exact (derived K c hc).down_closed (hchain v hv.2 hv.1)
          (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
    · exact ⟨⟨⟨by simp, hlow v hv.2 hv.1⟩, by simp⟩, hchain v hv.2 hv.1⟩
    · exact ⟨⟨⟨by simp, hlow w hw.2 hw.1⟩, by simp⟩, hchain w hw.2 hw.1⟩

variable (hc₁ : IsCentreMap (derived K c hc) c₁)
include hc₁

/-- **The arc of an edge** runs between the ends at its two vertices. -/
theorem exists_edgeArc :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧
      BijOn γ (Icc 0 1) (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a}) ∧
      γ 0 = c₁ {c σ, c e, c {v}} ∧ γ 1 = c₁ {c σ, c e, c {w}} := by
  set r₀ : Finset E := {c σ, c e}
  set rv : Finset E := {c σ, c e, c {v}}
  set rw' : Finset E := {c σ, c e, c {w}}
  have hset := lowEdgeChains_eq (hc := hc) hσ hσc hec heσ hev
  have hmem : ∀ r ∈ ({r₀, rv, rw'} : Set (Finset E)), r ∈ (derived K c hc).faces :=
    fun r hr ↦ (hset.symm.subset hr).2
  have h₀ := hmem r₀ (by simp)
  have hv := hmem rv (by simp)
  have hw := hmem rw' (by simp)
  have h₀v : r₀ ⊆ rv := by simp [r₀, rv, Finset.insert_subset_iff]
  have h₀w : r₀ ⊆ rw' := by simp [r₀, rw', Finset.insert_subset_iff]
  have hev' : v ≠ w := fun h ↦ by subst h; simp [hev] at hec
  have hfv : ({v} : Finset E) ∈ K.faces ∧ ({w} : Finset E) ∈ K.faces ∧ e ∈ K.faces := by
    have he : e ∈ K.faces := K.down_closed hσ heσ (Finset.card_pos.1 (by omega))
    exact ⟨K.down_closed he (by simp [hev]) (Finset.singleton_nonempty v),
      K.down_closed he (by simp [hev]) (Finset.singleton_nonempty w), he⟩
  have hnv : c {v} ∉ r₀ := fun h ↦ by
    simp only [r₀, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← hc.injOn hfv.1 hσ h] at hσc; simp at hσc
    · rw [← hc.injOn hfv.1 hfv.2.2 h] at hec; simp at hec
  have hnw : c {w} ∉ r₀ := fun h ↦ by
    simp only [r₀, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← hc.injOn hfv.2.1 hσ h] at hσc; simp at hσc
    · rw [← hc.injOn hfv.2.1 hfv.2.2 h] at hec; simp at hec
  have hvw : ¬ rv ⊆ rw' := fun h ↦ by
    have := h (show c {v} ∈ rv by simp [rv])
    simp only [rw', Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hnv (by simp [r₀, h'])
    · exact hnv (by simp [r₀, h'])
    · exact hev' (Finset.singleton_injective (hc.injOn hfv.1 hfv.2.1 h'))
  have hwv : ¬ rw' ⊆ rv := fun h ↦ by
    have := h (show c {w} ∈ rw' by simp [rw'])
    simp only [rv, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hnw (by simp [r₀, h'])
    · exact hnw (by simp [r₀, h'])
    · exact hev' (Finset.singleton_injective (hc.injOn hfv.2.1 hfv.1 h')).symm
  have hpair : ∀ r ∈ (derived K c hc).faces, r₀ ⊆ r →
      IsFaceChain (derived K c hc) {r₀, r} := fun r hr h ↦ ⟨by simp [h₀, hr], by simp [h]⟩
  have hsegv : chainSet (derived K c hc) c₁ {r₀, rv} = segment ℝ (c₁ r₀) (c₁ rv) := by
    rw [← convexHull_pair, ← Finset.coe_pair, chainSet_coe_eq_convexHull (hpair rv hv h₀v)]
    simp
  have hsegw : chainSet (derived K c hc) c₁ {r₀, rw'} = segment ℝ (c₁ r₀) (c₁ rw') := by
    rw [← convexHull_pair, ← Finset.coe_pair, chainSet_coe_eq_convexHull (hpair rw' hw h₀w)]
    simp
  have harc : chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a} =
      segment ℝ (c₁ r₀) (c₁ rv) ∪ segment ℝ (c₁ r₀) (c₁ rw') := by
    rw [chainSet_congr (S' := {r₀, rv, rw'}) fun r hr ↦
        ⟨fun h ↦ hset.subset ⟨h, hr⟩, fun h ↦ (hset.symm.subset h).1⟩, ← hsegv, ← hsegw]
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset (chainSet_mono (by
      rintro r (rfl | rfl) <;> simp)) (chainSet_mono (by rintro r (rfl | rfl) <;> simp)))
    obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
    by_cases hvC : rv ∈ C
    · refine .inl (mem_iUnion₂.2 ⟨C, ⟨hC, fun r hr ↦ ?_⟩, hxC⟩)
      rcases hCS hr with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (hC.2 _ hvC _ hr) (by simp [hvw, hwv])
    · refine .inr (mem_iUnion₂.2 ⟨C, ⟨hC, fun r hr ↦ ?_⟩, hxC⟩)
      rcases hCS hr with rfl | rfl | rfl
      · simp
      · exact absurd hr hvC
      · simp
  have hmeet : segment ℝ (c₁ r₀) (c₁ rv) ∩ segment ℝ (c₁ r₀) (c₁ rw') ⊆ {c₁ r₀} := by
    rw [← hsegv, ← hsegw, chainSet_inter hc₁, chainSet_congr (S' := ↑({r₀} : Finset (Finset E)))
      fun r _ ↦ ?_, chainSet_coe_eq_convexHull ⟨by simp [h₀], by simp⟩]
    · simp
    · simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Finset.coe_singleton]
      refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨.inl h, .inl h⟩⟩
      rcases h₁ with h₁ | rfl
      · exact h₁
      · exact h₂.elim id fun h ↦ absurd h.le hvw
  have hnev : c₁ r₀ ≠ c₁ rv := fun h ↦ hnv (by rw [hc₁.injOn h₀ hv h]; simp [rv])
  have hnew : c₁ r₀ ≠ c₁ rw' := fun h ↦ hnw (by rw [hc₁.injOn h₀ hw h]; simp [rw'])
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then AffineMap.lineMap (c₁ rv) (c₁ r₀) (2 * t)
    else AffineMap.lineMap (c₁ r₀) (c₁ rw') (2 * t - 1)
  have hcont : Continuous γ := Continuous.if_le
    (AffineMap.lineMap_continuous.comp (continuous_const.mul continuous_id))
    (AffineMap.lineMap_continuous.comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_id continuous_const fun t ht ↦ by
      subst ht; norm_num [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  have hfirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ t ∈ segment ℝ (c₁ r₀) (c₁ rv) := fun t ht ↦ by
    rw [segment_symm, segment_eq_image_lineMap]
    exact ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp only [γ]; rw [if_pos ht.2]⟩
  have hsecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬ t ≤ 1 / 2 → γ t ∈ segment ℝ (c₁ r₀) (c₁ rw') :=
    fun t ht h ↦ by
      rw [segment_eq_image_lineMap]
      exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp only [γ]; rw [if_neg h]⟩
  refine ⟨γ, hcont.continuousOn, ⟨fun t ht ↦ ?_, fun s hs t ht he ↦ ?_, fun x hx ↦ ?_⟩,
    by simp [γ], by norm_num [γ, AffineMap.lineMap_apply_one]⟩
  · rw [harc]
    by_cases h : t ≤ 1 / 2
    exacts [.inl (hfirst t ⟨ht.1, h⟩), .inr (hsecond t ⟨(le_of_not_ge h), ht.2⟩ h)]
  · have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → ¬ t ≤ 1 / 2 →
        γ s ≠ γ t := by
      intro s t hs ht h1 h2 he
      have hm := hmeet ⟨hfirst s ⟨hs.1, h1⟩, he ▸ hsecond t ⟨le_of_not_ge h2, ht.2⟩ h2⟩
      rw [mem_singleton_iff, he] at hm
      simp only [γ, if_neg h2, AffineMap.lineMap_eq_left_iff, hnew, false_or] at hm
      linarith
    by_cases h1 : s ≤ 1 / 2 <;> by_cases h2 : t ≤ 1 / 2
    · simp only [γ, if_pos h1, if_pos h2] at he
      linarith [AffineMap.lineMap_injective ℝ hnev.symm he]
    · exact absurd he (key s t hs ht h1 h2)
    · exact absurd he.symm (key t s ht hs h2 h1)
    · simp only [γ, if_neg h1, if_neg h2] at he
      linarith [AffineMap.lineMap_injective ℝ hnew he]
  · rw [harc] at hx
    rcases hx with hx | hx
    · rw [segment_symm, segment_eq_image_lineMap] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      simp only [γ]
      rw [if_pos (by linarith [hu.2]), show 2 * (u / 2) = u by ring]
    · rw [segment_eq_image_lineMap] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rcases hu.1.eq_or_lt with rfl | hpos
      · exact ⟨1 / 2, by norm_num, by norm_num [γ, AffineMap.lineMap_apply_one]⟩
      · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        simp only [γ]
        rw [if_neg (by linarith), show 2 * ((u + 1) / 2) - 1 = u by ring]

/-- The arc of an edge and the chains at one of its vertices meet in one point. -/
theorem lowRim_inter_vertex :
    chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a} ∩
      chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c {v} ∈ a} =
        {c₁ {c σ, c e, c {v}}} := by
  have hset := lowEdgeChains_eq (hc := hc) hσ hσc hec heσ hev
  have hv : ({c σ, c e, c {v}} : Finset E) ∈ (derived K c hc).faces :=
    (hset.symm.subset (by simp)).2
  rw [chainSet_inter hc₁,
    chainSet_congr (S' := ↑({{c σ, c e, c {v}}} : Finset (Finset E))) fun r hr ↦ ?_,
    chainSet_coe_eq_convexHull ⟨by simp [hv], by simp⟩]
  · simp
  rw [Finset.coe_singleton, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have he : e ∈ K.faces := K.down_closed hσ heσ (Finset.card_pos.1 (by omega))
    have hfv : ({v} : Finset E) ∈ K.faces :=
      K.down_closed he (by simp [hev]) (Finset.singleton_nonempty v)
    have hfw : ({w} : Finset E) ∈ K.faces :=
      K.down_closed he (by simp [hev]) (Finset.singleton_nonempty w)
    rcases hset.subset ⟨h₁, hr⟩ with rfl | rfl | rfl
    · exfalso
      have h := h₂.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · rw [← hc.injOn hfv hσ h] at hσc; simp at hσc
      · rw [← hc.injOn hfv he h] at hec; simp at hec
    · rfl
    · exfalso
      have h := h₂.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · rw [← hc.injOn hfv hσ h] at hσc; simp at hσc
      · rw [← hc.injOn hfv he h] at hec; simp at hec
      · rw [Finset.singleton_injective (hc.injOn hfv hfw h)] at hev
        simp [hev] at hec
  · rintro rfl
    obtain ⟨h, -⟩ := hset.symm.subset (show ({c σ, c e, c {v}} : Finset E) ∈
      ({{c σ, c e}, {c σ, c e, c {v}}, {c σ, c e, c {w}}} : Set (Finset E)) by simp)
    exact ⟨h, h.1, by simp⟩

end HandleCalculus
