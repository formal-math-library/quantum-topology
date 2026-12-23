/-
Tests for `Canon.Tangle.DiagramMoves`: explicit pairs of tangle diagrams related by the three
Reidemeister moves, pairs that are not, and the effect of the moves on the crossings.
-/
import Canon.Tangle.DiagramMoves
import Canon.Tangle.Diagram.Sanity
import Canon.Lemmas.Tangle.MoveExamples
import Canon.Lemmas.Tangle.IsotopyChain

namespace TangleB

open Set

/-! ### Strands across a rectangle -/

/-- A strand across a rectangle is a connected set: it does not consist of several pieces. -/
theorem IsStrandIn.isConnected_image {a b : ℝ × ℝ} {α : ℝ → ℝ × ℝ × ℝ} (h : IsStrandIn a b α) :
    IsConnected (α '' Icc 0 1) :=
  (isConnected_Icc zero_le_one).image α h.1

/-- A strand across a rectangle is an arc: a homeomorphic image of the unit interval. -/
theorem IsStrandIn.nonempty_homeomorph {a b : ℝ × ℝ} {α : ℝ → ℝ × ℝ × ℝ}
    (h : IsStrandIn a b α) : Nonempty (Icc (0 : ℝ) 1 ≃ₜ α '' Icc 0 1) :=
  ⟨Continuous.homeoOfEquivCompactToT2 (f := (h.2.1.bijOn_image).equiv _)
    (h.1.domRestrict.subtype_mk _)⟩

/-- A strand across a rectangle meets the boundary of the rectangle in its two end points only,
and these are different. -/
theorem IsStrandIn.image_inter_boundary {a b : ℝ × ℝ} {α : ℝ → ℝ × ℝ × ℝ}
    (h : IsStrandIn a b α) :
    α '' Icc 0 1 ∩ proj ⁻¹' (rect a b \ openRect a b) = {α 0, α 1} ∧ α 0 ≠ α 1 := by
  obtain ⟨-, hinj, hint, h0, h1⟩ := h
  refine ⟨?_, fun e => zero_ne_one (hinj (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) e)⟩
  ext p
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hp⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inl rfl
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inr rfl
    exact absurd (hint t ⟨ht0, ht1⟩) hp.2
  · rintro (rfl | rfl)
    · exact ⟨mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), h0⟩
    · exact ⟨mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), h1⟩

/-! ### Crossings away from the rectangle of a move -/

/-- The relation of two tangles that agree outside a rectangle is symmetric. -/
theorem AgreeOutside.symm {m n : ℕ} {a b : ℝ × ℝ} {T T' : TangleB m n}
    (h : AgreeOutside a b T T') : AgreeOutside a b T' T := by
  obtain ⟨hw, hh, hg, hg', hsub, hne, hcar⟩ := h
  exact ⟨hw.symm, hh.symm, hg', hg, by rw [← hw, ← hh]; exact hsub, hne, hcar.symm⟩

/-- Two tangles that agree away from an open rectangle have the same crossings outside the closed
rectangle. -/
theorem crossings_diff_rect_subset {m n : ℕ} {T T' : TangleB m n} {a b : ℝ × ℝ}
    (h : T.carrier \ proj ⁻¹' openRect a b = T'.carrier \ proj ⁻¹' openRect a b) :
    T.crossings \ rect a b ⊆ T'.crossings \ rect a b := by
  rintro k ⟨⟨p, hp, q, hq, hne, rfl, hq'⟩, hout⟩
  have hopen : ∀ x : ℝ × ℝ × ℝ, proj x = proj p → x ∉ proj ⁻¹' openRect a b := by
    intro x hx hmem
    have hmem' : proj x ∈ openRect a b := hmem
    rw [hx] at hmem'
    exact hout ⟨⟨hmem'.1.1.le, hmem'.1.2.le⟩, ⟨hmem'.2.1.le, hmem'.2.2.le⟩⟩
  have hp' : p ∈ T'.carrier \ proj ⁻¹' openRect a b := by
    rw [← h]
    exact ⟨hp, hopen p rfl⟩
  have hq'' : q ∈ T'.carrier \ proj ⁻¹' openRect a b := by
    rw [← h]
    exact ⟨hq, hopen q hq'⟩
  exact ⟨⟨p, hp'.1, q, hq''.1, hne, rfl, hq'⟩, hout⟩

/-- Two tangles that agree outside a rectangle have the same crossings outside it. -/
theorem AgreeOutside.crossings_diff_rect {m n : ℕ} {T T' : TangleB m n} {a b : ℝ × ℝ}
    (h : AgreeOutside a b T T') : T.crossings \ rect a b = T'.crossings \ rect a b :=
  Subset.antisymm (crossings_diff_rect_subset h.2.2.2.2.2.2)
    (crossings_diff_rect_subset h.2.2.2.2.2.2.symm)

/-! ### The curl move -/

/-- Adding to a strand a curl whose crossing is positive is the curl move with `positive = true`,
and adding one whose crossing is negative is the curl move with `positive = false`. -/
theorem isCurlMove_curlTangle (pos : Bool) :
    IsCurlMove pos (curlTangle false pos) (curlTangle true pos) := by
  refine Or.inl ⟨(1 / 2, 127 / 864), (5 / 2, 737 / 864),
    ⟨rfl, rfl, hasGenericProjection_curlTangle _ _, hasGenericProjection_curlTangle _ _,
      curl_rect_subset_strip, ⟨_, curl_cross_mem⟩, curl_carrier_diff _ _ _⟩,
    curlStrand false pos, curlStrand true pos, curlStrand_isStrandIn _ _,
    curlStrand_isStrandIn _ _, curlStrand_zero _ _ _, curlStrand_one _ _ _,
    curl_carrier_band _ _, curl_carrier_band _ _, ?_, (5 / 4, 1 / 2), ?_,
    isPositiveCrossing_curlTangle pos⟩
  · rw [crossings_curlTangle_false]
    exact empty_disjoint _
  · rw [crossings_curlTangle_true]
    exact inter_eq_left.2 (singleton_subset_iff.2 curl_cross_mem_rect)

/-- A curl move adds or removes exactly one crossing, positive for the move with
`positive = true` and not positive for the move with `positive = false`. -/
theorem IsCurlMove.crossings_eq {m n : ℕ} {pos : Bool} {T T' : TangleB m n}
    (h : IsCurlMove pos T T') :
    (∃ c, c ∉ T.crossings ∧ T'.crossings = insert c T.crossings ∧
        (T'.IsPositiveCrossing c ↔ pos = true)) ∨
      ∃ c, c ∉ T'.crossings ∧ T.crossings = insert c T'.crossings ∧
        (T.IsPositiveCrossing c ↔ pos = true) := by
  have key : ∀ {T T' : TangleB m n}, AddsCurl pos T T' → ∃ c, c ∉ T.crossings ∧
      T'.crossings = insert c T.crossings ∧ (T'.IsPositiveCrossing c ↔ pos = true) := by
    rintro T T' ⟨a, b, hA, α, α', -, -, -, -, -, -, hdis, c, hcr, hsign⟩
    have hc : c ∈ T'.crossings ∩ rect a b := by
      rw [hcr]
      exact rfl
    refine ⟨c, fun hcT => disjoint_left.1 hdis hcT hc.2, ?_, hsign⟩
    ext k
    by_cases hk : k ∈ rect a b
    · constructor
      · intro hkT'
        have h1 : k ∈ T'.crossings ∩ rect a b := ⟨hkT', hk⟩
        rw [hcr] at h1
        exact Or.inl h1
      · rintro (rfl | hkT)
        · exact hc.1
        · exact absurd hk (disjoint_left.1 hdis hkT)
    · constructor
      · intro hkT'
        have h1 : k ∈ T.crossings \ rect a b := by
          rw [hA.crossings_diff_rect]
          exact ⟨hkT', hk⟩
        exact Or.inr h1.1
      · rintro (rfl | hkT)
        · exact absurd hc.2 hk
        · have h1 : k ∈ T'.crossings \ rect a b := by
            rw [← hA.crossings_diff_rect]
            exact ⟨hkT, hk⟩
          exact h1.1
  exact h.imp key key

/-- No diagram is related to itself by a curl move. -/
theorem not_isCurlMove_self {m n : ℕ} (pos : Bool) (T : TangleB m n) : ¬ IsCurlMove pos T T := by
  intro h
  rcases h.crossings_eq with ⟨c, h1, e, -⟩ | ⟨c, h1, e, -⟩ <;>
    exact h1 (e ▸ mem_insert c T.crossings)

/-- The curl move is a symmetric relation. -/
theorem isCurlMove_comm {m n : ℕ} {pos : Bool} {T T' : TangleB m n} :
    IsCurlMove pos T T' ↔ IsCurlMove pos T' T :=
  Or.comm

/-- Removing the curl from the strand again is the same curl move as adding it. -/
theorem isCurlMove_curlTangle_remove (pos : Bool) :
    IsCurlMove pos (curlTangle true pos) (curlTangle false pos) :=
  isCurlMove_comm.1 (isCurlMove_curlTangle pos)

/-- Adding a curl whose crossing is positive is not the curl move with `positive = false`, and
adding one whose crossing is negative is not the curl move with `positive = true`. -/
theorem not_isCurlMove_wrong_sign (pos : Bool) :
    ¬ IsCurlMove (!pos) (curlTangle false pos) (curlTangle true pos) := by
  intro h
  rcases h.crossings_eq with ⟨c, -, e, hs⟩ | ⟨c, -, e, -⟩
  · rw [crossings_curlTangle_true, crossings_curlTangle_false] at e
    have hc : c ∈ ({(5 / 4, 1 / 2)} : Set (ℝ × ℝ)) := by
      rw [e]
      exact mem_insert c ∅
    rw [mem_singleton_iff] at hc
    subst hc
    rw [isPositiveCrossing_curlTangle] at hs
    cases pos <;> simp at hs
  · rw [crossings_curlTangle_false, crossings_curlTangle_true] at e
    have hne : (insert c ({(5 / 4, 1 / 2)} : Set (ℝ × ℝ))).Nonempty := insert_nonempty _ _
    rw [← e] at hne
    exact not_nonempty_empty hne

/-! ### The triple point move -/

/-- Pushing the third strand of the triangle across the crossing of the other two, in either
direction, is a triple point move; the first strand passes over the other two and the second
over the third. -/
theorem isTriplePointMove_triangle (p : Bool) :
    (triangleTangle p false).IsTriplePointMove (triangleTangle (!p) false) := by
  obtain ⟨s, hs, es, q₁, c1⟩ := triangle_cross_zero_one p false
  obtain ⟨u, hu, eu, q₂, c2⟩ := triangle_cross_zero_two p
  obtain ⟨v, -, -, r₃, c3⟩ := triangle_cross_one_two p
  obtain ⟨s', hs', es', q₁', c1'⟩ := triangle_cross_zero_one (!p) false
  obtain ⟨u', hu', eu', q₂', c2'⟩ := triangle_cross_zero_two (!p)
  obtain ⟨v', -, -, r₃', c3'⟩ := triangle_cross_one_two (!p)
  refine ⟨(1 / 2, 1 / 24), (7 / 2, 23 / 24),
    ⟨rfl, rfl, hasGenericProjection_triangleTangle p false,
      hasGenericProjection_triangleTangle _ false,
      band_subset_strip, band_nonempty, triangle_carrier_diff p _ false⟩,
    triangleStrand p false 0, triangleStrand p false 1, triangleStrand p false 2,
    triangleStrand (!p) false 0, triangleStrand (!p) false 1, triangleStrand (!p) false 2,
    triangleStrand_isStrandIn p false 0, triangleStrand_isStrandIn p false 1,
    triangleStrand_isStrandIn p false 2, triangleStrand_isStrandIn _ false 0,
    triangleStrand_isStrandIn _ false 1, triangleStrand_isStrandIn _ false 2,
    triangleStrand_zero _ _ false 0, triangleStrand_one _ _ false 0,
    triangleStrand_zero _ _ false 1, triangleStrand_one _ _ false 1,
    triangleStrand_zero _ _ false 2, triangleStrand_one _ _ false 2,
    triangle_carrier_band p false, triangle_carrier_band _ false,
    triangleStrand_proj_injOn p false 0, triangleStrand_proj_injOn p false 1,
    triangleStrand_proj_injOn p false 2, triangleStrand_proj_injOn _ false 0,
    triangleStrand_proj_injOn _ false 1, triangleStrand_proj_injOn _ false 2,
    s, hs, u, hu, s', hs', u', hu', q₁, q₂, triangleStrand p false 1 v, r₃, q₁', q₂',
    triangleStrand (!p) false 1 v', r₃', c1, c2, c3, c1', c2', c3', ?_⟩
  cases p <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true]
    at eu eu' <;> constructor <;> intro h <;> linarith

/-- Strands that cross exactly once, one passing over the other, have no common point. -/
theorem CrossOnceAt.disjoint {A B : Set (ℝ × ℝ × ℝ)} {p q : ℝ × ℝ × ℝ}
    (h : CrossOnceAt A B p q) : Disjoint A B := by
  refine disjoint_left.2 fun x hxA hxB => ?_
  obtain ⟨e1, e2⟩ := h.2.2.2 x hxA x hxB rfl
  have hlt := h.2.2.1.2
  rw [← e1, ← e2] at hlt
  exact lt_irrefl _ hlt

/-- In a tangle in generic position, a strand that passes over two strands which cross each other
does so at two different points: there are no triple points. -/
theorem CrossOnceAt.ne_of_hasGenericProjection {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) {A B C : Set (ℝ × ℝ × ℝ)} (hA : A ⊆ T.carrier)
    (hB : B ⊆ T.carrier) (hC : C ⊆ T.carrier) {p p' q₁ q₂ q₃ r₃ : ℝ × ℝ × ℝ}
    (c1 : CrossOnceAt A B p q₁) (c2 : CrossOnceAt A C p' q₂) (c3 : CrossOnceAt B C q₃ r₃) :
    p ≠ p' := by
  rintro rfl
  rcases hT.2.2 p (hA c1.1) q₁ (hB c1.2.1) q₂ (hC c2.2.1) c1.2.2.1.1
    (c1.2.2.1.1.symm.trans c2.2.2.1.1) with e | e | e
  · have hlt := c1.2.2.1.2
    rw [e] at hlt
    exact lt_irrefl _ hlt
  · exact disjoint_left.1 c3.disjoint c1.2.1 (e ▸ c2.2.1)
  · have hlt := c2.2.2.1.2
    rw [e] at hlt
    exact lt_irrefl _ hlt

/-- A triple point move changes the tangle: the images of two tangles related by it are
different, because the first strand meets its two crossings in opposite orders.  In particular no
diagram is related to itself. -/
theorem IsTriplePointMove.carrier_ne {a c : ℕ} {T T' : TangleB a c}
    (h : T.IsTriplePointMove T') : T.carrier ≠ T'.carrier := by
  intro hc
  obtain ⟨a, b, hA, α, β, γ, α', β', γ', hα, hβ, hγ, hα', hβ', hγ', eα0, -, eβ0, -, eγ0, -,
    hT, hT', -, -, -, -, -, -, s, hs, u, hu, s', hs', u', hu', q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃',
    c1, c2, c3, c1', c2', c3', hord⟩ := h
  have hcl : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, IsStrandIn a b δ → IsClosed (δ '' Icc 0 1) := fun hδ =>
    (isCompact_Icc.image_of_continuousOn hδ.1).isClosed
  have hpc : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, IsStrandIn a b δ → IsPreconnected (δ '' Icc 0 1) :=
    fun hδ => isPreconnected_Icc.image _ hδ.1
  have h0 : ∀ δ : ℝ → ℝ × ℝ × ℝ, δ 0 ∈ δ '' Icc (0 : ℝ) 1 := fun δ =>
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hK : α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 =
      α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∪ γ' '' Icc 0 1 := by
    rw [← hT, ← hT', hc]
  have hAA : α' '' Icc 0 1 = α '' Icc 0 1 := by
    apply Subset.antisymm
    · refine subset_of_isPreconnected_of_isClosed (hpc hα') (hcl hα) ((hcl hβ).union (hcl hγ))
        (disjoint_union_right.2 ⟨c1.disjoint, c2.disjoint⟩) ?_ ⟨α' 0, h0 α', eα0 ▸ h0 α⟩
      rw [← union_assoc, hK]
      exact fun x hx => Or.inl (Or.inl hx)
    · refine subset_of_isPreconnected_of_isClosed (hpc hα) (hcl hα') ((hcl hβ').union (hcl hγ'))
        (disjoint_union_right.2 ⟨c1'.disjoint, c2'.disjoint⟩) ?_ ⟨α 0, h0 α, eα0 ▸ h0 α'⟩
      rw [← union_assoc, ← hK]
      exact fun x hx => Or.inl (Or.inl hx)
  have hBB : β' '' Icc 0 1 = β '' Icc 0 1 := by
    apply Subset.antisymm
    · refine subset_of_isPreconnected_of_isClosed (hpc hβ') (hcl hβ) ((hcl hα).union (hcl hγ))
        (disjoint_union_right.2 ⟨c1.disjoint.symm, c3.disjoint⟩) ?_ ⟨β' 0, h0 β', eβ0 ▸ h0 β⟩
      intro x hx
      have hx' : x ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 := by
        rw [hK]
        exact Or.inl (Or.inr hx)
      rcases hx' with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · refine subset_of_isPreconnected_of_isClosed (hpc hβ) (hcl hβ') ((hcl hα').union (hcl hγ'))
        (disjoint_union_right.2 ⟨c1'.disjoint.symm, c3'.disjoint⟩) ?_ ⟨β 0, h0 β, eβ0 ▸ h0 β'⟩
      intro x hx
      have hx' : x ∈ α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∪ γ' '' Icc 0 1 := by
        rw [← hK]
        exact Or.inl (Or.inr hx)
      rcases hx' with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hCC : γ' '' Icc 0 1 = γ '' Icc 0 1 := by
    apply Subset.antisymm
    · refine subset_of_isPreconnected_of_isClosed (hpc hγ') (hcl hγ) ((hcl hα).union (hcl hβ))
        (disjoint_union_right.2 ⟨c2.disjoint.symm, c3.disjoint.symm⟩) ?_
        ⟨γ' 0, h0 γ', eγ0 ▸ h0 γ⟩
      intro x hx
      have hx' : x ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 := by
        rw [hK]
        exact Or.inr hx
      rcases hx' with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · refine subset_of_isPreconnected_of_isClosed (hpc hγ) (hcl hγ') ((hcl hα').union (hcl hβ'))
        (disjoint_union_right.2 ⟨c2'.disjoint.symm, c3'.disjoint.symm⟩) ?_
        ⟨γ 0, h0 γ, eγ0 ▸ h0 γ'⟩
      intro x hx
      have hx' : x ∈ α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∪ γ' '' Icc 0 1 := by
        rw [← hK]
        exact Or.inr hx
      rcases hx' with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have es : α' s' = α s :=
    (c1.2.2.2 (α' s') (hAA ▸ c1'.1) q₁' (hBB ▸ c1'.2.1) c1'.2.2.1.1).1
  have eu : α' u' = α u :=
    (c2.2.2.2 (α' u') (hAA ▸ c2'.1) q₂' (hCC ▸ c2'.2.1) c2'.2.2.1.1).1
  have hsub : α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 ⊆ T.carrier := by
    rw [← hT]
    exact inter_subset_left
  have hne : α s ≠ α u :=
    CrossOnceAt.ne_of_hasGenericProjection hA.2.2.1
      (fun x hx => hsub (Or.inl (Or.inl hx))) (fun x hx => hsub (Or.inl (Or.inr hx)))
      (fun x hx => hsub (Or.inr hx)) c1 c2 c3
  have hsu : s ≠ u := fun e => hne (e ▸ rfl)
  rcases lt_or_gt_of_ne hsu with h1 | h1
  · have h2 : s' < u' := lt_of_lt_of_image_eq hα.1 hα'.1 hα.2.1 hα'.2.1 eα0 hAA.symm hu hs hu' hs'
      eu.symm es.symm h1
    exact lt_asymm h2 (hord.1 h1)
  · have h2 : u' < s' := lt_of_lt_of_image_eq hα.1 hα'.1 hα.2.1 hα'.2.1 eα0 hAA.symm hs hu hs' hu'
      es.symm eu.symm h1
    exact lt_asymm h1 (hord.2 h2)

/-- No diagram is related to itself by a triple point move. -/
theorem not_isTriplePointMove_self {a c : ℕ} (T : TangleB a c) : ¬ T.IsTriplePointMove T :=
  fun h => h.carrier_ne rfl

/-- The triple point move is a symmetric relation. -/
theorem IsTriplePointMove.symm {a c : ℕ} {T T' : TangleB a c} (h : T.IsTriplePointMove T') :
    T'.IsTriplePointMove T := by
  obtain ⟨a, b, hA, α, β, γ, α', β', γ', hα, hβ, hγ, hα', hβ', hγ', eα0, eα1, eβ0, eβ1, eγ0,
    eγ1, hT, hT', iα, iβ, iγ, iα', iβ', iγ', s, hs, u, hu, s', hs', u', hu', q₁, q₂, q₃, r₃, q₁',
    q₂', q₃', r₃', c1, c2, c3, c1', c2', c3', hord⟩ := h
  have hsub : α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 ⊆ T.carrier := by
    rw [← hT]
    exact inter_subset_left
  have hsub' : α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∪ γ' '' Icc 0 1 ⊆ T'.carrier := by
    rw [← hT']
    exact inter_subset_left
  have hne : α s ≠ α u :=
    CrossOnceAt.ne_of_hasGenericProjection hA.2.2.1
      (fun x hx => hsub (Or.inl (Or.inl hx))) (fun x hx => hsub (Or.inl (Or.inr hx)))
      (fun x hx => hsub (Or.inr hx)) c1 c2 c3
  have hne' : α' s' ≠ α' u' :=
    CrossOnceAt.ne_of_hasGenericProjection hA.2.2.2.1
      (fun x hx => hsub' (Or.inl (Or.inl hx))) (fun x hx => hsub' (Or.inl (Or.inr hx)))
      (fun x hx => hsub' (Or.inr hx)) c1' c2' c3'
  have hsu : s ≠ u := fun e => hne (e ▸ rfl)
  have hsu' : s' ≠ u' := fun e => hne' (e ▸ rfl)
  refine ⟨a, b, hA.symm, α', β', γ', α, β, γ, hα', hβ', hγ', hα, hβ, hγ, eα0.symm, eα1.symm,
    eβ0.symm, eβ1.symm, eγ0.symm, eγ1.symm, hT', hT, iα', iβ', iγ', iα, iβ, iγ, s', hs', u', hu',
    s, hs, u, hu, q₁', q₂', q₃', r₃', q₁, q₂, q₃, r₃, c1', c2', c3', c1, c2, c3, ?_⟩
  constructor
  · intro h1
    by_contra hn
    exact lt_asymm h1 (hord.1 (lt_of_le_of_ne (not_lt.1 hn) hsu))
  · intro h1
    by_contra hn
    exact lt_asymm h1 (hord.2 (lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hsu')))

/-- A triple point move takes place in a rectangle over which each of the two diagrams has
exactly three crossings: no strand crosses itself there, and every two strands cross once. -/
theorem IsTriplePointMove.exists_ncard_crossings {k l : ℕ} {T T' : TangleB k l}
    (h : T.IsTriplePointMove T') :
    ∃ a b : ℝ × ℝ, AgreeOutside a b T T' ∧ (T.crossings ∩ rect a b).ncard = 3 ∧
      (T'.crossings ∩ rect a b).ncard = 3 := by
  obtain ⟨a, b, hA, α, β, γ, α', β', γ', -, -, -, -, -, -, -, -, -, -, -, -, hT, hT', iα, iβ, iγ,
    iα', iβ', iγ', s, -, u, -, s', -, u', -, q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃', c1, c2, c3, c1',
    c2', c3', -⟩ := h
  have three : ∀ {T : TangleB k l} {α β γ : ℝ → ℝ × ℝ × ℝ}, T.HasGenericProjection →
      T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 →
      InjOn (proj ∘ α) (Icc 0 1) → InjOn (proj ∘ β) (Icc 0 1) → InjOn (proj ∘ γ) (Icc 0 1) →
      ∀ {p₁ q₁ p₂ q₂ p₃ q₃ : ℝ × ℝ × ℝ}, CrossOnceAt (α '' Icc 0 1) (β '' Icc 0 1) p₁ q₁ →
        CrossOnceAt (α '' Icc 0 1) (γ '' Icc 0 1) p₂ q₂ →
        CrossOnceAt (β '' Icc 0 1) (γ '' Icc 0 1) p₃ q₃ →
        (T.crossings ∩ rect a b).ncard = 3 := by
    intro T α β γ hG hU iα iβ iγ p₁ q₁ p₂ q₂ p₃ q₃ d₁ d₂ d₃
    have mem : ∀ x ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1,
        x ∈ T.carrier ∧ proj x ∈ rect a b := fun x hx => by
      rw [← hU] at hx
      exact hx
    have hd : ∀ {A B : Set (ℝ × ℝ × ℝ)} {p q}, CrossOnceAt A B p q → p ≠ q := fun d e => by
      have hlt := d.2.2.1.2
      rw [e] at hlt
      exact lt_irrefl _ hlt
    have once : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, InjOn (proj ∘ δ) (Icc 0 1) →
        ∀ x ∈ δ '' Icc 0 1, ∀ y ∈ δ '' Icc 0 1, proj x = proj y → x = y := by
      rintro δ hi _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
      rw [hi ht ht' e]
    -- a point of the plane below two of the three crossings would be a triple point
    have ne : proj p₁ ≠ proj p₂ ∧ proj p₁ ≠ proj p₃ ∧ proj p₂ ≠ proj p₃ := by
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact CrossOnceAt.ne_of_hasGenericProjection hG (fun x hx => (mem x (.inl (.inl hx))).1)
          (fun x hx => (mem x (.inl (.inr hx))).1) (fun x hx => (mem x (.inr hx)).1) d₁ d₂ d₃
          (once iα _ d₁.1 _ d₂.1 e)
      · obtain ⟨e', -⟩ := d₂.2.2.2 p₁ d₁.1 q₃ d₃.2.1 (e.trans d₃.2.2.1.1)
        exact CrossOnceAt.ne_of_hasGenericProjection hG (fun x hx => (mem x (.inl (.inl hx))).1)
          (fun x hx => (mem x (.inl (.inr hx))).1) (fun x hx => (mem x (.inr hx)).1) d₁ d₂ d₃ e'
      · obtain ⟨e', -⟩ := d₁.2.2.2 p₂ d₂.1 p₃ d₃.1 e
        exact CrossOnceAt.ne_of_hasGenericProjection hG (fun x hx => (mem x (.inl (.inl hx))).1)
          (fun x hx => (mem x (.inl (.inr hx))).1) (fun x hx => (mem x (.inr hx)).1) d₁ d₂ d₃
          e'.symm
    have hset : T.crossings ∩ rect a b = {proj p₁, proj p₂, proj p₃} := by
      apply Subset.antisymm
      · rintro c ⟨⟨x, hx, y, hy, hxy, rfl, hyx⟩, hc⟩
        have hy' : proj y ∈ rect a b := by rwa [hyx]
        have hxU : x ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 := hU ▸ ⟨hx, hc⟩
        have hyU : y ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 := hU ▸ ⟨hy, hy'⟩
        rcases hxU with (hx' | hx') | hx' <;> rcases hyU with (hy'' | hy'') | hy''
        · exact absurd (once iα x hx' y hy'' hyx.symm) hxy
        · exact .inl (by rw [(d₁.2.2.2 x hx' y hy'' hyx.symm).1])
        · exact .inr (.inl (by rw [(d₂.2.2.2 x hx' y hy'' hyx.symm).1]))
        · exact .inl (by rw [← hyx, (d₁.2.2.2 y hy'' x hx' hyx).1])
        · exact absurd (once iβ x hx' y hy'' hyx.symm) hxy
        · exact .inr (.inr (by rw [(d₃.2.2.2 x hx' y hy'' hyx.symm).1]; rfl))
        · exact .inr (.inl (by rw [← hyx, (d₂.2.2.2 y hy'' x hx' hyx).1]))
        · exact .inr (.inr (by rw [← hyx, (d₃.2.2.2 y hy'' x hx' hyx).1]; rfl))
        · exact absurd (once iγ x hx' y hy'' hyx.symm) hxy
      · rintro c (rfl | rfl | rfl)
        · exact ⟨⟨p₁, (mem p₁ (.inl (.inl d₁.1))).1, q₁, (mem q₁ (.inl (.inr d₁.2.1))).1, hd d₁,
            rfl, d₁.2.2.1.1.symm⟩, (mem p₁ (.inl (.inl d₁.1))).2⟩
        · exact ⟨⟨p₂, (mem p₂ (.inl (.inl d₂.1))).1, q₂, (mem q₂ (.inr d₂.2.1)).1, hd d₂,
            rfl, d₂.2.2.1.1.symm⟩, (mem p₂ (.inl (.inl d₂.1))).2⟩
        · exact ⟨⟨p₃, (mem p₃ (.inl (.inr d₃.1))).1, q₃, (mem q₃ (.inr d₃.2.1)).1, hd d₃,
            rfl, d₃.2.2.1.1.symm⟩, (mem p₃ (.inl (.inr d₃.1))).2⟩
    exact Set.ncard_eq_three.2 ⟨_, _, _, ne.1, ne.2.1, ne.2.2, hset⟩
  exact ⟨a, b, hA, three hA.2.2.1 hT iα iβ iγ c1 c2 c3,
    three hA.2.2.2.1 hT' iα' iβ' iγ' c1' c2' c3'⟩

/-- Three strands that cross pairwise once in a cyclic height pattern admit no triple point move.
In the tangle below the first strand passes over the second (at the height `1/2`), the second
over the third (at the height `3/4`) and the third over the first (at the height `1/4`), so no
strand passes over both others, or under both others: the third strand cannot be pushed across
the crossing of the other two. -/
theorem not_isTriplePointMove_cyclic :
    (∀ t, (triangleTangle false true).arc 0 t = (1 + 2 * t, t * (1 - t) * (1 - 2 * t), t)) ∧
    (∀ t, (triangleTangle false true).arc 1 t =
      (3 - 2 * t, t * (1 - t) * (5 - 8 * t) / 2, t)) ∧
    (∀ t, (triangleTangle false true).arc 2 t = (3 / 2, 0, t)) ∧
    (triangleTangle false true).HasGenericProjection ∧
    ∀ T' : TangleB 3 0, ¬ (triangleTangle false true).IsTriplePointMove T' := by
  refine ⟨fun t => rfl, fun t => rfl, fun t => ?_, hasGenericProjection_triangleTangle _ _, ?_⟩
  · rw [triangleTangle_isGraphOf false true 2 t, triangleX_two, triangleY_two]
    simp
  intro T' h
  have hG := triangleTangle_isGraphOf false true
  -- a point of one strand of the tangle in front of a point of another: the pattern is cyclic
  have key : ∀ i j : Fin 3, ∀ p ∈ (triangleTangle false true).arc i '' Icc 0 1,
      ∀ q ∈ (triangleTangle false true).arc j '' Icc 0 1, InFront p q → j = i + 1 := by
    rintro i j _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ ⟨hproj, hlt⟩
    rw [hG i t, hG j t'] at hproj hlt
    have e2 : t = t' := congrArg Prod.snd hproj
    subst e2
    have e1 : triangleX false i t = triangleX false j t := congrArg Prod.fst hproj
    have hlt' : triangleY true i t < triangleY true j t := hlt
    fin_cases i <;> fin_cases j
    · exact absurd hlt' (lt_irrefl _)
    · rfl
    · have e := (triangleX_zero_eq_two_iff false).1 e1
      have h' : triangleY true 0 t < triangleY true 2 t := hlt'
      rw [triangleY_zero, triangleY_two, e] at h'
      norm_num at h'
    · have e := (triangleX_zero_eq_one_iff false).1 e1.symm
      have h' : triangleY true 1 t < triangleY true 0 t := hlt'
      rw [triangleY_zero, triangleY_one, e] at h'
      norm_num at h'
    · exact absurd hlt' (lt_irrefl _)
    · rfl
    · rfl
    · have e := (triangleX_one_eq_two_iff false).1 e1.symm
      have h' : triangleY true 2 t < triangleY true 1 t := hlt'
      rw [triangleY_one, triangleY_two, e] at h'
      norm_num at h'
    · exact absurd hlt' (lt_irrefl _)
  obtain ⟨a, b, -, α, β, γ, α', β', γ', hα, hβ, hγ, -, -, -, -, -, -, -, -, -, hT, -, -, -, -, -,
    -, -, s, -, u, -, s', -, u', -, q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃', c1, c2, c3, -⟩ := h
  have hsub : α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 ⊆ (triangleTangle false true).carrier := by
    rw [← hT]
    exact inter_subset_left
  -- every strand of the move lies on one strand of the tangle
  have harc : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, IsStrandIn a b δ →
      δ '' Icc 0 1 ⊆ (triangleTangle false true).carrier →
      ∃ i : Fin 3, δ '' Icc 0 1 ⊆ (triangleTangle false true).arc i '' Icc 0 1 := by
    intro δ hδ hsub
    have h0 : δ 0 ∈ δ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rcases hsub h0 with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact ⟨i, subset_arc_of_isPreconnected (isPreconnected_Icc.image _ hδ.1) hsub ⟨_, h0, hi⟩⟩
    · obtain ⟨k, -⟩ := mem_iUnion.1 hm
      exact k.elim0
  obtain ⟨i, hi⟩ := harc hα fun x hx => hsub (Or.inl (Or.inl hx))
  obtain ⟨j, hj⟩ := harc hβ fun x hx => hsub (Or.inl (Or.inr hx))
  obtain ⟨k, hk⟩ := harc hγ fun x hx => hsub (Or.inr hx)
  have e1 := key i j _ (hi c1.1) _ (hj c1.2.1) c1.2.2.1
  have e2 := key i k _ (hi c2.1) _ (hk c2.2.1) c2.2.2.1
  have e3 := key j k _ (hj c3.1) _ (hk c3.2.1) c3.2.2.1
  rw [e1] at e3
  rw [e3] at e2
  exact (by decide : ∀ i : Fin 3, i + 1 + 1 ≠ i + 1) i e2

/-! ### The tangency move -/

/-- Pushing the vertical strand of the pair across the parabola, in front of it, is a tangency
move. -/
theorem isTangencyMove_bigon :
    (bigonTangle false false).IsTangencyMove (bigonTangle true false) := by
  refine Or.inl ⟨(1 / 2, 1 / 24), (7 / 2, 23 / 24),
    ⟨rfl, rfl, hasGenericProjection_bigonTangle _ _, hasGenericProjection_bigonTangle _ _,
      band_subset_strip, band_nonempty, bigon_carrier_diff _ _ _⟩,
    bigonStrand false false 0, bigonStrand false false 1, bigonStrand true false 0,
    bigonStrand true false 1, bigonStrand_isStrandIn _ _ 0, bigonStrand_isStrandIn _ _ 1,
    bigonStrand_isStrandIn _ _ 0, bigonStrand_isStrandIn _ _ 1, bigonStrand_zero _ _ _ 0,
    bigonStrand_one _ _ _ 0, bigonStrand_zero _ _ _ 1, bigonStrand_one _ _ _ 1,
    bigon_carrier_band _ _, bigon_carrier_band _ _, bigonStrand_disjoint _ _,
    bigonStrand_disjoint _ _, ?_, (2, 1 / 4), (2, 3 / 4), ?_, ?_, ?_⟩
  · rw [crossings_bigonTangle_false]
    exact empty_disjoint _
  · intro e
    have e' : (1 / 4 : ℝ) = 3 / 4 := congrArg Prod.snd e
    norm_num at e'
  · rw [crossings_bigonTangle_true]
    exact inter_eq_left.2 bigon_crossings_subset
  · intro k hk
    rw [crossings_bigonTangle_true] at hk
    obtain ⟨p, hp, q, hq, e, -, hf⟩ := bigon_cross false hk.1
    exact ⟨p, hp, q, hq, e, hf rfl⟩

/-- The two crossings that appear when the vertical strand is pushed across the parabola have
opposite signs, both strands being directed upwards: the lower crossing is positive and the
upper one is negative. -/
theorem isPositiveCrossing_bigonTangle :
    (bigonTangle true false).IsPositiveCrossing (2, 1 / 4) ∧
      ¬ (bigonTangle true false).IsPositiveCrossing (2, 3 / 4) := by
  rw [(bigonTangle_isGraphOf true false).isPositiveCrossing_iff,
    (bigonTangle_isGraphOf true false).isPositiveCrossing_iff]
  constructor
  · refine ⟨0, 1, ⟨by norm_num, by norm_num⟩, bigonX_zero_cross (Or.inl rfl),
      ((bigonX_eq_iff true).2 ⟨rfl, Or.inl rfl⟩).symm.trans (bigonX_zero_cross (Or.inl rfl)),
      ?_, ?_⟩
    · rw [(bigonY_zero_cross false).1, bigonY_one]
      norm_num
    · rw [deriv_bigonX_one, deriv_bigonX_zero true (by norm_num) (by norm_num)]
      norm_num
  · rintro ⟨i, j, -, -, -, hy, hd⟩
    have hy0 : bigonY false 0 (3 / 4) < 0 := by
      rw [(bigonY_zero_cross false).2]
      norm_num
    have h1 : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        exact lt_irrefl _ hy
      · rw [h1 j hj, deriv_bigonX_one, deriv_bigonX_zero true (by norm_num) (by norm_num)] at hd
        norm_num at hd
    · rw [h1 i hi, bigonY_one] at hy
      by_cases hj : j = 0
      · subst hj
        exact lt_asymm hy hy0
      · rw [h1 j hj, bigonY_one] at hy
        exact lt_irrefl _ hy

/-- A tangency move adds or removes exactly two crossings. -/
theorem IsTangencyMove.crossings_eq {m n : ℕ} {T T' : TangleB m n} (h : T.IsTangencyMove T') :
    (∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∉ T.crossings ∧ c₂ ∉ T.crossings ∧
        T'.crossings = T.crossings ∪ {c₁, c₂}) ∨
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∉ T'.crossings ∧ c₂ ∉ T'.crossings ∧
        T.crossings = T'.crossings ∪ {c₁, c₂} := by
  have key : ∀ {T T' : TangleB m n}, AddsBigon T T' → ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∉ T.crossings ∧
      c₂ ∉ T.crossings ∧ T'.crossings = T.crossings ∪ {c₁, c₂} := by
    rintro T T' ⟨a, b, hA, α, β, α', β', -, -, -, -, -, -, -, -, -, -, -, -, hdis, c₁, c₂, hne,
      hcr, -⟩
    have hmem : ∀ k, k ∈ ({c₁, c₂} : Set (ℝ × ℝ)) → k ∈ rect a b ∧ k ∉ T.crossings := by
      intro k hk
      have hk' : k ∈ T'.crossings ∩ rect a b := hcr ▸ hk
      exact ⟨hk'.2, fun hkT => disjoint_left.1 hdis hkT hk'.2⟩
    refine ⟨c₁, c₂, hne, (hmem c₁ (Or.inl rfl)).2, (hmem c₂ (Or.inr rfl)).2, ?_⟩
    ext k
    by_cases hk : k ∈ rect a b
    · constructor
      · intro hkT'
        exact Or.inr (hcr ▸ (⟨hkT', hk⟩ : k ∈ T'.crossings ∩ rect a b))
      · rintro (hkT | hkc)
        · exact absurd hk (disjoint_left.1 hdis hkT)
        · exact (hcr ▸ hkc : k ∈ T'.crossings ∩ rect a b).1
    · constructor
      · intro hkT'
        have h1 : k ∈ T.crossings \ rect a b := by
          rw [hA.crossings_diff_rect]
          exact ⟨hkT', hk⟩
        exact Or.inl h1.1
      · rintro (hkT | hkc)
        · have h1 : k ∈ T'.crossings \ rect a b := by
            rw [← hA.crossings_diff_rect]
            exact ⟨hkT, hk⟩
          exact h1.1
        · exact absurd (hmem k hkc).1 hk
  exact h.imp key key

/-- No diagram is related to itself by a tangency move. -/
theorem not_isTangencyMove_self {m n : ℕ} (T : TangleB m n) : ¬ T.IsTangencyMove T := by
  intro h
  rcases h.crossings_eq with ⟨c₁, c₂, -, h1, -, e⟩ | ⟨c₁, c₂, -, h1, -, e⟩ <;>
    exact h1 (e ▸ Or.inr (Or.inl rfl))

/-- The tangency move is a symmetric relation. -/
theorem isTangencyMove_comm {m n : ℕ} {T T' : TangleB m n} :
    T.IsTangencyMove T' ↔ T'.IsTangencyMove T :=
  Or.comm

/-- Pulling the vertical strand of the pair back from the parabola is a tangency move as well. -/
theorem isTangencyMove_bigon_remove :
    (bigonTangle true false).IsTangencyMove (bigonTangle false false) :=
  isTangencyMove_comm.1 isTangencyMove_bigon

/-- Pushing the vertical strand of the pair across the parabola so that it passes behind it at
one crossing and in front of it at the other produces a clasp: this is not a tangency move. -/
theorem not_isTangencyMove_clasp :
    ¬ (bigonTangle false true).IsTangencyMove (bigonTangle true true) := by
  rintro (h | h)
  · obtain ⟨a, b, -, α, β, α', β', -, -, hα', -, -, -, -, -, -, hT', -, -, -, c₁, c₂, hne, hcr,
      hfront⟩ := h
    have hk : ∀ k ∈ ({(2, 1 / 4), (2, 3 / 4)} : Set (ℝ × ℝ)),
        k ∈ (bigonTangle true true).crossings ∩ rect a b := by
      have h1' : c₁ ∈ (bigonTangle true true).crossings ∩ rect a b := by
        rw [hcr]
        exact Or.inl rfl
      have h2' : c₂ ∈ (bigonTangle true true).crossings ∩ rect a b := by
        rw [hcr]
        exact Or.inr rfl
      have h1 : c₁ ∈ ({(2, 1 / 4), (2, 3 / 4)} : Set (ℝ × ℝ)) := by
        rw [← crossings_bigonTangle_true true]
        exact h1'.1
      have h2 : c₂ ∈ ({(2, 1 / 4), (2, 3 / 4)} : Set (ℝ × ℝ)) := by
        rw [← crossings_bigonTangle_true true]
        exact h2'.1
      intro k hk
      rw [hcr]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases hk with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | exact Or.inl rfl
        | exact Or.inr rfl
    have hsub : α' '' Icc 0 1 ∪ β' '' Icc 0 1 ⊆ (bigonTangle true true).carrier := by
      rw [← hT']
      exact inter_subset_left
    obtain ⟨p₁, hp₁, q₁, hq₁, e₁, f₁⟩ := hfront _ (hk _ (Or.inl rfl))
    obtain ⟨p₂, hp₂, q₂, hq₂, e₂, f₂⟩ := hfront _ (hk _ (Or.inr rfl))
    have m₁ := (bigon_clasp_front (hsub (Or.inl hp₁)) (hsub (Or.inr hq₁)) f₁).1 e₁
    have m₂ := (bigon_clasp_front (hsub (Or.inl hp₂)) (hsub (Or.inr hq₂)) f₂).2 e₂
    have hin : α' '' Icc 0 1 ⊆ (bigonTangle true true).arc 1 '' Icc 0 1 :=
      subset_arc_of_isPreconnected (isPreconnected_Icc.image _ hα'.1)
        (fun x hx => hsub (Or.inl hx)) ⟨p₁, hp₁, m₁⟩
    obtain ⟨t, ht, e⟩ := hin hp₂
    obtain ⟨t', ht', e'⟩ := m₂
    have h01 := ((bigonTangle true true).arc_injective 0 1 t' ht' t ht (e'.trans e.symm)).1
    exact absurd h01 (by decide)
  · obtain ⟨a, b, -, α, β, α', β', -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, -, hcr, -⟩ := h
    have h1 : c₁ ∈ (bigonTangle false true).crossings ∩ rect a b := hcr ▸ Or.inl rfl
    rw [crossings_bigonTangle_false] at h1
    exact h1.1

/-! ### The moves are relations between images -/

section Congr

variable {m n : ℕ} {T₁ T₁' T₂ T₂' : TangleB m n}

/-- The tangency move is a relation between the images of two tangles in their boxes: it does
not depend on parametrisations, directions or the numbering of the components. -/
theorem isTangencyMove_congr (hw : T₁.width = T₂.width) (hh : T₁.height = T₂.height)
    (hc : T₁.carrier = T₂.carrier) (hw' : T₁'.width = T₂'.width) (hh' : T₁'.height = T₂'.height)
    (hc' : T₁'.carrier = T₂'.carrier) : T₁.IsTangencyMove T₁' ↔ T₂.IsTangencyMove T₂' := by
  have hg := hasGenericProjection_iff_of_carrier_eq hw hh hc
  have hg' := hasGenericProjection_iff_of_carrier_eq hw' hh' hc'
  simp only [IsTangencyMove, AddsBigon, AgreeOutside, crossings, hw, hh, hc, hw', hh', hc', hg,
    hg']

/-- The triple point move is a relation between the images of two tangles in their boxes. -/
theorem isTriplePointMove_congr (hw : T₁.width = T₂.width) (hh : T₁.height = T₂.height)
    (hc : T₁.carrier = T₂.carrier) (hw' : T₁'.width = T₂'.width) (hh' : T₁'.height = T₂'.height)
    (hc' : T₁'.carrier = T₂'.carrier) :
    T₁.IsTriplePointMove T₁' ↔ T₂.IsTriplePointMove T₂' := by
  have hg := hasGenericProjection_iff_of_carrier_eq hw hh hc
  have hg' := hasGenericProjection_iff_of_carrier_eq hw' hh' hc'
  simp only [IsTriplePointMove, AgreeOutside, hw, hh, hc, hw', hh', hc', hg, hg']

/-- The curl move is a relation between the images of two tangles in their boxes: the sign of
the crossing of a curl does not depend on the direction of the strand. -/
theorem isCurlMove_congr (hw : T₁.width = T₂.width) (hh : T₁.height = T₂.height)
    (hc : T₁.carrier = T₂.carrier) (hw' : T₁'.width = T₂'.width) (hh' : T₁'.height = T₂'.height)
    (hc' : T₁'.carrier = T₂'.carrier) (positive : Bool) :
    T₁.IsCurlMove positive T₁' ↔ T₂.IsCurlMove positive T₂' := by
  have key : ∀ {S S' R R' : TangleB m n}, S.width = R.width → S.height = R.height →
      S.carrier = R.carrier → S'.width = R'.width → S'.height = R'.height →
      S'.carrier = R'.carrier → AddsCurl positive S S' → AddsCurl positive R R' := by
    rintro S S' R R' kw kh kc kw' kh' kc'
      ⟨a, b, hagree, α, α', hα, hα', e0, e1, hS, hS', hdisj, x, hx, hpos⟩
    have hg := hasGenericProjection_iff_of_carrier_eq kw kh kc
    have hg' := hasGenericProjection_iff_of_carrier_eq kw' kh' kc'
    refine ⟨a, b, ?_, α, α', hα, hα', e0, e1, kc ▸ hS, kc' ▸ hS', ?_, x, ?_, ?_⟩
    · simpa only [AgreeOutside, kw, kh, kc, kw', kh', kc', hg, hg'] using hagree
    · rwa [← crossings_congr kc]
    · rwa [← crossings_congr kc']
    · have hxr : x ∈ rect a b := by
        have h1 : x ∈ S'.crossings ∩ rect a b := by
          rw [hx]
          exact mem_singleton x
        exact h1.2
      rw [← isPositiveCrossing_iff_of_carrier_eq kw' kh' kc'
        (isPreconnected_Icc.image α' hα'.1) (hS' ▸ inter_subset_left)
        (fun p hp hpx => hS' ▸ ⟨hp, by rw [mem_preimage, hpx]; exact hxr⟩)]
      exact hpos
  constructor
  · rintro (h | h)
    · exact Or.inl (key hw hh hc hw' hh' hc' h)
    · exact Or.inr (key hw' hh' hc' hw hh hc h)
  · rintro (h | h)
    · exact Or.inl (key hw.symm hh.symm hc.symm hw'.symm hh'.symm hc'.symm h)
    · exact Or.inr (key hw'.symm hh'.symm hc'.symm hw.symm hh.symm hc.symm h)

/-- The values of the arcs outside `[0, 1]` play no role in the moves: a tangle may be replaced
by one with the same box and closed curves whose arcs agree with its arcs on `[0, 1]`. -/
theorem moves_iff_of_eqOn {T₁ T₂ T' : TangleB m n} (hw : T₁.width = T₂.width)
    (hh : T₁.height = T₂.height) (harc : ∀ i, EqOn (T₁.arc i) (T₂.arc i) (Icc 0 1))
    (hcirc : ∀ k, T₁.circle k = T₂.circle k) (positive : Bool) :
    (T₁.IsCurlMove positive T' ↔ T₂.IsCurlMove positive T') ∧
      (T₁.IsTangencyMove T' ↔ T₂.IsTangencyMove T') ∧
      (T₁.IsTriplePointMove T' ↔ T₂.IsTriplePointMove T') := by
  have hc : T₁.carrier = T₂.carrier := by
    rw [carrier_eq_image_jets, carrier_eq_image_jets, jets_eq_of_eqOn harc hcirc]
  exact ⟨isCurlMove_congr hw hh hc rfl rfl rfl positive, isTangencyMove_congr hw hh hc rfl rfl rfl,
    isTriplePointMove_congr hw hh hc rfl rfl rfl⟩

/-- The triple point move does not see the directions of the strands: the three strands of the
triangle may be directed in any way, for instance the third against the other two. -/
theorem isTriplePointMove_triangle_reverse (p : Bool) (s : Fin 3 → Bool) (r : Fin 0 → Bool) :
    ((triangleTangle p false).reverse s r).IsTriplePointMove
      ((triangleTangle (!p) false).reverse s r) :=
  (isTriplePointMove_congr (reverse_width _ s r) (reverse_height _ s r) (carrier_reverse _ s r)
    (reverse_width _ s r) (reverse_height _ s r) (carrier_reverse _ s r)).2
    (isTriplePointMove_triangle p)

end Congr

/-! ### The moves do not change the isotopy class of the tangle -/

section Isotopy

variable {m n : ℕ} {T T' : TangleB m n}

/-- Two tangles related by a curl move lie in the same box and are isotopic as unoriented
tangles: the first is isotopic with fixed end points to a tangle with the image of the second. -/
theorem IsCurlMove.fixedEndIsotopic_carrier {pos : Bool} (h : T.IsCurlMove pos T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ T'' : TangleB m n, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  cases pos
  · exact exists_fixedEndIsotopic_of_step (Or.inr (Or.inl h))
  · exact exists_fixedEndIsotopic_of_step (Or.inr (Or.inr (Or.inl h)))

/-- Two tangles related by a tangency move lie in the same box and are isotopic as unoriented
tangles. -/
theorem IsTangencyMove.fixedEndIsotopic_carrier (h : T.IsTangencyMove T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ T'' : TangleB m n, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' :=
  exists_fixedEndIsotopic_of_step (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Two tangles related by a triple point move lie in the same box and are isotopic as
unoriented tangles. -/
theorem IsTriplePointMove.fixedEndIsotopic_carrier (h : T.IsTriplePointMove T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ T'' : TangleB m n, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' :=
  exists_fixedEndIsotopic_of_step (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Isotopy

/-! ### The three moves suffice -/

/-- **The three moves suffice.**  Two `(m, n)`-tangles in generic position, in one box, that are
isotopic with fixed end points have plane diagrams connected by a chain of plane diagrams of
`(m, n)`-tangles in which consecutive diagrams differ by an isotopy of plane diagrams, a curl
move of either twist, a tangency move or a triple point move: no further move is needed, and none
of the three moves is too narrow to pass a cusp, a tangency or a triple point of a generic
isotopy (Khovanov, Proposition 10, the direction from isotopy to moves). -/
theorem eqvGen_moves_of_fixedEndIsotopic {m n c : ℕ} {T T' : TangleB (n + m) c}
    (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n)
    (hg : T.HasGenericProjection) (hg' : T'.HasGenericProjection)
    (hiso : T.FixedEndIsotopic T') :
    Relation.EqvGen
      (fun D D' : TangleB (n + m) c =>
        (D.IsEvenTangle m n ∧ D.HasGenericProjection) ∧
        (D'.IsEvenTangle m n ∧ D'.HasGenericProjection) ∧
        (D.DiagramIsotopic D' ∨ D.IsCurlMove false D' ∨ D.IsCurlMove true D' ∨
          D.IsTangencyMove D' ∨ D.IsTriplePointMove D'))
      T T' :=
  eqvGen_of_fixedEndIsotopic hT hT' hg hg' hiso

end TangleB
