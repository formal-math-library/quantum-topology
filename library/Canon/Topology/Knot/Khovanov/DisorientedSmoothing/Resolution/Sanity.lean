import Canon.Topology.Knot.Khovanov.DisorientedSmoothing.Resolution
import Canon.Topology.Knot.Khovanov.DisorientedSmoothing.Sanity
import Canon.Models.CableModels
import Canon.Topology.Knot.Khovanov.Lee

namespace DisorientedResolutionSanity

open Set Khovanov Khovanov.PlaneDiagram Khovanov.PlaneDiagram.CableModelsLift

/-- At a positive crossing the two terms of the resolution sit in heights `0` and `1`
(pdf p. 18). -/
theorem height_pos :
    ({disorientedHeight 1 false, disorientedHeight 1 true} : Finset ℤ) = {0, 1} := by
  decide

/-- At a negative crossing the two terms of the resolution sit in heights `-1` and `0`
(pdf p. 18). -/
theorem height_neg :
    ({disorientedHeight (-1) true, disorientedHeight (-1) false} : Finset ℤ) = {-1, 0} := by
  decide

/-- The disoriented term is the one in height `1` exactly at a positive crossing. -/
theorem height_true_eq_one_iff (ε : SignType) : disorientedHeight ε true = 1 ↔ ε = 1 := by
  cases ε <;> decide

/-- The differential goes from height `h` to `h + 1`: from the oriented to the disoriented term at
a positive crossing, from the disoriented to the oriented term at a negative one. -/
theorem height_step :
    disorientedHeight 1 true = disorientedHeight 1 false + 1 ∧
      disorientedHeight (-1) false = disorientedHeight (-1) true + 1 := by
  decide

/-- The shifts of display (2.2): `q`, `q^2` at a positive crossing, `q^{-2}`, `q^{-1}` at a
negative one. -/
theorem qShift_values :
    disorientedQShift 1 false = 1 ∧ disorientedQShift 1 true = 2 ∧
      disorientedQShift (-1) true = -2 ∧ disorientedQShift (-1) false = -1 := by
  decide

/-- At a crossing of sign `ε`, the shift less the height is `ε` on both terms: the saddle of
(2.2) changes the height by one and the shift by one in the same direction. -/
theorem qShift_sub_height (ε : SignType) (b : Bool) :
    disorientedQShift ε b - disorientedHeight ε b = ε := by
  cases ε <;> cases b <;> decide

/-- The sign for reordering the terms of two crossings is `-1` exactly when both Booleans are
`true` (pdf p. 18). -/
theorem reorderingSign_eq_neg_one_iff (b₁ b₂ : Bool) :
    crossingReorderingSign b₁ b₂ = -1 ↔ b₁ = true ∧ b₂ = true := by
  cases b₁ <;> cases b₂ <;> decide

/-- Appendix B.2 (pdf p. 86): the permutation `A^i ⊗ B^j ↦ (−1)^{ij} B^j ⊗ A^i` on the heights of
the terms of two crossings of any signs gives the reordering sign. -/
theorem reorderingSign_eq_pow_heights (ε₁ ε₂ : SignType) (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = 1 ∨ ε₂ = -1) (b₁ b₂ : Bool) :
    crossingReorderingSign b₁ b₂ =
      (-1) ^ (disorientedHeight ε₁ b₁ * disorientedHeight ε₂ b₂).natAbs := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> cases b₁ <;> cases b₂ <;> decide

/-- The reordering map switched twice is the identity on every object. -/
theorem reorderingSign_mul_self (b₁ b₂ : Bool) :
    crossingReorderingSign b₁ b₂ * crossingReorderingSign b₂ b₁ = 1 := by
  cases b₁ <;> cases b₂ <;> decide

/-- At every crossing of the torus diagram with height sign `c`, the `IsSmoothingAt` resolution
with bit `true` exactly at positive crossings carries a disoriented smoothing, with the
fringe bits `decide (e * ε = 1)`, `ε = -sign c` the sign of every crossing. -/
theorem torus_exists_isDisorientedSmoothingAt {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ}
    {K C : Set (ℝ × ℝ)}
    (hS : (torus c hc).IsSmoothingAt x (decide (-SignType.sign c = 1)) K C) :
    ∃ m, (torus c hc).IsDisorientedSmoothingAt x K C m
      (fun e => decide (e * -SignType.sign c = 1)) := by
  obtain ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩ := hS
  have hs := torus_crossingSign hc hX
  have hε : -SignType.sign c = 1 ∨ -SignType.sign c = -1 := by
    rcases hc.lt_or_gt with h | h
    · left; rw [sign_neg h]; rfl
    · right; rw [sign_pos h]
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨fun e => γ e t, hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ,
    fun e he => ⟨(hγ e he).1, ?_, (hγ e he).2.2, ⟨t, ht, rfl⟩, by rw [hs]⟩, hdisj, hC⟩
  have hu := (hγ e he).2.1
  have hdir : (if decide (-SignType.sign c = 1) = true then (1 : SignType) else -1) *
      -SignType.sign c * e = e := by
    rcases hε with h | h <;> rw [h] <;> cases e <;> decide
  rw [hs, hdir] at hu
  exact hu

/-- On the torus diagram with height sign `c`, every disoriented smoothing has the fringe bits
`decide (e * ε = 1)` with `ε = -sign c`. -/
theorem torus_fringe {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m : SignType → ℝ × ℝ} {f : SignType → Bool}
    (h : (torus c hc).IsDisorientedSmoothingAt x K C m f) :
    ∀ e ∈ ({1, -1} : Set SignType), f e = decide (e * -SignType.sign c = 1) := by
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -⟩ := h
  intro e he
  rw [(hγ e he).2.2.2.2, torus_crossingSign hc hX]

/-- The right-handed trefoil, at a positive crossing: the mark on the outgoing arc has the bit
`true` and the mark on the incoming arc the bit `false` (⸤to the right⸥). -/
theorem posTrefoil_fringe {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : posTrefoil.IsDisorientedSmoothingAt x K C m f) :
    f 1 = true ∧ f (-1) = false := by
  have hf := torus_fringe (c := -1) (by norm_num) h
  have hs : -SignType.sign (-1 : ℝ) = 1 := by rw [sign_neg (by norm_num)]; rfl
  rw [hs] at hf
  exact ⟨by rw [hf 1 (by simp)]; decide, by rw [hf (-1) (by simp)]; decide⟩

/-- The left-handed trefoil, at a negative crossing: the bits are the other way round. -/
theorem negTrefoil_fringe {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : negTrefoil.IsDisorientedSmoothingAt x K C m f) :
    f 1 = false ∧ f (-1) = true := by
  have hf := torus_fringe (c := 1) one_ne_zero h
  have hs : -SignType.sign (1 : ℝ) = -1 := by rw [sign_pos one_pos]
  rw [hs] at hf
  exact ⟨by rw [hf 1 (by simp)]; decide, by rw [hf (-1) (by simp)]; decide⟩

/-- A complete disoriented smoothing of the right-handed trefoil exists for every set `S` of its
crossings; its fringe bits are `decide (e = 1)` at every crossing of `S`. -/
theorem posTrefoil_exists_isDisorientedResolution (S : Finset (ℝ × ℝ))
    (hS : ↑S ⊆ posTrefoil.crossings) :
    ∃ C m, posTrefoil.IsDisorientedResolution S C m (fun _ e => decide (e = 1)) := by
  rw [show posTrefoil = torus (-1) (by norm_num) from rfl] at hS ⊢
  obtain ⟨-, K, hK, hoff, hsm⟩ := torus_isResolution (c := -1) (by norm_num) S hS
  have hs : -SignType.sign (-1 : ℝ) = 1 := by rw [sign_neg (by norm_num)]; rfl
  have hdis : ∀ x ∈ (torus (-1) (by norm_num)).crossings, x ∈ S → ∃ m,
      (torus (-1) (by norm_num)).IsDisorientedSmoothingAt x (K x) (resol (-1) (by norm_num) S) m
        (fun e => decide (e = 1)) := by
    intro x hx hxS
    have h1 := hsm x hx
    simp only [hxS, decide_true] at h1
    have h2 : (torus (-1) (by norm_num)).IsSmoothingAt x
        (decide (-SignType.sign (-1 : ℝ) = 1)) (K x) (resol (-1) (by norm_num) S) := by
      rw [hs]; exact h1
    obtain ⟨m, hm⟩ := torus_exists_isDisorientedSmoothingAt (c := -1) (by norm_num) h2
    refine ⟨m, ?_⟩
    simp only [hs, mul_one] at hm
    exact hm
  choose! m hm using hdis
  refine ⟨resol (-1) (by norm_num) S, m, hS, K, hK, hoff, hm, fun x hx hxS => ?_⟩
  have e2 := hsm x hx
  simp only [hxS, decide_false] at e2
  have hn : ¬ (torus (-1) (by norm_num)).HasSign x (-1) := by
    intro h
    have h' := ((torus_hasSign_iff (c := -1) (by norm_num)).1 h).2
    rw [sign_neg (by norm_num : (-1 : ℝ) < 0)] at h'
    exact absurd h' (by decide)
  simp only [hn, decide_false]
  exact e2

/-- At the right-handed trefoil, in every complete disoriented smoothing, the mark on the outgoing
arc at each disoriented crossing has the bit `true`. -/
theorem posTrefoil_isDisorientedResolution_fringe {S : Finset (ℝ × ℝ)} {C : Set (ℝ × ℝ)}
    {m : ℝ × ℝ → SignType → ℝ × ℝ} {f : ℝ × ℝ → SignType → Bool}
    (h : posTrefoil.IsDisorientedResolution S C m f) : ∀ x ∈ S, f x 1 = true ∧ f x (-1) = false :=
  by
  obtain ⟨hS, K, -, -, hdis, -⟩ := h
  exact fun x hx => posTrefoil_fringe (hdis x (hS hx) hx)

open Classical in
/-- The pictures of the complete objects are resolutions of the diagram, and so collections of closed
curves: with the crossings of `S` resolved in the disoriented way, it is the resolution that
`1`-resolves the positive crossings in `S` and the negative ones outside `S`. -/
theorem exists_isDisorientedResolution_iff (D : PlaneDiagram) {S : Finset (ℝ × ℝ)}
    (hS : ↑S ⊆ D.crossings) (C : Set (ℝ × ℝ)) :
    (∃ m f, D.IsDisorientedResolution S C m f) ↔
      D.IsResolution (D.crossingFinset.filter fun x => x ∈ S ↔ D.HasSign x 1) C := by
  have hmem : ∀ x ∈ D.crossings, (x ∈ D.crossingFinset.filter fun x => x ∈ S ↔ D.HasSign x 1) ↔
      (x ∈ S ↔ D.HasSign x 1) := fun x hx => by
    have hx' : x ∈ D.crossingFinset := (Set.Finite.mem_toFinset D.finite).2 hx
    rw [Finset.mem_filter, and_iff_right hx']
  have hneg : ∀ x ∈ D.crossings, (D.HasSign x (-1) ↔ ¬ D.HasSign x 1) := by
    rintro x ⟨i, j, p, q, hp, hq, hne⟩
    obtain ⟨i, p, j, q, hX⟩ : ∃ i p j q, D.IsCrossing x i p j q := by
      rcases lt_trichotomy (D.toFun j q).2 (D.toFun i p).2 with h | h | h
      · exact ⟨i, p, j, q, hp, hq, h⟩
      · exact absurd (Prod.ext (hp.trans hq.symm) h.symm) hne
      · exact ⟨j, q, i, p, hq, hp, h⟩
    rw [hasSign_iff_crossingSign hX, hasSign_iff_crossingSign hX]
    rcases crossingSign_eq_one_or_neg_one hX with h | h <;> rw [h] <;> decide
  constructor
  · rintro ⟨m, f, -, K, hK, hoff, hdis, hor⟩
    refine ⟨fun x hx => (Set.Finite.mem_toFinset D.finite).1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1, K, hK, hoff, fun x hx => ?_⟩
    by_cases hxS : x ∈ S
    · exact DisorientedSmoothingSanity.isSmoothingAt_of_isDisorientedSmoothingAt (hdis x hx hxS)
        (by rw [decide_eq_true_iff, hmem x hx, iff_true_left hxS])
    · convert hor x hx hxS using 2
      rw [hmem x hx, iff_false_left hxS, hneg x hx]
  · rintro ⟨-, K, hK, hoff, hsm⟩
    have hdis : ∀ x ∈ D.crossings, x ∈ S → ∃ m f, D.IsDisorientedSmoothingAt x (K x) C m f :=
      fun x hx hxS => DisorientedSmoothingSanity.exists_of_isSmoothingAt (hsm x hx)
        (by rw [decide_eq_true_iff, hmem x hx, iff_true_left hxS])
    choose! m f hmf using hdis
    refine ⟨m, f, hS, K, hK, hoff, hmf, fun x hx hxS => ?_⟩
    convert hsm x hx using 2
    rw [hmem x hx, iff_false_left hxS, hneg x hx]

open Classical in
/-- With no crossing resolved in the disoriented way, the complete object is the resolution that
`1`-resolves exactly the negative crossings, the oriented (Seifert) resolution; the marks are not
read. -/
theorem isDisorientedResolution_empty_iff (D : PlaneDiagram) (C : Set (ℝ × ℝ))
    (m : ℝ × ℝ → SignType → ℝ × ℝ) (f : ℝ × ℝ → SignType → Bool) :
    D.IsDisorientedResolution ∅ C m f ↔
      D.IsResolution (D.crossingFinset.filter (D.HasSign · (-1))) C := by
  constructor
  · rintro ⟨-, K, hK, hoff, -, hor⟩
    refine ⟨fun x hx => ?_, K, hK, hoff, fun x hx => ?_⟩
    · have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      exact (Set.Finite.mem_toFinset D.finite).1 hx'
    · have hx' : x ∈ D.crossingFinset := (Set.Finite.mem_toFinset D.finite).2 hx
      convert hor x hx (Finset.notMem_empty x) using 2
      simp only [Finset.mem_filter, hx', true_and]
  · rintro ⟨-, K, hK, hoff, hsm⟩
    refine ⟨by simp, K, hK, hoff, fun x _ h => absurd h (Finset.notMem_empty x),
      fun x hx _ => ?_⟩
    have hx' : x ∈ D.crossingFinset := (Set.Finite.mem_toFinset D.finite).2 hx
    convert hsm x hx using 2
    simp only [Finset.mem_filter, hx', true_and]

/-- With no crossing resolved in the disoriented way, the complete object is Lee's oriented
resolution, the resolution of `D` at the vertex `0` at positive and `1` at negative crossings,
whose circles are the Seifert circles. -/
theorem isDisorientedResolution_empty_iff_isOrientedResolution (D : PlaneDiagram)
    (C : Set (ℝ × ℝ)) (m : ℝ × ℝ → SignType → ℝ × ℝ) (f : ℝ × ℝ → SignType → Bool) :
    D.IsDisorientedResolution ∅ C m f ↔ D.IsResolution (D.oneResolved D.orientedVertex) C := by
  classical
  rw [isDisorientedResolution_empty_iff]
  have hL : D.crossingFinset.filter (D.HasSign · (-1)) = D.oneResolved D.orientedVertex := by
    ext x
    simp only [Finset.mem_filter, PlaneDiagram.oneResolved, PlaneDiagram.orientedVertex,
      PlaneDiagram.crossingUnit, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    by_cases h : D.HasSign x (-1)
    · simp [h]
    · simp [h]
  rw [hL]

/-- At the left-handed trefoil, the complete object with no crossing resolved in the disoriented
way is the resolution that `1`-resolves all three crossings. -/
theorem negTrefoil_isDisorientedResolution_empty_iff (C : Set (ℝ × ℝ))
    (m : ℝ × ℝ → SignType → ℝ × ℝ) (f : ℝ × ℝ → SignType → Bool) :
    negTrefoil.IsDisorientedResolution ∅ C m f ↔
      negTrefoil.IsResolution negTrefoil.crossingFinset C := by
  classical
  rw [isDisorientedResolution_empty_iff]
  have hfilt : negTrefoil.crossingFinset.filter (negTrefoil.HasSign · (-1)) =
      negTrefoil.crossingFinset := by
    refine Finset.filter_true_of_mem fun x hx => negTrefoil_hasSign ?_
    exact (Set.Finite.mem_toFinset negTrefoil.finite).1 hx
  rw [hfilt]

/-- A non-example: no complete object of the right-handed trefoil resolves the origin, which is no
crossing. -/
theorem posTrefoil_not_isDisorientedResolution_origin (C : Set (ℝ × ℝ))
    (m : ℝ × ℝ → SignType → ℝ × ℝ) (f : ℝ × ℝ → SignType → Bool) :
    ¬ posTrefoil.IsDisorientedResolution {(0, 0)} C m f := by
  rintro ⟨hS, -⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ posTrefoil.crossings := hS (by simp)
  have h0' : ((0 : ℝ), (0 : ℝ)) ∈ pts := by
    rw [← torus_crossings (c := -1) (by norm_num)]; exact h0
  simp only [pts, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h0'
  rcases h0' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h

end DisorientedResolutionSanity
