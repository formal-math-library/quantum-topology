/-
Tests of the flips between triangulations of a point configuration.
-/
import Canon.Lemmas.Links3.Geometry.FlipSupport
import Canon.Lemmas.Links3.Geometry.ThreePoints
import Canon.Published3.Geometry.RegularFlip

/-!
# Tests of the flips between triangulations of a point configuration

* An almost-triangulation has exactly two refinements, for the two parts of its circuit, and both
  are triangulations; those of a regular one are regular.
* A regular flip is a flip on a circuit, and the flips on circuits are those that are supported on
  an almost-triangulation.
* A regular subdivision is a subdivision, and a regular triangulation is a triangulation.
* Three points on a line have three subdivisions, two triangulations and one flip.
* Four points on a line have corank two, and two different circuits give no almost-triangulation.
-/

namespace Published3.RegularFlipSanity

open Set RegularFlip

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite set has corank zero if and only if it is affinely independent. -/
theorem corank_eq_zero_iff {C : Set E} (hC : C.Finite) :
    corank C = 0 ↔ AffineIndependent ℝ ((↑) : C → E) :=
  RegularFlip.corank_eq_zero_iff hC

/-- The lower facets of a finite configuration are the cells of a subdivision. -/
theorem isSubdivision_isLowerFacet {A : Set E} (hA : A.Finite) (h : E → ℝ) :
    IsSubdivision A {F | Geometry.IsLowerFacet A h F} :=
  RegularFlip.isSubdivision_isLowerFacet hA h

/-- The regular triangulations are the sets of all simplices of a regular subdivision without other
cells. -/
theorem isRegularTriangulation_iff {A : Set E} {T : Set (Set E)} :
    Geometry.IsRegularTriangulation A T ↔ A.Finite ∧ ∃ h : E → ℝ,
      IsTriangulation A {F | Geometry.IsLowerFacet A h F} ∧ T = simplices A h := by
  refine and_congr_right fun hA => exists_congr fun h => ?_
  have key (H : ∀ F, Geometry.IsLowerFacet A h F → AffineIndependent ℝ ((↑) : F → E)) :
      simplices A h = {F | Geometry.IsLowerFacet A h F} :=
    Subset.antisymm (fun F hF => hF.1) fun F hF => ⟨hF, H F hF⟩
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨isSubdivision_isLowerFacet hA h, h1⟩, (key h1).symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1.2, key h1.2⟩

/-- The two refinements of an almost-triangulation of a finite set. The coefficients `l` are those
of an affine dependence of one of its cells. -/
theorem isFlipOn_refineAlong {A : Finset E} {S : Set (Set E)}
    (H : IsAlmostTriangulation (A : Set E) S) {C : Set E} (hC : C ∈ S) {l : E → ℝ}
    (h0 : ∀ x ∉ C, l x = 0) (h1 : ∑ x ∈ A, l x = 0) (h2 : ∑ x ∈ A, l x • x = 0) (hl : l ≠ 0) :
    IsFlipOn (A : Set E) S (refineAlong S {x | 0 < l x}) (refineAlong S {x | l x < 0}) :=
  H.isFlipOn hC ⟨h0, h1, h2⟩ hl

/-- A regular almost-triangulation supports a flip. -/
theorem exists_isRegularFlip {A : Set E} (hA : A.Finite) {h : E → ℝ}
    (H : IsAlmostTriangulation A {F | Geometry.IsLowerFacet A h F}) :
    ∃ T T', IsRegularFlip A T T' := by
  lift A to Finset E using hA
  obtain ⟨C, hC, l, hl, hl0⟩ := H.exists_isDependence
  exact ⟨_, _, A.finite_toSet, h, H.isFlipOn hC hl hl0⟩

/-- A regular flip connects regular triangulations. -/
theorem isRegularTriangulation_of_isRegularFlip {A : Set E} {T T' : Set (Set E)}
    (H : IsRegularFlip A T T') :
    Geometry.IsRegularTriangulation A T ∧ Geometry.IsRegularTriangulation A T' :=
  H.isRegularTriangulation

/-- Equal heights produce one cell, the configuration. -/
theorem isLowerFacet_zero (A : Set E) : {F | Geometry.IsLowerFacet A 0 F} = {A} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨0, by simp, by ext; simp, rfl⟩, ?_⟩
  rintro F ⟨f, -, hF, hs⟩
  rw [hF]
  refine (sep_subset _ _).antisymm fun x hx => ⟨hx, ?_⟩
  refine AffineMap.eqOn_affineSpan (f := f) (g := 0) (s := F) (fun y hy => ?_)
    (hs ▸ subset_affineSpan ℝ _ hx)
  rw [hF] at hy
  exact hy.2

/-- Flips have no direction. -/
theorem isRegularFlip_comm {A : Set E} {T T' : Set (Set E)} :
    IsRegularFlip A T T' ↔ IsRegularFlip A T' T := by
  have key {T T' : Set (Set E)} (H : IsRegularFlip A T T') : IsRegularFlip A T' T := by
    obtain ⟨hA, h, H1, H2, H3⟩ := H
    exact ⟨hA, h, H1, H2.symm, fun U => (H3 U).trans or_comm⟩
  exact ⟨key, key⟩

/-- **Circuits.** Two triangulations that differ by a regular flip arise from each other by the flip
on a circuit, in the sense of the flips of labelled configurations. -/
theorem exists_isFlip {A : Set E} {T T' : Set (Set E)} (H : IsRegularFlip A T T') :
    ∃ P N : Set E, PointConfiguration.IsFlip (id : E → E) P N T T' :=
  H.2.choose_spec.exists_isFlip H.1

/-- **Circuits and supports.**  Two triangulations of a finite set are connected by a flip that is
supported on an almost-triangulation just if one of them arises from the other by the flip on a
circuit. -/
theorem exists_isFlipOn_iff {A : Set E} (hA : A.Finite) {T T' : Set (Set E)} :
    (∃ S, IsFlipOn A S T T') ↔ IsTriangulation A T ∧ IsTriangulation A T' ∧
      ∃ P N : Set E, PointConfiguration.IsFlip (id : E → E) P N T T' := by
  refine ⟨fun ⟨S, H⟩ => ⟨((H.2.2 T).2 (Or.inl rfl)).1, ((H.2.2 T').2 (Or.inr rfl)).1,
    H.exists_isFlip hA⟩, fun ⟨hT, hT', P, N, h⟩ => ?_⟩
  lift A to Finset E using hA
  exact exists_isFlipOn_of_isFlip hT hT' h

end General

section Line

/-- The subdivisions of three points on a line: one cell with the three points, two segments, or the
segment between the outer points. -/
theorem isSubdivision_iff (S : Set (Set ℝ)) : IsSubdivision ({0, 1, 2} : Set ℝ) S ↔
    S = {{0, 1, 2}} ∨ S = {{0, 1}, {1, 2}} ∨ S = {{0, 2}} := by
  have h01 := ThreePoints.convexHull_pair (a := 0) (b := 1) (by norm_num)
  have h12 := ThreePoints.convexHull_pair (a := 1) (b := 2) (by norm_num)
  have h02 := ThreePoints.convexHull_pair (a := 0) (b := 2) (by norm_num)
  have hs (C : Set ℝ) {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (h : a ≠ b) :
      affineSpan ℝ C = affineSpan ℝ ({0, 1, 2} : Set ℝ) := by
    rw [ThreePoints.affineSpan_eq_top ha hb h,
      ThreePoints.affineSpan_eq_top (a := 0) (b := 1) (by simp) (by simp) (by simp)]
  constructor
  · intro H
    have key (C) (hC : C ∈ S) (h : convexHull ℝ C = Icc 0 2) : S = {C} :=
      eq_singleton_iff_unique_mem.2 ⟨hC, fun D hD => H.eq_of_convexHull_subset (by simp) (by simp)
        hC hD (by rw [h, ← ThreePoints.convexHull_three]; exact convexHull_mono (H.1 D hD).1)⟩
    by_cases h1 : {0, 1, 2} ∈ S
    · exact Or.inl (key _ h1 ThreePoints.convexHull_three)
    by_cases h2 : {0, 2} ∈ S
    · exact Or.inr (Or.inr (key _ h2 h02))
    have h3 (C) (hC : C ∈ S) : C = {0, 1} ∨ C = {1, 2} := by
      obtain rfl | h | h | rfl := ThreePoints.eq_of_affineSpan_eq (H.1 C hC).1 (H.1 C hC).2
      exacts [absurd hC h1, Or.inl h, Or.inr h, absurd hC h2]
    refine Or.inr (Or.inl (Subset.antisymm h3 ?_))
    rintro C (rfl | rfl)
    · obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 (H.2.1
        (by rw [ThreePoints.convexHull_three]; norm_num : (1 / 2 : ℝ) ∈ convexHull ℝ {0, 1, 2}))
      obtain rfl | rfl := h3 C hC
      · exact hC
      · rw [h12] at hx
        norm_num at hx
    · obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 (H.2.1
        (by rw [ThreePoints.convexHull_three]; norm_num : (3 / 2 : ℝ) ∈ convexHull ℝ {0, 1, 2}))
      obtain rfl | rfl := h3 C hC
      · rw [h01] at hx
        norm_num at hx
      · exact hC
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp, by simp, ?_⟩
      simp only [mem_singleton_iff, forall_eq, inter_self, subset_rfl, true_and]
      exact ⟨0, fun x hx => ⟨le_rfl, by simpa using hx⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro C (rfl | rfl)
        · exact ⟨by rintro x (rfl | rfl) <;> simp, hs _ (a := 0) (b := 1) (by simp) (by simp)
            (by simp)⟩
        · exact ⟨by rintro x (rfl | rfl) <;> simp, hs _ (a := 1) (b := 2) (by simp) (by simp)
            (by simp)⟩
      · rw [ThreePoints.convexHull_three, biUnion_pair, h01, h12]
        exact (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).superset
      · have h1 : Icc (0 : ℝ) 1 ∩ Icc 1 2 ⊆ convexHull ℝ {1} := fun x hx => by
          rw [convexHull_singleton]
          exact le_antisymm hx.1.2 hx.2.1
        have h0 (C : Set ℝ) : ∃ f : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ C, f x ≤ 0 ∧ (f x = 0 ↔ x ∈ C) :=
          ⟨0, fun x hx => ⟨le_rfl, by simpa using hx⟩⟩
        rintro C (rfl | rfl) D (rfl | rfl)
        · exact ⟨by simp, h0 _⟩
        · rw [h01, h12]
          refine ⟨h1.trans (convexHull_mono (by simp)),
            AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1, ?_⟩
          rintro x (rfl | rfl) <;> norm_num
        · rw [h01, h12, inter_comm]
          refine ⟨h1.trans (convexHull_mono (by simp)),
            AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ, ?_⟩
          rintro x (rfl | rfl) <;> norm_num
        · exact ⟨by simp, h0 _⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro C rfl
        exact ⟨by rintro x (rfl | rfl) <;> simp, hs _ (a := 0) (b := 2) (by simp) (by simp)
          (by simp)⟩
      · rw [ThreePoints.convexHull_three, biUnion_singleton, h02]
      · simp only [mem_singleton_iff, forall_eq, inter_self, subset_rfl, true_and]
        exact ⟨0, fun x hx => ⟨le_rfl, by simpa using hx⟩⟩

/-- The triangulations of three points on a line. -/
theorem isTriangulation_iff (T : Set (Set ℝ)) : IsTriangulation ({0, 1, 2} : Set ℝ) T ↔
    T = {{0, 1}, {1, 2}} ∨ T = {{0, 2}} := by
  rw [IsTriangulation, isSubdivision_iff]
  constructor
  · rintro ⟨rfl | h, hi⟩
    · exact absurd (hi _ rfl) ThreePoints.not_affineIndependent_three
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain rfl | rfl := h
    · rintro C (rfl | rfl)
      exacts [ThreePoints.affineIndependent_pair (by norm_num),
        ThreePoints.affineIndependent_pair (by norm_num)]
    · rintro C rfl
      exact ThreePoints.affineIndependent_pair (by norm_num)

/-- Three points on a line have corank one, four have corank two. -/
theorem corank_line : corank ({0, 1, 2} : Set ℝ) = 1 ∧ corank ({0, 1, 2, 3} : Set ℝ) = 2 := by
  have h (C : Set ℝ) (h0 : 0 ∈ C) (h1 : 1 ∈ C) : vectorSpan ℝ C = ⊤ := by
    rw [← direction_affineSpan, ThreePoints.affineSpan_eq_top h0 h1 zero_ne_one,
      AffineSubspace.direction_top]
  refine ⟨?_, ?_⟩
  · rw [corank, h _ (by simp) (by simp), finrank_top, Module.finrank_self,
      ncard_eq_toFinset_card _ (by simp)]
    norm_num
  · rw [corank, h _ (by simp) (by simp), finrank_top, Module.finrank_self,
      ncard_eq_toFinset_card _ (by simp)]
    norm_num

/-- The almost-triangulation of three points on a line. -/
theorem isAlmostTriangulation_iff (S : Set (Set ℝ)) :
    IsAlmostTriangulation ({0, 1, 2} : Set ℝ) S ↔ S = {{0, 1, 2}} := by
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ((isSubdivision_iff S).1 h1).resolve_right fun h => h2 ((isTriangulation_iff S).2 h)
  · rintro rfl
    refine ⟨(isSubdivision_iff _).2 (Or.inl rfl),
      fun h => ThreePoints.not_affineIndependent_three (h.2 _ rfl),
      by simpa using corank_line.1.le, {0, 1, 2}, ThreePoints.minimal_three, by simp⟩

/-- Four points on a line have corank two, so they form no cell of an almost-triangulation. -/
theorem not_isAlmostTriangulation_four :
    ¬ IsAlmostTriangulation ({0, 1, 2, 3} : Set ℝ) {{0, 1, 2, 3}} := by
  rintro ⟨-, -, h, -⟩
  have := h _ rfl
  rw [corank_line.2] at this
  norm_num at this

/-- Two cells with different circuits form no almost-triangulation. -/
theorem not_isAlmostTriangulation_five :
    ¬ IsAlmostTriangulation ({0, 1, 2, 3, 4} : Set ℝ) {{0, 1, 2}, {2, 3, 4}} := by
  rintro ⟨-, -, -, Z, hZ, h⟩
  have h1 : Z ⊆ {2} := by
    refine (subset_inter (h _ (Or.inl rfl) corank_line.1) (h _ (Or.inr rfl) ?_)).trans ?_
    · rw [corank, ← direction_affineSpan,
        ThreePoints.affineSpan_eq_top (a := 2) (b := 3) (by simp) (by simp) (by norm_num),
        AffineSubspace.direction_top, finrank_top, Module.finrank_self,
        ncard_eq_toFinset_card _ (by simp)]
      norm_num
    · rintro x ⟨rfl | rfl | rfl, hx⟩
      · norm_num at hx
      · norm_num at hx
      · rfl
  have := (subsingleton_singleton.anti h1).coe_sort
  exact hZ.prop (affineIndependent_of_subsingleton ℝ _)

/-- The refinements of a subdivision of four points on a line: the middle one of three points is
removed, or the other two in turn, and the simplex is kept. -/
theorem refineAlong_line :
    refineAlong ({{0, 1, 2}, {2, 3}} : Set (Set ℝ)) {1} = {{0, 2}, {2, 3}} ∧
      refineAlong ({{0, 1, 2}, {2, 3}} : Set (Set ℝ)) {0, 2} = {{0, 1}, {1, 2}, {2, 3}} := by
  have h3 := ThreePoints.not_affineIndependent_three
  have h2 : AffineIndependent ℝ ((↑) : ({2, 3} : Set ℝ) → ℝ) :=
    ThreePoints.affineIndependent_pair (by norm_num)
  have key (P : Set ℝ) : refineAlong ({{0, 1, 2}, {2, 3}} : Set (Set ℝ)) P =
      (fun x => {0, 1, 2} \ {x}) '' P ∪ {{2, 3}} := by
    ext F
    constructor
    · rintro (⟨rfl | rfl, h⟩ | ⟨C, rfl | rfl, h, x, hx, rfl⟩)
      exacts [absurd h h3, Or.inr rfl, Or.inl ⟨x, hx, rfl⟩, absurd h2 h]
    · rintro (⟨x, hx, rfl⟩ | rfl)
      exacts [Or.inr ⟨_, Or.inl rfl, h3, x, hx, rfl⟩, Or.inl ⟨Or.inr rfl, h2⟩]
  have h0 : ({0, 1, 2} : Set ℝ) \ {0} = {1, 2} := by
    ext x
    constructor
    · rintro ⟨rfl | h, hx⟩
      exacts [absurd rfl hx, h]
    · rintro (rfl | rfl) <;> norm_num
  have h1 : ({0, 1, 2} : Set ℝ) \ {1} = {0, 2} := by
    ext x
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      exacts [Or.inl rfl, absurd rfl hx, Or.inr rfl]
    · rintro (rfl | rfl) <;> norm_num
  have h2 : ({0, 1, 2} : Set ℝ) \ {2} = {0, 1} := by
    ext x
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd rfl hx]
    · rintro (rfl | rfl) <;> norm_num
  rw [key, key, image_singleton, image_pair, h0, h1, h2, pair_comm {1, 2}]
  simp only [singleton_union, insert_union, and_self]

/-- A flip of four points on a line. The segment between the two outer points is a triangulation as
well, but does not refine the subdivision. -/
theorem isFlipOn_line : IsFlipOn ({0, 1, 2, 3} : Set ℝ) {{0, 1, 2}, {2, 3}}
    {{0, 1}, {1, 2}, {2, 3}} {{0, 2}, {2, 3}} := by
  have h3 : corank ({2, 3} : Set ℝ) = 0 :=
    (corank_eq_zero_iff (by simp)).2 (ThreePoints.affineIndependent_pair (by norm_num))
  have h012 := ThreePoints.convexHull_three
  have h23 := ThreePoints.convexHull_pair (a := 2) (b := 3) (by norm_num)
  have hA {a b : ℝ} (C : Set ℝ) (ha : a ∈ C) (hb : b ∈ C) (h : a ≠ b) :
      affineSpan ℝ C = affineSpan ℝ ({0, 1, 2, 3} : Set ℝ) := by
    rw [ThreePoints.affineSpan_eq_top ha hb h,
      ThreePoints.affineSpan_eq_top (a := 0) (b := 1) (by simp) (by simp) (by simp)]
  have H : IsAlmostTriangulation ({0, 1, 2, 3} : Set ℝ) {{0, 1, 2}, {2, 3}} := by
    refine ⟨⟨?_, ?_, ?_⟩, fun h => ThreePoints.not_affineIndependent_three (h.2 _ (Or.inl rfl)),
      ?_, {0, 1, 2}, ThreePoints.minimal_three, ?_⟩
    · rintro C (rfl | rfl)
      · exact ⟨by rintro x (rfl | rfl | rfl) <;> simp,
          hA (a := 0) (b := 1) _ (by simp) (by simp) (by norm_num)⟩
      · exact ⟨by rintro x (rfl | rfl) <;> simp,
          hA (a := 2) (b := 3) _ (by simp) (by simp) (by norm_num)⟩
    · rw [biUnion_pair, h012, h23, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      refine convexHull_min ?_ (convex_Icc 0 3)
      rintro x (rfl | rfl | rfl | rfl) <;> norm_num
    · have h1 : Icc (0 : ℝ) 2 ∩ Icc 2 3 ⊆ convexHull ℝ {2} := fun x hx => by
        rw [convexHull_singleton]
        exact le_antisymm hx.1.2 hx.2.1
      have h0 (C : Set ℝ) : ∃ f : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ C, f x ≤ 0 ∧ (f x = 0 ↔ x ∈ C) :=
        ⟨0, fun x hx => ⟨le_rfl, by simpa using hx⟩⟩
      rintro C (rfl | rfl) D (rfl | rfl)
      · exact ⟨by simp, h0 _⟩
      · rw [h012, h23]
        refine ⟨h1.trans (convexHull_mono (by simp)),
          AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 2, ?_⟩
        rintro x (rfl | rfl | rfl) <;> norm_num
      · rw [h012, h23, inter_comm]
        refine ⟨h1.trans (convexHull_mono (by simp)),
          AffineMap.const ℝ ℝ 2 - AffineMap.id ℝ ℝ, ?_⟩
        rintro x (rfl | rfl) <;> norm_num
      · exact ⟨by simp, h0 _⟩
    · rintro C (rfl | rfl)
      exacts [corank_line.1.le, h3.trans_le zero_le_one]
    · rintro C (rfl | rfl) h
      exacts [subset_rfl, absurd (h3.symm.trans h) zero_ne_one]
  let l : ℝ → ℝ := fun x => if x = 1 then -2 else if x = 0 ∨ x = 2 then 1 else 0
  have hpos : {x | 0 < l x} = {0, 2} := by
    ext x
    by_cases h1 : x = 1 <;> by_cases h2 : x = 0 ∨ x = 2 <;> simp_all [l]
  have hneg : {x | l x < 0} = {1} := by
    ext x
    by_cases h1 : x = 1 <;> by_cases h2 : x = 0 ∨ x = 2 <;> simp_all [l]
  have key := isFlipOn_refineAlong (A := {0, 1, 2, 3}) (l := l) (by simpa using H) (Or.inl rfl)
    (fun x hx => by simp_all [l]) (by norm_num [l]) (by norm_num [l])
    (fun h => by simpa [l] using congrFun h 1)
  rwa [hpos, hneg, refineAlong_line.1, refineAlong_line.2, Finset.coe_insert, Finset.coe_insert,
    Finset.coe_insert, Finset.coe_singleton] at key

/-- Heights on a line give three points on a line no simplex, those of a parabola two. -/
theorem simplices_line : simplices ({0, 1, 2} : Set ℝ) 0 = ∅ ∧
    simplices ({0, 1, 2} : Set ℝ) (fun x => x ^ 2) = {{0, 1}, {1, 2}} := by
  constructor
  · refine eq_empty_of_forall_notMem fun F hF => ?_
    obtain rfl : F = {0, 1, 2} := (isLowerFacet_zero _).subset hF.1
    exact ThreePoints.not_affineIndependent_three hF.2
  · have h1 : Geometry.IsLowerFacet ({0, 1, 2} : Set ℝ) (fun x => x ^ 2) {0, 1} := by
      refine ⟨AffineMap.id ℝ ℝ, ?_, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl) <;> norm_num
      · ext x
        constructor
        · rintro (rfl | rfl) <;> norm_num
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · norm_num at hx
      · rw [ThreePoints.affineSpan_eq_top (a := 0) (b := 1) (by simp) (by simp) (by simp),
          ThreePoints.affineSpan_eq_top (a := 0) (b := 1) (by simp) (by simp) (by simp)]
    have h2 := (isSubdivision_iff _).1
      (isSubdivision_isLowerFacet (A := {0, 1, 2}) (by simp) fun x : ℝ => x ^ 2)
    have h3 : {F | Geometry.IsLowerFacet ({0, 1, 2} : Set ℝ) (fun x => x ^ 2) F} =
        {{0, 1}, {1, 2}} := by
      obtain h | h | h := h2
      · have h4 : ({0, 1} : Set ℝ) = {0, 1, 2} := h.subset h1
        have h5 : (2 : ℝ) ∈ ({0, 1} : Set ℝ) := h4.symm ▸ Or.inr (Or.inr rfl)
        norm_num at h5
      · exact h
      · have h4 : ({0, 1} : Set ℝ) = {0, 2} := h.subset h1
        have h5 : (1 : ℝ) ∈ ({0, 2} : Set ℝ) := h4 ▸ Or.inr rfl
        norm_num at h5
    refine Subset.antisymm (fun F hF => h3.subset hF.1) fun F hF => ⟨h3.superset hF, ?_⟩
    obtain rfl | rfl := hF
    exacts [ThreePoints.affineIndependent_pair (by norm_num),
      ThreePoints.affineIndependent_pair (by norm_num)]

/-- The only flip of three points on a line joins the two segments into one. -/
theorem isRegularFlip_iff (T T' : Set (Set ℝ)) : IsRegularFlip ({0, 1, 2} : Set ℝ) T T' ↔
    T = {{0, 1}, {1, 2}} ∧ T' = {{0, 2}} ∨ T = {{0, 2}} ∧ T' = {{0, 1}, {1, 2}} := by
  constructor
  · rintro ⟨-, h, -, h1, h2⟩
    have h3 := (isTriangulation_iff T).1 ((h2 T).2 (Or.inl rfl)).1
    have h4 := (isTriangulation_iff T').1 ((h2 T').2 (Or.inr rfl)).1
    obtain rfl | rfl := h3 <;> obtain rfl | rfl := h4
    exacts [absurd rfl h1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl h1]
  · have key : IsRegularFlip ({0, 1, 2} : Set ℝ) {{0, 1}, {1, 2}} {{0, 2}} := by
      refine ⟨by simp, 0, ?_⟩
      rw [isLowerFacet_zero]
      refine ⟨(isAlmostTriangulation_iff _).2 rfl, fun h => ?_, fun U => ?_⟩
      · have h1 : ({0, 1} : Set ℝ) = {0, 2} := h.subset (Or.inl rfl)
        have h2 : (1 : ℝ) ∈ ({0, 2} : Set ℝ) := h1 ▸ Or.inr rfl
        norm_num at h2
      · rw [isTriangulation_iff, and_iff_left_iff_imp]
        exact fun h C hC => ⟨_, rfl, (((isTriangulation_iff U).2 h).1.1 C hC).1⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [key, isRegularFlip_comm.1 key]

/-- The finest and the coarsest triangulation of four points on a line are not connected by a
flip. -/
theorem not_isRegularFlip_four :
    ¬ IsRegularFlip ({0, 1, 2, 3} : Set ℝ) {{0, 1}, {1, 2}, {2, 3}} {{0, 3}} := by
  rintro ⟨-, h, H, -, h2⟩
  set S := {F | Geometry.IsLowerFacet ({0, 1, 2, 3} : Set ℝ) h F}
  have hT := ((h2 _).2 (Or.inl rfl)).2
  obtain ⟨D, hD, hD'⟩ := ((h2 _).2 (Or.inr rfl)).2 _ rfl
  have key (C) (hC : C ∈ S) : C = D := by
    refine H.1.eq_of_convexHull_subset (by simp) (by simp) hD hC ?_
    refine (convexHull_mono (H.1.1 C hC).1).trans ((convexHull_min ?_ (convex_convexHull ℝ D)))
    have h03 : Icc 0 3 ⊆ convexHull ℝ D := by
      rw [← ThreePoints.convexHull_pair (by norm_num)]
      exact convexHull_mono hD'
    rintro x (rfl | rfl | rfl | rfl) <;> exact h03 (by norm_num)
  obtain ⟨C, hC, h01⟩ := hT {0, 1} (Or.inl rfl)
  obtain ⟨C', hC', h23⟩ := hT {2, 3} (Or.inr (Or.inr rfl))
  rw [key C hC] at h01
  rw [key C' hC'] at h23
  have hDA : D = {0, 1, 2, 3} := (H.1.1 D hD).1.antisymm (by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [h01 (Or.inl rfl), h01 (Or.inr rfl), h23 (Or.inl rfl), h23 (Or.inr rfl)])
  have := H.2.2.1 D hD
  rw [hDA, corank_line.2] at this
  norm_num at this

end Line

end Published3.RegularFlipSanity
