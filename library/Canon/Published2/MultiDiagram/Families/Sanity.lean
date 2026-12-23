/-
Tests for sub-diagrams and further families of Heegaard multi-diagrams.
-/
import Canon.Lemmas.Links2.MultiDiagram.RoundCircles
import Canon.Lemmas.Links3.HeegaardFloer.Subdiagram
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Models.FloerAnalysis.SphereMultiDiagrams
import Canon.Published2.MultiDiagram.Families

/-!
# Tests for the families of a Heegaard multi-diagram

* `subdiagram`: its pairs are pairs of the diagram; all families give the diagram back, and a
  sub-diagram of a sub-diagram is one. Multi-periodic domains of a sub-diagram are some of the
  diagram, and sub-diagrams of an admissible diagram are admissible. Examples on the sphere: two of
  three round circles, in their order and in the other one.
* `IsFurtherFamily`: every family of a multi-diagram is one for the others, and every further family
  can be added. Non-examples: a family of the diagram itself, a circle with both basepoints on one
  side, a circle that touches others, and a circle through a crossing.
-/

namespace Published2.MultiDiagram.FamiliesSanity

open Set FloerAnalysis FloerAnalysis.PlaneCircles FloerAnalysis.SphereDiagrams
open scoped Manifold ContDiff ComplexConjugate

variable {m n : ℕ} (D : FloerAnalysis.MultiDiagram n)

/-! ### Sub-diagrams -/

/-- Property. The pointed diagrams of pairs of families of a sub-diagram are those of the
diagram. -/
theorem pair_subdiagram (f : Fin m ↪ Fin n) (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    (subdiagram D f hm).pair i j hij = D.pair (f i) (f j) (f.injective.ne hij) := rfl

/-- Property. All the families in their order give the diagram back. -/
theorem subdiagram_refl : subdiagram D (Function.Embedding.refl _) D.two_le = D := rfl

/-- Property. A sub-diagram of a sub-diagram is a sub-diagram. -/
theorem subdiagram_subdiagram {l : ℕ} (f : Fin m ↪ Fin n) (hm : 2 ≤ m) (g : Fin l ↪ Fin m)
    (hl : 2 ≤ l) : subdiagram (subdiagram D f hm) g hl = subdiagram D (g.trans f) hl := rfl

/-- Value. The second family of the triple of round circles without its second family is the third
one. -/
theorem curve_subdiagram_triple :
    (subdiagram RoundCircles.triple (Fin.succAboveEmb 1) le_rfl).curve 1 =
      RoundCircles.triple.curve 2 := rfl

/-- Value. Of the concentric circles of the radii `1`, `2` and `3` on the sphere, the last and the
first one form a diagram, in which the circle of radius `3` comes first. -/
theorem norm_curve_concentric (c : Fin SphereMulti.concentric.d) (p : ℂ) :
    (p : OnePoint ℂ) ∈ range ((subdiagram SphereMulti.concentric ⟨![2, 0], by decide⟩
      le_rfl).curve 0 c) ↔ ‖p‖ = 3 := by
  refine (SphereMulti.mem_range_roundCurve (SphereMulti.radius_pos 2)).trans ?_
  rw [dist_zero_right, SphereMulti.radius]
  norm_num

/-- Property. A multi-periodic domain of a sub-diagram is one of the diagram. -/
theorem isMultiPeriodicDomain_of_subdiagram (f : Fin m ↪ Fin n) (hm : 2 ≤ m) {φ : D.Surface → ℤ}
    (h : (subdiagram D f hm).IsMultiPeriodicDomain φ) : D.IsMultiPeriodicDomain φ :=
  Published3.isMultiPeriodicDomain_of_subdiagram h

/-- Property. A sub-diagram of an admissible diagram is admissible. -/
theorem isAdmissible_subdiagram (f : Fin m ↪ Fin n) (hm : 2 ≤ m) (h : D.IsAdmissible) :
    (subdiagram D f hm).IsAdmissible :=
  Published3.isAdmissible_subdiagram h

/-! ### Further families -/

/-- Example. Every family of a multi-diagram is a further family for the diagram of some others. -/
theorem isFurtherFamily_subdiagram (f : Fin m ↪ Fin n) (hm : 2 ≤ m) {i : Fin n}
    (hi : ∀ j, f j ≠ i) : IsFurtherFamily (subdiagram D f hm) (D.curve i) where
  isPointedSet := AttachingCircles.isPointedSet_iff.2 ⟨⟨D.genus, D.isOfType, D.d_add_one⟩,
    ⟨D.curve_isSmoothEmbedding i, D.curve_disjoint i, fun c => disjoint_right.2 fun _ ⟨l, hl⟩ hx =>
      D.w_notMem l i (mem_iUnion.2 ⟨c, hl ▸ hx⟩)⟩, D.component i⟩
  transverse j c c' := (Heegaard.transverse_iff_velocity
    (D.curve_isSmoothEmbedding (f j) c).contMDiff (D.curve_isSmoothEmbedding i c').contMDiff).2
    (D.transverse (f j) i (hi j) c c')
  no_triple_point j l h c c' c'' := disjoint_iff_inter_eq_empty.2
    (D.no_triple_point (f j) (f l) i (f.injective.ne h) (hi l) (hi j) c c' c'')

/-- Example. The third of three round circles is a further family for the other two. -/
theorem isFurtherFamily_triple :
    IsFurtherFamily (subdiagram RoundCircles.triple Fin.castSuccEmb le_rfl)
      (RoundCircles.triple.curve 2) :=
  isFurtherFamily_subdiagram _ _ _ fun j => (Fin.castSucc_lt_last j).ne

/-- Property. A further family of circles makes a multi-diagram with one family more. -/
theorem exists_addFamily {δ : Fin D.d → Circle → D.Surface} (h : IsFurtherFamily D δ) :
    ∃ D' : FloerAnalysis.MultiDiagram (n + 1),
      subdiagram D' Fin.castSuccEmb D.two_le = D ∧ HEq (D'.curve (Fin.last n)) δ := by
  have hδ := h.isPointedSet.isCircleSystem.1
  have hv : ∀ i c c' s t, D.curve i c s = δ c' t →
      (conj (HeegaardFloer.velocity (D.curve i c) s) * HeegaardFloer.velocity (δ c') t).im ≠ 0 :=
    fun i c c' => (Heegaard.transverse_iff_velocity (D.curve_isSmoothEmbedding i c).contMDiff
      (hδ c').contMDiff).1 (h.transverse i c c')
  have hv' : ∀ i c c' s t, δ c' t = D.curve i c s →
      (conj (HeegaardFloer.velocity (δ c') t) * HeegaardFloer.velocity (D.curve i c) s).im ≠ 0 :=
    fun i c c' s t e => (Heegaard.transverse_iff_velocity (hδ c').contMDiff
      (D.curve_isSmoothEmbedding i c).contMDiff).1 (h.transverse i c c').symm t s e
  have h3 : ∀ i j, i ≠ j → ∀ c c' c'',
      range (D.curve i c) ∩ range (D.curve j c') ∩ range (δ c'') = ∅ :=
    fun i j hij c c' c'' => disjoint_iff_inter_eq_empty.1 (h.no_triple_point i j hij c c' c'')
  let D' : FloerAnalysis.MultiDiagram (n + 1) :=
    { two_le := D.two_le.trans n.le_succ
      genus := D.genus
      k := D.k
      d := D.d
      d_add_one := D.d_add_one
      d_pos := D.d_pos
      Surface := D.Surface
      isOfType := D.isOfType
      curve := Fin.snoc (α := fun _ => Fin D.d → Circle → D.Surface) D.curve δ
      w := D.w
      curve_isSmoothEmbedding := by
        refine Fin.lastCases ?_ fun i => ?_
        · simpa using hδ
        · simpa using D.curve_isSmoothEmbedding i
      curve_disjoint := by
        refine Fin.lastCases ?_ fun i => ?_
        · simpa using h.isPointedSet.isCircleSystem.2.1
        · simpa using D.curve_disjoint i
      transverse := by
        refine Fin.lastCases ?_ fun i => ?_ <;> refine Fin.lastCases ?_ fun j => ?_
        · exact fun h => absurd rfl h
        · simpa using fun _ c c' s t e => hv' j c' c t s e
        · simpa using hv i
        · simpa [Fin.castSucc_inj] using D.transverse i j
      no_triple_point := by
        refine Fin.lastCases ?_ fun i => ?_ <;> refine Fin.lastCases ?_ fun j => ?_ <;>
          refine Fin.lastCases ?_ fun l => ?_
        · exact fun h => absurd rfl h
        · exact fun h => absurd rfl h
        · exact fun _ _ h => absurd rfl h
        · simp
          intro _ h' _ c c' c''
          rw [inter_assoc, inter_comm]
          exact h3 _ _ h' _ _ _
        · exact fun _ h => absurd rfl h
        · simp
          intro _ h' c c' c''
          rw [inter_right_comm]
          exact h3 _ _ h' _ _ _
        · simpa using h3 i j
        · simpa [Fin.castSucc_inj] using D.no_triple_point i j l
      w_injective := D.w_injective
      w_notMem l := by
        refine Fin.lastCases ?_ fun i => ?_
        · simpa using fun c =>
            disjoint_right.1 (h.isPointedSet.isCircleSystem.2.2 c) (mem_range_self l)
        · simpa using D.w_notMem l i
      component := by
        refine Fin.lastCases ?_ fun i => ?_
        · simpa using h.isPointedSet.existsUnique_mem
        · simpa using D.component i }
  refine ⟨D', ?_, ?_⟩
  · obtain ⟨_⟩ := D
    simp only [D', subdiagram]
    congr 1
    funext i
    exact Fin.snoc_castSucc (α := fun _ => _) _ _ i
  · exact heq_of_eq (Fin.snoc_last (α := fun _ => _) _ _)

/-- Non-example. No family of the diagram is a further family for it, as it is not transverse to
itself. -/
theorem not_isFurtherFamily_curve (i : Fin n) : ¬ IsFurtherFamily D (D.curve i) := fun h => by
  have h1 := (Heegaard.transverse_iff_velocity (D.curve_isSmoothEmbedding i ⟨0, D.d_pos⟩).contMDiff
    (D.curve_isSmoothEmbedding i ⟨0, D.d_pos⟩).contMDiff).1 (h.transverse i _ _) 1 1 rfl
  exact h1 (by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im])

/-- Non-example. A circle with both basepoints on its outer side. -/
theorem not_isFurtherFamily_outside :
    ¬ IsFurtherFamily RoundCircles.triple (fun _ => planeCircle (50 : ℝ) 1) := by
  intro h
  have hout : IsPreconnected ((↑) '' {z : ℂ | 1 < ‖z - 50‖} : Set (OnePoint ℂ)) :=
    (isPreconnected_outside 50 zero_le_one).image _ OnePoint.continuous_coe.continuousOn
  have hsub : ((↑) '' {z : ℂ | 1 < ‖z - 50‖} : Set (OnePoint ℂ)) ⊆
      (⋃ _ : Fin 1, range (planeCircle (50 : ℝ) 1))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hx
    obtain ⟨-, hx⟩ := mem_iUnion.1 hx
    exact hz.ne' ((coe_mem_range_planeCircle one_pos).1 hx)
  have h0 : RoundCircles.basepoint 0 ∈ ((↑) '' {z : ℂ | 1 < ‖z - 50‖} : Set (OnePoint ℂ)) :=
    ⟨3, by norm_num, rfl⟩
  have h1 : RoundCircles.basepoint 1 ∈ ((↑) '' {z : ℂ | 1 < ‖z - 50‖} : Set (OnePoint ℂ)) :=
    ⟨100, by norm_num, rfl⟩
  have hc := hout.subset_connectedComponentIn h1 hsub
  obtain ⟨-, -, -, hu⟩ := h.isPointedSet
  exact zero_ne_one ((hu _ (hsub h1)).unique (hc h0) (hc h1))

/-- Non-example. A circle that touches two circles of the diagram. -/
theorem not_isFurtherFamily_tangent :
    ¬ IsFurtherFamily RoundCircles.triple (fun _ => planeCircle (3 : ℝ) 2) := fun h =>
  RoundCircles.not_transverse (h.transverse 0 0 0)

/-- Non-example. A circle that passes through a crossing of two circles of the diagram. -/
theorem not_isFurtherFamily_crossing :
    ¬ IsFurtherFamily RoundCircles.triple (fun _ => planeCircle (3 : ℝ) 4) := by
  intro h
  have key : ∀ c r : ℝ, 0 < r → (3 - c) ^ 2 + 4 ^ 2 = r ^ 2 →
      ((⟨3, 4⟩ : ℂ) : OnePoint ℂ) ∈ range (planeCircle c r) :=
    fun c r hr hc => (RoundCircles.coe_mem_range hr).2 hc
  refine disjoint_left.1 (h.no_triple_point 0 1 (by decide) 0 0 0) ⟨key _ _ ?_ ?_, key _ _ ?_ ?_⟩
    (key _ _ four_pos ?_) <;> norm_num [RoundCircles.radius, RoundCircles.centre]

end Published2.MultiDiagram.FamiliesSanity
