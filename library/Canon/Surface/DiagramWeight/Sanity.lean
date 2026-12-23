/-
Tests for the weight of a simple diagram of `Canon.Surface.DiagramWeight`.
-/
import Canon.Surface.DiagramWeight
import Canon.Surface.Multicurve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionMeridians
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.PuncturedTorusSlope
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Mathlib.Data.ENat.BigOperators

/-!
# Tests for `Surface.diagramWeight`

* The sum over the family: the weight is `0` for the empty family, the intersection number for
  a family of one member, additive for disjoint families and monotone in the family; it
  vanishes exactly when all the intersection numbers do, and it is finite exactly when they all
  are.
* The least number of common points: the weight is the sum over the members `c` of the least
  number of points of `S' ∩ c` for `S'` isotopic to `S`, the member `c` staying in place; it is
  at most the number of points in which `S` meets the members, it does not change when `S` is
  moved by an isotopy with compact support or everything by a homeomorphism, and it is `0` for
  the empty diagram and for a diagram disjoint from all the members.
* The source's setting: with respect to the edges of an ideal triangulation the weight is the
  sum over the edges of the intersection numbers.  The once-punctured torus with the ideal
  triangulation `Surface.IdealTriangulation.puncturedTorus`, whose three edges are the arcs of
  the meridian, the longitude and the diagonal: the simple diagram `Circle × {-1}` has
  weight `0 + 1 + 1 = 2` and the graph of `z ↦ -z ^ 2`, a closed curve of slope `(1, 2)`, has
  weight `2 + 1 + 1 = 4`; on the three sides of each of the two triangles the intersection
  numbers of either diagram have an even sum and satisfy the triangle inequalities, so that
  they are an admissible colouring of the edges.
* The torus: the curve of coprime slope `(p, q)` has weight `|p| + |q|` with respect to the
  meridian and the longitude; the meridian has weight `0` with respect to itself, although it
  meets itself in infinitely many points; the longitude has weight `2` with respect to the
  meridian and the diagonal, although it can be made to meet their union in one point.
* The plane, where compact sets have weight `0`, and the circle, where the circle has weight `⊤`
  with respect to itself.
-/

noncomputable section

namespace Surface

namespace DiagramWeightSanity

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The sum over the family -/

/-- With respect to the empty family every set has weight `0`. -/
theorem diagramWeight_empty (S : Set X) : diagramWeight ∅ S = 0 :=
  Finset.sum_empty

/-- With respect to a family of one member the weight is the geometric intersection number. -/
theorem diagramWeight_singleton (c S : Set X) :
    diagramWeight {c} S = geometricIntersection S c :=
  Finset.sum_singleton _ _

open Classical in
/-- A further member `c` adds its intersection number `i(S, c)` to the weight. -/
theorem diagramWeight_insert {c : Set X} {𝒞 : Finset (Set X)} (hc : c ∉ 𝒞) (S : Set X) :
    diagramWeight (insert c 𝒞) S = geometricIntersection S c + diagramWeight 𝒞 S :=
  Finset.sum_insert hc

open Classical in
/-- The weight is additive for disjoint families. -/
theorem diagramWeight_union {𝒞 𝒟 : Finset (Set X)} (h : Disjoint 𝒞 𝒟) (S : Set X) :
    diagramWeight (𝒞 ∪ 𝒟) S = diagramWeight 𝒞 S + diagramWeight 𝒟 S :=
  Finset.sum_union h

/-- The weight grows with the family. -/
theorem diagramWeight_mono {𝒞 𝒟 : Finset (Set X)} (h : 𝒞 ⊆ 𝒟) (S : Set X) :
    diagramWeight 𝒞 S ≤ diagramWeight 𝒟 S :=
  Finset.sum_le_sum_of_subset h

/-- The weight vanishes exactly when the intersection numbers with all the members vanish. -/
theorem diagramWeight_eq_zero_iff (𝒞 : Finset (Set X)) (S : Set X) :
    diagramWeight 𝒞 S = 0 ↔ ∀ c ∈ 𝒞, geometricIntersection S c = 0 :=
  Finset.sum_eq_zero_iff

/-- The weight is finite exactly when the intersection numbers with all the members are. -/
theorem diagramWeight_ne_top_iff (𝒞 : Finset (Set X)) (S : Set X) :
    diagramWeight 𝒞 S ≠ ⊤ ↔ ∀ c ∈ 𝒞, geometricIntersection S c ≠ ⊤ :=
  ENat.sum_ne_top

/-- A finite weight is a natural number `w`, and then the intersection numbers `i(S, c)` with
the members are natural numbers `f c` of sum `w`: the admissible colouring of the source. -/
theorem exists_natCast_eq_diagramWeight {𝒞 : Finset (Set X)} {S : Set X}
    (h : diagramWeight 𝒞 S ≠ ⊤) :
    ∃ f : Set X → ℕ, (∀ c ∈ 𝒞, geometricIntersection S c = f c) ∧
      diagramWeight 𝒞 S = ((∑ c ∈ 𝒞, f c : ℕ) : ℕ∞) := by
  have hc := (diagramWeight_ne_top_iff 𝒞 S).1 h
  refine ⟨fun c => (geometricIntersection S c).toNat, fun c hcm =>
    (ENat.natCast_toNat (hc c hcm)).symm, ?_⟩
  unfold diagramWeight
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun c hcm => (ENat.natCast_toNat (hc c hcm)).symm

/-! ### The least number of common points -/

/-- The intersection number of `S` and `c` is the least number of points of `S' ∩ c` for the
sets `S'` isotopic to `S`, the set `c` staying in place. -/
theorem geometricIntersection_eq_iInf_left (S c : Set X) :
    geometricIntersection S c =
      ⨅ (S' : Set X) (_ : IsotopicWithCompactSupport S S'), (S' ∩ c).encard := by
  apply le_antisymm
  · exact le_iInf fun S' => le_iInf fun hS' =>
      geometricIntersection_le_encard_inter hS' (IsotopicWithCompactSupport.refl c)
  · obtain ⟨S', hS', hcard⟩ := exists_isotopic_encard_inter_eq c S
    rw [geometricIntersection_comm S c, ← hcard, inter_comm]
    exact iInf_le_of_le S' (iInf_le _ hS')

/-- The source's form of the weight: the sum over the members `c` of the family of the least
number of points of `S' ∩ c`, for the sets `S'` isotopic to `S` by an isotopy with compact
support. -/
theorem diagramWeight_eq_sum_iInf (𝒞 : Finset (Set X)) (S : Set X) :
    diagramWeight 𝒞 S =
      ∑ c ∈ 𝒞, ⨅ (S' : Set X) (_ : IsotopicWithCompactSupport S S'), (S' ∩ c).encard :=
  Finset.sum_congr rfl fun c _ => geometricIntersection_eq_iInf_left S c

/-- The weight is at most the number of points in which the set meets the members. -/
theorem diagramWeight_le_sum_encard (𝒞 : Finset (Set X)) (S : Set X) :
    diagramWeight 𝒞 S ≤ ∑ c ∈ 𝒞, (S ∩ c).encard :=
  Finset.sum_le_sum fun c _ => geometricIntersection_le_encard_inter_self S c

/-- The weight does not change when the set is moved by an isotopy with compact support. -/
theorem diagramWeight_congr {S S' : Set X} (h : IsotopicWithCompactSupport S S')
    (𝒞 : Finset (Set X)) : diagramWeight 𝒞 S = diagramWeight 𝒞 S' :=
  Finset.sum_congr rfl fun c _ => geometricIntersection_congr_left h c

/-- The empty diagram has weight `0`. -/
theorem diagramWeight_empty_diagram (𝒞 : Finset (Set X)) :
    diagramWeight 𝒞 (∅ : Set X) = 0 :=
  Finset.sum_eq_zero fun c _ => geometricIntersection_empty_left c

/-- A set disjoint from all the members has weight `0`. -/
theorem diagramWeight_eq_zero_of_disjoint {𝒞 : Finset (Set X)} {S : Set X}
    (h : ∀ c ∈ 𝒞, Disjoint S c) : diagramWeight 𝒞 S = 0 :=
  Finset.sum_eq_zero fun c hc => geometricIntersection_eq_zero_of_disjoint_self (h c hc)

open Classical in
/-- A homeomorphism of the ambient spaces preserves the weight. -/
theorem diagramWeight_image (e : X ≃ₜ Y) (𝒞 : Finset (Set X)) (S : Set X) :
    diagramWeight (𝒞.image fun c => e '' c) (e '' S) = diagramWeight 𝒞 S := by
  unfold diagramWeight
  rw [Finset.sum_image fun c _ c' _ h => e.injective.image_injective h]
  exact Finset.sum_congr rfl fun c _ => geometricIntersection_image e S c

/-! ### The once-punctured torus with its ideal triangulation -/

/-- The point `-1` of the circle is not the point `1`. -/
theorem neg_one_ne_one : (-1 : Circle) ≠ 1 :=
  Circle.neg_ne_self 1

/-- The point `(-1, w)` of the punctured torus. -/
def negOne (w : Circle) : puncturedTorus :=
  ⟨(-1, w), fun h => neg_one_ne_one (congrArg Prod.fst h)⟩

/-- The arc of the meridian is not the arc of the longitude: the point `(-1, 1)` is on the first
and not on the second. -/
theorem meridian_arc_ne_longitude_arc :
    {x : puncturedTorus | (x : Circle × Circle).2 = 1} ≠
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} := by
  intro he
  have h : negOne 1 ∈ {x : puncturedTorus | (x : Circle × Circle).1 = 1} :=
    he ▸ (rfl : (1 : Circle) = 1)
  exact neg_one_ne_one h

/-- The arc of the meridian is not the arc of the diagonal. -/
theorem meridian_arc_ne_diagonal_arc :
    {x : puncturedTorus | (x : Circle × Circle).2 = 1} ≠
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} := by
  intro he
  have h : negOne 1 ∈
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} :=
    he ▸ (rfl : (1 : Circle) = 1)
  exact neg_one_ne_one h

/-- The arc of the longitude is not the arc of the diagonal: the point `(-1, -1)` is on the
second and not on the first. -/
theorem longitude_arc_ne_diagonal_arc :
    {x : puncturedTorus | (x : Circle × Circle).1 = 1} ≠
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} := by
  intro he
  have h : negOne (-1) ∈ {x : puncturedTorus | (x : Circle × Circle).1 = 1} :=
    he.symm ▸ (rfl : (-1 : Circle) = -1)
  exact neg_one_ne_one h

open Classical in
/-- **The weight on the once-punctured torus.**  The arcs of the meridian, of the longitude and
of the diagonal cut the once-punctured torus into two ideal triangles.  The simple diagram
`Circle × {-1}` has the intersection numbers `0`, `1` and `1` with them, and so the
weight `2`. -/
theorem diagramWeight_puncturedTorus_neg_meridian :
    diagramWeight {{x : puncturedTorus | (x : Circle × Circle).2 = 1},
        {x : puncturedTorus | (x : Circle × Circle).1 = 1},
        {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2}}
      {x : puncturedTorus | (x : Circle × Circle).2 = -1} = 2 := by
  rw [diagramWeight_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨meridian_arc_ne_longitude_arc, meridian_arc_ne_diagonal_arc⟩),
    diagramWeight_insert (by
      simp only [Finset.mem_singleton]
      exact longitude_arc_ne_diagonal_arc),
    diagramWeight_singleton, geometricIntersection_puncturedTorus_neg_meridian_meridian_arc,
    geometricIntersection_puncturedTorus_neg_meridian_longitude_arc,
    geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
  rfl

/-- The diagram of the preceding test is a simple diagram of the punctured torus. -/
theorem isMulticurve_puncturedTorus_neg_meridian' :
    IsMulticurve {x : puncturedTorus | (x : Circle × Circle).2 = -1} :=
  isMulticurve_puncturedTorus_neg_meridian

/-- With respect to the arc of the meridian alone the diagram `Circle × {-1}` has weight `0`. -/
theorem diagramWeight_puncturedTorus_neg_meridian_meridian_arc :
    diagramWeight {{x : puncturedTorus | (x : Circle × Circle).2 = 1}}
      {x : puncturedTorus | (x : Circle × Circle).2 = -1} = 0 := by
  rw [diagramWeight_singleton, geometricIntersection_puncturedTorus_neg_meridian_meridian_arc]

open Classical in
/-- **The source's setting.**  With respect to the edges of an ideal triangulation `T` of a
surface, the weight of a set `S` is the sum, over the edges `e` of `T`, of the geometric
intersection numbers of `S` and the arc of `e`. -/
theorem diagramWeight_image_edgeSet {S₀ F E : Type*} [TopologicalSpace S₀] [Fintype E]
    (T : IdealTriangulation S₀ F E) (S : Set S₀) :
    diagramWeight (Finset.univ.image T.edgeSet) S =
      ∑ e, geometricIntersection S (T.edgeSet e) :=
  T.sum_image_edgeSet _

open Classical in
/-- **The weight for the ideal triangulation of the once-punctured torus.**  With respect to
the three edges of the ideal triangulation `Surface.IdealTriangulation.puncturedTorus`, the arcs
of the meridian, of the longitude and of the diagonal, the simple diagram `Circle × {-1}` has
the weight `0 + 1 + 1 = 2`. -/
theorem diagramWeight_puncturedTorus_edges :
    diagramWeight (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
      {x : puncturedTorus | (x : Circle × Circle).2 = -1} = 2 := by
  rw [diagramWeight_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two,
    geometricIntersection_puncturedTorus_neg_meridian_meridian_arc,
    geometricIntersection_puncturedTorus_neg_meridian_longitude_arc,
    geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
  rfl

open Classical in
/-- **A diagram of weight `4`.**  With respect to the three edges of the ideal triangulation of
the once-punctured torus, the graph of `z ↦ -z ^ 2`, a closed curve of slope `(1, 2)`, has the
intersection numbers `2`, `1` and `1` and so the weight `4`. -/
theorem diagramWeight_puncturedTorus_edges_negSq :
    diagramWeight (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} = 4 := by
  rw [diagramWeight_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two,
    geometricIntersection_puncturedTorus_negSq_meridian_arc,
    geometricIntersection_puncturedTorus_negSq_longitude_arc,
    geometricIntersection_puncturedTorus_negSq_diagonal_arc]
  rfl

/-- The diagram of the preceding test is a simple diagram of the punctured torus. -/
theorem isMulticurve_puncturedTorus_negSq' :
    IsMulticurve {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} :=
  isMulticurve_puncturedTorus_negSq

/-- The three sides of each of the two triangles of the once-punctured torus are the three
edges: the sides `0`, `1`, `2` of the first triangle are the edges `0`, `1`, `2`, and those of
the second are the edges `2`, `0`, `1`. -/
theorem puncturedTorus_side :
    IdealTriangulation.puncturedTorus.side = ![![0, 1, 2], ![2, 0, 1]] :=
  rfl

/-- **An admissible colouring.**  For the simple diagram `Circle × {-1}` of the once-punctured
torus, the intersection numbers with the three sides of each triangle of the ideal
triangulation are natural numbers with an even sum, each at most the sum of the other two:
the function `f_S` of the source is an admissible colouring of the edges. -/
theorem admissible_puncturedTorus_neg_meridian (f : Fin 2) :
    ∃ n : Fin 3 → ℕ,
      (∀ k, geometricIntersection {x : puncturedTorus | (x : Circle × Circle).2 = -1}
        (IdealTriangulation.puncturedTorus.edgeSet
          (IdealTriangulation.puncturedTorus.side f k)) = n k) ∧
      Even (n 0 + n 1 + n 2) ∧ n 0 ≤ n 1 + n 2 ∧ n 1 ≤ n 2 + n 0 ∧ n 2 ≤ n 0 + n 1 := by
  have h0 := geometricIntersection_puncturedTorus_neg_meridian_meridian_arc
  have h1 := geometricIntersection_puncturedTorus_neg_meridian_longitude_arc
  have h2 := geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc
  rw [← IdealTriangulation.puncturedTorus_edgeSet_zero] at h0
  rw [← IdealTriangulation.puncturedTorus_edgeSet_one] at h1
  rw [← IdealTriangulation.puncturedTorus_edgeSet_two] at h2
  fin_cases f
  · refine ⟨![0, 1, 1], fun k => ?_, by decide, by decide, by decide, by decide⟩
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  · refine ⟨![1, 0, 1], fun k => ?_, by decide, by decide, by decide, by decide⟩
    fin_cases k
    · exact h2
    · exact h0
    · exact h1

/-- The same for the graph of `z ↦ -z ^ 2`, with the intersection numbers `2`, `1`, `1`: an even
sum, and `2 ≤ 1 + 1`. -/
theorem admissible_puncturedTorus_negSq (f : Fin 2) :
    ∃ n : Fin 3 → ℕ,
      (∀ k, geometricIntersection
        {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
        (IdealTriangulation.puncturedTorus.edgeSet
          (IdealTriangulation.puncturedTorus.side f k)) = n k) ∧
      Even (n 0 + n 1 + n 2) ∧ n 0 ≤ n 1 + n 2 ∧ n 1 ≤ n 2 + n 0 ∧ n 2 ≤ n 0 + n 1 := by
  have h0 := geometricIntersection_puncturedTorus_negSq_meridian_arc
  have h1 := geometricIntersection_puncturedTorus_negSq_longitude_arc
  have h2 := geometricIntersection_puncturedTorus_negSq_diagonal_arc
  rw [← IdealTriangulation.puncturedTorus_edgeSet_zero] at h0
  rw [← IdealTriangulation.puncturedTorus_edgeSet_one] at h1
  rw [← IdealTriangulation.puncturedTorus_edgeSet_two] at h2
  fin_cases f
  · refine ⟨![2, 1, 1], fun k => ?_, by decide, by decide, by decide, by decide⟩
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  · refine ⟨![1, 2, 1], fun k => ?_, by decide, by decide, by decide, by decide⟩
    fin_cases k
    · exact h2
    · exact h0
    · exact h1

/-! ### The torus -/

/-- The meridian of the torus is not its longitude. -/
theorem torus_meridian_ne_longitude :
    {x : Circle × Circle | x.2 = 1} ≠ {x : Circle × Circle | x.1 = 1} := by
  intro he
  have h : ((-1 : Circle), (1 : Circle)) ∈ {x : Circle × Circle | x.1 = 1} :=
    he ▸ (rfl : (1 : Circle) = 1)
  exact neg_one_ne_one h

/-- The meridian of the torus is not its diagonal. -/
theorem torus_meridian_ne_diagonal :
    {x : Circle × Circle | x.2 = 1} ≠ {x : Circle × Circle | x.1 = x.2} := by
  intro he
  have h : ((-1 : Circle), (1 : Circle)) ∈ {x : Circle × Circle | x.1 = x.2} :=
    he ▸ (rfl : (1 : Circle) = 1)
  exact neg_one_ne_one h

open Classical in
/-- On the torus the curve of coprime slope `(p, q)` has weight `|p| + |q|` with respect to the
meridian `Circle × {1}` and the longitude `{1} × Circle`. -/
theorem diagramWeight_torus_slope {p q : ℤ} (h : IsCoprime p q) :
    diagramWeight {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = 1}}
      (range fun z : Circle => (z ^ p, z ^ q)) = ((q.natAbs + p.natAbs : ℕ) : ℕ∞) := by
  rw [diagramWeight_insert (by
      simp only [Finset.mem_singleton]
      exact torus_meridian_ne_longitude), diagramWeight_singleton,
    ← Torus.range_slopeMap_one_zero, ← Torus.range_slopeMap_zero_one,
    geometricIntersection_torus_slope h isCoprime_one_left,
    geometricIntersection_torus_slope h isCoprime_one_right]
  simp

/-- The meridian of the torus has weight `0` with respect to itself: it can be moved off
itself. -/
theorem diagramWeight_torus_meridian_self :
    diagramWeight {{x : Circle × Circle | x.2 = 1}} {x : Circle × Circle | x.2 = 1} = 0 := by
  rw [diagramWeight_singleton, geometricIntersection_torus_meridian_self]

/-- The meridian of the torus meets itself in infinitely many points, so that the weight of the
preceding test is not the number of common points. -/
theorem encard_torus_meridian_inter_self :
    ({x : Circle × Circle | x.2 = 1} ∩ {x : Circle × Circle | x.2 = 1}).encard = ⊤ := by
  rw [inter_self, Set.encard_eq_top_iff]
  exact isSimpleClosedCurve_torus_meridian.infinite

open Classical in
/-- The longitude of the torus has weight `2` with respect to the meridian and the diagonal:
it has intersection number `1` with each of them. -/
theorem diagramWeight_torus_longitude_meridian_diagonal :
    diagramWeight {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = x.2}}
      {x : Circle × Circle | x.1 = 1} = 2 := by
  have hd := geometricIntersection_torus_slope (p := 0) (q := 1) (r := 1) (s := 1)
    isCoprime_one_right isCoprime_one_left
  rw [Torus.range_slopeMap_zero_one, range_slopeMap_one_one] at hd
  rw [diagramWeight_insert (by
      simp only [Finset.mem_singleton]
      exact torus_meridian_ne_diagonal), diagramWeight_singleton,
    geometricIntersection_torus_longitude_meridian, hd]
  norm_num

/-- The longitude of the torus meets the union of the meridian and the diagonal in one point:
the weight of the preceding test is not the intersection number with the union of the
family. -/
theorem geometricIntersection_torus_longitude_union_le :
    geometricIntersection {x : Circle × Circle | x.1 = 1}
      ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = x.2}) ≤ 1 := by
  refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
  have hsub : {x : Circle × Circle | x.1 = 1} ∩
      ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = x.2}) ⊆ {(1, 1)} := by
    rintro ⟨a, b⟩ ⟨h1, h2 | h2⟩
    · exact Prod.ext h1 h2
    · have h1' : a = 1 := h1
      have h2' : a = b := h2
      exact Prod.ext h1' (h2'.symm.trans h1')
  exact (encard_le_encard hsub).trans (encard_singleton _).le

/-! ### The plane and the circle -/

/-- In the plane every compact set has weight `0` with respect to every family of compact
sets. -/
theorem diagramWeight_complex {𝒞 : Finset (Set ℂ)} {S : Set ℂ} (hS : IsCompact S)
    (h𝒞 : ∀ c ∈ 𝒞, IsCompact c) : diagramWeight 𝒞 S = 0 :=
  Finset.sum_eq_zero fun c hc => geometricIntersection_complex_eq_zero hS (h𝒞 c hc)

/-- Outside the source's setting the weight can be infinite: inside the circle, the circle has
weight `⊤` with respect to itself. -/
theorem diagramWeight_circle_univ : diagramWeight {(univ : Set Circle)} univ = ⊤ := by
  rw [diagramWeight_singleton, geometricIntersection_circle_univ_univ]

end DiagramWeightSanity

end Surface

end
