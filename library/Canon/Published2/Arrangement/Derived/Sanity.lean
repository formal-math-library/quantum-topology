/-
Tests for the derived subdivision of an arrangement.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Lemmas.Links2.Arrangement.Space
import Canon.Published2.Arrangement.Cells.Sanity
import Canon.Published2.Arrangement.Derived
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Tests for the derived subdivision

The simplices are spanned by the points chosen in the cells of a chain.  They cover a bounded union
of closed cells, each lies in a closed cell, and for the faces of a simplicial complex and their
barycentres they form the barycentric subdivision.  The example is a segment cut at an inner point.
-/

namespace Published2.Arrangement.Sanity

open Set

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {f : ι → E →ᵃ[ℝ] ℝ} {U : Set E}
  {c : (ι → SignType) → E}

/-! ### The simplices -/

/-- The simplices are spanned by the points chosen in the cells of a chain. -/
theorem mem_faces_iff [DecidableEq E]
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) (s : Finset E) :
    s ∈ (derivedSubdivision f U c hc).faces ↔
      ∃ K : Finset (ι → SignType), K.Nonempty ∧ (∀ σ ∈ K, ∃ x ∈ U, signVector f x = σ) ∧
        IsChain IsFace (K : Set (ι → SignType)) ∧ s = K.image c := by
  change s.Nonempty ∧ IsCellChain f U c s ↔ _
  rw [isCellChain_iff hc]
  constructor
  · rintro ⟨hs, K, h₁, h₂, rfl⟩
    exact ⟨K, Finset.image_nonempty.1 hs, h₁, h₂, rfl⟩
  · rintro ⟨K, hK, h₁, h₂, rfl⟩
    exact ⟨hK.image c, K, h₁, h₂, rfl⟩

/-- The vertices are the chosen points. -/
theorem vertices_derivedSubdivision
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) :
    (derivedSubdivision f U c hc).vertices = (fun x => c (signVector f x)) '' U := by
  ext p
  simp [Geometry.SimplicialComplex.mem_vertices, derivedSubdivision, IsCellChain]

/-- Every simplex lies in a closed cell. -/
theorem convexHull_subset_closedCell
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) {s : Finset E}
    (hs : s ∈ (derivedSubdivision f U c hc).faces) :
    ∃ x ∈ U, convexHull ℝ (s : Set E) ⊆ closedCell f x := by
  obtain ⟨p, hp, h⟩ := exists_convexHull_subset hs.1 hs.2
  obtain ⟨x, hx, rfl⟩ := hs.2.1 p hp
  exact ⟨x, hx, h.trans (closedCell_subset (mem_closedCell_of_eq (hc x hx)))⟩

/-- The simplices cover a bounded union of closed cells. -/
theorem space_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : ι → E →ᵃ[ℝ] ℝ} {U : Set E} {c : (ι → SignType) → E}
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) (hU : IsSubcomplex f U)
    (hb : Bornology.IsBounded U) : (derivedSubdivision f U c hc).space = U :=
  space_derivedSubdivision hc hU hb

/-- Boundedness is needed here: if there are no functions, then the whole space is one cell, and its
derived subdivision consists of a single point. -/
theorem faces_of_isEmpty [IsEmpty ι]
    (hc : ∀ x ∈ univ, signVector f (c (signVector f x)) = signVector f x) :
    (derivedSubdivision f univ c hc).faces = {{c isEmptyElim}} := by
  ext s
  have h : ∀ x, c (signVector f x) = c isEmptyElim := fun x => congrArg c (Subsingleton.elim _ _)
  simp only [derivedSubdivision, IsCellChain, mem_univ, true_and, h, exists_const, mem_ofPred_eq,
    mem_singleton_iff, Finset.eq_singleton_iff_nonempty_unique_mem]
  exact and_congr_right fun _ => ⟨fun h' p hp => (h'.1 p hp).symm, fun h' =>
    ⟨fun p hp => (h' p hp).symm, fun p hp q hq hne => absurd ((h' p hp).trans (h' q hq).symm) hne⟩⟩

/-- In the cells of a bounded subcomplex one can choose the barycentres of the vertices. -/
theorem exists_barycentres {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : ι → E →ᵃ[ℝ] ℝ} {U : Set E} (hU : IsSubcomplex f U) (hb : Bornology.IsBounded U) :
    ∃ c : (ι → SignType) → E, ∀ x ∈ U,
      c (signVector f x) = (finite_vertices f x).toFinset.centerMass (fun _ => (1 : ℝ)) id ∧
        signVector f (c (signVector f x)) = signVector f x := by
  let b : E → E := fun x => (finite_vertices f x).toFinset.centerMass (fun _ => (1 : ℝ)) id
  have hv : ∀ {x y}, signVector f x = signVector f y → b x = b y := fun h => by
    simp only [b, vertices, closedCell, h]
  refine ⟨Function.extend (signVector f) b 0, fun x hx => ?_⟩
  have hbx : Function.extend (signVector f) b 0 (signVector f x) = b x :=
    Function.FactorsThrough.extend_apply (fun _ _ => hv) _ _
  have hbd := hb.subset (hU x hx)
  have hne : (finite_vertices f x).toFinset.Nonempty := by
    simpa using convexHull_nonempty_iff.1 ⟨x, mem_convexHull_vertices hbd⟩
  have hcard : ((finite_vertices f x).toFinset.card : ℝ) ≠ 0 := by simpa using hne.ne_empty
  have := signVector_sum_vertices hbd (w := fun _ => ((finite_vertices f x).toFinset.card : ℝ)⁻¹)
    (fun v hv => by positivity) (by simp [hcard])
  refine ⟨hbx, hbx ▸ this ▸ congrArg (signVector f) ?_⟩
  simp [b, Finset.centerMass, Finset.smul_sum]

/-! ### A segment and a plane -/

/-- The segment from `0` to `1` is cut at `a` into two edges: there are the three vertices `0`, `a`
and `1`, the edge from `0` to `a` and the edge from `a` to `1`, and no edge from `0` to `1`. -/
theorem faces_segment {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    (derivedSubdivision line (Icc 0 1) (segmentPoint a) (signVector_segmentPoint h₀ h₁)).faces =
      {{0}, {a}, {1}, {0, a}, {a, 1}} := by
  ext s
  change s.Nonempty ∧ IsCellChain line (Icc 0 1) (segmentPoint a) s ↔ _
  simp only [isCellChain_segment h₀ h₁, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hs, rfl | h⟩
    exacts [absurd hs (by simp), h]
  · intro h
    refine ⟨?_, Or.inr h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The two coordinates of the plane. -/
noncomputable def axes (i : Fin 2) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap

/-- In the plane cut by the two axes, choose in each cell the point whose coordinates are the signs.
-/
def signPoint (σ : Fin 2 → SignType) (i : Fin 2) : ℝ := σ i

theorem signVector_signPoint :
    ∀ x ∈ univ, signVector axes (signPoint (signVector axes x)) = signVector axes x := by
  intro x _
  funext i
  change SignType.sign ((SignType.sign (x i) : SignType) : ℝ) = SignType.sign (x i)
  generalize SignType.sign (x i) = s
  cases s <;> simp

theorem signVector_axes (a b : ℝ) :
    signVector axes ![a, b] = ![SignType.sign a, SignType.sign b] := by
  funext i
  fin_cases i <;> rfl

/-- The origin, a point of an axis and a point of the quadrant beside it span a triangle.  A point
of one axis and a point of the other span no edge. -/
theorem faces_plane :
    {![0, 0], ![1, 0], ![1, 1]} ∈
        (derivedSubdivision axes univ signPoint signVector_signPoint).faces ∧
      {![1, 0], ![0, 1]} ∉ (derivedSubdivision axes univ signPoint signVector_signPoint).faces := by
  constructor
  · refine ⟨by simp, ?_, ?_⟩
    · intro p hp
      refine ⟨p, mem_univ p, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> funext i <;> fin_cases i <;>
        simp [signVector_axes, signPoint]
    · simp [IsChain, Set.Pairwise, signVector_axes, IsFace]
  · rintro ⟨-, -, h⟩
    have := h (x := ![1, 0]) (by simp) (y := ![0, 1]) (by simp) (by simp)
    simp [signVector_axes, IsFace] at this

/-! ### The barycentric subdivision of a simplicial complex -/

variable {V : Type*} [Fintype V]

/-- The coordinates of `ℝ^V`, and the sum of the coordinates minus one.  They cut the simplex on the
vertices `V` into its open faces. -/
noncomputable def coordinates (V : Type*) [Fintype V] : Option V → (V → ℝ) →ᵃ[ℝ] ℝ
  | none => (∑ v, LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ 1
  | some v => (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap

open Classical in
/-- The vertices of the open face of a point. -/
noncomputable def carrier (x : V → ℝ) : Finset V := {v | x v ≠ 0}

/-- The points of the faces of a simplicial complex, in barycentric coordinates. -/
def polyhedron (K : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x ∈ stdSimplex ℝ V | carrier x ∈ K.faces}

open Classical in
/-- The barycentre of the face with the vertices `s`. -/
noncomputable def barycentre (s : Finset V) (v : V) : ℝ := if v ∈ s then (s.card : ℝ)⁻¹ else 0

open Classical in
/-- The point chosen in a cell of the simplex: the barycentre of the face. -/
noncomputable def barycentreOfSigns (σ : Option V → SignType) : V → ℝ :=
  barycentre {v | σ (some v) ≠ 0}

theorem carrier_barycentre {s : Finset V} (hs : s.Nonempty) : carrier (barycentre s) = s := by
  ext v
  have : (s.card : ℝ) ≠ 0 := by simpa using hs.ne_empty
  rw [carrier, Finset.mem_filter_univ, barycentre]
  split_ifs with h <;> simp [h, this]

theorem barycentre_mem {K : PreAbstractSimplicialComplex V} {s : Finset V} (hs : s ∈ K.faces) :
    barycentre s ∈ polyhedron K := by
  classical
  have hn := (K.isRelLowerSet_faces hs).1
  have : (s.card : ℝ) ≠ 0 := by simpa using hn.ne_empty
  refine ⟨⟨fun v => ?_, ?_⟩, (carrier_barycentre hn).symm ▸ hs⟩
  · simp only [barycentre]
    split_ifs <;> positivity
  · simp [barycentre, this]

theorem barycentreOfSigns_signVector (x : V → ℝ) :
    barycentreOfSigns (signVector (coordinates V) x) = barycentre (carrier x) := by
  simp [barycentreOfSigns, carrier, signVector, coordinates]

/-- On the simplex the face order of sign vectors is the inclusion of faces. -/
theorem isFace_coordinates {x y : V → ℝ} (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) :
    IsFace (signVector (coordinates V) x) (signVector (coordinates V) y) ↔
      carrier x ⊆ carrier y := by
  have hsign : ∀ {z : V → ℝ}, z ∈ stdSimplex ℝ V → ∀ v, z v ≠ 0 →
      SignType.sign (z v) = 1 := fun hz v h => sign_pos ((hz.1 v).lt_of_ne' h)
  have hnone : signVector (coordinates V) x none = 0 := by
    simp [signVector, coordinates, hx.2]
  have hsome : ∀ (z : V → ℝ) v, signVector (coordinates V) z (some v) = SignType.sign (z v) :=
    fun _ _ => rfl
  simp only [IsFace, Option.forall, hnone, hsome, carrier, Finset.subset_iff,
    Finset.mem_filter_univ]
  constructor
  · intro h v hv h₀
    have := h.2 v (sign_ne_zero.2 hv)
    rw [h₀, sign_zero, sign_eq_zero_iff] at this
    exact hv this
  · refine fun h => ⟨by simp, fun v hv => ?_⟩
    rw [sign_ne_zero] at hv
    rw [hsign hx v hv, hsign hy v (h hv)]

/-- The barycentres lie in the cells of the simplex. -/
theorem signVector_barycentre (K : PreAbstractSimplicialComplex V) :
    ∀ x ∈ polyhedron K,
      signVector (coordinates V) (barycentreOfSigns (signVector (coordinates V) x)) =
      signVector (coordinates V) x := by
  intro x hx
  have hb := barycentre_mem hx.2
  have hc := carrier_barycentre (K.isRelLowerSet_faces hx.2).1
  rw [barycentreOfSigns_signVector]
  exact IsFace.antisymm ((isFace_coordinates hb.1 hx.1).2 hc.subset)
    ((isFace_coordinates hx.1 hb.1).2 hc.superset)

open Classical in
/-- For the faces of a simplicial complex and their barycentres the derived subdivision is the
barycentric subdivision of the complex. -/
theorem derivedSubdivision_simplicialComplex (K : PreAbstractSimplicialComplex V) :
    (derivedSubdivision (coordinates V) (polyhedron K) barycentreOfSigns
      (signVector_barycentre K)).toPreAbstractSimplicialComplex =
      (DefectTQFT.barycentricSubdivision K).map barycentre := by
  have hK : ∀ {t : Finset V}, t ∈ K.faces → t.Nonempty := fun h => (K.isRelLowerSet_faces h).1
  ext s
  constructor
  · rintro ⟨hs, h, hchain⟩
    simp only [barycentreOfSigns_signVector] at h
    have hcar : ∀ p ∈ s, p ∈ polyhedron K ∧ barycentre (carrier p) = p := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := h p hp
      exact ⟨barycentre_mem hx.2, by rw [carrier_barycentre (hK hx.2)]⟩
    refine ⟨s.image carrier, ⟨hs.image _, ?_, ?_⟩, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun p hp => (hcar p hp).1.2
    · rw [Finset.coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      have := hchain hp hq fun e => hne (e ▸ rfl)
      simpa only [isFace_coordinates (hcar p hp).1.1 (hcar q hq).1.1,
        isFace_coordinates (hcar q hq).1.1 (hcar p hp).1.1] using this
    · simp only [Finset.image_image]
      exact (Finset.image_congr fun p hp => (hcar p hp).2).trans Finset.image_id
  · rintro ⟨t, ⟨ht, h, hchain⟩, rfl⟩
    refine ⟨ht.image _, ?_, ?_⟩
    · simp only [Finset.forall_mem_image, barycentreOfSigns_signVector]
      exact fun a ha =>
        ⟨barycentre a, barycentre_mem (h a ha), by rw [carrier_barycentre (hK (h a ha))]⟩
    · rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have := hchain ha hb fun e => hne (e ▸ rfl)
      simpa only [isFace_coordinates (barycentre_mem (h a ha)).1 (barycentre_mem (h b hb)).1,
        isFace_coordinates (barycentre_mem (h b hb)).1 (barycentre_mem (h a ha)).1,
        carrier_barycentre (hK (h a ha)), carrier_barycentre (hK (h b hb))] using this

end Published2.Arrangement.Sanity
