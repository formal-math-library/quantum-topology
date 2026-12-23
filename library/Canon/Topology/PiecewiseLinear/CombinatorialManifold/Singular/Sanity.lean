import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular.Widening.SegmentFaces
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Tests for the simplices of a complex and the faces induced by an order of the vertices

For a simplicial complex `K` the type `K.Simplices k` is the set `K_k` of its `k`-simplices, and
for a linear order on the vertices of `K`, an `n`-simplex `τ` with vertices `v_0 < ⋯ < v_n` and an
increasing injection `j : [k] → [n]`, the face `K.orderedFace j τ` is the `k`-simplex spanned by
`v_{j 0}, …, v_{j k}`. Both are defined for every simplicial complex, not only for combinatorial
manifolds; on an ordered combinatorial manifold they are the notions of the source word for word.

* Simplices: the `k`-simplices correspond to the faces with `k + 1` vertices, the `0`-simplices to
  the vertices; the standard `n`-simplex has `(n + 1).choose (k + 1)` simplices of dimension `k`,
  and its boundary has no `n`-simplex.
* Faces: the vertices of `K.orderedFace j τ` are the `v_{j i}`, and its `i`-th vertex is
  `v_{j i}`; it is the only `k`-simplex containing these vertices; the face of the identity is `τ`,
  faces of faces are faces, different `j` give different faces, and every `k`-simplex contained in
  `τ` is a face. The two faces of an edge and the three edges of a triangle are computed; they
  depend on the order. On the segment `[0, 1]`, ordered by `0 < 1`, the faces of the edge are
  its end points.
-/

namespace Geometry.SimplicialComplex.OrderedFaceSanity

open Geometry.SimplicialComplex

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-! ### Simplices -/

section Simplices

variable (K : SimplicialComplex ℝ E)

/-- The `k`-simplices of `K` are its faces with `k + 1` vertices: a finite set of points is the
vertex set of a `k`-simplex exactly when it is a face with `k + 1` elements. -/
theorem exists_simplices_map_eq_iff (k : ℕ) (t : Finset E) :
    (∃ τ : K.Simplices k, τ.1.map (Function.Embedding.subtype _) = t) ↔
      t ∈ K.faces ∧ t.card = k + 1 := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.2.1, by rw [Finset.card_map]; exact τ.2.2⟩
  · rintro ⟨ht, hc⟩
    classical
    have hm : (t.subtype (· ∈ K.vertices)).map (Function.Embedding.subtype _) = t := by
      rw [Finset.subtype_map, Finset.filter_eq_self]
      exact fun x hx => K.down_closed ht (Finset.singleton_subset_iff.2 hx)
        (Finset.singleton_nonempty x)
    exact ⟨⟨t.subtype (· ∈ K.vertices), by rw [hm]; exact ht,
      by rw [← Finset.card_map (Function.Embedding.subtype _), hm]; exact hc⟩, hm⟩

/-- A simplex is determined by its set of vertices. -/
theorem simplices_ext {k : ℕ} {σ τ : K.Simplices k} (h : σ.1 = τ.1) : σ = τ :=
  Subtype.ext h

/-- The number of `k`-simplices is the number of faces with `k + 1` vertices. -/
theorem card_simplices (k : ℕ) :
    Nat.card (K.Simplices k) = {t : Finset E | t ∈ K.faces ∧ t.card = k + 1}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun τ => ⟨τ.1.map (Function.Embedding.subtype _),
      (exists_simplices_map_eq_iff K k _).1 ⟨τ, rfl⟩⟩) ⟨fun σ τ h => ?_, fun t => ?_⟩)
  · exact simplices_ext K (Finset.map_injective _ (congrArg Subtype.val h))
  · obtain ⟨τ, hτ⟩ := (exists_simplices_map_eq_iff K k t.1).2 t.2
    exact ⟨τ, Subtype.ext hτ⟩

/-- Every vertex is the only vertex of a `0`-simplex. -/
theorem exists_simplices_zero (v : K.vertices) : ∃ τ : K.Simplices 0, τ.1 = {v} :=
  ⟨⟨{v}, by rw [Finset.map_singleton]; exact v.2, Finset.card_singleton v⟩, rfl⟩

/-- A `0`-simplex has exactly one vertex. -/
theorem existsUnique_simplices_zero (τ : K.Simplices 0) : ∃! v : K.vertices, τ.1 = {v} := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 τ.2.2
  exact ⟨v, hv, fun w hw => (Finset.singleton_injective (hv.symm.trans hw)).symm⟩

/-- An edge has two distinct vertices. -/
theorem exists_simplices_one_eq [DecidableEq E] (τ : K.Simplices 1) :
    ∃ v w : K.vertices, v ≠ w ∧ τ.1 = {v, w} :=
  Finset.card_eq_two.1 τ.2.2

end Simplices

section Standard

/-- The standard `n`-simplex has `(n + 1).choose (k + 1)` simplices of dimension `k`: one for each
set of `k + 1` of its `n + 1` vertices. -/
theorem card_simplices_stdSimplex (n k : ℕ) :
    Nat.card ((stdSimplex n).Simplices k) = (n + 1).choose (k + 1) := by
  rw [card_simplices]
  have hinj : Function.Injective
      (Finset.image fun i : Fin (n + 1) => Finsupp.single i (1 : ℝ)) :=
    Finset.image_injective single_one_injective
  have himg : {t : Finset (Fin (n + 1) →₀ ℝ) | t ∈ (stdSimplex n).faces ∧ t.card = k + 1} =
      (Finset.image fun i : Fin (n + 1) => Finsupp.single i (1 : ℝ)) ''
        ((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1) :
          Set (Finset (Fin (n + 1)))) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨ht, hc⟩
      obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
      exact ⟨u, by rwa [Finset.card_image_of_injective _ single_one_injective] at hc, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(image_single_mem_faces_onFinsupp _ u).2 ?_,
        by rw [Finset.card_image_of_injective _ single_one_injective, hu]⟩
      exact Finset.card_pos.1 (by omega)
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The boundary of the standard `n`-simplex has no `n`-simplex: the set of all `n + 1` vertices
is not one of its faces. -/
theorem isEmpty_simplices_stdSimplexBoundary (n : ℕ) :
    IsEmpty ((stdSimplexBoundary n).Simplices n) := by
  refine ⟨fun τ => ?_⟩
  obtain ⟨u, hu, hτ⟩ := exists_image_single_eq_of_mem_faces_onFinsupp τ.2.1
  have hc : u.card = n + 1 := by
    rw [← Finset.card_image_of_injective u single_one_injective, hτ, Finset.card_map]
    exact τ.2.2
  exact hu.2 ((Finset.card_eq_iff_eq_univ u).1 (by rw [hc, Fintype.card_fin]))

/-- The triangle has three vertices, three edges and one `2`-simplex, and its boundary has the
same vertices and edges but no `2`-simplex. -/
theorem card_simplices_triangle :
    Nat.card ((stdSimplex 2).Simplices 0) = 3 ∧ Nat.card ((stdSimplex 2).Simplices 1) = 3 ∧
      Nat.card ((stdSimplex 2).Simplices 2) = 1 ∧ IsEmpty ((stdSimplexBoundary 2).Simplices 2) :=
  ⟨card_simplices_stdSimplex 2 0, card_simplices_stdSimplex 2 1, card_simplices_stdSimplex 2 2,
    isEmpty_simplices_stdSimplexBoundary 2⟩

end Standard

/-! ### Faces induced by an order of the vertices -/

section OrderedFace

variable (K : SimplicialComplex ℝ E) [LinearOrder K.vertices] {k n : ℕ}
  (j : Fin (k + 1) ↪o Fin (n + 1)) (τ : K.Simplices n)

/-- The vertices of the face `∂_j τ` are `v_{j 0}, …, v_{j k}`, where `v_0 < ⋯ < v_n` is the
increasing list of the vertices of `τ`. -/
theorem mem_orderedFace_iff (v : K.vertices) :
    v ∈ (K.orderedFace j τ).1 ↔ ∃ i, τ.1.orderEmbOfFin τ.2.2 (j i) = v := by
  simp only [orderedFace, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, RelEmbedding.coe_trans, Function.comp_apply]

/-- The face `∂_j τ` is contained in `τ`. -/
theorem orderedFace_subset : (K.orderedFace j τ).1 ⊆ τ.1 := fun v hv => by
  obtain ⟨i, rfl⟩ := (mem_orderedFace_iff K j τ v).1 hv
  exact Finset.orderEmbOfFin_mem _ _ _

/-- The `i`-th vertex of the face `∂_j τ`, in increasing order, is the `j i`-th vertex of `τ`. -/
theorem orderEmbOfFin_orderedFace (i : Fin (k + 1)) :
    (K.orderedFace j τ).1.orderEmbOfFin (K.orderedFace j τ).2.2 i =
      τ.1.orderEmbOfFin τ.2.2 (j i) := by
  have he : j.trans (τ.1.orderEmbOfFin τ.2.2) =
      (K.orderedFace j τ).1.orderEmbOfFin (K.orderedFace j τ).2.2 :=
    Finset.orderEmbOfFin_unique' _ fun x => Finset.mem_map_of_mem _ (Finset.mem_univ x)
  rw [← he]
  rfl

/-- The vertices `v_{j 0}, …, v_{j k}` span a unique `k`-simplex: a `k`-simplex of `K` that
contains them is the face `∂_j τ`. -/
theorem eq_orderedFace_of_forall_mem (σ : K.Simplices k)
    (h : ∀ i, τ.1.orderEmbOfFin τ.2.2 (j i) ∈ σ.1) : σ = K.orderedFace j τ := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
  · obtain ⟨i, rfl⟩ := (mem_orderedFace_iff K j τ v).1 hv
    exact h i
  · rw [σ.2.2, (K.orderedFace j τ).2.2]

/-- The face of the identity of `[n]` is `τ` itself. -/
theorem orderedFace_refl : K.orderedFace (RelEmbedding.refl _) τ = τ :=
  (eq_orderedFace_of_forall_mem K _ τ τ fun _ => Finset.orderEmbOfFin_mem _ _ _).symm

/-- A face of a face is a face: `∂_{j₁} (∂_{j₂} τ) = ∂_{j₂ ∘ j₁} τ`. -/
theorem orderedFace_trans {l : ℕ} (j₁ : Fin (k + 1) ↪o Fin (l + 1))
    (j₂ : Fin (l + 1) ↪o Fin (n + 1)) :
    K.orderedFace j₁ (K.orderedFace j₂ τ) = K.orderedFace (j₁.trans j₂) τ :=
  eq_orderedFace_of_forall_mem K _ τ _ fun i =>
    (mem_orderedFace_iff K j₁ _ _).2 ⟨i, orderEmbOfFin_orderedFace K j₂ τ (j₁ i)⟩

/-- Different index sets give different faces. -/
theorem orderedFace_injective :
    Function.Injective fun j : Fin (k + 1) ↪o Fin (n + 1) => K.orderedFace j τ := by
  intro j j' h
  refine RelEmbedding.ext fun i => (τ.1.orderEmbOfFin τ.2.2).injective ?_
  rw [← orderEmbOfFin_orderedFace, ← orderEmbOfFin_orderedFace]
  exact congrArg (fun σ : K.Simplices k => σ.1.orderEmbOfFin σ.2.2 i) h

/-- Every `k`-simplex of `K` contained in `τ` is one of the faces `∂_j τ`. -/
theorem exists_orderedFace_eq (σ : K.Simplices k) (h : σ.1 ⊆ τ.1) :
    ∃ j : Fin (k + 1) ↪o Fin (n + 1), K.orderedFace j τ = σ := by
  refine ⟨OrderEmbedding.ofStrictMono (fun i => (τ.1.orderIsoOfFin τ.2.2).symm
    ⟨σ.1.orderEmbOfFin σ.2.2 i, h (Finset.orderEmbOfFin_mem _ _ _)⟩) fun a b hab => ?_, ?_⟩
  · exact (τ.1.orderIsoOfFin τ.2.2).symm.strictMono
      (Subtype.mk_lt_mk.2 ((σ.1.orderEmbOfFin σ.2.2).strictMono hab))
  · refine (eq_orderedFace_of_forall_mem K _ τ σ fun i => ?_).symm
    have hi : τ.1.orderEmbOfFin τ.2.2 ((τ.1.orderIsoOfFin τ.2.2).symm
        ⟨σ.1.orderEmbOfFin σ.2.2 i, h (Finset.orderEmbOfFin_mem _ _ _)⟩) =
        σ.1.orderEmbOfFin σ.2.2 i := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    exact hi ▸ Finset.orderEmbOfFin_mem _ _ _

/-- The vertex `∂_{[i]} τ` is the `i`-th vertex of `τ`. -/
theorem orderedFace_vertex (j : Fin 1 ↪o Fin (n + 1)) :
    (K.orderedFace j τ).1 = {τ.1.orderEmbOfFin τ.2.2 (j 0)} := by
  ext v
  rw [mem_orderedFace_iff, Fin.exists_fin_one, Finset.mem_singleton, eq_comm]

/-- The edge `∂_{[a, b]} τ` joins the `a`-th and the `b`-th vertex of `τ`. -/
theorem orderedFace_edge_eq [DecidableEq E] (j : Fin 2 ↪o Fin (n + 1)) :
    (K.orderedFace j τ).1 = {τ.1.orderEmbOfFin τ.2.2 (j 0), τ.1.orderEmbOfFin τ.2.2 (j 1)} := by
  ext v
  rw [mem_orderedFace_iff, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton,
    eq_comm, @eq_comm _ _ v]

/-- The two faces of an edge with vertices `v < w`: the face `∂_{[1]}` is `w` and the face
`∂_{[0]}` is `v`. -/
theorem orderedFace_edge [DecidableEq E] (τ : K.Simplices 1) {v w : K.vertices} (hvw : v < w)
    (h : τ.1 = {v, w}) :
    (K.orderedFace (Fin.succAboveOrderEmb 0) τ).1 = {w} ∧
      (K.orderedFace (Fin.succAboveOrderEmb 1) τ).1 = {v} := by
  have he : ![v, w] = τ.1.orderEmbOfFin τ.2.2 :=
    Finset.orderEmbOfFin_unique τ.2.2 (fun i => by fin_cases i <;> simp [h])
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact hvw)
  rw [orderedFace_vertex, orderedFace_vertex, ← he]
  exact ⟨rfl, rfl⟩

/-- The three edges of a triangle with vertices `x < y < z`: `∂_{[1, 2]}` joins `y` and `z`,
`∂_{[0, 2]}` joins `x` and `z`, and `∂_{[0, 1]}` joins `x` and `y`. -/
theorem orderedFace_triangle [DecidableEq E] (τ : K.Simplices 2) {x y z : K.vertices}
    (hxy : x < y) (hyz : y < z) (h : τ.1 = {x, y, z}) :
    (K.orderedFace (Fin.succAboveOrderEmb 0) τ).1 = {y, z} ∧
      (K.orderedFace (Fin.succAboveOrderEmb 1) τ).1 = {x, z} ∧
        (K.orderedFace (Fin.succAboveOrderEmb 2) τ).1 = {x, y} := by
  have he : ![x, y, z] = τ.1.orderEmbOfFin τ.2.2 :=
    Finset.orderEmbOfFin_unique τ.2.2 (fun i => by fin_cases i <;> simp [h])
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        · exact hxy
        · exact hyz)
  rw [orderedFace_edge_eq, orderedFace_edge_eq, orderedFace_edge_eq, ← he]
  exact ⟨rfl, rfl, rfl⟩

/-- The faces depend on the order: for two orders of the vertices that compare the two vertices
of an edge in opposite ways, the face `∂_{[1]}` of the edge is not the same vertex. -/
theorem orderedFace_ne_of_lt_of_gt [DecidableEq E] (K : SimplicialComplex ℝ E)
    (o o' : LinearOrder K.vertices) (τ : K.Simplices 1) {v w : K.vertices} (h : τ.1 = {v, w})
    (hvw : o.lt v w) (hwv : o'.lt w v) :
    (letI := o; K.orderedFace (Fin.succAboveOrderEmb 0) τ) ≠
      (letI := o'; K.orderedFace (Fin.succAboveOrderEmb 0) τ) := by
  intro he
  have h1 := (letI := o; (orderedFace_edge K τ hvw h).1)
  have h2 := (letI := o'; (orderedFace_edge K τ hwv (h.trans (Finset.pair_comm v w))).1)
  rw [he, h2] at h1
  exact (@ne_of_lt _ o.toPreorder _ _ hvw) (Finset.singleton_injective h1)

open FaceNotationWidening in
/-- On the segment `[0, 1]`, with its two vertices ordered by `0 < 1`, the face `∂_{[1]}` of the
edge is the end point `1` and the face `∂_{[0]}` is the end point `0`. -/
theorem orderedFace_seg :
    seg.orderedFace (Fin.succAboveOrderEmb 0) edge = vert v1 ∧
      seg.orderedFace (Fin.succAboveOrderEmb 1) edge = vert v0 :=
  FaceNotationWidening.orderedFace_edge

end OrderedFace

end Geometry.SimplicialComplex.OrderedFaceSanity

namespace Geometry.SimplicialComplex.OrientationSanity

open Geometry Geometry.SimplicialComplex

noncomputable section

/-!
### Orientations

An orientation of a complex in dimension `n` is tested on the circle `∂Δ²`, the boundary of the
triangle with vertices `e 0`, `e 1`, `e 2`: the cyclic orientation `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩`,
`⟨e 2, e 0⟩` exists, the orientations `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩`, `⟨e 0, e 2⟩` of the edges do not
form one, and the circle has exactly two orientations, each the reverse of the other. The same is
true of the standard `n`-simplex. In dimension `0` every choice of signs is an orientation, and a
complex in which three `n`-simplices share a face of dimension `n - 1` has none.
-/

/-- The vertex `e i` of the triangle: the `i`-th basis vector of `ℝ³`. -/
abbrev e (i : Fin 3) : Fin 3 →₀ ℝ := Finsupp.single i 1

/-- The vertices of the triangle are distinct. -/
theorem e_injective : Function.Injective e :=
  Finsupp.single_left_injective one_ne_zero

/-- A set of vertices is a face of the circle `∂Δ²` exactly when it is nonempty and not the set
of all three vertices. -/
theorem image_e_mem_faces (u : Finset (Fin 3)) :
    u.image e ∈ (stdSimplexBoundary 2).faces ↔ u.Nonempty ∧ u ≠ Finset.univ :=
  image_single_mem_faces_onFinsupp _ u

/-- A pair of distinct vertices is an ordered edge of the circle `∂Δ²`. -/
theorem isOrderedFace_pair {i j : Fin 3} (hij : i ≠ j) :
    (stdSimplexBoundary 2).IsOrderedFace ![e i, e j] := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (e_injective hab) hij
    · exact absurd (e_injective hab).symm hij
    · rfl
  · have h : Finset.univ.image ![e i, e j] = ({i, j} : Finset (Fin 3)).image e := by
      ext v
      simp [Fin.exists_fin_two, eq_comm]
    rw [h, image_e_mem_faces]
    refine ⟨Finset.insert_nonempty _ _, fun hu => ?_⟩
    have hc := congrArg Finset.card hu
    rw [Finset.card_pair hij] at hc
    exact absurd hc (by decide)

/-- The ordered edges of the circle `∂Δ²` are the pairs of distinct vertices. -/
theorem isOrderedFace_iff (f : Fin 2 → (Fin 3 →₀ ℝ)) :
    (stdSimplexBoundary 2).IsOrderedFace f ↔ ∃ i j : Fin 3, i ≠ j ∧ f = ![e i, e j] := by
  constructor
  · rintro ⟨hinj, hf⟩
    obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hf
    have h0 : f 0 ∈ u.image e := hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
    have h1 : f 1 ∈ u.image e := hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
    refine ⟨i, j, ?_, ?_⟩
    · rintro rfl
      exact absurd (hinj (hi.symm.trans hj)) (by decide)
    · funext k
      fin_cases k
      · exact hi.symm
      · exact hj.symm
  · rintro ⟨i, j, hij, rfl⟩
    exact isOrderedFace_pair hij

/-- A single vertex is a face of the circle `∂Δ²`. -/
theorem image_singleton_mem_faces (k : Fin 3) :
    Finset.univ.image ![e k] ∈ (stdSimplexBoundary 2).faces := by
  have h : Finset.univ.image ![e k] = ({k} : Finset (Fin 3)).image e := by
    ext v
    simp
  rw [h, image_e_mem_faces]
  refine ⟨Finset.singleton_nonempty _, fun hu => ?_⟩
  have hc := congrArg Finset.card hu
  rw [Finset.card_singleton] at hc
  exact absurd hc (by decide)

/-- Reversing an ordered edge changes the sign of an orientation. -/
theorem toFun_swap (ω : (stdSimplexBoundary 2).Orientation 1) (i j : Fin 3) :
    ω.toFun ![e j, e i] = -ω.toFun ![e i, e j] := by
  have h := ω.toFun_comp_perm ![e i, e j] (Equiv.swap 0 1)
  have hs : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]
    rfl
  have hf : ![e i, e j] ∘ Equiv.swap (0 : Fin 2) 1 = ![e j, e i] := by
    funext k
    fin_cases k <;> simp
  rw [hs, hf, neg_one_mul] at h
  exact h

/-- The two edges of the circle at a vertex `e k`, ordered towards `e k`, have opposite signs. -/
theorem toFun_opposite (ω : (stdSimplexBoundary 2).Orientation 1) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : ω.toFun ![e i, e k] = -ω.toFun ![e j, e k] := by
  have hc : ∀ a : Fin 3, (Fin.cons (e a) ![e k] : Fin 2 → (Fin 3 →₀ ℝ)) = ![e a, e k] :=
    fun a => rfl
  have h := ω.opposite (e i) (e j) ![e k] (fun h => hij (e_injective h))
    (image_singleton_mem_faces k) (by rw [hc]; exact isOrderedFace_pair hik)
    (by rw [hc]; exact isOrderedFace_pair hjk)
  rwa [hc, hc] at h

/-- The cyclic sign of a pair of indices: `1` on `(0, 1)`, `(1, 2)`, `(2, 0)`, `-1` on the
reversed pairs, `0` on the diagonal. -/
def cyc (a b : Fin 3) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

/-- Every orientation of the circle `∂Δ²` is the cyclic sign times its value on the edge from
`e 0` to `e 1`. -/
theorem toFun_pair (ω : (stdSimplexBoundary 2).Orientation 1) {i j : Fin 3} (hij : i ≠ j) :
    ω.toFun ![e i, e j] = cyc i j * ω.toFun ![e 0, e 1] := by
  have h21 : ω.toFun ![e 2, e 1] = -ω.toFun ![e 0, e 1] :=
    toFun_opposite ω (by decide) (by decide) (by decide)
  have h12 : ω.toFun ![e 1, e 2] = ω.toFun ![e 0, e 1] := by
    rw [toFun_swap ω 2 1, h21, neg_neg]
  have h02 : ω.toFun ![e 0, e 2] = -ω.toFun ![e 0, e 1] := by
    rw [toFun_opposite ω (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), h12]
  have h20 : ω.toFun ![e 2, e 0] = ω.toFun ![e 0, e 1] := by
    rw [toFun_swap ω 0 2, h02, neg_neg]
  have h10 : ω.toFun ![e 1, e 0] = -ω.toFun ![e 0, e 1] := toFun_swap ω 0 1
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [cyc, *]

/-- The index of a vertex of the triangle; `0` on the vectors that are no vertices. -/
def idx (v : Fin 3 →₀ ℝ) : Fin 3 :=
  if v 1 = 1 then 1 else if v 2 = 1 then 2 else 0

/-- The index of the vertex `e i` is `i`. -/
theorem idx_e (i : Fin 3) : idx (e i) = i := by
  fin_cases i <;> simp [idx, e]

/-- Being an ordered edge does not depend on the order. -/
theorem isOrderedFace_comp_perm (f : Fin 2 → (Fin 3 →₀ ℝ)) (σ : Equiv.Perm (Fin 2)) :
    (stdSimplexBoundary 2).IsOrderedFace (f ∘ σ) ↔ (stdSimplexBoundary 2).IsOrderedFace f := by
  unfold IsOrderedFace
  rw [Equiv.injective_comp, ← Finset.image_image, Finset.image_univ_equiv]

open scoped Classical in
/-- The cyclic orientation of the circle `∂Δ²`: the edges `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩` and
`⟨e 2, e 0⟩` are positive. -/
def cyclic : (stdSimplexBoundary 2).Orientation 1 where
  toFun f := if (stdSimplexBoundary 2).IsOrderedFace f then cyc (idx (f 0)) (idx (f 1)) else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    obtain ⟨i, j, hij, rfl⟩ := (isOrderedFace_iff f).1 hf
    rw [if_pos hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, idx_e]
    exact (by decide : ∀ i j : Fin 3, i ≠ j → cyc i j = 1 ∨ cyc i j = -1) i j hij
  toFun_comp_perm f σ := by
    by_cases hf : (stdSimplexBoundary 2).IsOrderedFace f
    · obtain ⟨i, j, hij, rfl⟩ := (isOrderedFace_iff f).1 hf
      rw [if_pos hf, if_pos ((isOrderedFace_comp_perm _ σ).2 hf)]
      rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
      · rw [Equiv.Perm.sign_one, Units.val_one, one_mul]
        rfl
      · have hs : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) : ℤ) = -1 := by
          rw [Equiv.Perm.sign_swap (by decide)]
          rfl
        rw [hs, neg_one_mul]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, idx_e]
        exact (by decide : ∀ i j : Fin 3, cyc j i = -cyc i j) i j
    · rw [if_neg hf, if_neg (mt (isOrderedFace_comp_perm f σ).1 hf), mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨i, k, hik, h1⟩ := (isOrderedFace_iff _).1 ha
    obtain ⟨j, k', hjk, h2⟩ := (isOrderedFace_iff _).1 hb
    have ha0 : a = e i := congrFun h1 0
    have hk : g 0 = e k := congrFun h1 1
    have hb0 : b = e j := congrFun h2 0
    have hk' : g 0 = e k' := congrFun h2 1
    obtain rfl : k = k' := e_injective (hk.symm.trans hk')
    have hij : i ≠ j := by
      rintro rfl
      exact hab (ha0.trans hb0.symm)
    rw [if_pos ha, if_pos hb]
    simp only [Fin.cons_zero, Fin.cons_one, ha0, hb0, hk, idx_e]
    exact (by decide : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → cyc i k = -cyc j k)
      i j k hij hik hjk

/-- The value of the cyclic orientation on an ordered edge is the cyclic sign. -/
theorem cyclic_toFun {i j : Fin 3} (hij : i ≠ j) : cyclic.toFun ![e i, e j] = cyc i j := by
  have h : cyclic.toFun ![e i, e j] = cyc (idx (e i)) (idx (e j)) :=
    if_pos (isOrderedFace_pair hij)
  rw [h, idx_e, idx_e]

/-- The circle `∂Δ²` has the cyclic orientation, in which the edges `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩`
and `⟨e 2, e 0⟩` are positive. -/
theorem exists_orientation_cyclic :
    ∃ ω : (stdSimplexBoundary 2).Orientation 1,
      ω.toFun ![e 0, e 1] = 1 ∧ ω.toFun ![e 1, e 2] = 1 ∧ ω.toFun ![e 2, e 0] = 1 :=
  ⟨cyclic, cyclic_toFun (by decide), cyclic_toFun (by decide), cyclic_toFun (by decide)⟩

/-- The orientations `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩`, `⟨e 0, e 2⟩` of the three edges of the circle
`∂Δ²` do not form an orientation: the two edges at `e 2` induce the same orientation of it. -/
theorem not_exists_orientation_ordered :
    ¬ ∃ ω : (stdSimplexBoundary 2).Orientation 1,
      ω.toFun ![e 0, e 1] = 1 ∧ ω.toFun ![e 1, e 2] = 1 ∧ ω.toFun ![e 0, e 2] = 1 := by
  rintro ⟨ω, -, h12, h02⟩
  have h := toFun_opposite ω (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [h12, h02] at h
  exact absurd h (by decide)

/-- In every orientation of the circle `∂Δ²` the three edges `⟨e 0, e 1⟩`, `⟨e 1, e 2⟩` and
`⟨e 2, e 0⟩` have the same sign. -/
theorem toFun_cycle (ω : (stdSimplexBoundary 2).Orientation 1) :
    ω.toFun ![e 1, e 2] = ω.toFun ![e 0, e 1] ∧ ω.toFun ![e 2, e 0] = ω.toFun ![e 0, e 1] := by
  rw [toFun_pair ω (i := 1) (j := 2) (by decide), toFun_pair ω (i := 2) (j := 0) (by decide)]
  exact ⟨by simp [cyc], by simp [cyc]⟩

/-- An orientation of the circle `∂Δ²` is determined by its value on one edge. -/
theorem eq_of_toFun_eq {ω ω' : (stdSimplexBoundary 2).Orientation 1}
    (h : ω.toFun ![e 0, e 1] = ω'.toFun ![e 0, e 1]) : ω = ω' := by
  ext f
  by_cases hf : (stdSimplexBoundary 2).IsOrderedFace f
  · obtain ⟨i, j, hij, rfl⟩ := (isOrderedFace_iff f).1 hf
    rw [toFun_pair ω hij, toFun_pair ω' hij, h]
  · rw [ω.toFun_eq_zero f hf, ω'.toFun_eq_zero f hf]

/-- The circle `∂Δ²` has exactly two orientations, an orientation and its reverse. -/
theorem eq_or_eq_reverse (ω ω' : (stdSimplexBoundary 2).Orientation 1) :
    ω' = ω ∨ ω' = ω.reverse := by
  have h01 : (stdSimplexBoundary 2).IsOrderedFace ![e 0, e 1] := isOrderedFace_pair (by decide)
  rcases ω.toFun_eq_one_or _ h01 with h | h <;> rcases ω'.toFun_eq_one_or _ h01 with h' | h'
  · exact Or.inl (eq_of_toFun_eq (h'.trans h.symm))
  · exact Or.inr (eq_of_toFun_eq (h'.trans (by rw [← h]; rfl)))
  · exact Or.inr (eq_of_toFun_eq (h'.trans (by
      show (1 : ℤ) = -ω.toFun ![e 0, e 1]
      rw [h, neg_neg])))
  · exact Or.inl (eq_of_toFun_eq (h'.trans h.symm))

/-- The listings of the `n`-simplex with vertices `e 0, …, e n` are the permutations of
`e 0, …, e n`. -/
theorem isOrderedFace_stdSimplex_iff {n : ℕ} (v : Fin (n + 1) → (Fin (n + 1) →₀ ℝ)) :
    (stdSimplex n).IsOrderedFace v ↔
      ∃ π : Equiv.Perm (Fin (n + 1)), v = (fun i => Finsupp.single i 1) ∘ π := by
  constructor
  · intro hv
    obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv.2
    have hmem (i) : ∃ j, Finsupp.single j (1 : ℝ) = v i := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
      exact ⟨j, hj⟩
    choose f hf using hmem
    have hinj : Function.Injective f := fun i j h => hv.1 (by rw [← hf, ← hf, h])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext fun i => (hf i).symm⟩
  · rintro ⟨π, rfl⟩
    refine ⟨single_one_injective.comp π.injective, ?_⟩
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact (image_single_mem_faces_onFinsupp _ _).2 Finset.univ_nonempty

/-- The `n`-simplex has an orientation, in which the listing `e 0, …, e n` of its vertices is
positive. -/
theorem exists_orientation_stdSimplex (n : ℕ) :
    ∃ ω : (stdSimplex n).Orientation n, ω.toFun (fun i => Finsupp.single i 1) = 1 := by
  classical
  let e (i : Fin (n + 1)) : Fin (n + 1) →₀ ℝ := Finsupp.single i 1
  have hface (π : Equiv.Perm (Fin (n + 1))) : (stdSimplex n).IsOrderedFace (e ∘ π) :=
    (isOrderedFace_stdSimplex_iff _).2 ⟨π, rfl⟩
  choose! p hp using fun v => (isOrderedFace_stdSimplex_iff (n := n) v).1
  have hpe (π : Equiv.Perm (Fin (n + 1))) : p (e ∘ π) = π :=
    Equiv.ext fun i => single_one_injective (congrFun (hp _ (hface π)).symm i)
  let s (v : Fin (n + 1) → (Fin (n + 1) →₀ ℝ)) : ℤ :=
    if (stdSimplex n).IsOrderedFace v then (Equiv.Perm.sign (p v) : ℤ) else 0
  have hs (π : Equiv.Perm (Fin (n + 1))) : s (e ∘ π) = (Equiv.Perm.sign π : ℤ) :=
    (if_pos (hface π)).trans (by rw [hpe])
  refine ⟨⟨s, fun v hv => if_neg hv, fun v hv => ?_, fun v π => ?_, fun a b g hab _ ha hb => ?_⟩,
    (hs 1).trans (by simp)⟩
  · obtain ⟨π, rfl⟩ := (isOrderedFace_stdSimplex_iff v).1 hv
    rw [show s _ = _ from hs π]
    exact (Int.units_eq_one_or _).imp (congrArg _) (congrArg _)
  · by_cases hv : (stdSimplex n).IsOrderedFace v
    · obtain ⟨ρ, rfl⟩ := (isOrderedFace_stdSimplex_iff v).1 hv
      exact (hs (ρ * π)).trans (by
        rw [show s _ = _ from hs ρ, Equiv.Perm.sign_mul, Units.val_mul, mul_comm])
    · have hv' : ¬ (stdSimplex n).IsOrderedFace (v ∘ π) := fun h => hv (by
        obtain ⟨ρ, hρ⟩ := (isOrderedFace_stdSimplex_iff _).1 h
        refine (isOrderedFace_stdSimplex_iff v).2 ⟨ρ * π⁻¹, funext fun i => ?_⟩
        have := congrFun hρ (π⁻¹ i)
        simpa using this)
      rw [show s v = 0 from if_neg hv, show s _ = 0 from if_neg hv', mul_zero]
  · obtain ⟨π, hπ⟩ := (isOrderedFace_stdSimplex_iff _).1 ha
    obtain ⟨ρ, hρ⟩ := (isOrderedFace_stdSimplex_iff _).1 hb
    refine absurd ?_ hab
    obtain ⟨k, hk⟩ := ρ.surjective (π 0)
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ k
    · exact (show a = e (π 0) from congrFun hπ 0).trans
        ((congrArg e hk).symm.trans (congrFun hρ 0).symm)
    · have : π i.succ = π 0 := (single_one_injective
        ((congrFun hπ i.succ).symm.trans (congrFun hρ i.succ))).trans hk
      exact absurd (π.injective this) (Fin.succ_ne_zero i)

/-- **The `n`-simplex has exactly two orientations**: two of them are equal or opposite, as listings
of its vertices that are even permutations of each other have the same sign. -/
theorem eq_or_eq_reverse_stdSimplex {n : ℕ} (ω ω' : (stdSimplex n).Orientation n) :
    ω' = ω ∨ ω' = ω.reverse := by
  have key (ω : (stdSimplex n).Orientation n) (π : Equiv.Perm (Fin (n + 1))) :=
    ω.toFun_comp_perm (fun i => Finsupp.single i 1) π
  have he : (stdSimplex n).IsOrderedFace (fun i => Finsupp.single i 1) :=
    (isOrderedFace_stdSimplex_iff _).2 ⟨1, rfl⟩
  have ext {ω ω' : (stdSimplex n).Orientation n}
      (h : ω'.toFun (fun i => Finsupp.single i 1) = ω.toFun fun i => Finsupp.single i 1) :
      ω' = ω := by
    refine Orientation.ext (funext fun v => ?_)
    by_cases hv : (stdSimplex n).IsOrderedFace v
    · obtain ⟨π, rfl⟩ := (isOrderedFace_stdSimplex_iff v).1 hv
      rw [key, key, h]
    · rw [ω.toFun_eq_zero v hv, ω'.toFun_eq_zero v hv]
  rcases ω.toFun_eq_one_or _ he with h | h <;> rcases ω'.toFun_eq_one_or _ he with h' | h'
  · exact Or.inl (ext (h'.trans h.symm))
  · exact Or.inr (ext (h'.trans (by rw [← h]; rfl)))
  · exact Or.inr (ext (h'.trans (by
      show (1 : ℤ) = -ω.toFun _
      rw [h, neg_neg])))
  · exact Or.inl (ext (h'.trans h.symm))

section General

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Reversing an orientation twice gives it back. -/
theorem reverse_reverse {K : SimplicialComplex ℝ E} {n : ℕ} (ω : K.Orientation n) :
    ω.reverse.reverse = ω := by
  ext f
  exact neg_neg (ω.toFun f)

/-- The reverse of an orientation of a complex that has an `n`-simplex is another orientation. -/
theorem reverse_ne {K : SimplicialComplex ℝ E} {n : ℕ} (ω : K.Orientation n)
    {f : Fin (n + 1) → E} (hf : K.IsOrderedFace f) : ω.reverse ≠ ω := by
  intro h
  have h1 : -ω.toFun f = ω.toFun f := congrArg (fun η => η.toFun f) h
  rcases ω.toFun_eq_one_or f hf with h2 | h2 <;> omega

/-- In dimension `0` there is no condition: all the points of a complex can be given the
positive orientation. -/
theorem exists_orientation_zero (K : SimplicialComplex ℝ E) :
    ∃ ω : K.Orientation 0, ∀ f, K.IsOrderedFace f → ω.toFun f = 1 := by
  classical
  refine ⟨⟨fun f => if K.IsOrderedFace f then 1 else 0, fun f hf => if_neg hf,
    fun f hf => Or.inl (if_pos hf), fun f σ => ?_, fun a b g _ hg _ _ => ?_⟩,
    fun f hf => if_pos hf⟩
  · have hσ : σ = 1 := Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
    rw [hσ, Equiv.Perm.sign_one, Units.val_one, one_mul]
    rfl
  · exact absurd (K.nonempty_of_mem_faces hg) (by simp)

/-- A complex in which three `n`-simplices share a face of dimension `n - 1` has no orientation:
of the three orientations induced on the common face, two coincide. -/
theorem isEmpty_orientation_of_three {K : SimplicialComplex ℝ E} {n : ℕ} {a b c : E} {g : Fin n → E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hg : Finset.univ.image g ∈ K.faces)
    (ha : K.IsOrderedFace (Fin.cons a g : Fin (n + 1) → E))
    (hb : K.IsOrderedFace (Fin.cons b g : Fin (n + 1) → E))
    (hc : K.IsOrderedFace (Fin.cons c g : Fin (n + 1) → E)) : IsEmpty (K.Orientation n) := by
  refine ⟨fun ω => ?_⟩
  have h1 := ω.opposite a b g hab hg ha hb
  have h2 := ω.opposite a c g hac hg ha hc
  have h3 := ω.opposite b c g hbc hg hb hc
  rcases ω.toFun_eq_one_or _ ha with h | h <;> omega

end General

end

end Geometry.SimplicialComplex.OrientationSanity

namespace Geometry.SimplicialComplex.SemiSimplicialSanity

open CategoryTheory Opposite Geometry Geometry.SimplicialComplex

open scoped Simplicial

/-!
### The semisimplicial set of an ordered complex and its truncations

The semisimplicial set of a complex `K` with ordered vertices sends `[n]` to the set `K_n` of
the `n`-simplices and an increasing injection `j : [k] → [n]` to the map `τ ↦ ∂_j τ`, whose value
is spanned by the vertices of `τ` in the positions `j 0, …, j k`. Its truncation at `m` is the
restriction to the objects `[n]` with `n ≤ m`, for `m = 2` to `[0]`, `[1]` and `[2]`, and to all
the maps between them. The face maps of the `2`-truncation are computed on a triangle and on
the segment `[0, 1]`.
-/

universe u

section General

variable {E : Type u} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)
  [LinearOrder K.vertices]

/-- The semisimplicial set of an ordered complex sends `[n]` to the set `K_n` of the
`n`-simplices. -/
theorem semiSimplicialSet_obj (n : ℕ) : K.semiSimplicialSet.obj (op ⦋n⦌ₛ) = K.Simplices n :=
  rfl

/-- The semisimplicial set of an ordered complex sends an increasing injection `j : [k] → [n]`
to the map `τ ↦ ∂_j τ` from `K_n` to `K_k`. -/
theorem semiSimplicialSet_map {k n : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (τ : K.Simplices n) :
    K.semiSimplicialSet.map (SemiSimplexCategory.homEquiv.symm j : ⦋k⦌ₛ ⟶ ⦋n⦌ₛ).op τ =
      K.orderedFace j τ := by
  show K.orderedFace (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm j)) τ = _
  rw [Equiv.apply_symm_apply]

/-- The image of an `n`-simplex `τ` under the map of an increasing injection `j : [k] → [n]` is
spanned by the vertices of `τ` in the positions `j 0, …, j k`. -/
theorem mem_semiSimplicialSet_map_iff {k n : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1))
    (τ : K.Simplices n) (v : K.vertices) :
    v ∈ (K.semiSimplicialSet.map (SemiSimplexCategory.homEquiv.symm j : ⦋k⦌ₛ ⟶ ⦋n⦌ₛ).op τ).1 ↔
      ∃ i, τ.1.orderEmbOfFin τ.2.2 (j i) = v := by
  rw [semiSimplicialSet_map]
  simp only [orderedFace, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, RelEmbedding.coe_trans, Function.comp_apply]

/-- The truncation at `m` sends an object `[n]` with `n ≤ m` to `K_n`. -/
theorem truncatedSemiSimplicialSet_obj (m : ℕ) (X : SemiSimplexCategory.Truncated m) :
    (K.truncatedSemiSimplicialSet m).obj (op X) = K.Simplices X.obj.len :=
  rfl

/-- The truncation at `m` is the restriction of the semisimplicial set: on the maps between the
objects `[n]` with `n ≤ m` it has the same values. -/
theorem truncatedSemiSimplicialSet_map (m : ℕ) {X Y : SemiSimplexCategory.Truncated m}
    (f : X ⟶ Y) (τ : K.Simplices Y.obj.len) :
    (K.truncatedSemiSimplicialSet m).map f.op τ = K.semiSimplicialSet.map f.hom.op τ :=
  rfl

/-- The truncation at `m` sends a map `f : [k] → [n]` between objects with `k, n ≤ m` to the
map `τ ↦ ∂_f τ`. -/
theorem truncatedSemiSimplicialSet_map_eq_orderedFace (m : ℕ)
    {X Y : SemiSimplexCategory.Truncated m} (f : X ⟶ Y) (τ : K.Simplices Y.obj.len) :
    (K.truncatedSemiSimplicialSet m).map f.op τ =
      K.orderedFace (SemiSimplexCategory.homEquiv f.hom) τ :=
  rfl

/-- The truncation at `m` is defined on the object `[n]`, with the value `K_n`, exactly for
`n ≤ m`: its levels are `K_0, …, K_m` and no others. -/
theorem exists_truncatedSemiSimplicialSet_obj_iff (m n : ℕ) :
    (∃ X : SemiSimplexCategory.Truncated m, X.obj.len = n ∧
      (K.truncatedSemiSimplicialSet m).obj (op X) = K.Simplices n) ↔ n ≤ m := by
  constructor
  · rintro ⟨X, rfl, -⟩
    exact X.property
  · intro h
    exact ⟨⟨⦋n⦌ₛ, h⟩, rfl, rfl⟩

/-- The three face maps `K_2 → K_1` of the `2`-truncation on a triangle with vertices
`x < y < z`: they give the edges `{y, z}`, `{x, z}` and `{x, y}`. -/
theorem truncatedSemiSimplicialSet_two_map_triangle [DecidableEq E] (τ : K.Simplices 2)
    {x y z : K.vertices} (hxy : x < y) (hyz : y < z) (h : τ.1 = {x, y, z}) :
    ((K.truncatedSemiSimplicialSet 2).map (ObjectProperty.homMk
      (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb 0) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ) :
        (⟨⦋1⦌ₛ, by decide⟩ : SemiSimplexCategory.Truncated 2) ⟶
          ⟨⦋2⦌ₛ, by decide⟩).op τ).1 = {y, z} ∧
      ((K.truncatedSemiSimplicialSet 2).map (ObjectProperty.homMk
        (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb 1) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ) :
          (⟨⦋1⦌ₛ, by decide⟩ : SemiSimplexCategory.Truncated 2) ⟶
            ⟨⦋2⦌ₛ, by decide⟩).op τ).1 = {x, z} ∧
        ((K.truncatedSemiSimplicialSet 2).map (ObjectProperty.homMk
          (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb 2) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ) :
            (⟨⦋1⦌ₛ, by decide⟩ : SemiSimplexCategory.Truncated 2) ⟶
              ⟨⦋2⦌ₛ, by decide⟩).op τ).1 = {x, y} := by
  have ht := OrderedFaceSanity.orderedFace_triangle K τ hxy hyz h
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg Subtype.val (semiSimplicialSet_map K (Fin.succAboveOrderEmb 0) τ)).trans ht.1
  · exact (congrArg Subtype.val (semiSimplicialSet_map K (Fin.succAboveOrderEmb 1) τ)).trans
      ht.2.1
  · exact (congrArg Subtype.val (semiSimplicialSet_map K (Fin.succAboveOrderEmb 2) τ)).trans
      ht.2.2

end General

open FaceNotationWidening in
/-- On the segment `[0, 1]`, with its vertices ordered by `0 < 1`, the two face maps
`K_1 → K_0` of the `2`-truncation send the edge to the end point `1` and to the end point `0`. -/
theorem truncatedSemiSimplicialSet_two_map_seg :
    (seg.truncatedSemiSimplicialSet 2).map (ObjectProperty.homMk
      (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb 0) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ) :
        (⟨⦋0⦌ₛ, by decide⟩ : SemiSimplexCategory.Truncated 2) ⟶
          ⟨⦋1⦌ₛ, by decide⟩).op edge = vert v1 ∧
      (seg.truncatedSemiSimplicialSet 2).map (ObjectProperty.homMk
        (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb 1) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ) :
          (⟨⦋0⦌ₛ, by decide⟩ : SemiSimplexCategory.Truncated 2) ⟶
            ⟨⦋1⦌ₛ, by decide⟩).op edge = vert v0 :=
  ⟨(semiSimplicialSet_map seg (Fin.succAboveOrderEmb 0) edge).trans
      FaceNotationWidening.orderedFace_edge.1,
    (semiSimplicialSet_map seg (Fin.succAboveOrderEmb 1) edge).trans
      FaceNotationWidening.orderedFace_edge.2⟩

/-- The objects of the category that indexes the `2`-truncation are `[0]`, `[1]` and `[2]`. -/
theorem truncated_two_len (X : SemiSimplexCategory.Truncated 2) :
    X.obj.len = 0 ∨ X.obj.len = 1 ∨ X.obj.len = 2 := by
  have h := X.property
  omega

/-- Each of `[0]`, `[1]`, `[2]` is an object of the category that indexes the
`2`-truncation, and `[3]` is not. -/
theorem exists_truncated_two_len_eq_iff (n : ℕ) :
    (∃ X : SemiSimplexCategory.Truncated 2, X.obj.len = n) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨X, rfl⟩
    exact X.property
  · intro h
    exact ⟨⟨⦋n⦌ₛ, h⟩, rfl⟩

/-- The category that indexes the truncation at `m` has exactly the `m + 1` objects
`[0], …, [m]`. -/
theorem card_truncated (m : ℕ) : Nat.card (SemiSimplexCategory.Truncated m) = m + 1 := by
  have e : SemiSimplexCategory.Truncated m ≃ Fin (m + 1) :=
    { toFun := fun X => ⟨X.obj.len, Nat.lt_succ_of_le X.property⟩
      invFun := fun i => ⟨⦋i⦌ₛ, Nat.le_of_lt_succ i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- The category on which the truncation at `m` is defined: `K.truncatedSemiSimplicialSet m` is
a functor on its opposite. -/
abbrev _root_.Geometry.SimplicialComplex.truncatedSemiSimplicialSet.IndexCategory (m : ℕ) :
    Type :=
  SemiSimplexCategory.Truncated m

/-- The truncation at `m` is indexed by exactly `m + 1` objects, `[0], …, [m]`: it has the
levels `K_0, …, K_m` and no others. -/
theorem card_indexCategory (m : ℕ) :
    Nat.card (truncatedSemiSimplicialSet.IndexCategory m) = m + 1 :=
  card_truncated m

/-- The category that indexes the truncation is a full subcategory: its maps are all the
increasing injections. -/
theorem truncated_hom_bijective (m : ℕ) (X Y : SemiSimplexCategory.Truncated m) :
    Function.Bijective fun f : X ⟶ Y => SemiSimplexCategory.homEquiv f.hom := by
  refine ⟨fun f g h => ?_, fun j => ⟨ObjectProperty.homMk (SemiSimplexCategory.homEquiv.symm j),
    Equiv.apply_symm_apply _ j⟩⟩
  exact ObjectProperty.hom_ext _ (SemiSimplexCategory.homEquiv.injective h)

end Geometry.SimplicialComplex.SemiSimplicialSanity
