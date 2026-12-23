/-
Tests for the simplices of a triangulation and for orientations.
-/
import Canon.Triangulation.Simplex
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# Tests for the simplices and the orientations of a triangulation

* The `i`-th vertex of a simplex has exactly `i` smaller vertices in the simplex; its singular
  simplex sends the vertices of the standard simplex to the vertices in this order, is injective
  and covers exactly the closed simplex of the triangulation.
* An orientation is determined by its signs; reversing all signs gives the opposite orientation;
  in dimension `0` every choice of signs is an orientation.
* The defining condition in incidence form: signs `ε` on the `(d + 1)`-simplices form an
  orientation exactly when, for every `d`-simplex `t`, the sum of `(-1) ^ i * ε s` over the pairs
  `(s, i)` with `s.face i = t` vanishes.
* Coherence: two simplices that share a face which lies in no third simplex induce opposite
  orientations on it.  When every `d`-simplex lies in exactly two `(d + 1)`-simplices, as in a
  triangulated closed manifold, this coherence of all pairs of neighbours is the whole condition.
* A face that lies in only one simplex, a boundary face, excludes every orientation.
* The boundary of a simplex of dimension at least `2`, a sphere: every face of codimension one
  lies in exactly two facets; the signs `(-1) ^ a` of the facets opposite to the vertices `a`
  are an orientation, the standard one; every orientation is this one or its opposite; the signs
  that are all `1` are not an orientation.
* The sphere has a triangulation with an orientation that is its standard orientation as a manifold.
* The projective plane with six vertices has no orientation, though every edge lies in exactly two
  triangles.
-/

namespace TriangulationB

section Generic

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The first vertex of a simplex is its least vertex. -/
theorem Simplex.vertex_zero_eq_min' (s : T.Simplex d) :
    s.vertex 0 = s.1.min' (Finset.card_pos.1 (lt_of_lt_of_eq (Nat.succ_pos d) s.2.2.symm)) :=
  Finset.orderEmbOfFin_zero s.2.2 (Nat.succ_pos d)

/-- The faces of a simplex obtained by removing different vertices are different. -/
theorem Simplex.face_injective (s : T.Simplex (d + 1)) : Function.Injective s.face := by
  intro i j h
  have h' : s.1.erase (s.vertex i) = s.1.erase (s.vertex j) := congrArg Subtype.val h
  by_contra hij
  have hne : s.vertex i ≠ s.vertex j := fun e => hij (s.vertex.injective e)
  have hmem : s.vertex i ∈ s.1.erase (s.vertex j) :=
    Finset.mem_erase.2 ⟨hne, Finset.orderEmbOfFin_mem s.1 s.2.2 i⟩
  rw [← h'] at hmem
  exact Finset.notMem_erase _ _ hmem

/-- The position of a vertex in a simplex is the number of smaller vertices of the simplex. -/
theorem Simplex.coe_eq_card_filter_lt (s : T.Simplex d) (i : Fin (d + 1)) :
    (i : ℕ) = (s.1.filter (· < s.vertex i)).card := by
  have h : s.1.filter (· < s.vertex i) = (Finset.Iio i).map s.vertex.toEmbedding := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hw, hlt⟩
      have hr : w ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (s.1.orderEmbOfFin s.2.2).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, s.vertex.lt_iff_lt.2 hj⟩
  rw [h, Finset.card_map, Fin.card_Iio]

/-- Every vertex of a simplex is its `i`-th vertex for some `i`. -/
theorem Simplex.exists_vertex_eq (s : T.Simplex d) {v : Fin T.numVertices} (hv : v ∈ s.1) :
    ∃ i, s.vertex i = v := by
  have hr : v ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact hv
  exact hr

/-- The singular simplex of a simplex `s` sends the `i`-th vertex of the standard simplex to the
`i`-th vertex of `s`. -/
theorem Simplex.toSingular_vertex (s : T.Simplex d) (i : Fin (d + 1)) :
    s.toSingular (stdSimplex.vertex i) = T.toHomeomorph (T.complex.vertex (s.vertex i)) := by
  classical
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) s.vertex i)

/-- The singular simplex of a simplex is injective. -/
theorem Simplex.toSingular_injective (s : T.Simplex d) : Function.Injective s.toSingular := by
  classical
  intro x y h
  have h1 : (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) = stdSimplex.map s.vertex y :=
    congrArg (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ))
      (T.toHomeomorph.injective h)
  refine Subtype.ext (funext fun j => ?_)
  have h2 := congrFun h1 (s.vertex j)
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply] at h2
  have hf : (Finset.univ.filter fun k => s.vertex k = s.vertex j) = {j} := by
    ext k
    simp [s.vertex.injective.eq_iff]
  rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h2
  exact h2

/-- The image of the singular simplex of a simplex `s` is the closed simplex of the triangulation
spanned by the vertices of `s`. -/
theorem Simplex.range_toSingular (s : T.Simplex d) : Set.range s.toSingular = T.simplex s.1 := by
  classical
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (Finset.orderEmbOfFin_mem _ _) x, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1 := hy
    have hsum : ∑ j, (y : Fin T.numVertices → ℝ) (s.vertex j) = 1 := by
      rw [← hy'.1.2]
      have : ∑ v ∈ s.1, (y : Fin T.numVertices → ℝ) v = ∑ v, (y : Fin T.numVertices → ℝ) v :=
        Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hy'.2 v hv
      rw [← this]
      have himg : s.1 = Finset.univ.map s.vertex.toEmbedding := by
        rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, Finset.map_eq_image]
        rfl
      rw [himg, Finset.sum_map]
      rfl
    refine ⟨⟨fun j => (y : Fin T.numVertices → ℝ) (s.vertex j), fun j => hy'.1.1 _, hsum⟩, ?_⟩
    refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
    show (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) v = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hv : v ∈ s.1
    · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
        have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hv)
        exact this
      have hf : (Finset.univ.filter fun k => s.vertex k = s.vertex j) = {j} := by
        ext k
        simp [s.vertex.injective.eq_iff]
      rw [hf, Finset.sum_singleton]
      rfl
    · rw [hy'.2 v hv]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter] at hk
      exact absurd (hk.2 ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 k) hv

/-- An orientation is determined by its signs. -/
theorem Orientation.eq_of_sign_eq {o o' : T.Orientation d} (h : ∀ s, o.sign s = o'.sign s) :
    o = o' := by
  cases o
  cases o'
  congr
  exact funext h

/-- Reversing all signs of an orientation gives an orientation, the opposite one. -/
theorem Orientation.exists_sign_eq_neg (o : T.Orientation d) :
    ∃ o' : T.Orientation d, ∀ s, o'.sign s = -o.sign s := by
  refine ⟨⟨fun s => -o.sign s, fun t ht => ?_⟩, fun s => rfl⟩
  have h := o.boundary_eq_zero t ht
  rw [finsum_eq_sum_of_fintype] at h ⊢
  have : ∀ s : T.Simplex d, (∑ i : Fin (d + 1),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((-o.sign s : ℤˣ) : ℤ) else 0)) =
      -∑ i : Fin (d + 1),
        (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((o.sign s : ℤˣ) : ℤ) else 0) := by
    intro s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_neg_distrib, h, neg_zero]

/-- In dimension `0` every choice of signs is an orientation: a point has no boundary. -/
theorem Orientation.exists_sign_eq_of_dim_zero (ε : T.Simplex 0 → ℤˣ) :
    ∃ o : T.Orientation 0, ∀ s, o.sign s = ε s := by
  refine ⟨⟨ε, fun t ht => ?_⟩, fun s => rfl⟩
  refine finsum_eq_zero_of_forall_eq_zero fun s => Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro h
  have hmem : s.vertex i ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
  have hc : (s.1.erase (s.vertex i)).card = 0 := by
    rw [Finset.card_erase_of_mem hmem, s.2.2]
  rw [Finset.card_eq_zero] at hc
  rw [h] at hc
  exact (T.complex.isRelLowerSet_faces ht).1.ne_empty hc

/-- Signs on the `(d + 1)`-simplices form an orientation exactly when, for every `d`-simplex `t`,
the signed incidences cancel: the sum of `(-1) ^ i * ε s` over the `(d + 1)`-simplices `s` and the
indices `i` with `s.face i = t` is zero. -/
theorem Orientation.exists_sign_eq_iff (ε : T.Simplex (d + 1) → ℤˣ) :
    (∃ o : T.Orientation (d + 1), ∀ s, o.sign s = ε s) ↔
      ∀ t : T.Simplex d, ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) = 0 := by
  have key : ∀ (t : T.Simplex d) (s : T.Simplex (d + 1)) (i : Fin (d + 2)),
      (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) =
        (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) := by
    intro t s i
    by_cases hc : s.face i = t
    · have hc' : s.1.erase (s.vertex i) = t.1 := congrArg Subtype.val hc
      rw [if_pos hc, if_pos hc']
    · have hc' : ¬ s.1.erase (s.vertex i) = t.1 := fun e => hc (Subtype.ext e)
      rw [if_neg hc, if_neg hc']
  constructor
  · rintro ⟨o, ho⟩ t
    have h := o.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    rw [key, ho s]
  · intro h
    refine ⟨⟨ε, fun t ht => ?_⟩, fun s => rfl⟩
    rw [finsum_eq_sum_of_fintype]
    by_cases hc : t.card = d + 1
    · refine Eq.trans ?_ (h ⟨t, ht, hc⟩)
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        (key ⟨t, ht, hc⟩ s i).symm
    · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun e => hc ?_
      have hmem : s.vertex i ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
      rw [← e, Finset.card_erase_of_mem hmem, s.2.2]
      rfl

/-- The incidence sum at a face `t` that lies in exactly two simplices `s₁` and `s₂`, as their
`i₁`-th and `i₂`-th face, has the two terms of these simplices. -/
theorem Simplex.sum_ite_face_eq_add (w : T.Simplex (d + 1) → ℤ) (t : T.Simplex d)
    (s₁ s₂ : T.Simplex (d + 1)) (i₁ i₂ : Fin (d + 2)) (h₁ : s₁.face i₁ = t)
    (h₂ : s₂.face i₂ = t) (hne : s₁ ≠ s₂) (honly : ∀ s i, s.face i = t → s = s₁ ∨ s = s₂) :
    ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.face i = t then (-1) ^ (i : ℕ) * w s else 0) =
      (-1) ^ (i₁ : ℕ) * w s₁ + (-1) ^ (i₂ : ℕ) * w s₂ := by
  have inner : ∀ (s : T.Simplex (d + 1)) (i₀ : Fin (d + 2)), s.face i₀ = t →
      ∑ i : Fin (d + 2), (if s.face i = t then (-1) ^ (i : ℕ) * w s else 0) =
        (-1) ^ (i₀ : ℕ) * w s := by
    intro s i₀ h₀
    rw [Finset.sum_eq_single i₀, if_pos h₀]
    · intro i _ hi
      exact if_neg fun e => hi (s.face_injective (e.trans h₀.symm))
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  have hsum := Finset.sum_pair (f := fun s : T.Simplex (d + 1) => ∑ i : Fin (d + 2),
    (if s.face i = t then (-1) ^ (i : ℕ) * w s else 0)) hne
  rw [← inner s₁ i₁ h₁, ← inner s₂ i₂ h₂]
  refine (hsum.symm.trans (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_)).symm
  refine Finset.sum_eq_zero fun i _ => if_neg fun e => hs ?_
  rcases honly s i e with rfl | rfl <;> simp

/-- Two `(d + 1)`-simplices that meet in a common face `t`, which is a face of no other simplex,
induce opposite orientations on it: if `t` is the `i₁`-th face of `s₁` and the `i₂`-th face of
`s₂`, then `(-1) ^ i₁ * sign s₁ + (-1) ^ i₂ * sign s₂ = 0`. -/
theorem Orientation.sign_add_sign_eq_zero_of_common_face (o : T.Orientation (d + 1))
    (t : T.Simplex d) (s₁ s₂ : T.Simplex (d + 1)) (i₁ i₂ : Fin (d + 2)) (h₁ : s₁.face i₁ = t)
    (h₂ : s₂.face i₂ = t) (hne : s₁ ≠ s₂) (honly : ∀ s i, s.face i = t → s = s₁ ∨ s = s₂) :
    (-1) ^ (i₁ : ℕ) * ((o.sign s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * ((o.sign s₂ : ℤˣ) : ℤ) = 0 := by
  have h := (Orientation.exists_sign_eq_iff o.sign).1 ⟨o, fun s => rfl⟩ t
  rw [Simplex.sum_ite_face_eq_add (fun s => ((o.sign s : ℤˣ) : ℤ)) t s₁ s₂ i₁ i₂ h₁ h₂ hne
    honly] at h
  exact h

/-- **Coherent orientations.**  In a triangulation in which every `d`-simplex is a face of
exactly two `(d + 1)`-simplices, as in a triangulated closed manifold, signs on the
`(d + 1)`-simplices form an orientation exactly when any two simplices with a common face induce
opposite orientations on it. -/
theorem Orientation.exists_sign_eq_iff_of_two_cofaces (ε : T.Simplex (d + 1) → ℤˣ)
    (h2 : ∀ t : T.Simplex d, ∃ (s₁ s₂ : T.Simplex (d + 1)) (i₁ i₂ : Fin (d + 2)),
      s₁.face i₁ = t ∧ s₂.face i₂ = t ∧ s₁ ≠ s₂ ∧ ∀ s i, s.face i = t → s = s₁ ∨ s = s₂) :
    (∃ o : T.Orientation (d + 1), ∀ s, o.sign s = ε s) ↔
      ∀ (s₁ s₂ : T.Simplex (d + 1)) (i₁ i₂ : Fin (d + 2)), s₁ ≠ s₂ → s₁.face i₁ = s₂.face i₂ →
        (-1) ^ (i₁ : ℕ) * ((ε s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * ((ε s₂ : ℤˣ) : ℤ) = 0 := by
  constructor
  · rintro ⟨o, ho⟩ s₁ s₂ i₁ i₂ hne hface
    obtain ⟨r₁, r₂, j₁, j₂, -, -, -, honly⟩ := h2 (s₂.face i₂)
    have honly' : ∀ s i, s.face i = s₂.face i₂ → s = s₁ ∨ s = s₂ := by
      intro s i h
      rcases honly s₁ i₁ hface with e₁ | e₁ <;> rcases honly s₂ i₂ rfl with e₂ | e₂ <;>
        rcases honly s i h with e | e
      · exact Or.inl (e.trans e₁.symm)
      · exact absurd (e₁.trans e₂.symm) hne
      · exact Or.inl (e.trans e₁.symm)
      · exact Or.inr (e.trans e₂.symm)
      · exact Or.inr (e.trans e₂.symm)
      · exact Or.inl (e.trans e₁.symm)
      · exact absurd (e₁.trans e₂.symm) hne
      · exact Or.inl (e.trans e₁.symm)
    have key := o.sign_add_sign_eq_zero_of_common_face (s₂.face i₂) s₁ s₂ i₁ i₂ hface rfl hne
      honly'
    rw [ho, ho] at key
    exact key
  · intro h
    refine (Orientation.exists_sign_eq_iff ε).2 fun t => ?_
    obtain ⟨s₁, s₂, i₁, i₂, f₁, f₂, hne, honly⟩ := h2 t
    rw [Simplex.sum_ite_face_eq_add (fun s => ((ε s : ℤˣ) : ℤ)) t s₁ s₂ i₁ i₂ f₁ f₂ hne honly]
    exact h s₁ s₂ i₁ i₂ hne (f₁.trans f₂.symm)

/-- A triangulation in which some `d`-simplex is a face of only one `(d + 1)`-simplex, a boundary
face, has no orientation in dimension `d + 1`. -/
theorem Orientation.isEmpty_of_unique_coface (t : T.Simplex d) (s₀ : T.Simplex (d + 1))
    (i₀ : Fin (d + 2)) (h₀ : s₀.face i₀ = t) (honly : ∀ s i, s.face i = t → s = s₀) :
    IsEmpty (T.Orientation (d + 1)) := by
  refine ⟨fun o => ?_⟩
  have h := (Orientation.exists_sign_eq_iff o.sign).1 ⟨o, fun s => rfl⟩ t
  rw [Finset.sum_eq_single s₀, Finset.sum_eq_single i₀, if_pos h₀] at h
  · rcases Int.units_eq_one_or (o.sign s₀) with e | e <;> rw [e] at h <;>
      rcases neg_one_pow_eq_or ℤ (i₀ : ℕ) with e' | e' <;> rw [e'] at h <;> simp at h
  · intro i _ hi
    exact if_neg fun e => hi (s₀.face_injective (e.trans h₀.symm))
  · intro hi
    exact absurd (Finset.mem_univ _) hi
  · intro s _ hs
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hs (honly s i e)
  · intro hs
    exact absurd (Finset.mem_univ _) hs

end Generic

section SimplexBoundary

variable {X : Type*} [TopologicalSpace X]

/-- On a triangulation by the boundary of a simplex with at least three vertices, the signs that
are all `1` are not an orientation: the facets opposite to the vertices `0` and `1` share a
face, which is the first face of both, so their signs must be opposite. -/
theorem Orientation.not_forall_sign_eq_one_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation (n + 1)) :
    ¬ ∀ s, o.sign s = 1 := by
  intro ho
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have c0 : (Finset.univ.erase (0 : Fin (n + 3))).card = n + 1 + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  have c1 : (Finset.univ.erase (1 : Fin (n + 3))).card = n + 1 + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  have ct : ((Finset.univ.erase (0 : Fin (n + 3))).erase 1).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ _⟩), c0]
    rfl
  have hpos : ∀ {u : Finset (Fin (n + 3))} {k : ℕ}, u.card = k + 1 → u.Nonempty := fun h =>
    Finset.card_pos.1 (lt_of_lt_of_eq (Nat.succ_pos _) h.symm)
  let s₁ : (TriangulationB.ofHomeomorph K e).Simplex (n + 1) :=
    ⟨Finset.univ.erase (0 : Fin (n + 3)),
      (hK _).2 ⟨hpos c0, fun h => Finset.notMem_erase (0 : Fin (n + 3)) _
        (h ▸ Finset.mem_univ _)⟩, c0⟩
  let s₂ : (TriangulationB.ofHomeomorph K e).Simplex (n + 1) :=
    ⟨Finset.univ.erase (1 : Fin (n + 3)),
      (hK _).2 ⟨hpos c1, fun h => Finset.notMem_erase (1 : Fin (n + 3)) _
        (h ▸ Finset.mem_univ _)⟩, c1⟩
  let t : (TriangulationB.ofHomeomorph K e).Simplex n :=
    ⟨(Finset.univ.erase (0 : Fin (n + 3))).erase 1,
      (hK _).2 ⟨hpos ct, fun h => Finset.notMem_erase (1 : Fin (n + 3)) _
        (h ▸ Finset.mem_univ _)⟩, ct⟩
  have hv1 : s₁.vertex 0 = (1 : Fin (n + 3)) := by
    rw [Simplex.vertex_zero_eq_min']
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ _⟩)) ?_
    refine (Finset.le_min'_iff _ _).2 fun y hy => ?_
    have hy0 : y ≠ 0 := (Finset.mem_erase.1 hy).1
    rw [Fin.le_def]
    have : (y : ℕ) ≠ 0 := fun h => hy0 (Fin.ext h)
    have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
    omega
  have hv2 : s₂.vertex 0 = (0 : Fin (n + 3)) := by
    rw [Simplex.vertex_zero_eq_min']
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_erase.2 ⟨h01, Finset.mem_univ _⟩))
      (Fin.zero_le _)
  have hf1 : s₁.face 0 = t := Subtype.ext (by
    change (Finset.univ.erase (0 : Fin (n + 3))).erase (s₁.vertex 0) = _
    rw [hv1])
  have hf2 : s₂.face 0 = t := Subtype.ext (by
    change (Finset.univ.erase (1 : Fin (n + 3))).erase (s₂.vertex 0) = _
    rw [hv2, Finset.erase_right_comm])
  have hne : s₁ ≠ s₂ := fun h => by
    have h' : Finset.univ.erase (0 : Fin (n + 3)) = Finset.univ.erase 1 :=
      congrArg Subtype.val h
    have : (1 : Fin (n + 3)) ∈ Finset.univ.erase (0 : Fin (n + 3)) :=
      Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ _⟩
    rw [h'] at this
    exact Finset.notMem_erase _ _ this
  have honly : ∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1))
      (i : Fin (n + 1 + 1)), s.face i = t → s = s₁ ∨ s = s₂ := by
    intro s i h
    have h' : s.1.erase (s.vertex i) = (Finset.univ.erase (0 : Fin (n + 3))).erase 1 :=
      congrArg Subtype.val h
    have hmem : s.vertex i ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
    have hs : s.1 = insert (s.vertex i) ((Finset.univ.erase (0 : Fin (n + 3))).erase 1) := by
      rw [← h', Finset.insert_erase hmem]
    have hv : s.vertex i = 0 ∨ s.vertex i = 1 := by
      by_contra hcon
      rcases not_or.1 hcon with ⟨hc0, hc1⟩
      have : s.vertex i ∈ (Finset.univ.erase (0 : Fin (n + 3))).erase 1 :=
        Finset.mem_erase.2 ⟨hc1, Finset.mem_erase.2 ⟨hc0, Finset.mem_univ _⟩⟩
      rw [← h'] at this
      exact Finset.notMem_erase _ _ this
    rcases hv with hv | hv
    · right
      refine Subtype.ext ?_
      change s.1 = Finset.univ.erase 1
      rw [hs, hv, Finset.erase_right_comm, Finset.insert_erase
        (Finset.mem_erase.2 ⟨h01, Finset.mem_univ _⟩)]
    · left
      refine Subtype.ext ?_
      change s.1 = Finset.univ.erase 0
      rw [hs, hv, Finset.insert_erase (Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ _⟩)]
  have key := o.sign_add_sign_eq_zero_of_common_face t s₁ s₂ 0 0 hf1 hf2 hne honly
  rw [ho, ho] at key
  norm_num at key

/-- The boundary of a simplex of dimension at least `2`, a sphere of dimension at least `1`, is
not oriented by the signs that are all `1`. -/
theorem Orientation.not_exists_sign_eq_one_simplexBoundary (n : ℕ) :
    ¬ ∃ o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1), ∀ s, o.sign s = 1 := by
  rintro ⟨o, ho⟩
  exact Orientation.not_forall_sign_eq_one_of_simplexBoundary n
    (AbstractSimplicialComplex.simplexBoundaryB (n + 1)) (fun _ => Iff.rfl) (Homeomorph.refl _) o ho

/-- In a triangulation by the boundary of a simplex, the vertices other than `a` span a facet,
the facet opposite to `a`. -/
theorem Simplex.exists_eq_erase_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (a : Fin (n + 3)) :
    ∃ s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1), s.1 = Finset.univ.erase a := by
  have c : (Finset.univ.erase a).card = n + 1 + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  exact ⟨⟨Finset.univ.erase a, (hK _).2 ⟨Finset.card_pos.1 (lt_of_lt_of_eq (Nat.succ_pos _)
    c.symm), fun h => Finset.notMem_erase a _ (h ▸ Finset.mem_univ _)⟩, c⟩, rfl⟩

/-- In a triangulation by the boundary of a simplex, every facet is the facet opposite to each
vertex that it does not contain. -/
theorem Simplex.eq_erase_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3))) (e : K.stdRealization ≃ₜ X)
    (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) {a : Fin (n + 3)} (ha : a ∉ s.1) :
    s.1 = Finset.univ.erase a := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2
    ⟨fun h => ha (h ▸ hx), Finset.mem_univ _⟩) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, s.2.2]
  rfl

/-- In a triangulation by the boundary of a simplex, for vertices `a < b` the face opposite to
both is the `a`-th face of the facet opposite to `b` and the `(b - 1)`-th face of the facet
opposite to `a`, and it is a face of no other simplex. -/
theorem Simplex.exists_face_eq_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3))) (e : K.stdRealization ≃ₜ X)
    {a b : Fin (n + 3)} (hab : a < b) (t : (TriangulationB.ofHomeomorph K e).Simplex n)
    (ht : t.1 = (Finset.univ.erase a).erase b)
    (s₁ s₂ : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (h₁ : s₁.1 = Finset.univ.erase b)
    (h₂ : s₂.1 = Finset.univ.erase a) :
    (∃ i₁ i₂ : Fin (n + 2), (i₁ : ℕ) = a ∧ (i₂ : ℕ) + 1 = b ∧ s₁.face i₁ = t ∧ s₂.face i₂ = t) ∧
      ∀ s i, s.face i = t → s = s₁ ∨ s = s₂ := by
  have ha1 : a ∈ s₁.1 := h₁ ▸ Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩
  have hb2 : b ∈ s₂.1 := h₂ ▸ Finset.mem_erase.2 ⟨hab.ne', Finset.mem_univ _⟩
  obtain ⟨i₁, hi₁⟩ := s₁.exists_vertex_eq ha1
  obtain ⟨i₂, hi₂⟩ := s₂.exists_vertex_eq hb2
  have e₁ : (i₁ : ℕ) = a := by
    rw [s₁.coe_eq_card_filter_lt i₁, hi₁, h₁, ← Fin.card_Iio a]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨(h.trans hab).ne, h⟩⟩
  have e₂ : (i₂ : ℕ) + 1 = b := by
    have h3 : (s₂.1.filter (· < s₂.vertex i₂)) = (Finset.Iio b).erase a := by
      rw [hi₂, h₂]
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    rw [s₂.coe_eq_card_filter_lt i₂, h3, Finset.card_erase_of_mem (Finset.mem_Iio.2 hab),
      Fin.card_Iio]
    have : (a : ℕ) < b := hab
    omega
  refine ⟨⟨i₁, i₂, e₁, e₂, Subtype.ext ?_, Subtype.ext ?_⟩, fun s i h => ?_⟩
  · change s₁.1.erase (s₁.vertex i₁) = t.1
    rw [hi₁, h₁, ht, Finset.erase_right_comm]
  · change s₂.1.erase (s₂.vertex i₂) = t.1
    rw [hi₂, h₂, ht]
  · have h' : s.1.erase (s.vertex i) = (Finset.univ.erase a).erase b :=
      (congrArg Subtype.val h).trans ht
    have hmem : s.vertex i ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
    have hs : s.1 = insert (s.vertex i) ((Finset.univ.erase a).erase b) := by
      rw [← h', Finset.insert_erase hmem]
    have hv : s.vertex i = a ∨ s.vertex i = b := by
      by_contra hcon
      rcases not_or.1 hcon with ⟨hc0, hc1⟩
      have : s.vertex i ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.2 ⟨hc1, Finset.mem_erase.2 ⟨hc0, Finset.mem_univ _⟩⟩
      rw [← h'] at this
      exact Finset.notMem_erase _ _ this
    rcases hv with hv | hv
    · left
      refine Subtype.ext ?_
      rw [hs, hv, h₁, Finset.erase_right_comm, Finset.insert_erase
        (Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩)]
    · right
      refine Subtype.ext ?_
      rw [hs, hv, h₂, Finset.insert_erase (Finset.mem_erase.2 ⟨hab.ne', Finset.mem_univ _⟩)]

/-- In a triangulation by the boundary of a simplex, the vertices other than two given ones
span a face. -/
theorem Simplex.exists_eq_erase_erase_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) {a b : Fin (n + 3)} (hab : a ≠ b) :
    ∃ t : (TriangulationB.ofHomeomorph K e).Simplex n, t.1 = (Finset.univ.erase a).erase b := by
  have c : ((Finset.univ.erase a).erase b).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  exact ⟨⟨(Finset.univ.erase a).erase b, (hK _).2 ⟨Finset.card_pos.1 (lt_of_lt_of_eq
    (Nat.succ_pos _) c.symm), fun h => Finset.notMem_erase b _ (h ▸ Finset.mem_univ _)⟩, c⟩, rfl⟩

/-- In a triangulation by the boundary of a simplex, every face of codimension one is opposite
to two vertices `a < b`. -/
theorem Simplex.eq_erase_erase_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3))) (e : K.stdRealization ≃ₜ X)
    (t : (TriangulationB.ofHomeomorph K e).Simplex n) :
    ∃ a b : Fin (n + 3), a < b ∧ t.1 = (Finset.univ.erase a).erase b := by
  have hc : (t.1ᶜ).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, t.2.2]
    show n + 3 - (n + 1) = 2
    omega
  obtain ⟨x, y, hxy, hc'⟩ := Finset.card_eq_two.1 hc
  have key : ∀ x y : Fin (n + 3), t.1ᶜ = {x, y} → t.1 = (Finset.univ.erase x).erase y := by
    intro x y h
    ext w
    have hw : w ∈ t.1ᶜ ↔ w = x ∨ w = y := by
      rw [h, Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.mem_compl] at hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h1
      exact ⟨fun h2 => (hw.2 (Or.inr h2)) h1, fun h2 => (hw.2 (Or.inl h2)) h1⟩
    · rintro ⟨h1, h2⟩
      by_contra h3
      rcases hw.1 h3 with h4 | h4
      · exact h2 h4
      · exact h1 h4
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, key x y hc'⟩
  · exact ⟨y, x, h, key y x (hc'.trans (Finset.pair_comm x y))⟩

/-- In a triangulation by the boundary of a simplex every face of codimension one is a face of
exactly two facets, as in every triangulated closed manifold. -/
theorem Simplex.exists_two_cofaces_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (t : (TriangulationB.ofHomeomorph K e).Simplex n) :
    ∃ (s₁ s₂ : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (i₁ i₂ : Fin (n + 2)),
      s₁.face i₁ = t ∧ s₂.face i₂ = t ∧ s₁ ≠ s₂ ∧ ∀ s i, s.face i = t → s = s₁ ∨ s = s₂ := by
  obtain ⟨a, b, hab, ht⟩ := Simplex.eq_erase_erase_of_simplexBoundary n K e t
  obtain ⟨s₁, h₁⟩ := Simplex.exists_eq_erase_of_simplexBoundary n K hK e b
  obtain ⟨s₂, h₂⟩ := Simplex.exists_eq_erase_of_simplexBoundary n K hK e a
  obtain ⟨⟨i₁, i₂, -, -, f₁, f₂⟩, honly⟩ :=
    Simplex.exists_face_eq_of_simplexBoundary n K e hab t ht s₁ s₂ h₁ h₂
  have ha2 : a ∉ s₂.1 := h₂ ▸ Finset.notMem_erase a _
  exact ⟨s₁, s₂, i₁, i₂, f₁, f₂,
    fun h => ha2 (h ▸ (h₁ ▸ Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩)), honly⟩

/-- **The standard orientation of a sphere.**  A triangulation by the boundary of a simplex with
at least three vertices has the orientation in which the facet opposite to the vertex `a` has
the sign `(-1) ^ a`. -/
theorem Orientation.exists_sign_eq_neg_one_pow_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) :
    ∃ o : (TriangulationB.ofHomeomorph K e).Orientation (n + 1),
      ∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (a : Fin (n + 3)), a ∉ s.1 →
        o.sign s = (-1) ^ (a : ℕ) := by
  have hε : ∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (a : Fin (n + 3)), a ∉ s.1 →
      (-1 : ℤˣ) ^ (∑ x ∈ Finset.univ \ s.1, (x : ℕ)) = (-1) ^ (a : ℕ) := by
    intro s a ha
    rw [Simplex.eq_erase_of_simplexBoundary n K e s ha,
      Finset.sdiff_erase_self (Finset.mem_univ _), Finset.sum_singleton]
  obtain ⟨o, ho⟩ : ∃ o : (TriangulationB.ofHomeomorph K e).Orientation (n + 1),
      ∀ s, o.sign s = (-1 : ℤˣ) ^ (∑ x ∈ Finset.univ \ s.1, (x : ℕ)) := by
    refine (Orientation.exists_sign_eq_iff _).2 fun t => ?_
    obtain ⟨a, b, hab, ht⟩ := Simplex.eq_erase_erase_of_simplexBoundary n K e t
    obtain ⟨s₁, h₁⟩ := Simplex.exists_eq_erase_of_simplexBoundary n K hK e b
    obtain ⟨s₂, h₂⟩ := Simplex.exists_eq_erase_of_simplexBoundary n K hK e a
    obtain ⟨⟨i₁, i₂, e₁, e₂, f₁, f₂⟩, honly⟩ :=
      Simplex.exists_face_eq_of_simplexBoundary n K e hab t ht s₁ s₂ h₁ h₂
    have hb1 : b ∉ s₁.1 := h₁ ▸ Finset.notMem_erase b _
    have ha2 : a ∉ s₂.1 := h₂ ▸ Finset.notMem_erase a _
    have hne : s₁ ≠ s₂ := fun h => ha2 (h ▸ (h₁ ▸ Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩))
    rw [Simplex.sum_ite_face_eq_add (fun s => (((-1 : ℤˣ) ^ (∑ x ∈ Finset.univ \ s.1, (x : ℕ)) :
      ℤˣ) : ℤ)) t s₁ s₂ i₁ i₂ f₁ f₂ hne honly, hε s₁ b hb1, hε s₂ a ha2, e₁, ← e₂]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_mul, pow_succ]
    ring
  exact ⟨o, fun s a ha => (ho s).trans (hε s a ha)⟩

/-- **A sphere has exactly two orientations.**  Every orientation of a triangulation by the
boundary of a simplex with at least three vertices is the standard one or its opposite. -/
theorem Orientation.sign_eq_or_of_simplexBoundary (n : ℕ)
    (K : AbstractSimplicialComplex (Fin (n + 3)))
    (hK : ∀ s : Finset (Fin (n + 3)), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation (n + 1)) :
    (∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (a : Fin (n + 3)), a ∉ s.1 →
        o.sign s = (-1) ^ (a : ℕ)) ∨
      ∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (a : Fin (n + 3)), a ∉ s.1 →
        o.sign s = -(-1) ^ (a : ℕ) := by
  have hkey : ∀ (a b : Fin (n + 3)), a < b →
      ∀ s₁ s₂ : (TriangulationB.ofHomeomorph K e).Simplex (n + 1), b ∉ s₁.1 → a ∉ s₂.1 →
        o.sign s₁ * (-1) ^ (b : ℕ) = o.sign s₂ * (-1) ^ (a : ℕ) := by
    intro a b hab s₁ s₂ hb1 ha2
    have h₁ := Simplex.eq_erase_of_simplexBoundary n K e s₁ hb1
    have h₂ := Simplex.eq_erase_of_simplexBoundary n K e s₂ ha2
    obtain ⟨t, ht⟩ := Simplex.exists_eq_erase_erase_of_simplexBoundary n K hK e hab.ne
    obtain ⟨⟨i₁, i₂, e₁, e₂, f₁, f₂⟩, honly⟩ :=
      Simplex.exists_face_eq_of_simplexBoundary n K e hab t ht s₁ s₂ h₁ h₂
    have hne : s₁ ≠ s₂ := fun h => ha2 (h ▸ (h₁ ▸ Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ _⟩))
    have h := o.sign_add_sign_eq_zero_of_common_face t s₁ s₂ i₁ i₂ f₁ f₂ hne honly
    rw [e₁] at h
    have hx : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    have hy : ((-1 : ℤ) ^ (i₂ : ℕ)) * (-1) ^ (i₂ : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, ← e₂, pow_succ]
    linear_combination (-((-1 : ℤ) ^ (a : ℕ) * (-1) ^ (i₂ : ℕ))) * h +
      ((-1 : ℤ) ^ (i₂ : ℕ) * ((o.sign s₁ : ℤˣ) : ℤ)) * hx +
      ((-1 : ℤ) ^ (a : ℕ) * ((o.sign s₂ : ℤˣ) : ℤ)) * hy
  obtain ⟨s₀, h₀⟩ := Simplex.exists_eq_erase_of_simplexBoundary n K hK e 0
  have h0 : (0 : Fin (n + 3)) ∉ s₀.1 := h₀ ▸ Finset.notMem_erase _ _
  have hall : ∀ (s : (TriangulationB.ofHomeomorph K e).Simplex (n + 1)) (a : Fin (n + 3)),
      a ∉ s.1 → o.sign s * (-1) ^ (a : ℕ) = o.sign s₀ := by
    intro s a ha
    by_cases ha0 : a = 0
    · subst ha0
      have : s = s₀ := Subtype.ext
        ((Simplex.eq_erase_of_simplexBoundary n K e s ha).trans h₀.symm)
      rw [this]
      simp
    · have hpos : (0 : Fin (n + 3)) < a := Fin.pos_of_ne_zero ha0
      have := hkey 0 a hpos s s₀ ha h0
      rw [this]
      simp
  have hsq : ∀ a : Fin (n + 3), ((-1 : ℤˣ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by
    intro a
    rw [← mul_pow]
    simp
  rcases Int.units_eq_one_or (o.sign s₀) with h1 | h1
  · left
    intro s a ha
    have := hall s a ha
    rw [h1] at this
    calc o.sign s = o.sign s * ((-1) ^ (a : ℕ) * (-1) ^ (a : ℕ)) := by rw [hsq, mul_one]
      _ = (-1) ^ (a : ℕ) := by rw [← mul_assoc, this, one_mul]
  · right
    intro s a ha
    have := hall s a ha
    rw [h1] at this
    calc o.sign s = o.sign s * ((-1) ^ (a : ℕ) * (-1) ^ (a : ℕ)) := by rw [hsq, mul_one]
      _ = -(-1) ^ (a : ℕ) := by rw [← mul_assoc, this, neg_one_mul]

/-- The boundary of a simplex of dimension at least `2`, a sphere of dimension at least `1`,
has the orientation in which the facet opposite to the vertex `a` has the sign `(-1) ^ a`. -/
theorem Orientation.exists_sign_eq_neg_one_pow_simplexBoundary (n : ℕ) :
    ∃ o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1),
      ∀ (s : (TriangulationB.simplexBoundaryB (n + 1)).Simplex (n + 1)) (a : Fin (n + 3)),
        a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ) :=
  Orientation.exists_sign_eq_neg_one_pow_of_simplexBoundary n
    (AbstractSimplicialComplex.simplexBoundaryB (n + 1)) (fun _ => Iff.rfl) (Homeomorph.refl _)

/-- The boundary of a simplex of dimension at least `2` has exactly two orientations: the
standard one and its opposite. -/
theorem Orientation.sign_eq_or_simplexBoundary (n : ℕ)
    (o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1)) :
    (∀ (s : (TriangulationB.simplexBoundaryB (n + 1)).Simplex (n + 1)) (a : Fin (n + 3)),
        a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ)) ∨
      ∀ (s : (TriangulationB.simplexBoundaryB (n + 1)).Simplex (n + 1)) (a : Fin (n + 3)),
        a ∉ s.1 → o.sign s = -(-1) ^ (a : ℕ) :=
  Orientation.sign_eq_or_of_simplexBoundary n
    (AbstractSimplicialComplex.simplexBoundaryB (n + 1)) (fun _ => Iff.rfl) (Homeomorph.refl _) o

/-- **The sphere as an oriented manifold.** In every dimension the sphere has an oriented
triangulation whose signed sum of simplices is a fundamental cycle of its standard orientation. -/
theorem Orientation.exists_isFundamentalCycle_sphere (n : ℕ) :
    ∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (o : T.Orientation n),
      Manifold.IsFundamentalCycle (Manifold.sphereOrientation n) o.singularChain :=
  ⟨_, _, Manifold.isFundamentalCycle_sphereTriangulation n⟩

end SimplexBoundary

section ProjectivePlane

/-- The ten triangles of the projective plane with six vertices: the five triangles `i, i+1, i+2` of
a Möbius strip, for `i` modulo `5`, and the cone with apex `5` over its boundary. -/
def projectivePlaneTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}, {0, 1, 4},
    {0, 2, 5}, {1, 3, 5}, {2, 4, 5}, {0, 3, 5}, {1, 4, 5}}

/-- The projective plane with six vertices as a simplicial complex. -/
def projectivePlane : AbstractSimplicialComplex (Fin 6) where
  faces := {s | s.Nonempty ∧ ∃ f ∈ projectivePlaneTriangles, s ⊆ f}
  isRelLowerSet_faces := fun _ ⟨hs, f, hf, hsf⟩ => ⟨hs, fun _ hts ht => ⟨ht, f, hf, hts.trans hsf⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by revert v; decide⟩

/-- Every edge of the projective plane lies in exactly two triangles. -/
theorem card_projectivePlaneTriangles (s : Finset (Fin 6)) (hs : s.card = 2) :
    (projectivePlaneTriangles.filter (s ⊆ ·)).card = 2 := by
  revert s
  decide

/-- **The projective plane has no orientation**, though every edge lies in exactly two triangles:
around the Möbius strip the sign changes five times. -/
theorem Orientation.isEmpty_projectivePlane :
    IsEmpty ((TriangulationB.ofHomeomorph projectivePlane (Homeomorph.refl _)).Orientation 2) := by
  refine ⟨fun o => ?_⟩
  let T := TriangulationB.ofHomeomorph projectivePlane (Homeomorph.refl _)
  have hmem (f : Finset (Fin 6)) (hf : f ∈ projectivePlaneTriangles) :
      f ∈ projectivePlane.faces ∧ f.card = 2 + 1 :=
    ⟨⟨by revert f; decide, f, hf, Finset.Subset.refl f⟩, by revert f; decide⟩
  let ε (f : Finset (Fin 6)) (hf : f ∈ projectivePlaneTriangles) : ℤ :=
    ((o.sign ⟨f, hmem f hf⟩ : ℤˣ) : ℤ)
  -- two triangles `f` and `g` that meet in the edge opposite to the vertex `v` of `f` and to the
  -- vertex `w` of `g`, the numbers of smaller vertices being both even or both odd
  have key (f g : Finset (Fin 6)) (v w : Fin 6) (hf : f ∈ projectivePlaneTriangles)
      (hg : g ∈ projectivePlaneTriangles) (h : v ∈ f ∧ w ∈ g ∧ f ≠ g ∧ f.erase v = g.erase w ∧
        (-1 : ℤ) ^ (f.filter (· < v)).card = (-1) ^ (g.filter (· < w)).card ∧
        ∀ s ∈ projectivePlaneTriangles, f.erase v ⊆ s → s = f ∨ s = g) : ε f hf = -ε g hg := by
    obtain ⟨hv, hw, hne, h, hs, honly⟩ := h
    let F : T.Simplex 2 := ⟨f, hmem f hf⟩
    let G : T.Simplex 2 := ⟨g, hmem g hg⟩
    obtain ⟨i, hi⟩ := F.exists_vertex_eq hv
    obtain ⟨j, hj⟩ := G.exists_vertex_eq hw
    have h1 := o.sign_add_sign_eq_zero_of_common_face (F.face i) F G i j rfl
      (Subtype.ext (by
        show g.erase (G.vertex j) = f.erase (F.vertex i)
        rw [hi, hj, h])) (fun h => hne (congrArg Subtype.val h)) fun s k hs => ?_
    · rw [F.coe_eq_card_filter_lt i, G.coe_eq_card_filter_lt j, hi, hj] at h1
      have h2 : (-1 : ℤ) ^ (f.filter (· < v)).card * (ε f hf + ε g hg) = 0 := by
        rw [mul_add]
        nth_rw 2 [hs]
        exact h1
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2).resolve_left (by simp))
    · obtain ⟨⟨-, q, hq, hsq⟩, hc⟩ := s.2
      have hs1 : s.1 = q := Finset.eq_of_subset_of_card_le hsq ((hmem q hq).2.trans hc.symm).le
      have hsub : f.erase v ⊆ s.1 := by
        have : s.1.erase (s.vertex k) = f.erase v := hi ▸ congrArg Subtype.val hs
        exact this ▸ Finset.erase_subset _ _
      exact (honly s.1 (hs1 ▸ hq) hsub).imp Subtype.ext Subtype.ext
  have h0 := key {0, 1, 2} {1, 2, 3} 0 3 (by decide) (by decide) (by decide)
  have h1 := key {1, 2, 3} {2, 3, 4} 1 4 (by decide) (by decide) (by decide)
  have h2 := key {2, 3, 4} {0, 3, 4} 2 0 (by decide) (by decide) (by decide)
  have h3 := key {0, 3, 4} {0, 1, 4} 3 1 (by decide) (by decide) (by decide)
  have h4 := key {0, 1, 4} {0, 1, 2} 4 2 (by decide) (by decide) (by decide)
  have h5 : ε {0, 1, 2} (by decide) ≠ 0 := Units.ne_zero _
  omega

end ProjectivePlane

end TriangulationB
