/-
Tests for the re-indexing action on indexed ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.Reindex
import Canon.Surface.IdealTriangulation.Indexed.Sanity

/-!
# Tests for `IndexedIdealTriangulations.reindex`

* Values: on the class of a triangulation `T` with edges labelled by `Fin n`, re-indexing by
  `σ` gives the class of the triangulation with the same faces whose edge labelled `i` is the
  edge of `T` labelled `σ i`, and the class of every triangulation with these labelled edges.
  The class of `T'` is the re-indexed class exactly when an isotopy carries the edge `σ i` of
  `T` onto the edge `i` of `T'` for every `i`.
* Laws of a right action: the identity permutation fixes every element, and re-indexing by `τ`
  and then by `σ` is re-indexing by `τ * σ`.  Re-indexing is a bijection of `Λ(S)` that keeps
  the number of edges.
* The classes with a number of edges other than `n` are fixed.
* The action is not trivial, and it is not a left action: in the disjoint union of two
  triangles, with the six sides labelled, exchanging the labels of the two triangles changes the
  element, and for two transpositions `σ`, `τ` the element `σ(τ(λ))` is not `(σ τ)(λ)`.
* On the once-punctured torus cut into two triangles, with edges `0, 1, 2`, the re-indexed
  element is again a triangulation by these two triangles with three interior edges.
-/

namespace IndexedIdealTriangulationsReindexSanity

open Surface Surface.IdealTriangulation Surface.IdealTriangulationMovesSanity
open IndexedIdealTriangulations IndexedIdealTriangulationsSanity

section General

variable {S : Type*} [TopologicalSpace S]

/-- The edge `e` of a triangulation with renamed edges is the edge with the old name. -/
theorem relabel_edgeSet_symm {F E E' : Type*} (T : IdealTriangulation S F E) (φ : E ≃ E')
    (e : E') : (T.relabel φ).edgeSet e = T.edgeSet (φ.symm e) := by
  have h := T.relabel_edgeSet φ (φ.symm e)
  rwa [Equiv.apply_symm_apply] at h

/-- On the class of a triangulation with edges labelled by `Fin n`, re-indexing by `σ` is the
class of the triangulation with the edge `e` renamed `σ⁻¹ e`. -/
theorem reindex_mk {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (T : IdealTriangulation S (Fin m) (Fin n)) : reindex σ (mk T) = mk (T.relabel σ.symm) := by
  change Quot.mk _ (IndexedIdealTriangulation.reindex σ ⟨n, m, T⟩) = _
  have h : IndexedIdealTriangulation.reindex σ ⟨n, m, T⟩ =
      ⟨n, m, T.relabel ((finCongr rfl).trans σ.symm)⟩ := dif_pos rfl
  rw [h]
  rfl

/-- The re-indexed element keeps the faces and the edges, and its edge labelled `i` is the edge
labelled `σ i`: it is the class of a triangulation with the same face maps, whose side `k` of
the face `f` has the label `σ⁻¹ (T.side f k)`, and whose edge `i` is the edge `σ i` of `T`. -/
theorem exists_reindex_mk {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (T : IdealTriangulation S (Fin m) (Fin n)) :
    ∃ T' : IdealTriangulation S (Fin m) (Fin n), reindex σ (mk T) = mk T' ∧
      (∀ f x, T'.faceMap f x = T.faceMap f x) ∧ (∀ f k, T'.side f k = σ.symm (T.side f k)) ∧
      ∀ i, T'.edgeSet i = T.edgeSet (σ i) :=
  ⟨T.relabel σ.symm, reindex_mk σ T, fun _ _ => rfl, fun _ _ => rfl,
    fun i => relabel_edgeSet_symm T σ.symm i⟩

/-- The class of `T'` is the class of `T` re-indexed by `σ` exactly when a homeomorphism
isotopic to the identity carries, for every label `i`, the edge `σ i` of `T` onto the edge `i`
of `T'`. -/
theorem reindex_mk_eq_mk_iff {n m m' : ℕ} (σ : Equiv.Perm (Fin n))
    (T : IdealTriangulation S (Fin m) (Fin n)) (T' : IdealTriangulation S (Fin m') (Fin n)) :
    reindex σ (mk T) = mk T' ↔ ∃ g : S ≃ₜ S, Homeomorph.IsotopicB (Homeomorph.refl S) g ∧
      ∀ i, g '' T.edgeSet (σ i) = T'.edgeSet i := by
  rw [reindex_mk, mk_eq_mk_iff]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun i => ?_⟩
    have h := he i
    rwa [relabel_edgeSet_symm, Equiv.symm_symm] at h
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun i => ?_⟩
    rw [relabel_edgeSet_symm, Equiv.symm_symm]
    exact he i

/-- Every triangulation whose edge labelled `i` is the edge of `T` labelled `σ i` represents the
class of `T` re-indexed by `σ`. -/
theorem reindex_mk_eq_mk_of_edgeSet_eq {n m m' : ℕ} (σ : Equiv.Perm (Fin n))
    (T : IdealTriangulation S (Fin m) (Fin n)) (T' : IdealTriangulation S (Fin m') (Fin n))
    (h : ∀ i, T'.edgeSet i = T.edgeSet (σ i)) : reindex σ (mk T) = mk T' :=
  (reindex_mk_eq_mk_iff σ T T').2
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun i => by simpa using (h i).symm⟩

/-- Re-indexing by a permutation of `Fin n` fixes the class of a triangulation whose number of
edges is not `n`. -/
theorem reindex_mk_of_ne {n n' m : ℕ} (σ : Equiv.Perm (Fin n))
    (T : IdealTriangulation S (Fin m) (Fin n')) (h : n' ≠ n) : reindex σ (mk T) = mk T := by
  change Quot.mk _ (IndexedIdealTriangulation.reindex σ ⟨n', m, T⟩) = _
  have h' : IndexedIdealTriangulation.reindex σ ⟨n', m, T⟩ = ⟨n', m, T⟩ := dif_neg h
  rw [h']
  rfl

/-- The identity permutation fixes every element of `Λ(S)`. -/
theorem reindex_one {n : ℕ} (l : IndexedIdealTriangulations S) :
    reindex (1 : Equiv.Perm (Fin n)) l = l := by
  induction l using Quot.ind with
  | _ a =>
    obtain ⟨k, m, T⟩ := a
    by_cases hk : k = n
    · subst hk
      exact reindex_mk_eq_mk_of_edgeSet_eq 1 T T fun _ => rfl
    · exact reindex_mk_of_ne 1 T hk

/-- The action is on the right: re-indexing by `τ` and then by `σ` is re-indexing by the
product `τ * σ`, the permutation `i ↦ τ (σ i)`. -/
theorem reindex_reindex {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (l : IndexedIdealTriangulations S) :
    reindex σ (reindex τ l) = reindex (τ * σ) l := by
  induction l using Quot.ind with
  | _ a =>
    obtain ⟨k, m, T⟩ := a
    by_cases hk : k = n
    · subst hk
      change reindex σ (reindex τ (mk T)) = reindex (τ * σ) (mk T)
      rw [reindex_mk τ T, reindex_mk σ, reindex_mk (τ * σ) T]
      refine mk_eq_mk_of_edgeSet_eq _ _ fun e => ?_
      rw [relabel_edgeSet_symm, relabel_edgeSet_symm, relabel_edgeSet_symm]
      rfl
    · change reindex σ (reindex τ (mk T)) = reindex (τ * σ) (mk T)
      rw [reindex_mk_of_ne τ T hk, reindex_mk_of_ne σ T hk, reindex_mk_of_ne (τ * σ) T hk]

/-- Re-indexing by `σ` is a bijection of `Λ(S)`, with inverse the re-indexing by `σ⁻¹`. -/
theorem reindex_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (reindex (S := S) σ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨reindex σ⁻¹, fun l => ?_, fun l => ?_⟩
  · rw [reindex_reindex, mul_inv_cancel, reindex_one]
  · rw [reindex_reindex, inv_mul_cancel, reindex_one]

/-- Re-indexing keeps the number of edges: an element is the class of a triangulation with `k`
edges exactly when its re-indexed element is. -/
theorem exists_mk_eq_reindex_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (l : IndexedIdealTriangulations S) (k : ℕ) :
    (∃ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)), mk T = reindex σ l) ↔
      ∃ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)), mk T = l := by
  have key : ∀ (τ : Equiv.Perm (Fin n)) (l' : IndexedIdealTriangulations S),
      (∃ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)), mk T = l') →
        ∃ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)), mk T = reindex τ l' := by
    rintro τ _ ⟨m, T, rfl⟩
    by_cases hk : k = n
    · subst hk
      exact ⟨m, T.relabel τ.symm, (reindex_mk τ T).symm⟩
    · exact ⟨m, T, (reindex_mk_of_ne τ T hk).symm⟩
  refine ⟨fun h => ?_, key σ l⟩
  have h2 := key σ⁻¹ _ h
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h2

end General

/-! ### The action is not trivial and is not a left action -/

/-- Re-indexing can change the element: in the disjoint union of two triangles with the six
sides labelled, the permutation of the labels that exchanges the two triangles does. -/
theorem exists_reindex_ne :
    ∃ (S : Type) (_ : TopologicalSpace S) (n : ℕ) (σ : Equiv.Perm (Fin n))
      (l : IndexedIdealTriangulations S), reindex σ l ≠ l := by
  obtain ⟨S, _, n, m, T, σ, h⟩ := exists_mk_relabel_ne_mk
  refine ⟨S, inferInstance, n, σ.symm, mk T, ?_⟩
  rw [reindex_mk, Equiv.symm_symm]
  exact h

/-- A homeomorphism of the disjoint union of two triangles that is isotopic to the identity
cannot carry an edge of one triangle onto an edge of the other. -/
theorem fst_eq_of_image_edgeSet_twoTriangles
    {g : IdealRealization twoSide ≃ₜ IdealRealization twoSide}
    (hg : Homeomorph.IsotopicB (Homeomorph.refl _) g) {p q : Fin 2 × Fin 3}
    (h : g '' twoTriangles.edgeSet p = twoTriangles.edgeSet q) : p.1 = q.1 := by
  obtain ⟨x, hx⟩ := twoTriangles.edgeSet_nonempty p
  have hy : g x ∈ twoTriangles.edgeSet q := h ▸ Set.mem_image_of_mem g hx
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
  let γ : Path x (g x) := ⟨⟨fun t => G (t, x), by fun_prop⟩, h0 x, h1 x⟩
  have hc : twoIndex (γ 0) = twoIndex (γ 1) :=
    PreconnectedSpace.constant inferInstance (continuous_twoIndex.comp γ.continuous)
  rw [γ.source, γ.target, twoIndex_of_mem_edgeSet (f := p.1) (k := p.2) hx,
    twoIndex_of_mem_edgeSet (f := q.1) (k := q.2) hy] at hc
  exact hc

/-- The action is not a left action: in the disjoint union of two triangles with the six sides
labelled, there are transpositions `σ` and `τ` of the labels for which re-indexing by `τ` and
then by `σ` is not re-indexing by `σ * τ`. -/
theorem exists_reindex_reindex_ne :
    ∃ (S : Type) (_ : TopologicalSpace S) (n : ℕ) (σ τ : Equiv.Perm (Fin n))
      (l : IndexedIdealTriangulations S), reindex σ (reindex τ l) ≠ reindex (σ * τ) l := by
  obtain ⟨φ⟩ : Nonempty (Fin 2 × Fin 3 ≃ Fin 6) := ⟨finProdFinEquiv⟩
  have hab : φ (1, 0) ≠ φ (0, 1) := fun h => absurd (φ.injective h) (by decide)
  have hac : φ (1, 0) ≠ φ (0, 0) := fun h => absurd (φ.injective h) (by decide)
  have hbc : φ (0, 1) ≠ φ (0, 0) := fun h => absurd (φ.injective h) (by decide)
  refine ⟨IdealRealization twoSide, inferInstance, 6, Equiv.swap (φ (0, 0)) (φ (1, 0)),
    Equiv.swap (φ (0, 0)) (φ (0, 1)), mk (twoTriangles.relabel φ), fun h => ?_⟩
  rw [reindex_reindex, reindex_mk, reindex_mk, mk_eq_mk_iff] at h
  obtain ⟨g, hg, he⟩ := h
  have h0 := he (φ (0, 0))
  rw [relabel_edgeSet_symm, relabel_edgeSet_symm, relabel_edgeSet_symm, relabel_edgeSet_symm,
    Equiv.symm_symm, Equiv.symm_symm, Equiv.refl_apply] at h0
  have h1 : (Equiv.swap (φ (0, 0)) (φ (0, 1)) * Equiv.swap (φ (0, 0)) (φ (1, 0))) (φ (0, 0)) =
      φ (1, 0) := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab]
  have h2 : (Equiv.swap (φ (0, 0)) (φ (1, 0)) * Equiv.swap (φ (0, 0)) (φ (0, 1))) (φ (0, 0)) =
      φ (0, 1) := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hab.symm]
  rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
  exact absurd (fst_eq_of_image_edgeSet_twoTriangles hg h0) (by decide)

/-! ### A punctured surface -/

/-- On the once-punctured torus, glued from two triangles whose sides carry the labels `0, 1, 2`,
the triangulation by these two triangles re-indexed by a permutation `σ` is the class of a
triangulation by the same two triangles, in which the side `k` of each triangle has the label
`σ⁻¹ k`; it has three edges, none of them a boundary edge, and its edge `i` is the old edge
`σ i`. -/
theorem exists_reindex_puncturedTorus (σ : Equiv.Perm (Fin 3)) :
    ∃ T T' : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      (∀ f k, T.side f k = k) ∧ reindex σ (mk T) = mk T' ∧
        (∀ f x, T'.faceMap f x = T.faceMap f x) ∧ (∀ f k, T'.side f k = σ.symm k) ∧
        (∀ e, ¬ T'.IsBoundaryEdge e) ∧ ∀ i, T'.edgeSet i = T.edgeSet (σ i) := by
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_reindex_mk σ
    (ofSide (fun (_ : Fin 2) (k : Fin 3) => k) (fun e => ⟨0, e, rfl⟩)
      (by unfold SideLeTwo; decide))
  refine ⟨_, T', fun _ _ => rfl, h1, h2, h3, ?_, h4⟩
  rintro e ⟨p, -, hp⟩
  have h0 : ((0 : Fin 2), σ e) = p :=
    hp (0, σ e) ((h3 0 (σ e)).trans (σ.symm_apply_apply e))
  have h1 : ((1 : Fin 2), σ e) = p :=
    hp (1, σ e) ((h3 1 (σ e)).trans (σ.symm_apply_apply e))
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst (h0.trans h1.symm)
  exact absurd h01 (by decide)

end IndexedIdealTriangulationsReindexSanity
