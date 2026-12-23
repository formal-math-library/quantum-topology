/-
Tests for polyhedra cut along normal surfaces.
-/
import Canon.Published3.NormalSurface.Admissible.Sanity
import Canon.Published3.NormalSurface.CutPolyhedron

/-!
# Tests for polyhedra cut along normal surfaces

* The vectors of normal discs are those with at most one square type in each tetrahedron and no
  octagon.
* For an admissible vector two tetrahedra with a common face have equally many arcs around each of
  its corners.  The link of a vertex of two tetrahedra with a common face is admissible, and the
  half of it in one of the tetrahedra is not.
* In a triangulated manifold the admissible vectors are those of the normal surfaces of the gluing
  of the tetrahedra along their common faces.
* Cut along the empty surface the polyhedron stays whole.  A tetrahedron cut along a triangle, and
  along a square.
-/

namespace Published3.CutPolyhedronTest

open NormalSurfaces TetrahedralGluing Set Function

variable {τ : Type} {N : ℕ}

/-- Property. The quadrilateral conditions on the first seven entries, and no octagons. -/
theorem isNormalDiscVector_iff {n : ℕ} (x : Fin n × Fin 10 → ℕ) :
    IsNormalDiscVector x ↔ HasOneSquareType (fun p => x (p.1, p.2.castLE (by norm_num))) ∧
      ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0 := by
  refine ⟨fun h => ⟨fun t k l hk hl hxk hxl => ?_, h.octagon⟩, fun ⟨h, ho⟩ =>
    ⟨fun t k l hk hl hkl => ?_, ho⟩⟩
  · by_contra hkl
    rcases h.compatible t (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
      (by simpa [Fin.ext_iff] using hkl) with h0 | h0
    exacts [hxk h0, hxl h0]
  · by_contra hx
    rw [not_or] at hx
    have hk7 : k.val < 7 := not_le.1 fun e => hx.1 (ho t k e)
    have hl7 : l.val < 7 := not_le.1 fun e => hx.2 (ho t l e)
    exact hkl (Fin.ext (congrArg Fin.val
      (h t ⟨k, hk7⟩ ⟨l, hl7⟩ hk hl hx.1 hx.2) :))

/-- Property. An admissible vector satisfies the matching conditions: if two tetrahedra have a
common face, they have equally many arcs around each of its corners. -/
theorem matching {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ} (h : IsAdmissibleVector V x)
    {t u : τ} {a : Fin 4} (σ : Equiv.Perm (Fin 4)) (hσ : ∀ b, b ≠ a → V t b = V u (σ b))
    {b : Fin 4} (hb : b ≠ a) : arcSum x (t, a) b = arcSum x (u, σ a) (σ b) := by
  have corners : ∀ a b : Fin 4, ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by decide
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ := corners a b
  have key : ∀ p q : Fin 4, p ≠ a → q ≠ a → p ≠ q →
      arcSum x (t, a) p + arcSum x (t, a) q =
        arcSum x (u, σ a) (σ p) + arcSum x (u, σ a) (σ q) := by
    intro p q hp hq hpq
    have h1 := h.edgeGaps_eq t u p q (σ p) (σ q) (hσ p hp) (hσ q hq)
    have hpq' : σ p ≠ σ q := fun e => hpq (σ.injective e)
    rw [edgeGaps, edgeGaps, dif_neg hpq, dif_neg hpq',
      edgeCount_eq x ⟨(t, p, q), hpq⟩ (c := a) hp.symm hq.symm,
      edgeCount_eq x ⟨(u, σ p, σ q), hpq'⟩ (c := σ a) (fun e => hp (σ.injective e).symm)
        (fun e => hq (σ.injective e).symm)] at h1
    simpa using h1
  have h1 := key b c hb hca hcb.symm
  have h2 := key b d hb hda hdb.symm
  have h3 := key c d hca hda hcd
  omega

/-- Two tetrahedra with a common face. -/
def twoTetrahedra : Fin 2 → Fin 4 → Fin 5 := ![![0, 1, 2, 3], ![1, 2, 3, 4]]

/-- Example. The link of the vertex `1`: a triangle at the corner `1` of the first tetrahedron and
one at the corner `0` of the second. -/
theorem isAdmissibleVector_link : IsAdmissibleVector twoTetrahedra
    (fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0) where
  numbers := ⟨by unfold IsCompatible NormalSurface.IsMiddleType; decide, by decide⟩
  label_injective := by decide
  eq_of_range_eq t u h := by
    have h0 : ∀ t, t = 0 ↔ (0 : Fin 5) ∈ range (twoTetrahedra t) := by decide
    have h1 := h0 t
    rw [h, ← h0 u] at h1
    omega
  edgeGaps_eq := by decide +kernel

/-- Non-example. Without the triangle in the second tetrahedron. -/
theorem not_isAdmissibleVector : ¬ IsAdmissibleVector twoTetrahedra
    (fun p => if p = (0, 1) then 1 else 0) := fun h =>
  absurd (h.edgeGaps_eq 0 1 1 2 0 1 rfl rfl) (by decide)

/-- Non-example. Squares of two types in one tetrahedron. -/
theorem not_isNormalDiscVector : ¬ IsNormalDiscVector (fun p : Fin 1 × Fin 10 =>
    if p = (0, 4) ∨ p = (0, 5) then 1 else 0) := fun h =>
  absurd (h.compatible 0 4 5) (by unfold NormalSurface.IsMiddleType; decide)

/-- Value. Cut along the empty surface the polyhedron stays whole. -/
theorem cutPolyhedron_zero (V : τ → Fin 4 → Fin N) : cutPolyhedron V 0 =
    ⋃ t, convexHull ℝ (range fun b => (Pi.single (V t b) 1 : Fin N → ℝ)) := by
  refine iUnion_congr fun t => ?_
  have h : range (fun b => (Pi.single (V t b) 1 : Fin N → ℝ)) =
      Retriangulate.placeMap V t '' range fun b : Fin 4 => (Pi.single b 1 : Fin 4 → ℝ) := by
    rw [← range_comp]
    congr 1
    funext b
    simp [Retriangulate.placeMap, Pi.single_apply]
  rw [h, ← (Retriangulate.placeMap V t).image_convexHull, convexHull_rangle_single_eq_stdSimplex]
  have h0 : flatBand (0 : τ × Fin 10 → ℕ) t {r | |r| < 1 / 4} = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨k, j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  rw [h0, compl_empty, image_univ]
  exact (image_eq_range _ _).symm

/-- The points that are left of one tetrahedron. -/
theorem mem_cutPolyhedron_iff {x : Unit × Fin 10 → ℕ} {y : Fin 4 → ℝ} :
    y ∈ cutPolyhedron (fun _ : Unit => (id : Fin 4 → Fin 4)) x ↔ y ∈ stdSimplex ℝ (Fin 4) ∧
      ∀ (k : Fin 7) (j : ℕ), j < x ((), k.castLE (by norm_num)) →
        1 / 4 ≤ |∑ b, y b * discWeight x () k b - (j + 1)| := by
  have hp : ∀ z : Fin 4 → ℝ,
      Retriangulate.placeMap (fun _ : Unit => (id : Fin 4 → Fin 4)) () z = z := fun z => by
    funext b
    simp [Retriangulate.placeMap, Pi.single_apply]
  simp only [cutPolyhedron, Retriangulate.cutComplement, mem_iUnion, mem_image, hp]
  constructor
  · rintro ⟨⟨⟩, z, hz, rfl⟩
    refine ⟨z.2, fun k j hj => not_lt.1 fun hlt => hz ⟨k, j, hj, ?_⟩⟩
    rw [discLevel_eq_sum]
    exact hlt
  · rintro ⟨hy, h⟩
    refine ⟨(), ⟨y, hy⟩, ?_, rfl⟩
    rintro ⟨k, j, hj, hlt⟩
    rw [discLevel_eq_sum] at hlt
    exact absurd (h k j hj) (not_le.2 hlt)

/-- The points that are left of one tetrahedron with one disc. -/
theorem mem_cutPolyhedron_single_iff (k : Fin 7) {y : Fin 4 → ℝ} :
    y ∈ cutPolyhedron (fun _ : Unit => (id : Fin 4 → Fin 4))
        (Pi.single ((), k.castLE (by norm_num)) 1) ↔ y ∈ stdSimplex ℝ (Fin 4) ∧
      1 / 4 ≤ |∑ b, y b * discWeight (Pi.single ((), k.castLE (by norm_num)) 1) () k b - 1| := by
  rw [mem_cutPolyhedron_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h l j hj => ?_⟩
  · simpa using h k 0 (by rw [Pi.single_eq_same]; exact one_pos)
  · have hl : l = k := by
      by_contra hlk
      rw [Pi.single_eq_of_ne fun e => hlk (by simpa [Fin.ext_iff] using e)] at hj
      exact Nat.not_lt_zero j hj
    subst hl
    rw [Pi.single_eq_same, Nat.lt_one_iff] at hj
    subst hj
    simpa using h

/-- Value. A tetrahedron cut along a triangle at its corner `0`. -/
theorem cutPolyhedron_triangle : cutPolyhedron (fun _ : Unit => (id : Fin 4 → Fin 4))
    (Pi.single ((), 0) 1) = {y | y ∈ stdSimplex ℝ (Fin 4) ∧ (y 0 ≤ 3 / 8 ∨ 5 / 8 ≤ y 0)} := by
  ext y
  refine (mem_cutPolyhedron_single_iff 0).trans (and_congr_right fun hy => ?_)
  have hsum : y 0 + y 1 + y 2 + y 3 = 1 := by
    rw [← hy.2, Fin.sum_univ_four]
  have hw : ∀ b, discWeight (Pi.single ((), (0 : Fin 7).castLE (by norm_num)) 1) () 0 b =
      ((if b = 0 then 0 else 2 : ℕ) : ℝ) := by
    have h : ∀ b, edgeGaps (Pi.single ((), 0) 1 : Unit × Fin 10 → ℕ) () 0 b =
        if b = 0 then 0 else 2 := by decide
    intro b
    rw [discWeight, dif_pos (by decide)]
    exact congrArg Nat.cast (h b)
  rw [Fin.sum_univ_four, hw, hw, hw, hw, le_abs]
  norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Value. A tetrahedron cut along a square that separates the corners `0` and `1` from the other
two. -/
theorem cutPolyhedron_square : cutPolyhedron (fun _ : Unit => (id : Fin 4 → Fin 4))
    (Pi.single ((), 4) 1) =
      {y | y ∈ stdSimplex ℝ (Fin 4) ∧ (y 0 + y 1 ≤ 3 / 8 ∨ 5 / 8 ≤ y 0 + y 1)} := by
  ext y
  refine (mem_cutPolyhedron_single_iff 4).trans (and_congr_right fun hy => ?_)
  have hsum : y 0 + y 1 + y 2 + y 3 = 1 := by
    rw [← hy.2, Fin.sum_univ_four]
  have hw : ∀ b, discWeight (Pi.single ((), (4 : Fin 7).castLE (by norm_num)) 1) () 4 b =
      ((if b = 0 ∨ b = 1 then 0 else 2 : ℕ) : ℝ) := by
    intro b
    rw [discWeight, dif_neg (by decide)]
    fin_cases b <;> simp [IsNearSide, triangles, squares] <;> norm_num
  rw [Fin.sum_univ_four, hw, hw, hw, hw, le_abs]
  norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-! ### Comparison with the normal surfaces of a gluing -/

/-- The arcs of triangles and squares. -/
theorem arcsAt_eq_arcSum {n : ℕ} {x : Fin n × Fin 10 → ℕ}
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) (t : Fin n) :
    ∀ a b : Fin 4, b ≠ a →
      arcsAt (fun p => x (p.1, p.2.castLE (by norm_num))) t a b = arcSum x (t, a) b := by
  have h7 := ho t 7 (by decide)
  have h8 := ho t 8 (by decide)
  have h9 := ho t 9 (by decide)
  have hk : ∀ a b : Fin 4, b ≠ a → (Finset.univ.filter fun k : Fin 7 =>
      4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k)) =
        Finset.univ.filter fun k : Fin 7 => 4 ≤ k.val ∧ a.val ^^^ b.val = k.val - 3 := by
    decide +kernel
  intro a b hab
  rw [arcsAt, hk a b hab, Finset.sum_filter, arcSum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | simp [_root_.NormalSurface.arcNumber, h7, h8, h9]

/-- The edge from the corner `p.2.1` to the corner `p.2.2` of the tetrahedron `p.1` lies in a face
that is glued to a face of the tetrahedron `q.1`, and becomes the edge from `q.2.1` to `q.2.2`. -/
def IsNextEdge {n : ℕ} (G : PartialGluing n) (p q : Fin n × Fin 4 × Fin 4) : Prop :=
  ∃ a d σ, G.pairing (p.1, a) = some ((q.1, d), σ) ∧ p.2.1 ≠ a ∧ p.2.2 ≠ a ∧
    q.2 = (σ p.2.1, σ p.2.2)

/-- Property. In a triangulated manifold, where the tetrahedra at an edge are joined through common
faces, these are the admissible vectors of the gluing of the tetrahedra along their common faces. -/
theorem isAdmissibleVector_iff {n N : ℕ} {G : PartialGluing n} {V : Fin n → Fin 4 → Fin N}
    {x : Fin n × Fin 10 → ℕ} (hV : ∀ t, Injective (V t))
    (hV' : ∀ t u, range (V t) = range (V u) → t = u)
    (hG : ∀ f g σ, G.pairing f = some (g, σ) → ∀ b, b ≠ f.2 → V f.1 b = V g.1 (σ b))
    (hE : ∀ t u b c b' c', b ≠ c → V t b = V u b' → V t c = V u c' →
      Relation.ReflTransGen (IsNextEdge G) (t, b, c) (u, b', c')) :
    IsAdmissibleVector V x ↔
      NormalSurface.IsAdmissible G (fun p => x (p.1, p.2.castLE (by norm_num))) ∧
        ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0 := by
  rw [NormalSurface.AdmissibleSanity.isAdmissible_iff]
  constructor
  · intro h
    obtain ⟨h1, ho⟩ := (isNormalDiscVector_iff x).1 h.numbers
    refine ⟨⟨fun t a u σ hp b hb => ?_, h1⟩, ho⟩
    have ha : σ a = u.2 := G.pairing_opposite _ _ _ hp
    rw [arcsAt_eq_arcSum ho t a b hb, arcsAt_eq_arcSum ho u.1 _ _ fun e => hb (σ.injective
      (e.trans ha.symm)), ← ha]
    exact matching h σ (hG _ _ _ hp) hb
  · rintro ⟨⟨hm, h1⟩, ho⟩
    refine ⟨(isNormalDiscVector_iff x).2 ⟨h1, ho⟩, hV, hV', fun t u b c b' c' hb hc => ?_⟩
    by_cases hbc : b = c
    · subst hbc
      rw [hV u (hb.symm.trans hc), edgeGaps, edgeGaps, dif_pos rfl, dif_pos rfl]
    · have key : ∀ q : Fin n × Fin 4 × Fin 4, Relation.ReflTransGen (IsNextEdge G) (t, b, c) q →
          q.2.1 ≠ q.2.2 ∧ edgeGaps x t b c = edgeGaps x q.1 q.2.1 q.2.2 := fun q hq => by
        induction hq with
        | refl => exact ⟨hbc, rfl⟩
        | @tail p q _ hpq ih =>
          obtain ⟨a, d, σ, hp, h2, h3, h4⟩ := hpq
          have ha : σ a = d := G.pairing_opposite _ _ _ hp
          have h5 : σ p.2.1 ≠ σ p.2.2 := σ.injective.ne ih.1
          have h6 : σ p.2.1 ≠ d := ha ▸ σ.injective.ne h2
          have h7 : σ p.2.2 ≠ d := ha ▸ σ.injective.ne h3
          rw [h4]
          refine ⟨h5, ih.2.trans ?_⟩
          have e1 := hm _ _ _ _ hp _ h2
          have e2 := hm _ _ _ _ hp _ h3
          rw [arcsAt_eq_arcSum ho _ _ _ h2, arcsAt_eq_arcSum ho _ _ _ h6] at e1
          rw [arcsAt_eq_arcSum ho _ _ _ h3, arcsAt_eq_arcSum ho _ _ _ h7] at e2
          rw [edgeGaps, edgeGaps, dif_neg ih.1, dif_neg h5, edgeCount_eq x _ h2.symm h3.symm,
            edgeCount_eq x ⟨(q.1, _, _), h5⟩ h6.symm h7.symm, e1, e2]
      exact (key _ (hE t u b c b' c' hbc hb hc)).2

end Published3.CutPolyhedronTest
