import Canon.QuantumTrace.SLn.NTriangulation
import Canon.Lemmas.QuantumTrace.SLn.CuttingEdge
import Canon.Lemmas.QuantumTrace.SLn.CuttingRange
import Canon.Lemmas.QuantumTrace.SLn.EdgeFormLink
import Canon.Lemmas.QuantumTrace.SLn.SmallVertexCount
import Canon.Lemmas.QuantumTrace.SLn.TorusDescent
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the `n`-triangulation and its quantum torus

The small vertices are counted on every triangulation, in terms of the faces and the edges and in
terms of Lê and Yu's rank; the quiver is computed on the triangle and on the square cut along a
diagonal, where the arrows of weight `1` along the diagonal cancel; the commutation rule of the
torus and the map induced by cutting the square into its two triangles are checked on generators,
and the image of a cutting map is spanned by the monomials with matched exponents; along every
interior edge of every triangulation there is the cut surface, with the source's values.
-/

noncomputable section

namespace Surface.NTriangulationSanity

open IdealTriangulation
open scoped Manifold

/-- A small vertex of the triangle from three numerals. -/
abbrev sv {n : ℕ} (i j k : Fin n) (h : (i : ℕ) + j + k = n := by decide) : SmallVertex n :=
  ⟨![i, j, k], h⟩

/-! ### The triangle -/

/-- The triangle has `(n + 1) (n + 2) / 2 - 3` small vertices: `3`, `7` and `12` for `n = 2, 3, 4`,
and none for `n = 1`. -/
theorem card_smallVertex :
    Fintype.card (SmallVertex 1) = 0 ∧ Fintype.card (SmallVertex 2) = 3 ∧
      Fintype.card (SmallVertex 3) = 7 ∧ Fintype.card (SmallVertex 4) = 12 := by
  decide

/-- Different barycentric coordinates give different points. -/
theorem point_injective {n : ℕ} : Function.Injective (SmallVertex.point (n := n)) := by
  intro b c h
  have hn : (n : ℝ) ≠ 0 := by
    have := (b.1 0).isLt
    exact_mod_cast (by omega : n ≠ 0)
  refine Subtype.ext (funext fun k => Fin.ext ?_)
  have hk := congrFun (congrArg Subtype.val h) k
  simp only [SmallVertex.point] at hk
  field_simp at hk
  exact_mod_cast hk

/-- The small vertex with the coordinates `b` has the barycentric coordinates `b k / n`. -/
theorem point_apply {n : ℕ} (b : SmallVertex n) (k : Fin 3) :
    (b.point : Fin 3 → ℝ) k = (b.1 k : ℝ) / n :=
  rfl

/-- The `3`-triangulation of the triangle has seven small vertices, six of them on the sides. -/
theorem ncard_smallVertices_triangle : (triangle.smallVertices 3).ncard = 7 := by
  have hinj : Function.Injective fun p : Unit × SmallVertex 3 => triangle.faceMap p.1 p.2.point := by
    rintro ⟨⟨⟩, b⟩ ⟨⟨⟩, c⟩ h
    exact Prod.ext rfl (point_injective (by simpa using h))
  rw [smallVertices, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  decide

/-- A small vertex with `b (k + 2) = 0` lies on the edge of the side `k`. -/
theorem mem_edgeSet_of_eq_zero {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) {n : ℕ} (f : F) (k : Fin 3) (b : SmallVertex n)
    (hb : (b.1 (k + 2) : ℕ) = 0) : (lam.smallVertex f b : S) ∈ lam.edgeSet (lam.side f k) :=
  ⟨f, k, b.point, rfl, by simp [SmallVertex.point, hb], rfl⟩

/-- For `n = 2` every small vertex lies on an edge of the triangulation: there is none inside a
face. -/
theorem smallVertices_two_subset_edges {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) {v : S} (hv : v ∈ lam.smallVertices 2) :
    ∃ e, v ∈ lam.edgeSet e := by
  obtain ⟨⟨f, b⟩, rfl⟩ := hv
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, (b.1 (k + 2) : ℕ) = 0 := by
    revert b
    decide
  exact ⟨_, mem_edgeSet_of_eq_zero lam f k b hk⟩

/-- Every point of a face's small vertices is a small vertex of the surface. -/
theorem mem_smallVertices {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) {n : ℕ} (f : F) (b : SmallVertex n) :
    lam.faceMap f b.point ∈ lam.smallVertices n :=
  (lam.smallVertex f b).2

/-- The quiver of the `2`-triangulated triangle: one cycle of three arrows of weight `2`, each
parallel to and directed like a counterclockwise side. -/
theorem triangleQuiver_two :
    triangleQuiver (sv (n := 2) 1 0 1) (sv 0 1 1) = 2 ∧
      triangleQuiver (sv (n := 2) 0 1 1) (sv 1 1 0) = 2 ∧
      triangleQuiver (sv (n := 2) 1 1 0) (sv 1 0 1) = 2 ∧
      triangleQuiver (sv (n := 2) 0 1 1) (sv 1 0 1) = -2 := by
  decide

/-- In the `3`-triangulation the arrows along the sides run counterclockwise with weight `1` and
those through the centre have weight `2`. -/
theorem triangleQuiver_three :
    triangleQuiver (sv (n := 3) 2 1 0) (sv 1 2 0) = 1 ∧
      triangleQuiver (sv (n := 3) 0 2 1) (sv 0 1 2) = 1 ∧
      triangleQuiver (sv (n := 3) 1 0 2) (sv 2 0 1) = 1 ∧
      triangleQuiver (sv (n := 3) 1 2 0) (sv 1 1 1) = 2 ∧
      triangleQuiver (sv (n := 3) 1 1 1) (sv 0 2 1) = 2 ∧
      triangleQuiver (sv (n := 3) 2 1 0) (sv 0 1 2) = 0 := by
  decide

/-- The quiver of the triangle is unchanged by the rotation of the triangle. -/
theorem triangleQuiver_rotate :
    ∀ v w : SmallVertex 4, ∀ v' w' : SmallVertex 4, (∀ k, v'.1 k = v.1 (k + 1)) →
      (∀ k, w'.1 k = w.1 (k + 1)) → triangleQuiver v' w' = triangleQuiver v w := by
  decide +kernel

/-! ### The skew form -/

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  (lam : IdealTriangulation S F E) {n : ℕ}

/-- The form of the surface is antisymmetric. -/
theorem nForm_swap (a b : lam.smallVertices n → ℤ) : lam.nForm n b a = -lam.nForm n a b := by
  have h : ∀ v w : SmallVertex n, triangleQuiver w v = -triangleQuiver v w := fun v w => by
    simp only [triangleQuiver, ← Finset.sum_neg_distrib, neg_sub]
  simp only [nForm, AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [h v w]; ring

/-- On two basis vectors the form is the sum of the weights of the arrows between their copies in
the faces. -/
theorem nForm_single [DecidableEq (lam.smallVertices n)] (u v : lam.smallVertices n) :
    lam.nForm n (Pi.single u 1) (Pi.single v 1) = ∑ f : F, ∑ b : SmallVertex n, ∑ c : SmallVertex n,
      if lam.smallVertex f b = u ∧ lam.smallVertex f c = v then triangleQuiver b c else 0 := by
  simp only [nForm, AddMonoidHom.mk'_apply, Pi.single_apply]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp_all

/-- On the triangle the form is the matrix of the quiver. -/
theorem nForm_triangle (b c : SmallVertex n) :
    triangle.nForm n (Pi.single (triangle.smallVertex () b) 1)
      (Pi.single (triangle.smallVertex () c) 1) = triangleQuiver b c := by
  classical
  have h : ∀ x y : SmallVertex n, triangle.smallVertex () x = triangle.smallVertex () y ↔ x = y :=
    fun x y => ⟨fun e => point_injective (by simpa [smallVertex] using e), fun e => e ▸ rfl⟩
  rw [nForm_single triangle]
  simp [h, ite_and]

/-! ### The square: two triangles glued along a diagonal -/

/-- The two coordinates, times `n`, of a small vertex of the cut square. -/
def code {n : ℕ} (f : Fin 2) (b : SmallVertex n) : ℕ × ℕ :=
  if f = 0 then ((b.1 1 : ℕ) + b.1 2, b.1 2) else (b.1 1, (b.1 1 : ℕ) + b.1 2)

/-- Two small vertices of the faces give one vertex of the square exactly when they have the same
code. -/
theorem smallVertex_square_eq_iff {n : ℕ} (f g : Fin 2) (b c : SmallVertex n) :
    square.smallVertex f b = square.smallVertex g c ↔ code f b = code g c := by
  have hn : (n : ℝ) ≠ 0 := by
    have := (b.1 0).isLt
    exact_mod_cast (by omega : n ≠ 0)
  have hb := square_faceMap_coords b.point
  have hc := square_faceMap_coords c.point
  simp only [point_apply, ← add_div] at hb hc
  have key : ∀ (h : Fin 2) (d : SmallVertex n),
      ((square.faceMap h d.point : unitInterval × unitInterval).1 : ℝ) = (code h d).1 / n ∧
        ((square.faceMap h d.point : unitInterval × unitInterval).2 : ℝ) = (code h d).2 / n := by
    intro h d
    have hd := square_faceMap_coords d.point
    simp only [point_apply, ← add_div] at hd
    fin_cases h <;> simp [code, hd]
  constructor
  · intro h
    have h' : (square.faceMap f b.point : unitInterval × unitInterval) = square.faceMap g c.point :=
      congrArg Subtype.val (congrArg Subtype.val h)
    refine Prod.ext ?_ ?_
    · have := congrArg (fun s : unitInterval × unitInterval => (s.1 : ℝ)) h'
      simp only [(key f b).1, (key g c).1] at this
      field_simp at this
      exact_mod_cast this
    · have := congrArg (fun s : unitInterval × unitInterval => (s.2 : ℝ)) h'
      simp only [(key f b).2, (key g c).2] at this
      field_simp at this
      exact_mod_cast this
  · intro h
    exact Subtype.ext (square_ext_real (by rw [smallVertex, smallVertex, (key f b).1, (key g c).1, h])
      (by rw [smallVertex, smallVertex, (key f b).2, (key g c).2, h]))

/-- On two vertices of the cut square the form is a sum over both faces. -/
theorem nForm_square {n : ℕ} (f g : Fin 2) (b c : SmallVertex n) :
    square.nForm n (Pi.single (square.smallVertex f b) 1) (Pi.single (square.smallVertex g c) 1) =
      ∑ h : Fin 2, ∑ x : SmallVertex n, ∑ y : SmallVertex n,
        if code h x = code f b ∧ code h y = code g c then triangleQuiver x y else 0 := by
  classical
  rw [nForm_single square]
  simp only [smallVertex_square_eq_iff]

/-- Glued small vertices are one vertex: `(2, 0, 1)` of the lower face is `(2, 1, 0)` of the upper. -/
theorem smallVertex_square_glued :
    square.smallVertex 0 (sv (n := 3) 2 0 1) = square.smallVertex 1 (sv 2 1 0) ∧
      square.smallVertex 0 (sv (n := 3) 1 0 2) = square.smallVertex 1 (sv 1 2 0) ∧
      square.smallVertex 0 (sv (n := 3) 1 1 1) ≠ square.smallVertex 1 (sv 1 1 1) := by
  simp only [ne_eq, smallVertex_square_eq_iff]
  decide

/-- The `3`-triangulation of the cut square has `7 + 7 - 2` small vertices. -/
theorem ncard_smallVertices_square : (square.smallVertices 3).ncard = 12 := by
  classical
  have h : (square.smallVertices 3).ncard =
      ((Finset.univ : Finset (Fin 2 × SmallVertex 3)).image fun p => code p.1 p.2).card := by
    rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨code (Classical.choose u.2).1
      (Classical.choose u.2).2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) ⟨?_, ?_⟩)
    · intro u v huv
      have e := (smallVertex_square_eq_iff _ _ _ _).2 (congrArg Subtype.val huv)
      rw [← Subtype.coe_injective.eq_iff, ← Classical.choose_spec u.2, ← Classical.choose_spec v.2]
      exact congrArg Subtype.val e
    · rintro ⟨c, hc⟩
      obtain ⟨⟨f, b⟩, -, rfl⟩ := Finset.mem_image.1 hc
      refine ⟨square.smallVertex f b, Subtype.ext ?_⟩
      exact (smallVertex_square_eq_iff _ _ _ _).1
        (Subtype.ext (Classical.choose_spec (square.smallVertex f b).2))
  rw [h]
  decide +kernel

/-- The two arrows of weight `1` along the diagonal cancel, while on the triangle there is one. -/
theorem nForm_diagonal :
    square.nForm 3 (Pi.single (square.smallVertex 0 (sv 1 0 2)) 1)
        (Pi.single (square.smallVertex 0 (sv 2 0 1)) 1) = 0 ∧
      triangle.nForm 3 (Pi.single (triangle.smallVertex () (sv 1 0 2)) 1)
        (Pi.single (triangle.smallVertex () (sv 2 0 1)) 1) = 1 := by
  rw [nForm_square, nForm_triangle]
  decide +kernel

/-- The arrows to the diagonal from both faces are present: weight `2` in the lower and in the
upper face. -/
theorem nForm_towards_diagonal :
    square.nForm 3 (Pi.single (square.smallVertex 0 (sv 2 0 1)) 1)
        (Pi.single (square.smallVertex 0 (sv 1 1 1)) 1) = 2 ∧
      square.nForm 3 (Pi.single (square.smallVertex 0 (sv 2 0 1)) 1)
        (Pi.single (square.smallVertex 1 (sv 1 1 1)) 1) = -2 := by
  rw [nForm_square, nForm_square]
  decide +kernel

/-- For `n = 2` the form is twice the Chekhov–Fock form of the edges, read at their midpoints. -/
theorem nForm_two_edgeForm (a b : lam.smallVertices 2 → ℤ) (a' b' : E → ℤ)
    (ha : ∀ f k v, (v.1 (k + 2) : ℕ) = 0 → a (lam.smallVertex f v) = a' (lam.side f k))
    (hb : ∀ f k v, (v.1 (k + 2) : ℕ) = 0 → b (lam.smallVertex f v) = b' (lam.side f k)) :
    lam.nForm 2 a b = 2 * edgeForm lam.side a' b' :=
  nForm_two_eq_edgeForm lam a b a' b' ha hb

/-! ### The exchange form -/

section Exchange

/-- The exchange form is antisymmetric. -/
theorem exchangeForm_swap (a b : lam.smallVertices n → ℤ) :
    lam.exchangeForm n b a = -lam.exchangeForm n a b := by
  have h : ∀ v w : SmallVertex n, triangleExchange w v = -triangleExchange v w := fun v w => by
    simp only [triangleExchange, ← Finset.sum_neg_distrib, neg_sub]
  simp only [exchangeForm, AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [h v w]; ring

/-- For `n = 2` twice the exchange form is the form. -/
theorem two_mul_exchangeForm (a b : lam.smallVertices 2 → ℤ) :
    2 * lam.exchangeForm 2 a b = lam.nForm 2 a b := by
  simp only [nForm, exchangeForm, AddMonoidHom.mk'_apply, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl
    fun w _ => ?_
  rw [(by decide : ∀ v w : SmallVertex 2, 2 * triangleExchange v w = triangleQuiver v w) v w]

/-- For `n = 3` on a surface without boundary twice the exchange form is the form: the arrows along
the sides cancel. -/
theorem two_mul_exchangeForm_three [ChartedSpace (EuclideanHalfSpace 2) S]
    (hb : (𝓡∂ 2).boundary S = ∅) (a b : lam.smallVertices 3 → ℤ) :
    2 * lam.exchangeForm 3 a b = lam.nForm 3 a b :=
  (lam.nForm_eq_two_mul_exchangeForm hb a b).symm

open Classical in
/-- On two basis vectors the exchange form is the sum of the exchanges between their copies in the
faces. -/
theorem exchangeForm_single (u v : lam.smallVertices n) :
    lam.exchangeForm n (Pi.single u 1) (Pi.single v 1) =
      ∑ f : F, ∑ b : SmallVertex n, ∑ c : SmallVertex n,
        if lam.smallVertex f b = u ∧ lam.smallVertex f c = v then triangleExchange b c else 0 := by
  simp only [exchangeForm, AddMonoidHom.mk'_apply, Pi.single_apply]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp_all

end Exchange

/-- The ideal triangle, triangulated by itself. -/
def oneTriangle :
    IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) :=
  ofSide _ (fun e => ⟨(), e, rfl⟩) fun _ _ _ hpq _ => Or.inl (Prod.ext rfl hpq)

/-- Each edge of the sphere with three punctures is two sides. -/
theorem fact_doubleSide : Fact (SideLeTwo fun (_ : Fin 2) (k : Fin 3) => k) :=
  ⟨by unfold SideLeTwo; decide⟩

attribute [local instance] fact_doubleSide

/-- Two triangles glued side to side along all three sides: the sphere with three punctures. -/
def doubleTriangle :
    IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
  ofSide _ (fun e => ⟨0, e, rfl⟩) fact_doubleSide.out

/-- The sphere with three punctures has no boundary. -/
theorem boundary_doubleTriangle :
    (𝓡∂ 2).boundary (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) = ∅ := by
  rw [doubleTriangle.boundary_eq_iUnion_edgeSet]
  simp only [Set.iUnion_eq_empty]
  rintro e ⟨⟨f, k⟩, hk, h⟩
  have h' := congrArg Prod.fst (h (1 - f, k) hk)
  clear h hk
  exact absurd h' ((by decide : ∀ g : Fin 2, (1 - g : Fin 2) ≠ g) f)

/-- The gluing of small vertices of the sphere: the points of glued sides are exchanged. -/
theorem smallVertex_doubleTriangle_eq_iff {n : ℕ} (f g : Fin 2) (b c : SmallVertex n) :
    doubleTriangle.smallVertex f b = doubleTriangle.smallVertex g c ↔
      (f = g ∧ b = c) ∨ ∃ k l : Fin 3, (f, k) ≠ (g, l) ∧ k = l ∧ (b.1 (k + 2) : ℕ) = 0 ∧
        (c.1 (l + 2) : ℕ) = 0 ∧ (c.1 l : ℕ) = b.1 (k + 1) ∧ (c.1 (l + 1) : ℕ) = b.1 k := by
  have hn : (n : ℝ) ≠ 0 := by
    have := (b.1 0).isLt
    exact_mod_cast (by omega : n ≠ 0)
  rw [Subtype.ext_iff]
  refine (doubleTriangle.faceMap_eq_faceMap_iff (f := f) (f' := g) (x := b.point)
    (x' := c.point)).trans (or_congr (and_congr_right fun _ => point_injective.eq_iff) ?_)
  refine exists_congr fun k => exists_congr fun l => and_congr_right fun _ => and_congr Iff.rfl ?_
  simp only [point_apply, div_eq_zero_iff, hn, or_false, Nat.cast_eq_zero, div_left_inj' hn,
    Nat.cast_inj]

/-- A name for each small vertex of the sphere: the face and the coordinates inside a face, the
coordinates read on the face `0` on an edge. -/
def doubleCode {n : ℕ} (f : Fin 2) (b : SmallVertex n) : ℕ × ℕ × ℕ × ℕ :=
  if f = 0 then
    (if (b.1 0 : ℕ) * b.1 1 * b.1 2 = 0 then 2 else 0, b.1 0, b.1 1, b.1 2)
  else if (b.1 2 : ℕ) = 0 then (2, b.1 1, b.1 0, b.1 2)
  else if (b.1 0 : ℕ) = 0 then (2, b.1 0, b.1 2, b.1 1)
  else if (b.1 1 : ℕ) = 0 then (2, b.1 2, b.1 1, b.1 0)
  else (1, b.1 0, b.1 1, b.1 2)

/-- The `3`-triangulation of the sphere with three punctures has `n² - 1 = 8` small vertices. -/
theorem ncard_smallVertices_doubleTriangle : (doubleTriangle.smallVertices 3).ncard = 8 := by
  classical
  have hiff : ∀ (f g : Fin 2) (b c : SmallVertex 3),
      doubleTriangle.smallVertex f b = doubleTriangle.smallVertex g c ↔
        doubleCode f b = doubleCode g c := by
    intro f g b c
    rw [smallVertex_doubleTriangle_eq_iff]
    revert f g b c
    decide +kernel
  have h : (doubleTriangle.smallVertices 3).ncard =
      ((Finset.univ : Finset (Fin 2 × SmallVertex 3)).image fun p => doubleCode p.1 p.2).card := by
    rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨doubleCode (Classical.choose u.2).1
      (Classical.choose u.2).2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) ⟨?_, ?_⟩)
    · intro u v huv
      have e := (hiff _ _ _ _).2 (congrArg Subtype.val huv)
      rw [← Subtype.coe_injective.eq_iff, ← Classical.choose_spec u.2, ← Classical.choose_spec v.2]
      exact congrArg Subtype.val e
    · rintro ⟨c, hc⟩
      obtain ⟨⟨f, b⟩, -, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨doubleTriangle.smallVertex f b, Subtype.ext ((hiff _ _ _ _).1
        (Subtype.ext (Classical.choose_spec (doubleTriangle.smallVertex f b).2)))⟩
  rw [h]
  decide +kernel

open Classical in
/-- On the sphere with three punctures an arrow into or out of the middle of a face has exchange
`±1`, and the two arrows along a glued side cancel. -/
theorem exchangeForm_doubleTriangle :
    doubleTriangle.exchangeForm 3 (Pi.single (doubleTriangle.smallVertex 0 (sv 1 2 0)) 1)
        (Pi.single (doubleTriangle.smallVertex 0 (sv 1 1 1)) 1) = 1 ∧
      doubleTriangle.exchangeForm 3 (Pi.single (doubleTriangle.smallVertex 0 (sv 1 1 1)) 1)
        (Pi.single (doubleTriangle.smallVertex 0 (sv 1 2 0)) 1) = -1 ∧
      doubleTriangle.exchangeForm 3 (Pi.single (doubleTriangle.smallVertex 0 (sv 2 1 0)) 1)
        (Pi.single (doubleTriangle.smallVertex 0 (sv 1 2 0)) 1) = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [exchangeForm_single doubleTriangle]
    simp only [smallVertex_doubleTriangle_eq_iff]
    decide +kernel

/-- The form of the sphere is twice its exchange form, and not zero. -/
theorem exchangeForm_doubleTriangle_ne_zero :
    ∃ a b, doubleTriangle.exchangeForm 3 a b ≠ 0 ∧
      2 * doubleTriangle.exchangeForm 3 a b = doubleTriangle.nForm 3 a b := by
  classical
  exact ⟨_, _, by rw [exchangeForm_doubleTriangle.1]; exact one_ne_zero,
    two_mul_exchangeForm_three doubleTriangle boundary_doubleTriangle _ _⟩

open Classical in
/-- On the triangle, a surface with boundary, the edges along the sides are not counted and those
inside are, so the form is not half of `nForm` there. -/
theorem exchangeForm_oneTriangle :
    oneTriangle.exchangeForm 3 (Pi.single (oneTriangle.smallVertex () (sv 1 0 2)) 1)
        (Pi.single (oneTriangle.smallVertex () (sv 2 0 1)) 1) = 0 ∧
      oneTriangle.exchangeForm 3 (Pi.single (oneTriangle.smallVertex () (sv 1 2 0)) 1)
        (Pi.single (oneTriangle.smallVertex () (sv 1 1 1)) 1) = 1 := by
  classical
  have h : ∀ x y : SmallVertex 3,
      oneTriangle.smallVertex () x = oneTriangle.smallVertex () y ↔ x = y := fun x y => by
    rw [Subtype.ext_iff]
    refine oneTriangle.faceMap_eq_faceMap_iff.trans ⟨?_, fun e => Or.inl ⟨rfl, e ▸ rfl⟩⟩
    rintro (⟨-, e⟩ | ⟨k, l, hne, hkl, -⟩)
    · exact point_injective e
    · exact (hne (Prod.ext rfl hkl)).elim
  simp only [exchangeForm, AddMonoidHom.mk'_apply, Pi.single_apply, h, Finset.univ_unique,
    Finset.sum_singleton]
  decide +kernel

/-! ### The number of small vertices -/

/-- Every triangulation has `n - 1` small vertices on each edge and `(n - 1).choose 2` inside each
face, and no other. -/
theorem ncard_smallVertices_eq [Finite E] (n : ℕ) :
    (lam.smallVertices n).ncard =
      Nat.card F * (n - 1).choose 2 + Nat.card E * (n - 1) :=
  lam.ncard_smallVertices n

/-- The triangle has `(n - 1).choose 2` small vertices inside and `3 (n - 1)` on its sides. -/
theorem ncard_smallVertices_oneTriangle (n : ℕ) :
    (oneTriangle.smallVertices n).ncard = (n - 1).choose 2 + 3 * (n - 1) := by
  rw [oneTriangle.ncard_smallVertices n]
  simp

omit [TopologicalSpace S] [Fintype F] in
/-- Twice the edges are the sides and the edges that are one side only, those on the boundary. -/
theorem sides_add_boundaryEdges [Finite F] [Finite E] (side : F → Fin 3 → E)
    (hsurj : ∀ e, ∃ f k, side f k = e) (htwo : SideLeTwo side) :
    3 * Nat.card F + Nat.card {e // ∃! p : F × Fin 3, side p.1 p.2 = e} = 2 * Nat.card E := by
  classical
  cases nonempty_fintype F
  cases nonempty_fintype E
  have h3 : (Finset.univ : Finset (F × Fin 3)).card = 3 * Nat.card F := by
    simp [mul_comm]
  rw [← h3, Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (side p.1 p.2)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib,
    Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨f, k, hfk⟩ := hsurj e
  split_ifs with he
  · obtain ⟨q, hq, hu⟩ := he
    rw [show Finset.univ.filter (fun p : F × Fin 3 => side p.1 p.2 = e) = {q} from
      Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩, fun p hp => hu p (Finset.mem_filter.1 hp).2⟩,
      Finset.card_singleton]
  · obtain ⟨q, hq, hne⟩ : ∃ q : F × Fin 3, side q.1 q.2 = e ∧ q ≠ (f, k) := by
      by_contra h
      push Not at h
      exact he ⟨(f, k), hfk, h⟩
    rw [show Finset.univ.filter (fun p : F × Fin 3 => side p.1 p.2 = e) = {(f, k), q} from ?_,
      Finset.card_pair hne.symm]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hp => ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases htwo p (f, k) q (hp.trans hfk.symm) (hfk.trans hq.symm) with h | h | h
    exacts [Or.inl h, absurd h.symm hne, Or.inr h]

/-- Lê and Yu's count: with `b` boundary edges and the rank `r = |E| - |F|`, there are
`(n ^ 2 - 1) r - n.choose 2 * b` small vertices. -/
theorem ncard_smallVertices_rank [Finite E] (hn : 1 ≤ n) :
    ((lam.smallVertices n).ncard : ℤ) =
      ((n : ℤ) ^ 2 - 1) * (Nat.card E - Nat.card F) -
        n.choose 2 * Nat.card {e // ∃! p : F × Fin 3, lam.side p.1 p.2 = e} := by
  have hb : (3 : ℤ) * Nat.card F + Nat.card {e // ∃! p : F × Fin 3, lam.side p.1 p.2 = e} =
      2 * Nat.card E := by
    exact_mod_cast sides_add_boundaryEdges lam.side lam.side_surjective lam.side_le_two
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
  have h2 : ∀ j : ℕ, 2 * (j.choose 2 : ℤ) = j * (j - 1) := fun j => by
    induction j with
    | zero => simp
    | succ i hi =>
      rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right]
      push_cast
      linarith
  have h3 := h2 m
  rw [lam.ncard_smallVertices, h1, Nat.add_sub_cancel]
  push_cast at h3 hb ⊢
  linear_combination ((m.choose 2 : ℤ) + m) * hb + ((Nat.card E : ℤ) - Nat.card F) * h3

/-! ### The torus -/

open Skein

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The generators satisfy `x_u x_v = ω ^ (2 Q u v) x_v x_u`. -/
theorem generator_mul_comm (u v : lam.smallVertices n) [DecidableEq (lam.smallVertices n)] :
    (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1) *
        QuantumTorus.e ω (lam.nForm n) (Pi.single v 1) : FockGoncharovTorus R ω lam n) =
      ((ω ^ (2 * lam.nForm n (Pi.single u 1) (Pi.single v 1)) : Rˣ) : R) •
        (QuantumTorus.e ω (lam.nForm n) (Pi.single v 1) *
          QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) := by
  rw [QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, nForm_swap lam (Pi.single u 1) (Pi.single v 1),
    smul_smul, add_comm (Pi.single v 1) (Pi.single u 1), ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The monomials are a basis of the torus, one for each integer function of the vertices. -/
theorem exists_monomial_basis :
    ∃ b : Module.Basis (lam.smallVertices n → ℤ) R (FockGoncharovTorus R ω lam n),
      ∀ k, b k = QuantumTorus.e ω (lam.nForm n) k :=
  ⟨QuantumTorus.basis ω (lam.nForm n), QuantumTorus.basis_apply⟩

/-- The torus of the `2`-triangulated triangle has infinitely many monomials, even over a finite
field. -/
theorem infinite_oneTriangle_torus :
    Infinite (FockGoncharovTorus (ZMod 2) 1 oneTriangle 2) :=
  have : Nonempty (oneTriangle.smallVertices 2) := ⟨oneTriangle.smallVertex () (sv 1 0 1)⟩
  Infinite.of_injective
    (fun k => QuantumTorus.e (1 : (ZMod 2)ˣ) (oneTriangle.nForm 2) k)
    (fun a b h => (QuantumTorus.basis (1 : (ZMod 2)ˣ) (oneTriangle.nForm 2)).injective
      (by simpa only [QuantumTorus.basis_apply] using h))

/-- The torus of the `2`-triangulated triangle at `ω = 2` is not commutative. -/
theorem oneTriangle_torus_noncommutative :
    ∃ x y : FockGoncharovTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) oneTriangle 2, x * y ≠ y * x := by
  classical
  have hinj : ∀ b c : SmallVertex 2,
      oneTriangle.smallVertex () b = oneTriangle.smallVertex () c ↔ b = c := fun b c => by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    rcases oneTriangle.faceMap_eq_faceMap_iff.1 (congrArg Subtype.val h) with ⟨-, e⟩ | e
    · exact point_injective e
    · exact absurd e (not_sideGlued_of_injective (fun p q e => Prod.ext rfl e) _ _)
  have hv : oneTriangle.nForm 2 (Pi.single (oneTriangle.smallVertex () (sv 1 0 1)) 1)
      (Pi.single (oneTriangle.smallVertex () (sv 0 1 1)) 1) = 2 := by
    rw [nForm_single oneTriangle]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hinj]
    decide
  refine ⟨QuantumTorus.e _ _ (Pi.single (oneTriangle.smallVertex () (sv 1 0 1)) 1),
    QuantumTorus.e _ _ (Pi.single (oneTriangle.smallVertex () (sv 0 1 1)) 1), fun h => ?_⟩
  have h2 := h
  rw [generator_mul_comm, hv, QuantumTorus.e_mul_e, smul_smul] at h2
  have h3 := congrArg (fun z => (QuantumTorus.basis _ _).repr z) h2
  simp only [map_smul, QuantumTorus.repr_e, Finsupp.smul_single, smul_eq_mul, mul_one] at h3
  have h4 := Finsupp.single_injective _ h3
  rw [nForm_swap oneTriangle, hv] at h4
  simp at h4
  norm_num at h4

/-! ### Cutting -/

/-- The map from two disjoint triangles onto the square. -/
def glue : IdealRealization twoSide → (squareCornersᶜ : Set (unitInterval × unitInterval)) :=
  Quot.lift (fun p => square.faceMap p.1 p.2) fun p q h => absurd h (not_sideGlued_twoSide p q)

/-- The gluing map carries each face to the same face. -/
theorem glue_faceMap (f : Fin 2) (x : idealTriangle) :
    glue (twoTriangles.faceMap f x) = square.faceMap f x :=
  rfl

/-- Two small vertices of disjoint triangles differ if their faces or coordinates differ. -/
theorem smallVertex_twoTriangles_eq_iff {n : ℕ} (f g : Fin 2) (b c : SmallVertex n) :
    twoTriangles.smallVertex f b = twoTriangles.smallVertex g c ↔ f = g ∧ b = c := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' : twoTriangles.faceMap f b.point = twoTriangles.faceMap g c.point :=
    congrArg Subtype.val h
  have hfg : f = g := by simpa using congrArg twoIndex h'
  subst hfg
  refine ⟨rfl, point_injective ?_⟩
  have := congrArg (fun s => glue s) h'
  simp only [glue_faceMap] at this
  have e := (smallVertex_square_eq_iff f f b c).1 (Subtype.ext this)
  refine congrArg SmallVertex.point (Subtype.ext (funext fun k => Fin.ext ?_))
  have hb := b.2
  have hc := c.2
  fin_cases f <;> simp [code, Prod.ext_iff] at e <;> fin_cases k <;> simp <;> omega

open Classical in
/-- The torus of two disjoint triangles is the product of theirs: generators of different faces
commute. -/
theorem twoTriangles_mul_comm (b c : SmallVertex n) :
    (QuantumTorus.e ω (twoTriangles.nForm n) (Pi.single (twoTriangles.smallVertex 0 b) 1) *
        QuantumTorus.e ω (twoTriangles.nForm n) (Pi.single (twoTriangles.smallVertex 1 c) 1) :
          FockGoncharovTorus R ω twoTriangles n) =
      QuantumTorus.e ω (twoTriangles.nForm n) (Pi.single (twoTriangles.smallVertex 1 c) 1) *
        QuantumTorus.e ω (twoTriangles.nForm n) (Pi.single (twoTriangles.smallVertex 0 b) 1) := by
  have h : twoTriangles.nForm n (Pi.single (twoTriangles.smallVertex 0 b) 1)
      (Pi.single (twoTriangles.smallVertex 1 c) 1) = 0 := by
    rw [nForm_single twoTriangles]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun y _ => if_neg fun e => ?_
    rw [smallVertex_twoTriangles_eq_iff, smallVertex_twoTriangles_eq_iff] at e
    exact absurd (e.1.1.symm.trans e.2.1) (by decide)
  rw [generator_mul_comm, h, mul_zero, zpow_zero, Units.val_one, one_smul]

open Classical in
/-- Cutting the diagonal: the generator of a vertex on it goes to the Weyl product of its two
copies. -/
theorem cutting_diagonal :
    FockGoncharovTorus.cutting (R := R) ω glue_faceMap 3
        (QuantumTorus.e ω (square.nForm 3) (Pi.single (square.smallVertex 0 (sv 2 0 1)) 1)) =
      QuantumTorus.e ω (twoTriangles.nForm 3)
        (Pi.single (twoTriangles.smallVertex 0 (sv 2 0 1)) 1 +
          Pi.single (twoTriangles.smallVertex 1 (sv 2 1 0)) 1) := by
  rw [FockGoncharovTorus.cutting, QuantumTorus.lift_e]
  congr 1
  funext v
  obtain ⟨⟨f, b⟩, hb⟩ := v.2
  obtain rfl : v = twoTriangles.smallVertex f b := Subtype.ext hb.symm
  have hp : FockGoncharovTorus.projectVertex glue_faceMap (twoTriangles.smallVertex f b) =
      square.smallVertex f b := rfl
  simp only [hp, Pi.add_apply, Pi.single_apply, smallVertex_square_eq_iff,
    smallVertex_twoTriangles_eq_iff]
  clear hb hp
  revert f b
  decide +kernel

open Classical in
/-- A vertex off the diagonal goes to its one copy. -/
theorem cutting_off_diagonal :
    FockGoncharovTorus.cutting (R := R) ω glue_faceMap 3
        (QuantumTorus.e ω (square.nForm 3) (Pi.single (square.smallVertex 0 (sv 1 1 1)) 1)) =
      QuantumTorus.e ω (twoTriangles.nForm 3)
        (Pi.single (twoTriangles.smallVertex 0 (sv 1 1 1)) 1) := by
  rw [FockGoncharovTorus.cutting, QuantumTorus.lift_e]
  congr 1
  funext v
  obtain ⟨⟨f, b⟩, hb⟩ := v.2
  obtain rfl : v = twoTriangles.smallVertex f b := Subtype.ext hb.symm
  have hp : FockGoncharovTorus.projectVertex glue_faceMap (twoTriangles.smallVertex f b) =
      square.smallVertex f b := rfl
  simp only [hp, Pi.single_apply, smallVertex_square_eq_iff, smallVertex_twoTriangles_eq_iff]
  clear hb hp
  revert f b
  decide +kernel

/-- Cutting maps of tori are injective when every vertex has a copy. -/
theorem cutting_injective {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    Function.Injective (FockGoncharovTorus.cutting (R := R) ω h n) := by
  let φ : (lam.smallVertices n → ℤ) → lam₀.smallVertices n → ℤ :=
    fun k v => k (FockGoncharovTorus.projectVertex h v)
  have hφ : Function.Injective φ := fun k k' e => funext fun u => by
    obtain ⟨⟨f, b⟩, hb⟩ := u.2
    obtain rfl : u = FockGoncharovTorus.projectVertex h (lam₀.smallVertex f b) :=
      Subtype.ext (hb.symm.trans (h f _).symm)
    exact congrFun e _
  intro x y hxy
  apply (QuantumTorus.basis ω (lam.nForm n)).repr.injective
  apply Finsupp.mapDomain_injective hφ
  have key : ∀ z, (QuantumTorus.basis ω (lam₀.nForm n)).repr
      (FockGoncharovTorus.cutting ω h n z) =
        Finsupp.mapDomain φ ((QuantumTorus.basis ω (lam.nForm n)).repr z) := by
    have hl : ((QuantumTorus.basis ω (lam₀.nForm n)).repr : _ →ₗ[R] _).comp
        (FockGoncharovTorus.cutting ω h n).toLinearMap = (Finsupp.lmapDomain R R φ).comp
          ((QuantumTorus.basis ω (lam.nForm n)).repr : _ →ₗ[R] _) := by
      apply QuantumTorus.linearMap_ext
      intro a
      simp [FockGoncharovTorus.cutting, QuantumTorus.lift_e, QuantumTorus.repr_e, φ]
    exact fun z => LinearMap.congr_fun hl z
  rw [← key, ← key, hxy]

/-- Cutting along no edge, by the identity of the surface, changes nothing. -/
theorem cutting_id (x : FockGoncharovTorus R ω lam n) :
    FockGoncharovTorus.cutting (R := R) ω (pr := id) (lam₀ := lam) (lam := lam)
      (fun _ _ => rfl) n x = x := by
  have h : FockGoncharovTorus.cutting (R := R) ω (pr := id) (lam₀ := lam) (lam := lam)
      (fun _ _ => rfl) n = AlgHom.id R _ := by
    refine QuantumTorus.algHom_ext fun a => ?_
    rw [FockGoncharovTorus.cutting, QuantumTorus.lift_e, AlgHom.id_apply]
    rfl
  rw [h, AlgHom.id_apply]

/-- The source's cut: along every interior edge `c` there is the cut surface, triangulated by the
same faces with `c` doubled, and its cutting map sends the generator of a vertex off `c` to that of
the vertex's one copy and of a vertex on `c` to the Weyl normalised product of those of its two. -/
theorem cutting_interiorEdge (c : E) (hc : ¬ lam.IsBoundaryEdge c) :
    ∃ (side₀ : F → Fin 3 → Option E)
      (lam₀ : IdealTriangulation (IdealRealization side₀) F (Option E))
      (pr : IdealRealization side₀ → S) (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x),
      open Classical in
      (∀ u : lam.smallVertices n, (u : S) ∉ lam.edgeSet c → ∃ z,
        FockGoncharovTorus.cutting ω h n (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) =
          QuantumTorus.e ω (lam₀.nForm n) (Pi.single z 1)) ∧
      ∀ u : lam.smallVertices n, (u : S) ∈ lam.edgeSet c → ∃ z z', z ≠ z' ∧
        FockGoncharovTorus.cutting ω h n (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) =
          ((ω ^ (-lam₀.nForm n (Pi.single z 1) (Pi.single z' 1)) : Rˣ) : R) •
            (QuantumTorus.e ω (lam₀.nForm n) (Pi.single z 1) *
              QuantumTorus.e ω (lam₀.nForm n) (Pi.single z' 1)) :=
  FockGoncharovTorus.exists_cut_interiorEdge ω hc n

/-- The image of a cutting map is spanned by the monomials with equal exponents at the copies of
one vertex. -/
theorem range_cutting_eq {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    LinearMap.range (FockGoncharovTorus.cutting ω h n).toLinearMap =
      Submodule.span R (QuantumTorus.e ω (lam₀.nForm n) '' {a : lam₀.smallVertices n → ℤ |
        ∀ u v, FockGoncharovTorus.projectVertex h u = FockGoncharovTorus.projectVertex h v →
          a u = a v}) :=
  FockGoncharovTorus.range_cutting ω h n

end Surface.NTriangulationSanity

end
