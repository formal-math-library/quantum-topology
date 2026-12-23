import Canon.Lemmas.Links2.LocalCoefficients.Simplicial
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Published2.LocalCoefficients.LocalSystem.Sanity
import Canon.Published2.LocalCoefficients.Simplicial

/-!
# Tests for simplicial chains with local coefficients

* the map to the singular chains is injective and commutes with the boundary, so that the
  simplicial chains are a subcomplex, and a simplicial chain is a cycle exactly when the singular
  chain is one;
* the boundary of a simplex: the coefficient of each face, and zero for every other simplex;
* for a field and a choice of paths from a base point, the boundary is the product with the matrix
  `TriangulationB.twistedBoundary`;
* on the circle, triangulated by the boundary of a triangle, the edges form a cycle for constant
  integral coefficients, and there is none if the loop around the circle changes the sign.
-/

namespace Published2.LocalCoefficients.Tests

universe u v w

open CategoryTheory TriangulatedSpace

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  {T : TriangulationB X} {n : ℕ}

/-- The boundary of a simplicial chain is its boundary as a singular chain. -/
theorem ofSimplicial_simplicialBoundary (c : SimplicialChain L T (n + 1)) :
    ofSimplicial L T n (simplicialBoundary L T n c) = boundary L n (ofSimplicial L T (n + 1) c) :=
  (boundary_ofSimplicial L c).symm

/-- For constant coefficients, the coefficient of a simplex of the triangulation is its coefficient
in the singular chain. -/
theorem ofSimplicial_constant (A : ModuleCat.{w} R)
    (c : SimplicialChain (constant X A : LocalSystem.{u, v, w} R X) T n) (s : T.Simplex n) :
    (ofSimplicial (constant X A) T n c s.toSingular : A) = c s :=
  ofSimplicial_apply _ c s

/-- A simplicial chain is determined by the singular chain. -/
theorem ofSimplicial_inj {c c' : SimplicialChain L T n} :
    ofSimplicial L T n c = ofSimplicial L T n c' ↔ c = c' :=
  (ofSimplicial_injective L).eq_iff

/-- A simplicial chain is a cycle exactly when its singular chain is one. -/
theorem mem_simplicialCycles_iff (c : SimplicialChain L T n) :
    c ∈ simplicialCycles L T n ↔ ofSimplicial L T n c ∈ cycles L n := by
  cases n with
  | zero => exact iff_of_true trivial trivial
  | succ n =>
    refine LinearMap.mem_ker.trans (Iff.trans ?_ LinearMap.mem_ker.symm)
    rw [boundary_ofSimplicial, (ofSimplicial_injective L).eq_iff' (map_zero _)]

/-- Boundaries are cycles. -/
theorem simplicialBoundary_mem_simplicialCycles (c : SimplicialChain L T (n + 1)) :
    simplicialBoundary L T n c ∈ simplicialCycles L T n := by
  cases n with
  | zero => trivial
  | succ n => exact simplicialBoundary_simplicialBoundary L c

open scoped Classical in
/-- The coefficient of a face in the boundary of a simplex is the transport of its coefficient,
with the sign of the face. -/
theorem simplicialBoundary_single_face (s : T.Simplex (n + 1)) (i : Fin (n + 2))
    (h : {s.vertex 0, (s.face i).vertex 0} ∈ T.complex.faces)
    (a : L.obj ⟨T.vertex (s.vertex 0)⟩) :
    simplicialBoundary L T n (DFinsupp.single s a) (s.face i) =
      (-1 : ℤ) ^ (i : ℕ) • L.map (FundamentalGroupoid.fromPath (.mk (T.edgePath h))) a := by
  rw [simplicialBoundary_single, DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [DFinsupp.smul_apply, DFinsupp.single_eq_same]
  · intro j _ hj
    rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne, smul_zero]
    refine fun h => hj (s.vertex.injective ?_)
    exact ((Finset.erase_inj s.1 (s.vertex_mem j)).1 (congrArg Subtype.val h.symm))
  · exact fun h => absurd (Finset.mem_univ i) h

open scoped Classical in
/-- A simplex that is not a face has the coefficient zero in the boundary. -/
theorem simplicialBoundary_single_of_ne (s : T.Simplex (n + 1)) (p : T.Simplex n)
    (hp : ∀ i, s.face i ≠ p) (a : L.obj ⟨T.vertex (s.vertex 0)⟩) :
    simplicialBoundary L T n (DFinsupp.single s a) p = 0 := by
  rw [simplicialBoundary_single, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne (hp i).symm, smul_zero]

open scoped Classical in
/-- Let the fibre of `L` over a base point be identified with `F ^ k` by `b`, so that the loops act
by a representation `ρ`, and let `γ` be paths from the base point to all points.  They identify
every fibre with `F ^ k`, and then the boundary is given by the matrix `T.twistedBoundary ρ γ n`. -/
theorem simplicialBoundary_eq_twistedBoundary {F : Type v} [Field F]
    (L : LocalSystem.{u, v, w} F X) {x₀ : X} {k : ℕ} (b : (Fin k → F) ≃ₗ[F] L.obj ⟨x₀⟩)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (hρ : ∀ g u, b ((ρ g).1.mulVec u) = L.map g.toArrow (b u))
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (s : T.Simplex (n + 1)) (u : Fin k → F)
    (p : T.Simplex n) :
    simplicialBoundary L T n (DFinsupp.single s
        (L.map (FundamentalGroupoid.fromPath (γ (T.vertex (s.vertex 0)))) (b u))) p =
      L.map (FundamentalGroupoid.fromPath (γ (T.vertex (p.vertex 0))))
        (b fun i => ∑ j, T.twistedBoundary ρ γ n (p, i) (s, j) * u j) := by
  by_cases h : ∃ i, s.face i = p
  · obtain ⟨i, rfl⟩ := h
    have hi : (fun k => ∑ j, T.twistedBoundary ρ γ n (s.face i, k) (s, j) * u j) =
        (-1 : ℤ) ^ (i : ℕ) •
          (ρ (T.edgeLoop γ (s.vertex 0) ((s.face i).vertex 0))).1.mulVec u := by
      ext k
      simp only [T.twistedBoundary_apply_of_erase_eq ρ γ n (s.face i, k) (s, _) (s.vertex_mem i)
        rfl, s.card_filter_lt_vertex i, mul_assoc, ← Finset.mul_sum]
      simp [Matrix.mulVec, dotProduct]
    rw [simplicialBoundary_single_face L s i (first_pair_mem_faces s i), hi, map_zsmul, map_zsmul,
      hρ]
    refine congrArg _ ?_
    rw [T.edgeLoop_of_mem γ (first_pair_mem_faces s i)]
    have key : (FundamentalGroupoid.fromPath (((γ (T.vertex (s.vertex 0))).trans
        (.mk (T.edgePath (first_pair_mem_faces s i)))).trans
          (γ (T.vertex ((s.face i).vertex 0))).symm)) ≫
        FundamentalGroupoid.fromPath (γ (T.vertex ((s.face i).vertex 0))) =
      FundamentalGroupoid.fromPath (γ (T.vertex (s.vertex 0))) ≫
        FundamentalGroupoid.fromPath (.mk (T.edgePath (first_pair_mem_faces s i))) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Groupoid.inv_comp _)).trans
        (Category.comp_id _))
    exact ((ConcreteCategory.congr_hom (L.map_comp _ _) (b u)).symm.trans
      (congrArg (fun f => L.map f (b u)) key.symm)).trans
        (ConcreteCategory.congr_hom (L.map_comp _ _) (b u))
  · rw [simplicialBoundary_single_of_ne L s p (not_exists.1 h)]
    have hp (i j : Fin k) : T.twistedBoundary ρ γ n (p, i) (s, j) = 0 :=
      Finset.sum_eq_zero fun v hv => if_neg fun hvp => h <| by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s.1 s.2.2] at hv
        obtain ⟨i, rfl⟩ := hv
        exact ⟨i, Subtype.ext hvp⟩
    simp only [hp, zero_mul, Finset.sum_const_zero]
    exact ((congrArg _ (map_zero b)).trans (map_zero _)).symm

/-! ### The boundary of a triangle -/

open AbstractSimplicialComplex

/-- The circle, triangulated by the boundary of a triangle. -/
private noncomputable abbrev circle : TriangulationB hollowTriangle.stdRealization :=
  hollowTriangle.toTriangulationB

/-- The ends of an edge of the boundary of a triangle are its faces. -/
private theorem face_of_eq_pair {s : circle.Simplex 1} {a b : Fin 3} (hab : a < b)
    (hs : s.1 = {a, b}) :
    s.face 0 = hollowTriangleVertexSimplex b ∧ s.face 1 = hollowTriangleVertexSimplex a := by
  have h0 : s.vertex 0 = a := s.vertex_zero_of_eq_pair hab hs
  have h1 : s.vertex 1 = b := by
    have h := s.vertex_mem 1
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left fun h => zero_ne_one (s.vertex.injective (h0.trans h.symm))
  constructor
  · refine Subtype.ext ?_
    change s.1.erase (s.vertex 0) = {b}
    rw [h0, hs]
    exact Finset.erase_insert (by simpa using hab.ne)
  · refine Subtype.ext ?_
    change s.1.erase (s.vertex 1) = {a}
    rw [h1, hs, Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hab.ne')

open scoped Classical in
/-- **Example.** With constant integral coefficients the three edges of the circle, with suitable
signs, form a cycle. -/
theorem sum_edges_mem_simplicialCycles :
    (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • DFinsupp.single (hollowTriangleEdgeSimplex j) (1 : ℤ) :
      SimplicialChain (constant _ (ModuleCat.of ℤ ℤ)) circle 1) ∈
        simplicialCycles (constant _ (ModuleCat.of ℤ ℤ)) circle 1 := by
  let S {n : ℕ} (s : circle.Simplex n) :
      SimplicialChain (constant _ (ModuleCat.of ℤ ℤ)) circle n := DFinsupp.single s (1 : ℤ)
  have h {j a b : Fin 3} (hab : a < b) (hs : ({j}ᶜ : Finset (Fin 3)) = {a, b}) :
      simplicialBoundary (constant _ (ModuleCat.of ℤ ℤ)) circle 0
        (S (hollowTriangleEdgeSimplex j)) =
          S (hollowTriangleVertexSimplex b) - S (hollowTriangleVertexSimplex a) := by
    obtain ⟨h0, h1⟩ := face_of_eq_pair (s := hollowTriangleEdgeSimplex j) hab hs
    refine (simplicialBoundary_single (constant _ (ModuleCat.of ℤ ℤ)) (hollowTriangleEdgeSimplex j)
      (1 : ℤ)).trans ?_
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • S ((hollowTriangleEdgeSimplex j).face i) = _
    rw [Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  change ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • S (hollowTriangleEdgeSimplex j) ∈
    LinearMap.ker (simplicialBoundary _ _ 0)
  rw [LinearMap.mem_ker, Fin.sum_univ_three, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
    h (j := 0) (a := 1) (b := 2) (by decide) (by decide),
    h (j := 1) (a := 0) (b := 2) (by decide) (by decide),
    h (j := 2) (a := 0) (b := 1) (by decide) (by decide)]
  simp

variable (χ : FundamentalGroupoid hollowTriangle.stdRealization ⥤ SingleObj Rˣ)

/-- The unit by which the edge from `a` to `b` acts. -/
private noncomputable def edgeUnit (a b : Fin 3) : Rˣ :=
  χ.map (FundamentalGroupoid.fromPath (.mk (circle.edgePath (pair_mem_hollowTriangle a b))))

private theorem edgeUnit_self (a : Fin 3) : edgeUnit χ a a = 1 := by
  have h := hollowTriangle.linePath_self (hollowTriangle.vertex a)
    (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle a a))
  exact (congrArg (fun p => χ.map (FundamentalGroupoid.fromPath (.mk p))) h).trans (χ.map_id _)

private theorem map_edgePath_eq {a b v w : Fin 3} (hv : v = a) (hw : w = b)
    (h : {v, w} ∈ circle.complex.faces) :
    χ.map (FundamentalGroupoid.fromPath (.mk (circle.edgePath h))) = edgeUnit χ a b := by
  subst hv hw
  rfl

open scoped Classical in
/-- The boundary of an edge with a coefficient in a system of rank one. -/
private theorem simplicialBoundary_edge {s : circle.Simplex 1} {a b : Fin 3} (hab : a < b)
    (hs : s.1 = {a, b}) (r : R) :
    simplicialBoundary (ofUnits χ) circle 0 (DFinsupp.single s r) =
      DFinsupp.single (hollowTriangleVertexSimplex b) (edgeUnit χ a b * r : R) -
        DFinsupp.single (hollowTriangleVertexSimplex a) r := by
  have h (p q : circle.Simplex 0) (hpq : p = q) (x : R) :
      (DFinsupp.single p x : SimplicialChain (ofUnits χ) circle 0) = DFinsupp.single q x := by
    subst hpq
    rfl
  have key (i : Fin 2) (c : Fin 3) (hc : s.face i = hollowTriangleVertexSimplex c) :
      (DFinsupp.single (s.face i) ((ofUnits χ).map (FundamentalGroupoid.fromPath
        (.mk (circle.edgePath (first_pair_mem_faces s i)))) r) :
          SimplicialChain (ofUnits χ) circle 0) =
        DFinsupp.single (hollowTriangleVertexSimplex c) (edgeUnit χ a c * r : R) :=
    (congrArg (fun u : Rˣ => DFinsupp.single (s.face i) (u * r : R))
      (map_edgePath_eq χ (s.vertex_zero_of_eq_pair hab hs)
        ((s.face i).vertex_zero_of_eq_singleton (congrArg Subtype.val hc)) _)).trans (h _ _ hc _)
  refine (simplicialBoundary_single (ofUnits χ) s r).trans ?_
  rw [Fin.sum_univ_two]
  refine (congrArg₂ (· + ·) (congrArg _ (key 0 b (face_of_eq_pair hab hs).1))
    (congrArg _ (key 1 a (face_of_eq_pair hab hs).2))).trans ?_
  rw [edgeUnit_self, Units.val_one, one_mul]
  simp [sub_eq_add_neg]

open scoped Classical in
/-- The coefficients of the vertices in the boundary of a chain of edges. -/
private theorem simplicialBoundary_edges (r : Fin 3 → R) (k : Fin 3) :
    (simplicialBoundary (ofUnits χ) circle 0
      (∑ j, DFinsupp.single (hollowTriangleEdgeSimplex j) (r j))
        (hollowTriangleVertexSimplex k) : R) =
      ![-(r 1 + r 2), edgeUnit χ 0 1 * r 2 - r 0,
        edgeUnit χ 1 2 * r 0 + edgeUnit χ 0 2 * r 1] k := by
  have hv (b : Fin 3) (x : R) : ((DFinsupp.single (hollowTriangleVertexSimplex b) x :
      SimplicialChain (ofUnits χ) circle 0) (hollowTriangleVertexSimplex k) : R) =
        if k = b then x else 0 := by
    split_ifs with h
    · subst h
      exact DFinsupp.single_eq_same
    · exact DFinsupp.single_eq_of_ne (hollowTriangleVertexSimplex_bijective.1.ne h)
  have he {j a b : Fin 3} (hab : a < b) (hs : ({j}ᶜ : Finset (Fin 3)) = {a, b}) :
      (simplicialBoundary (ofUnits χ) circle 0
        (DFinsupp.single (hollowTriangleEdgeSimplex j) (r j)) (hollowTriangleVertexSimplex k) : R) =
          (if k = b then edgeUnit χ a b * r j else 0) - if k = a then r j else 0 := by
    rw [simplicialBoundary_edge χ hab hs]
    exact congrArg₂ (fun x y : R => x - y) (hv b _) (hv a _)
  rw [map_sum, Fin.sum_univ_three]
  refine (congrArg₂ (fun x y : R => x + y) (congrArg₂ (fun x y : R => x + y)
    (he (j := 0) (a := 1) (b := 2) (by decide) (by decide))
    (he (j := 1) (a := 0) (b := 2) (by decide) (by decide)))
    (he (j := 2) (a := 0) (b := 1) (by decide) (by decide))).trans ?_
  fin_cases k <;> simp <;> ring

/-- For every unit `u` there is a system of rank one on the circle for which the loop around it acts
by `u`. -/
private theorem exists_edgeUnit (u : Rˣ) :
    ∃ χ : FundamentalGroupoid hollowTriangle.stdRealization ⥤ SingleObj Rˣ,
      edgeUnit χ 1 2 * edgeUnit χ 0 1 = edgeUnit χ 0 2 * u := by
  have : PathConnectedSpace hollowTriangle.stdRealization :=
    ⟨⟨hollowTriangle.vertex 0⟩, fun x y => (joined_hollowTriangle x).symm.trans
      (joined_hollowTriangle y)⟩
  obtain ⟨χ, hχ⟩ := exists_map_eq (hollowTriangle.vertex 0)
    ((zpowersHom Rˣ u).comp hollowTriangleWinding)
  refine ⟨χ, ?_⟩
  have h (a b : Fin 3) :=
    hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle a b)
  let p (a b : Fin 3) : FundamentalGroupoid.mk (hollowTriangle.vertex a) ⟶
      FundamentalGroupoid.mk (hollowTriangle.vertex b) :=
    FundamentalGroupoid.fromPath (.mk (hollowTriangle.linePath _ _ (h a b)))
  have h1 : χ.map ((p 0 1 ≫ p 1 2) ≫ Groupoid.inv (p 0 2)) = u :=
    (hχ _).trans ((congrArg (zpowersHom Rˣ u)
      (hollowTriangleWinding_boundary (h 0 1) (h 1 2) (h 0 2))).trans (by simp))
  have h2 : χ.map (p 0 1 ≫ p 1 2) =
      χ.map (((p 0 1 ≫ p 1 2) ≫ Groupoid.inv (p 0 2)) ≫ p 0 2) := by
    rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  rw [χ.map_comp, χ.map_comp _ (p 0 2), h1] at h2
  exact h2

/-- **Non-example.** If the loop around the circle changes the sign of the integers, no chain of
edges but zero is a cycle. -/
theorem exists_simplicialCycles_eq_bot :
    ∃ χ : FundamentalGroupoid hollowTriangle.stdRealization ⥤ SingleObj ℤˣ,
      simplicialCycles (ofUnits χ) circle 1 = ⊥ := by
  classical
  obtain ⟨χ, hχ⟩ := exists_edgeUnit (-1 : ℤˣ)
  refine ⟨χ, (Submodule.eq_bot_iff _).2 fun c hc => ?_⟩
  let r (j : Fin 3) : ℤ := c (hollowTriangleEdgeSimplex j)
  have hr : ∑ j, DFinsupp.single (hollowTriangleEdgeSimplex j) (r j) = c := by
    refine DFinsupp.ext fun s => ?_
    obtain ⟨i, rfl⟩ := hollowTriangleEdgeSimplex_bijective.2 s
    rw [DFinsupp.finsetSum_apply]
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · exact DFinsupp.single_eq_of_ne (hollowTriangleEdgeSimplex_bijective.1.ne hj.symm)
    · exact DFinsupp.single_eq_same
  have h (k : Fin 3) : ![-(r 1 + r 2), edgeUnit χ 0 1 * r 2 - r 0,
      edgeUnit χ 1 2 * r 0 + edgeUnit χ 0 2 * r 1] k = 0 := by
    rw [← simplicialBoundary_edges χ r k, hr, LinearMap.mem_ker.1 hc]
    rfl
  have h0 : -(r 1 + r 2) = 0 := h 0
  have h1 : edgeUnit χ 0 1 * r 2 - r 0 = 0 := h 1
  have h2 : edgeUnit χ 1 2 * r 0 + edgeUnit χ 0 2 * r 1 = 0 := h 2
  have h3 : (edgeUnit χ 1 2 * edgeUnit χ 0 1 : ℤ) = edgeUnit χ 0 2 * -1 := congrArg Units.val hχ
  have h4 : r 2 = 0 := by
    have : (edgeUnit χ 0 2 : ℤ) * (2 * r 2) = 0 := by
      linear_combination r 2 * h3 - edgeUnit χ 1 2 * h1 - h2 - edgeUnit χ 0 2 * h0
    simpa using this
  rw [h4] at h0 h1
  rw [← hr]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : r j = 0 := by
    fin_cases j
    · simpa using h1
    · simpa using h0
    · exact h4
  rw [hj]
  exact DFinsupp.single_zero _

end Published2.LocalCoefficients.Tests
