import Canon.Lemmas.QuantumTeichmuller.Admissible.Stars
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity
import Canon.QuantumTeichmuller.OrderedTriangulation.Space

/-!
# Tests of the space of an ordered triangulation

The space of a closed triangulation is that of glued tetrahedra, and that of tetrahedra without
gluings is their disjoint union.  A tetrahedron alone has four vertices, two triangulations of the
three-sphere have one and two.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The point of a side with given barycentric coordinates at its vertices, in their order, is that
of its partner with the same coordinates. -/
theorem space_eq_of_side (t : X.Tet) (i : Fin 4) (x y : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) i = 0) (hy : (y : Fin 4 → ℝ) (X.partner (t, i)).2 = 0)
    (h : ∀ k : Fin 3, (y : Fin 4 → ℝ) ((X.partner (t, i)).2.succAbove k) =
      (x : Fin 4 → ℝ) (i.succAbove k)) :
    (Quot.mk _ ⟨t, x⟩ : X.space) = Quot.mk _ ⟨(X.partner (t, i)).1, y⟩ :=
  Quot.sound ⟨i, hx, rfl, hy, h⟩

/-- The two ways to write that a point of a side goes to a point of another one. -/
theorem eq_comp_gluingPerm_symm {i i' : Fin 4} {x y : Fin 4 → ℝ} (hx : x i = 0) (hy : y i' = 0) :
    (∀ k, y (i'.succAbove k) = x (i.succAbove k)) ↔ y = x ∘ (gluingPerm i i').symm := by
  have h1 : (gluingPerm i i').symm i' = i := by rw [Equiv.symm_apply_eq, gluingPerm_self]
  have h2 : ∀ k, (gluingPerm i i').symm (i'.succAbove k) = i.succAbove k := fun k => by
    rw [Equiv.symm_apply_eq, gluingPerm_succAbove]
  refine ⟨fun h => funext fun a => ?_, fun h k => by rw [h, Function.comp_apply, h2]⟩
  rcases Fin.eq_self_or_eq_succAbove i' a with rfl | ⟨k, rfl⟩
  · rw [hy, Function.comp_apply, h1, hx]
  · rw [h, Function.comp_apply, h2]

/-- The space of a closed triangulation is that of glued tetrahedra none of whose vertices is cut
off. -/
def spaceHomeomorph (hX : X.IsClosed) : X.space ≃ₜ GluedSpace (sideEquiv hX)
    (fun g => gluingPerm g.1.2 (X.partner g.1).2) fun _ _ => False where
  toFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, ⟨p.2, p.2.2, fun _ h => h.elim⟩⟩) <| by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨i, hx, hu, hy, h⟩
    by_cases hs : X.sideSign (t, i) = 1
    · exact Quot.sound ⟨⟨(t, i), hs⟩, rfl, hx, hu, (eq_comp_gluingPerm_symm hx hy).1 h⟩
    · refine (Quot.sound ⟨⟨X.partner (t, i), by
        rw [sideSign_partner X (hX _), (Int.units_eq_one_or _).resolve_left hs, neg_neg]⟩,
        hu, hy, ?_, ?_⟩).symm
      · show t = (X.partner (X.partner (t, i))).1
        rw [X.partner_involutive]
      · show (x : Fin 4 → ℝ) = y ∘ (gluingPerm _ (X.partner (X.partner (t, i))).2).symm
        rw [X.partner_involutive]
        exact (eq_comp_gluingPerm_symm hy hx).1 fun k => (h k).symm
  invFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, ⟨p.2, p.2.2.1⟩⟩) <| by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨⟨⟨v, i⟩, hf⟩, ht, hx, hu, h⟩
    obtain rfl : t = v := ht
    have hy : (y : Fin 4 → ℝ) (X.partner (t, i)).2 = 0 := by
      have h1 : (gluingPerm i (X.partner (t, i)).2).symm (X.partner (t, i)).2 = i := by
        rw [Equiv.symm_apply_eq, gluingPerm_self]
      exact (congrFun h _).trans ((congrArg (x : Fin 4 → ℝ) h1).trans hx)
    exact Quot.sound ⟨i, hx, hu, hy, (eq_comp_gluingPerm_symm hx hy).2 h⟩
  left_inv := by rintro ⟨t, x⟩; rfl
  right_inv := by rintro ⟨t, x⟩; rfl
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)

/-- A point inside a tetrahedron is glued to no other point. -/
theorem space_eq_iff_of_pos (p q : Σ _ : X.Tet, stdSimplex ℝ (Fin 4))
    (hp : ∀ i, 0 < (p.2 : Fin 4 → ℝ) i) : (Quot.mk _ q : X.space) = Quot.mk _ p ↔ q = p :=
  ⟨eq_of_toSpace_eq hp, congrArg _⟩

/-- A point is a vertex if one of its barycentric coordinates is one. -/
theorem mk_mem_vertices_iff (p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4)) :
    (Quot.mk _ p : X.space) ∈ X.vertices ↔ ∃ i, (p.2 : Fin 4 → ℝ) i = 1 := by
  have key : ∀ {p q}, X.PointStep p q → (∃ i, (p.2 : Fin 4 → ℝ) i = 1) →
      ∃ i, (q.2 : Fin 4 → ℝ) i = 1 := by
    rintro p q ⟨i, h0, -, -, h⟩ ⟨j, hj⟩
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · exact absurd (h0.symm.trans hj) zero_ne_one
    · exact ⟨_, (h k).trans hj⟩
  refine ⟨?_, fun ⟨i, hi⟩ => ⟨p.1, p.2, i, hi, rfl⟩⟩
  rintro ⟨t, x, i, hx, h⟩
  exact (congrArg (Quot.lift (fun q => ∃ i, (q.2 : Fin 4 → ℝ) i = 1) fun a b hab =>
    propext ⟨key hab, key (pointStep_symm hab)⟩) h).mp ⟨i, hx⟩

/-- The vertex `i` of the tetrahedron `t`, as a point of the space. -/
def vertexPoint (t : X.Tet) (i : Fin 4) : X.space :=
  Quot.mk _ ⟨t, stdSimplex.vertex i⟩

/-- The vertices of a triangulation are those of its tetrahedra. -/
theorem vertices_eq_range :
    X.vertices = Set.range fun p : X.Tet × Fin 4 => vertexPoint p.1 p.2 := by
  ext z
  constructor
  · rintro ⟨t, x, i, hx, rfl⟩
    refine ⟨(t, i), congrArg (fun y => (Quot.mk _ ⟨t, y⟩ : X.space)) (stdSimplex.ext ?_)⟩
    have h := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at h
    have h0 := stdSimplex.zero_le x
    funext j
    have := h0 0
    have := h0 1
    have := h0 2
    have := h0 3
    fin_cases i <;> fin_cases j <;> simp at hx ⊢ <;> linarith
  · rintro ⟨⟨t, i⟩, rfl⟩
    exact ⟨t, stdSimplex.vertex i, i, by simp, rfl⟩

/-- Glued sides have the same vertices, in their order. -/
theorem vertexPoint_partner (t : X.Tet) (i : Fin 4) (k : Fin 3) :
    vertexPoint t (i.succAbove k) =
      vertexPoint (X.partner (t, i)).1 ((X.partner (t, i)).2.succAbove k) :=
  space_eq_of_side t i _ _ (by simp [Fin.ne_succAbove]) (by simp [Fin.ne_succAbove]) fun l => by
    simp [Pi.single_apply]

/-- Without gluings the space is the disjoint union of the tetrahedra. -/
def spaceHomeomorphSigma (h : ∀ s, X.partner s = s) :
    X.space ≃ₜ Σ _ : X.Tet, stdSimplex ℝ (Fin 4) where
  toFun := Quot.lift id <| by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨i, hx, hu, hy, hk⟩
    simp only [h] at hu hy hk
    subst hu
    refine congrArg (Sigma.mk u) (stdSimplex.ext (funext fun a => ?_))
    rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨k, rfl⟩
    · exact hx.trans hy.symm
    · exact (hk k).symm
  invFun := Quot.mk _
  left_inv := by rintro ⟨p⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- A tetrahedron alone has four vertices. -/
theorem ncard_vertices_tetrahedron (ε : ℤˣ) : (tetrahedron ε).vertices.ncard = 4 := by
  have hinj : Function.Injective fun p : (tetrahedron ε).Tet × Fin 4 =>
      vertexPoint (X := tetrahedron ε) p.1 p.2 := fun p q hpq => by
    have h := congrArg (spaceHomeomorphSigma (X := tetrahedron ε) fun _ => rfl) hpq
    obtain ⟨t, i⟩ := p
    obtain ⟨u, j⟩ := q
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg _ (stdSimplex.vertex_injective (eq_of_heq h))
  rw [vertices_eq_range, Set.ncard_range_of_injective hinj]
  simp

/-- The triangulation of the three-sphere with the trefoil as an edge has one vertex. -/
theorem ncard_vertices_trefoilH : trefoilH.vertices.ncard = 1 := by
  have h : ∀ i : Fin 4, vertexPoint (X := trefoilH) 0 i = vertexPoint (X := trefoilH) 0 0 := by
    have h0 : ∀ k : Fin 3, vertexPoint (X := trefoilH) 0 ((0 : Fin 4).succAbove k) =
        vertexPoint (X := trefoilH) 0 ((3 : Fin 4).succAbove k) :=
      vertexPoint_partner (X := trefoilH) 0 0
    intro i
    fin_cases i
    exacts [rfl, h0 0, (h0 1).trans (h0 0), (h0 2).trans ((h0 1).trans (h0 0))]
  rw [vertices_eq_range, show (fun p : trefoilH.Tet × Fin 4 => vertexPoint p.1 p.2) = fun _ =>
    vertexPoint (X := trefoilH) 0 0 from funext fun p => by
      obtain ⟨t, i⟩ := p
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      exact h i, Set.range_const, Set.ncard_singleton]

/-- `twoVertexSphere` has two vertices. -/
theorem ncard_vertices_twoVertexSphere : twoVertexSphere.vertices.ncard = 2 := by
  have h0 : ∀ k : Fin 3, vertexPoint (X := twoVertexSphere) 0 ((0 : Fin 4).succAbove k) =
      vertexPoint (X := twoVertexSphere) 0 ((1 : Fin 4).succAbove k) :=
    vertexPoint_partner (X := twoVertexSphere) 0 0
  have h2 : ∀ k : Fin 3, vertexPoint (X := twoVertexSphere) 0 ((2 : Fin 4).succAbove k) =
      vertexPoint (X := twoVertexSphere) 0 ((3 : Fin 4).succAbove k) :=
    vertexPoint_partner (X := twoVertexSphere) 0 2
  let f : twoVertexSphere.space → ℝ :=
    Quot.lift (fun p => (p.2 : Fin 4 → ℝ) 2 + (p.2 : Fin 4 → ℝ) 3) <| by
      rintro ⟨t, x⟩ ⟨u, y⟩ ⟨i, hx, -, hy, h⟩
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      fin_cases i <;> simp [Fin.succAbove] at hx hy h0 h1 h2 ⊢ <;> linarith
  have hne : vertexPoint (X := twoVertexSphere) 0 0 ≠ vertexPoint (X := twoVertexSphere) 0 2 :=
    fun h => by simpa [f, vertexPoint] using congrArg f h
  rw [vertices_eq_range, ← Set.ncard_pair hne]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨t, i⟩, rfl⟩
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    fin_cases i
    exacts [Or.inl rfl, Or.inl (h0 0), Or.inr rfl, Or.inr (h2 2)]
  · rintro (rfl | rfl)
    exacts [⟨(0, 0), rfl⟩, ⟨(0, 2), rfl⟩]

end QuantumTeichmuller.OrderedTriangulation

end
