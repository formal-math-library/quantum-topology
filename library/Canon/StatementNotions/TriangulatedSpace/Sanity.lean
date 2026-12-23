/-
Tests of the space of a triangulation.
-/
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity
import Canon.StatementNotions.TriangulatedSpace

/-!
# Tests of the space of a triangulation

The space of a single tetrahedron is the standard simplex with its vertices, and that of a closed
triangulation is the library's space of glued tetrahedra.  The triangulated complements of the
trefoil and of the figure-eight knot have a single vertex.
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation TuraevViro

namespace StatementNotions

variable {X : OrderedTriangulation}

/-- The point with barycentric coordinates `x` of the tetrahedron `t`. -/
def pointOf (X : OrderedTriangulation) (t : X.Tet) (x : stdSimplex ℝ (Fin 4)) :
    TriangulatedSpace X :=
  Quot.mk _ ⟨t, x⟩

/-- The space of a single tetrahedron is the standard simplex. -/
theorem nonempty_homeomorph_tetrahedron (ε : ℤˣ) :
    ∃ f : TriangulatedSpace (tetrahedron ε) ≃ₜ stdSimplex ℝ (Fin 4),
      f '' TriangulatedSpace.vertices _ = Set.range stdSimplex.vertex := by
  have hstep : ∀ p q, GluesPoints (tetrahedron ε) p q → p.2 = q.2 := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨i, -, hx, hy, h⟩
    refine Subtype.ext (funext fun a => ?_)
    rcases eq_or_ne a i with rfl | ha
    · exact hx.trans hy.symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
      exact (h k).symm
  let f : TriangulatedSpace (tetrahedron ε) ≃ₜ stdSimplex ℝ (Fin 4) :=
    { toFun := Quot.lift (fun p => p.2) hstep
      invFun := fun x => pointOf _ (0 : Fin 1) x
      left_inv := by
        rintro ⟨t, x⟩
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
        rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_id)
      continuous_invFun := continuous_quot_mk.comp continuous_sigmaMk }
  refine ⟨f, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨t, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨(0 : Fin 1), a, rfl⟩, rfl⟩

/-- The space of a closed triangulation is that of the triangulation by glued tetrahedra with the
same gluings. -/
theorem nonempty_homeomorph_gluedSpace (hX : X.IsClosed) :
    ∃ f : TriangulatedSpace X ≃ₜ GluedSpace (sideEquiv hX)
        (fun g => gluingPerm g.1.2 (X.partner g.1).2) fun _ _ => False,
      ∀ (t : X.Tet) (x : stdSimplex ℝ (Fin 4)),
        f (pointOf X t x) = Quot.mk _ ⟨t, ⟨x, x.2, fun _ h => h.elim⟩⟩ := by
  let e : stdSimplex ℝ (Fin 4) ≃ₜ truncatedTetrahedron fun _ => False :=
    { toFun := fun x => ⟨x, x.2, fun _ h => h.elim⟩
      invFun := fun x => ⟨x.1, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : ∀ p q, GluesPoints X p q →
      (Quot.mk _ ⟨p.1, e p.2⟩ : GluedSpace (sideEquiv hX)
        (fun g => gluingPerm g.1.2 (X.partner g.1).2) fun _ _ => False) =
        Quot.mk _ ⟨q.1, e q.2⟩ := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨i, hu, hx, hy, h⟩
    have hxy : ∀ a, y (gluingPerm i (X.partner (t, i)).2 a) = x a := fun a => by
      rcases eq_or_ne a i with rfl | ha
      · rw [gluingPerm_self]
        exact hy.trans hx.symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
        rw [gluingPerm_succAbove]
        exact h k
    by_cases hs : X.sideSign (t, i) = 1
    · refine Quot.sound ⟨⟨(t, i), hs⟩, rfl, hx, hu, funext fun a => ?_⟩
      exact (congrArg y ((gluingPerm i (X.partner (t, i)).2).apply_symm_apply a).symm).trans
        (hxy _)
    · refine (Quot.sound ⟨⟨X.partner (t, i), by
        rw [sideSign_partner X (hX _), (Int.units_eq_one_or _).resolve_left hs, neg_neg]⟩,
        hu, hy, ?_, ?_⟩).symm
      · show t = (X.partner (X.partner (t, i))).1
        rw [X.partner_involutive]
      · show (x : Fin 4 → ℝ) = (y : Fin 4 → ℝ) ∘
          (gluingPerm (X.partner (t, i)).2 (X.partner (X.partner (t, i))).2).symm
        rw [X.partner_involutive]
        exact funext fun a => (hxy a).symm
  have h2 : ∀ p q, GlueStep (sideEquiv hX) (fun g => gluingPerm g.1.2 (X.partner g.1).2)
      (fun _ _ => False) p q → pointOf X p.1 (e.symm p.2) = pointOf X q.1 (e.symm q.2) := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨⟨⟨v, i⟩, hf⟩, h1, h2, h3, h4⟩
    change t = v at h1
    subst h1
    have hxy : ∀ a, (y : Fin 4 → ℝ) (gluingPerm i (X.partner (t, i)).2 a) = (x : Fin 4 → ℝ) a :=
      fun a => (congrFun h4 _).trans (congrArg (x : Fin 4 → ℝ)
        ((gluingPerm i (X.partner (t, i)).2).symm_apply_apply a))
    refine Quot.sound ⟨i, h3, h2, ?_, fun k => ?_⟩
    · have := hxy i
      rw [gluingPerm_self] at this
      exact this.trans h2
    · have := hxy (i.succAbove k)
      rw [gluingPerm_succAbove] at this
      exact this
  refine ⟨{
    toFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, e p.2⟩) h1
    invFun := Quot.lift (fun p => pointOf X p.1 (e.symm p.2)) h2
    left_inv := by rintro ⟨p⟩; rfl
    right_inv := by rintro ⟨p⟩; rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun _ => continuous_sigmaMk.comp e.continuous))
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun _ => continuous_sigmaMk.comp e.symm.continuous)) },
    fun t x => rfl⟩

/-- The gluings carry vertices to vertices, in their order. -/
theorem pointOf_vertex_partner (t : X.Tet) (i : Fin 4) (k : Fin 3) :
    pointOf X t (stdSimplex.vertex (i.succAbove k)) = pointOf X (X.partner (t, i)).1
      (stdSimplex.vertex ((X.partner (t, i)).2.succAbove k)) := by
  refine Quot.sound ⟨i, rfl, ?_, ?_, fun m => ?_⟩
  · simp [stdSimplex.vertex, (i.succAbove_ne k).symm]
  · simp [stdSimplex.vertex, ((X.partner (t, i)).2.succAbove_ne k).symm]
  · simp [stdSimplex.vertex, Pi.single_apply]

/-- The triangulation of the complement of the trefoil has a single vertex. -/
theorem exists_vertices_trefoil_eq : ∃ v, TriangulatedSpace.vertices trefoil = {v} := by
  let P (t : Fin 2) (a : Fin 4) : TriangulatedSpace trefoil :=
    pointOf trefoil t (stdSimplex.vertex a)
  have h (t : Fin 2) (i : Fin 4) (k : Fin 3) : P t (i.succAbove k) = P t.rev (i.rev.succAbove k) :=
    pointOf_vertex_partner (X := trefoil) t i k
  have h10 : P 1 0 = P 0 0 := (h 0 1 0).symm
  have h01 : P 0 1 = P 0 0 := (h 0 0 0).trans h10
  have h11 : P 1 1 = P 0 0 := h 1 0 0
  have h02 : P 0 2 = P 0 0 := (h 0 0 1).trans h11
  have h12 : P 1 2 = P 0 0 := (h 1 0 1).trans h01
  have h03 : P 0 3 = P 0 0 := (h 0 0 2).trans h12
  have h13 : P 1 3 = P 0 0 := (h 1 0 2).trans h02
  refine ⟨P 0 0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, 0, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, a, rfl⟩
  change P t a = _
  fin_cases t <;> fin_cases a
  exacts [rfl, h01, h02, h03, h10, h11, h12, h13]

/-- The triangulation of the complement of the figure-eight knot has a single vertex. -/
theorem exists_vertices_figureEight_eq : ∃ v, TriangulatedSpace.vertices figureEight = {v} := by
  let P (t : Fin 2) (a : Fin 4) : TriangulatedSpace figureEight :=
    pointOf figureEight t (stdSimplex.vertex a)
  have h (t : Fin 2) (i : Fin 4) (k : Fin 3) :
      P t (i.succAbove k) = P t.rev ((i + 2).succAbove k) :=
    pointOf_vertex_partner (X := figureEight) t i k
  have h10 : P 1 0 = P 0 0 := (h 0 1 0).symm
  have h01 : P 0 1 = P 0 0 := (h 0 0 0).trans h10
  have h11 : P 1 1 = P 0 0 := (h 0 2 0).symm
  have h02 : P 0 2 = P 0 0 := (h 0 0 1).trans h11
  have h12 : P 1 2 = P 0 0 := (h 0 2 1).symm.trans h01
  have h03 : P 0 3 = P 0 0 := (h 0 1 2).trans h12
  have h13 : P 1 3 = P 0 0 := (h 0 0 2).symm.trans h03
  refine ⟨P 0 0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, 0, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, a, rfl⟩
  change P t a = _
  fin_cases t <;> fin_cases a
  exacts [rfl, h01, h02, h03, h10, h11, h12, h13]

end StatementNotions

end
