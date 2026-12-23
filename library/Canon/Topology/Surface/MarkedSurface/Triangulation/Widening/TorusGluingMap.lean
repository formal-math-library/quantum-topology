import Canon.Topology.Surface.MarkedSurface.Triangulation.Widening.ExamplePuncturedTorus

noncomputable section

namespace PuncturedTorusExample

open Set CombinatorialTriangulation

/-- The combinatorics of the once-punctured torus: two faces, each with the three edges
`0, 1, 2` on its sides `0, 1, 2`; every edge is carried by exactly two sides.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
abbrev torusTri : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- Every edge of the combinatorics of the once-punctured torus is carried by two sides.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem card_side_torusTri (e : Fin 3) :
    Nat.card {p : torusTri.Face × Fin 3 // torusTri.side p.1 p.2 = e} = 2 := by
  rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The plane coordinates of a point with barycentric coordinates `x` in a face: the face `0`
has vertices `(0, 0), (1, 0), (1, 1)`, the face `1` has vertices `(1, 1), (0, 1), (0, 0)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def planar (f : Fin 2) (x : Fin 3 → ℝ) : ℝ × ℝ :=
  ![(x 1 + x 2, x 2), (x 0, x 0 + x 1)] f

/-- The point of the torus over a point `(u, v)` of the plane: `(e^{2π i u}, e^{2π i v})`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def torusPoint (p : ℝ × ℝ) : Torus :=
  (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))

/-- If `e^{2π i u} = 1` and `0 ≤ u ≤ 1`, then `u` is `0` or `1`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem eq_zero_or_one_of_exp {u : ℝ} (h : Circle.exp (2 * Real.pi * u) = 1) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) : u = 0 ∨ u = 1 := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have hu : u = n := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  subst hu
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast h0
  have hn1 : n ≤ 1 := by exact_mod_cast h1
  interval_cases n <;> simp

/-- A point of a face of the square that is not a vertex is not sent to the puncture.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem torusPoint_planar_ne (f : Fin 2) (x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    torusPoint (planar f x.1.1) ≠ (1, 1) := by
  intro h
  have hx0 := x.1.2.1 0
  have hx1 := x.1.2.1 1
  have hx2 := x.1.2.1 2
  have hs := x.1.2.2
  rw [Fin.sum_univ_three] at hs
  have hne := x.2
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  fin_cases f
  · change Circle.exp (2 * Real.pi * (x.1.1 1 + x.1.1 2)) = 1 at hu
    change Circle.exp (2 * Real.pi * x.1.1 2) = 1 at hv
    rcases eq_zero_or_one_of_exp hu (by linarith) (by linarith) with hu' | hu'
    · exact hne 0 (by linarith)
    · rcases eq_zero_or_one_of_exp hv (by linarith) (by linarith) with hv' | hv'
      · exact hne 1 (by linarith)
      · exact hne 2 hv'
  · change Circle.exp (2 * Real.pi * x.1.1 0) = 1 at hu
    change Circle.exp (2 * Real.pi * (x.1.1 0 + x.1.1 1)) = 1 at hv
    rcases eq_zero_or_one_of_exp hu (by linarith) (by linarith) with hu' | hu'
    · rcases eq_zero_or_one_of_exp hv (by linarith) (by linarith) with hv' | hv'
      · exact hne 2 (by linarith)
      · exact hne 1 (by linarith)
    · exact hne 0 hu'

/-- The gluing map of the once-punctured torus: a point of a face, not a vertex, goes to the
point of the punctured torus over its plane coordinates.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def gluingMap (x : torusTri.CutSurface) : puncturedTorus.carrier :=
  ⟨torusPoint (planar x.1 x.2.1.1), (mem_carrier _).2 (torusPoint_planar_ne x.1 x.2)⟩

/-- The gluing map is continuous.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem continuous_gluingMap : Continuous gluingMap := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_sigma fun f => ?_
  have hc (j : Fin 3) : Continuous fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
      x.1.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have he : Continuous fun r : ℝ => Circle.exp (2 * Real.pi * r) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  fin_cases f
  · exact (he.comp ((hc 1).add (hc 2))).prodMk (he.comp (hc 2))
  · exact (he.comp (hc 0)).prodMk (he.comp ((hc 0).add (hc 1)))

/-- The centres of the two faces go to different points of the punctured torus: the plane
coordinates `(2/3, 1/3)` and `(1/3, 2/3)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem torusPoint_centres_ne :
    torusPoint (2 / 3, 1 / 3) ≠ torusPoint (1 / 3, 2 / 3) := by
  intro h
  have h1 := congrArg Prod.fst h
  change Circle.exp (2 * Real.pi * (2 / 3)) = Circle.exp (2 * Real.pi * (1 / 3)) at h1
  rw [Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have hpi := Real.pi_pos
  have h3 : (1 - 3 * (m : ℝ)) * (2 * Real.pi) = 0 := by linarith
  have hm' : (1 : ℝ) = 3 * m := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have : (1 : ℤ) = 3 * m := by exact_mod_cast hm'
  omega

/-- The coordinates of the point `e_{i+1}(t) = (1 - t) v_i + t v_{i+1}` of the side `i` of `Δ²`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem triangleEdge_val (i j : Fin 3) (t : unitInterval) :
    (triangleEdge i t).1 j =
      (1 - (t : ℝ)) * (Pi.single i 1 : Fin 3 → ℝ) j +
        (t : ℝ) * (Pi.single (i + 1) 1 : Fin 3 → ℝ) j :=
  rfl

/-- Two points of the plane that differ by a point of `ℤ²` lie over one point of the torus.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem torusPoint_eq_of_sub (a b : ℝ × ℝ) (m n : ℤ) (h1 : a.1 = b.1 + m) (h2 : a.2 = b.2 + n) :
    torusPoint a = torusPoint b := by
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
  · rw [h1]; ring
  · rw [h2]; ring

/-- The side `i` of the face `0` at `t` and the side `i` of the face `1` at `1 - t` lie over one
point of the torus: the gluing of opposite sides of the square and of the two diagonal sides.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem torusPoint_side (i : Fin 3) (t : unitInterval) :
    torusPoint (planar 0 (triangleEdge i t).1) =
      torusPoint (planar 1 (triangleEdge i (unitInterval.symm t)).1) := by
  fin_cases i
  · refine torusPoint_eq_of_sub _ _ 0 (-1) ?_ ?_ <;>
      simp [planar, triangleEdge_val, unitInterval.coe_symm_eq]
  · refine torusPoint_eq_of_sub _ _ 1 0 ?_ ?_ <;>
      simp [planar, triangleEdge_val, unitInterval.coe_symm_eq]
  · refine torusPoint_eq_of_sub _ _ 0 0 ?_ ?_ <;>
      simp [planar, triangleEdge_val, unitInterval.coe_symm_eq]

/-- Points of the faces that the gluing of the once-punctured torus identifies go to one point:
the gluing map is constant on the classes of the gluing relation of the ideal realizations.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem gluingMap_eq_of_glued (x y : torusTri.CutSurface)
    (h : ∃ f g i j t, (f, i) ≠ (g, j) ∧ torusTri.side f i = torusTri.side g j ∧ x.1 = f ∧
      x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (unitInterval.symm t)) :
    gluingMap x = gluingMap y := by
  obtain ⟨f, g, i, j, t, hne, hs, hf, hx, hg, hy⟩ := h
  change i = j at hs
  subst hs
  have hfg : f ≠ g := fun h => hne (by rw [h])
  apply Subtype.ext
  change torusPoint (planar x.1 x.2.1.1) = torusPoint (planar y.1 y.2.1.1)
  rw [hf, hg, hx, hy]
  fin_cases f <;> fin_cases g
  · exact absurd rfl hfg
  · exact torusPoint_side i t
  · have := torusPoint_side i (unitInterval.symm t)
    rw [unitInterval.symm_symm] at this
    exact this.symm
  · exact absurd rfl hfg

/-- The gluing map is constant on the equivalence classes generated by the gluing: one half of
the exact description of its fibres that an ideal realization asks for.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem gluingMap_eq_of_eqvGen (x y : torusTri.CutSurface)
    (h : Relation.EqvGen (fun x y : torusTri.CutSurface => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      torusTri.side f i = torusTri.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧
        y.2.1 = triangleEdge j (unitInterval.symm t)) x y) :
    gluingMap x = gluingMap y := by
  induction h with
  | rel x y h => exact gluingMap_eq_of_glued x y h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Every point of the circle is `e^{2π i u}` for some `u ∈ [0, 1)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem exists_exp_eq (z : Circle) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ Circle.exp (2 * Real.pi * u) = z := by
  have hpi := Real.pi_pos
  have ha1 := Complex.neg_pi_lt_arg (z : ℂ)
  have ha2 := Complex.arg_le_pi (z : ℂ)
  rcases le_or_gt 0 (Complex.arg z) with h | h
  · refine ⟨Complex.arg z / (2 * Real.pi), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg z
  · refine ⟨Complex.arg z / (2 * Real.pi) + 1, ?_, ?_, ?_⟩
    · have : -(1 / 2 : ℝ) < Complex.arg z / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : Complex.arg z / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h (by positivity)
      linarith
    · rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one, Circle.exp_add_two_pi]
      exact Circle.exp_arg z

/-- The gluing map is onto the punctured torus: a point over `(u, v) ∈ [0, 1)²` comes from the
face `0` if `v ≤ u`, from the face `1` if `u < v`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem surjective_gluingMap : Function.Surjective gluingMap := by
  rintro ⟨⟨z, w⟩, hp⟩
  obtain ⟨u, hu0, hu1, hu⟩ := exists_exp_eq z
  obtain ⟨v, hv0, hv1, hv⟩ := exists_exp_eq w
  rcases le_or_gt v u with h | h
  · have hnot : ¬(u = 0 ∧ v = 0) := by
      rintro ⟨rfl, rfl⟩
      apply (mem_carrier _).1 hp
      rw [← hu, ← hv]; simp
    refine ⟨⟨0, ⟨⟨![1 - u, u - v, v], ⟨fun j => ?_, ?_⟩⟩, fun j => ?_⟩⟩, ?_⟩
    · fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · fin_cases j <;> simp
      · intro h0; exact hnot ⟨h0, by linarith⟩
      · intro h1; linarith
      · intro h2; linarith
    · apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change Circle.exp (2 * Real.pi * (u - v + v)) = z
        rw [sub_add_cancel]; exact hu
      · exact hv
  · refine ⟨⟨1, ⟨⟨![u, v - u, 1 - v], ⟨fun j => ?_, ?_⟩⟩, fun j => ?_⟩⟩, ?_⟩
    · fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · fin_cases j <;> simp
      · intro h0; linarith
      · intro h1; linarith
      · intro h2; linarith
    · apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact hu
      · change Circle.exp (2 * Real.pi * (u + (v - u))) = w
        rw [add_sub_cancel]; exact hv

end PuncturedTorusExample
