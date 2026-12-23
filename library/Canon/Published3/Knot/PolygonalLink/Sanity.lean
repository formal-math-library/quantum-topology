/-
Tests for the smooth forms and the elementary moves of polygonal links.
-/
import Canon.Knot.Basic.Sanity
import Canon.Knot.Polygonal
import Canon.Lemmas.Kirby.DualHandles.RoundSquare
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Published.PolygonalKnot.TriangleMove
import Canon.Published3.Knot.PolygonalLink
import Mathlib.Analysis.Convex.Join

/-!
# Tests for smooth forms and elementary moves

* The curve of a component passes the vertices at equally spaced times.
* Every polygonal link has a smooth form, any two are isotopic, and every smooth link is a smooth
  form of some polygonal link.
* A square is a form of the unknot and not of the trefoil.
* Elementary moves are symmetric, keep the smooth forms, and cut edges in two; pushing an edge
  across another component is none.
* On the point sets, elementary moves are the triangle moves `Published.PolygonalKnot.IsTriangleMove`
  and their inverses, unless an edge is cut in two or two edges in one line are joined.
-/

namespace Published3.PolygonalLink

open scoped Manifold

open Knot Knot.PolygonChain

variable {n : ℕ} {P P' : PolyLink n}
  {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### The curves -/

/-- The curve of a component passes the vertex of number `r` at the time `2πr/N`, where `N` is the
number of vertices. -/
theorem curve_vertex (P : PolyLink n) (i : Fin n) (r : ℕ) (hr : r < (P i).length) :
    curve P i (2 * Real.pi * r / (P i).length) = (P i)[r] := by
  have h := polyPath_vertex (E := PolyLink.R3) (Nat.zero_lt_of_lt hr) (listCycle (P i)) (r : ℤ)
  rw [Int.cast_natCast] at h
  rw [curve, h, listCycle_natCast _ r hr]

/-- The curve of a component is closed, of period `2π`. -/
theorem periodic_curve (P : PolyLink n) (i : Fin n) :
    Function.Periodic (curve P i) (2 * Real.pi) :=
  periodic_polyPath _ (listCycle_add_length (P i))

/-- The curve through the points `v 0, …, v m` is the loop `Diagram.polygonLoop v`. -/
theorem polyPath_listCycle_ofFn {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    polyPath (List.ofFn v).length (listCycle (List.ofFn v)) = Diagram.polygonLoop v := by
  funext t
  have hl : 0 < (List.ofFn v).length := by simp
  have hx : ((List.ofFn v).length : ℝ) * t / (2 * Real.pi) = t * ((m : ℝ) + 1) / (2 * Real.pi) := by
    rw [List.length_ofFn]
    push_cast
    ring
  obtain ⟨r, hr, h1, h2, z, hz⟩ :=
    exists_listCycle_eq (List.ofFn v) hl ⌊t * ((m : ℝ) + 1) / (2 * Real.pi)⌋
  have hr' : r < m + 1 := by simpa using hr
  have he : Diagram.polygonEdgeAt m (t * ((m : ℝ) + 1) / (2 * Real.pi)) = ⟨r, hr'⟩ := by
    apply Fin.ext
    have h3 := Diagram.polygonEdgeAt_coe m (t * ((m : ℝ) + 1) / (2 * Real.pi))
    rw [hz, List.length_ofFn] at h3
    have h4 : ((r : ℤ) + z * ((m + 1 : ℕ) : ℤ)) % ((m : ℤ) + 1) = r := by
      push_cast
      rw [Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')
    have h5 := h3.trans h4
    exact_mod_cast h5
  unfold polyPath Diagram.polygonLoop Diagram.polygonRun Knot.polygonPath
  rw [hx, h1, h2, he, AffineMap.lineMap_apply_module', add_comm]
  have h6 : (⟨r, hr'⟩ : Fin (m + 1)) + 1 = ⟨(r + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
    apply Fin.ext
    simp [Fin.val_add]
  simp only [List.getElem_ofFn, List.length_ofFn, h6]

/-! ### Smooth forms -/

/-- An embedded polygonal link is given by injective families of vertices. -/
theorem exists_eq_ofFn (hP : P.Embedded) :
    ∃ (m : Fin n → ℕ) (v : (i : Fin n) → Fin (m i + 1) → EuclideanSpace ℝ (Fin 3)),
      (∀ i, Function.Injective (v i)) ∧ P = fun i => List.ofFn (v i) := by
  have hlen : ∀ i, (P i).length - 1 + 1 = (P i).length := fun i => by
    have := hP.three_le i
    omega
  refine ⟨fun i => (P i).length - 1, fun i j => (P i).get (j.cast (hlen i)), fun i =>
    (hP.nodup i).injective_get.comp (Fin.cast_injective _), ?_⟩
  funext i
  refine List.ext_getElem (by simp [hlen i]) fun j hj hj' => ?_
  rw [List.getElem_ofFn]
  simp

/-- The point set of a polygonal link with `n` components is a polygonal link in the sense of
`Knot.IsPolygonalLink`. -/
theorem isPolygonalLink_carrier (hP : P.Embedded) : IsPolygonalLink P.carrier n := by
  obtain ⟨m, v, hv, rfl⟩ := exists_eq_ofFn hP
  have hinj := injOn_polygonPoint hv hP
  refine ⟨fun i => polygonPath (v i) '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1),
    fun i => ⟨m i, v i, fun p hp q hq h => ?_, rfl⟩, fun i j hij => ?_, ?_⟩
  · have h' : Diagram.polygonPoint v (⟨i, p.1⟩, p.2) = Diagram.polygonPoint v (⟨i, q.1⟩, q.2) := h
    have h1 := hinj (Set.mk_mem_prod (Set.mem_univ _) hp.2)
      (Set.mk_mem_prod (Set.mem_univ _) hq.2) h'
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact Prod.ext h1.1 h1.2
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    have h' : Diagram.polygonPoint v (⟨j, q.1⟩, q.2) = Diagram.polygonPoint v (⟨i, p.1⟩, p.2) := h
    have h1 := hinj (Set.mk_mem_prod (Set.mem_univ _) hq.2)
      (Set.mk_mem_prod (Set.mem_univ _) hp.2) h'
    exact hij (congrArg (fun z => z.1.1) h1).symm
  · ext x
    simp only [PolyLink.carrier, PolyLink.edges, edgeList_ofFn', List.mem_ofFn, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨i, r, rfl⟩, hx⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rcases ht.2.lt_or_eq with h1 | rfl
      · exact ⟨i, (r, t), ⟨trivial, ht.1, h1⟩, rfl⟩
      · exact ⟨i, (r + 1, 0), ⟨trivial, le_rfl, one_pos⟩, by simp [polygonPath]⟩
    · rintro ⟨i, ⟨r, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨_, ⟨i, r, rfl⟩, ?_⟩
      rw [segment_eq_image_lineMap]
      exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

/-- The smooth forms of a polygonal link are its roundings in the sense of `Knot.IsRoundedBy`,
where the polygons may be run through at any piecewise constant speeds. -/
theorem isSmoothForm_iff_isRoundedBy : IsSmoothForm P L ↔ P.Embedded ∧ IsRoundedBy P L := by
  refine and_congr_right fun hP => ?_
  obtain ⟨m, v, hv, rfl⟩ := exists_eq_ofFn hP
  have hc : curve (fun i => List.ofFn (v i)) = fun i => Diagram.polygonLoop (v i) :=
    funext fun i => polyPath_listCycle_ofFn (v i)
  rw [hc]
  refine ⟨isRoundedBy_ofFn hv, fun h => ?_⟩
  have hinj := injOn_polygonPoint hv hP
  obtain ⟨ρ, hρ, ε, hε, H⟩ := Diagram.PD.exists_forall_isotopic_of_isNear_polygonLoop hinj
  obtain ⟨δ, hδ, hloc⟩ := Diagram.exists_locDir_polygonLoop hinj
  obtain ⟨L₀, hL₀⟩ := Link.exists_isNear
    (fun i => Diagram.continuous_polygonLoop (v i)) (fun i => Diagram.polygonLoop_periodic (v i))
    hδ (Diagram.polygonLoop_injective hinj) hloc hρ hε
  have h₀ : NearIso (fun i => Diagram.polygonLoop (v i)) L₀ :=
    ⟨ρ, hρ, ε, hε, fun M hM => H M L₀ hM hL₀⟩
  exact h₀.isotopic ((isRoundedBy_ofFn hv h₀).isotopic h hP)

/-- Every polygonal link has a smooth form. -/
theorem exists_isSmoothForm (hP : P.Embedded) : ∃ L, IsSmoothForm P L := by
  obtain ⟨L, hL⟩ := exists_isRoundedBy hP
  exact ⟨L, isSmoothForm_iff_isRoundedBy.2 ⟨hP, hL⟩⟩

/-- The smooth forms of a polygonal link are one isotopy class. -/
theorem isSmoothForm_iff_isotopicB (h : IsSmoothForm P L) :
    IsSmoothForm P L' ↔ L.IsotopicB L' := by
  rw [isSmoothForm_iff_isRoundedBy] at h ⊢
  exact ⟨fun h' => h.2.isotopic h'.2 h.1, fun hL => ⟨h.1, h.2.trans_isotopic hL⟩⟩

/-- Every smooth link is a smooth form of a polygonal link. -/
theorem exists_polygonalLink (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ P, IsSmoothForm P L := by
  obtain ⟨P, B, γ, q, hq, hP, -, hL⟩ := L.exists_realises
  exact ⟨P, isSmoothForm_iff_isRoundedBy.2 ⟨hP, B, γ, q, hq, hL⟩⟩

/-- The smooth forms of some components of a polygonal link are the same components of its smooth
forms. -/
theorem isSmoothForm_sublink {m : ℕ} (h : IsSmoothForm P L) (f : Fin m ↪ Fin n)
    (hf : PolyLink.Embedded fun j => P (f j)) :
    IsSmoothForm (fun j => P (f j)) (L.sublink f) := by
  rw [isSmoothForm_iff_isRoundedBy] at h ⊢
  exact ⟨hf, h.2.sublink h.1 f⟩

/-- The square with vertices `(1, 0, 0)`, `(0, 1, 0)`, `(-1, 0, 0)`, `(0, -1, 0)`. -/
noncomputable def square : PolyLink 1 :=
  polyLink 1 1 [[(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]]

/-- The square is a simple polygon. -/
theorem embedded_square : square.Embedded :=
  IsValid.embedded one_pos (by decide) rfl

/-- A curve moves in the directions in which it advances. -/
private theorem dirNear_self {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Differentiable ℝ g) {ρ : ℝ}
    (hρ : 0 < ρ) : DirNear g g ρ := by
  intro x w m hm hmono
  have hd : HasDerivAt (fun y => inner ℝ (g y) w) (inner ℝ (deriv g x) w) x := by
    simpa using (hg x).hasDerivAt.inner ℝ (hasDerivAt_const x w)
  refine hm.trans_le (ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi x)
    (lt_irrefl x)).1 hd.hasDerivWithinAt) ?_)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hρ)] with y hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1), ← inner_sub_left]
  exact hmono x y (by linarith) hy.1.le hy.2.le

/-- The unknot is a smooth form of the square. -/
theorem isSmoothForm_square_unknot : IsSmoothForm square Knot.unknot := by
  obtain ⟨L, hL⟩ := exists_isSmoothForm embedded_square
  refine (isSmoothForm_iff_isotopicB hL).2 ?_
  obtain ⟨B, γ, q, hq, hN⟩ := (isSmoothForm_iff_isRoundedBy.1 hL).2
  have hs : square 0 = [Kirby.DualHandles.circlePt 0, Kirby.DualHandles.circlePt (Real.pi / 2),
      Kirby.DualHandles.circlePt Real.pi, Kirby.DualHandles.circlePt (3 * Real.pi / 2)] := by
    have h3 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    have h0 : square 0 = [(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)].map (point 1) := rfl
    rw [h0]
    simp [Kirby.DualHandles.circlePt, point, h3, Real.sin_add, Real.cos_add]
  -- the circle, run through at a speed that follows the square
  obtain ⟨θ, hθs, hθd, hθp, δ, hδ, hθ⟩ := hq.exists_round_square hs
  set M := Knot.unknot.reparam (fun _ => θ) (fun _ => hθs) (fun _ => hθd) fun _ => hθp
  have hM : ∀ i t, M i t = Kirby.DualHandles.circlePt (θ t) := fun i t => by
    rw [Subsingleton.elim i 0]
    rfl
  have hNM : NearIso M L := by
    refine hN.of_segment hq.continuous (fun i => (M.contDiff i).continuous) hq.periodic
      M.periodic hδ (fun a ha i j s t he => ⟨Subsingleton.elim i j, ?_⟩) fun a ha i => ?_
    · rw [hM, hM, Subsingleton.elim i 0, Subsingleton.elim j 0] at he
      exact (hθ a ha).2.2 s t he
    · simp only [hM]
      rw [Subsingleton.elim i 0]
      exact (hθ a ha).1
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hNM
  exact (H M ⟨fun i t => by simp [hε.le], fun i =>
    dirNear_self ((M.contDiff i).differentiable (by simp)) hρ⟩).symm.trans
      (Knot.unknot.isotopic_reparam _ _ _ _).symm

/-- The trefoil is no smooth form of the square. -/
theorem not_isSmoothForm_square_leftTrefoil : ¬ IsSmoothForm square Knot.leftTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot
    ((isSmoothForm_iff_isotopicB h).1 isSmoothForm_square_unknot)

/-! ### Elementary moves -/

/-- An elementary move can be undone by an elementary move. -/
theorem isElementaryMove_comm : IsElementaryMove P P' ↔ IsElementaryMove P' P := by
  unfold IsElementaryMove
  tauto

/-- An elementary move keeps the smooth forms. -/
theorem isSmoothForm_iff_of_isElementaryMove (h : IsElementaryMove P P') :
    IsSmoothForm P L ↔ IsSmoothForm P' L := by
  have key : ∀ {P P' : PolyLink n}, P.Embedded → P'.Embedded → AddsVertex P P' →
      ∀ {L}, IsSmoothForm P L → IsSmoothForm P' L := by
    rintro P P' - hP' ⟨Q, hQ, hr⟩ L hL
    rw [isSmoothForm_iff_isRoundedBy] at hL ⊢
    exact ⟨hP', (hL.2.move hL.1 hQ).of_isRotated hr⟩
  have both : ∀ {P P' : PolyLink n}, P.Embedded → P'.Embedded → AddsVertex P P' →
      ∀ {L}, IsSmoothForm P L ↔ IsSmoothForm P' L := by
    intro P P' hP hP' ha L
    obtain ⟨L₀, h₀⟩ := exists_isSmoothForm hP
    rw [isSmoothForm_iff_isotopicB h₀, isSmoothForm_iff_isotopicB (key hP hP' ha h₀)]
  rcases h.2.2 with h' | h'
  · exact both h.1 h.2.1 h'
  · exact (both h.2.1 h.1 h').symm

/-- A vertex may be put anywhere on an edge of a polygonal link. -/
theorem isElementaryMove_subdivide (hP : P.Embedded) {i : Fin n}
    {A B C : EuclideanSpace ℝ (Fin 3)} {l : List (EuclideanSpace ℝ (Fin 3))}
    (h : P i = A :: B :: l) (hC : C ∈ openSegment ℝ A B) :
    IsElementaryMove P (Function.update P i (A :: C :: B :: l)) := by
  have hm : P.Move (Function.update P i (A :: C :: B :: l)) :=
    ⟨i, A, B, C, l, h ▸ List.IsRotated.refl _, rfl, Or.inl hC⟩
  exact ⟨hP, hm.embedded hP, Or.inl ⟨_, hm, fun _ => List.IsRotated.refl _⟩⟩

/-! ### The point sets of elementary moves -/

open Published.PolygonalKnot in
/-- The triangle `A B C` is free on the edge `A B` of a polygonal link exactly if the vertex `C` may
be put between `A` and `B` and does not lie on their line. -/
theorem isFreeTriangle_iff {A B C : EuclideanSpace ℝ (Fin 3)} (hAB : (A, B) ∈ P.edges)
    (hne : A ≠ B) : IsFreeTriangle P.carrier A B C ↔ (∀ t : ℝ, C ≠ A + t • (B - A)) ∧
      ∀ x ∈ PolyLink.triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B := by
  have h1 : convexHull ℝ {A, B, C} = PolyLink.triangle A B C := by
    ext x
    rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin]
    constructor
    · rintro ⟨_, rfl, _, ⟨b, c, hb, hc, hbc, rfl⟩, s, t, hs, ht, hst, rfl⟩
      exact ⟨s, t * b, t * c, hs, by positivity, by positivity,
        by rw [add_assoc, ← mul_add, hbc, mul_one, hst], by module⟩
    · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
      rcases eq_or_ne (b + c) 0 with h0 | h0
      · obtain rfl : b = 0 := by linarith
        obtain rfl : c = 0 := by linarith
        obtain rfl : a = 1 := by linarith
        exact ⟨A, rfl, B, left_mem_segment ℝ _ _, by simpa using left_mem_segment ℝ A B⟩
      · refine ⟨A, rfl, (b / (b + c)) • B + (c / (b + c)) • C, ⟨_, _, by positivity, by positivity,
          by field_simp, rfl⟩, a, b + c, ha, by positivity, by linarith, ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0, add_assoc]
  have h2 : Collinear ℝ {A, B, C} ↔ ∃ t : ℝ, C = A + t • (B - A) := by
    constructor
    · intro h
      have h3 := h.mem_affineSpan_of_mem_of_ne (p₃ := C) (by simp) (by simp) (by simp) hne
      rw [← vsub_vadd C A, vadd_left_mem_affineSpan_pair] at h3
      obtain ⟨t, ht⟩ := h3
      exact ⟨t, (add_eq_of_eq_sub' ht).symm⟩
    · rintro ⟨t, rfl⟩
      have := collinear_insert_of_mem_affineSpan_pair (smul_vsub_vadd_mem_affineSpan_pair t A B)
      rwa [vadd_eq_add, vsub_eq_sub, add_comm, Set.insert_comm, Set.pair_comm] at this
  rw [IsFreeTriangle, h1, h2, not_exists]
  refine and_congr_right fun _ => ⟨fun h x hx hx' => h.le ⟨hx, hx'⟩, fun h =>
    Set.Subset.antisymm (fun x hx => h x hx.1 hx.2) fun x hx =>
      ⟨PolyLink.segment_subset_triangle A B C hx, PolyLink.segment_subset_carrier hAB hx⟩⟩

open Published.PolygonalKnot in
/-- Putting a new vertex between the ends of an edge pushes this edge. -/
theorem carrier_update (hP : P.Embedded) {i : Fin n} {A B : EuclideanSpace ℝ (Fin 3)}
    {l : List (EuclideanSpace ℝ (Fin 3))} (h : (P i).IsRotated (A :: B :: l))
    (C : EuclideanSpace ℝ (Fin 3)) :
    PolyLink.carrier (Function.update P i (A :: C :: B :: l)) = pushEdge P.carrier A B C := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    rcases (PolyLink.mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', hne⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
    · by_cases hx' : x ∈ segment ℝ A B
      · rcases (hP.inter e he' (A, B) (PolyLink.mem_edges_of_isRotated h) hne x hx hx').2 with
          rfl | rfl
        · exact Or.inr (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inr (Or.inr (right_mem_segment ℝ _ _))
      · exact Or.inl ⟨⟨e, he', hx⟩, hx'⟩
  · rintro (⟨⟨e, he, hx⟩, hx'⟩ | hx | hx)
    · refine ⟨e, (PolyLink.mem_edges_insert hP h C).2 (Or.inr (Or.inr ⟨he, ?_⟩)), hx⟩
      rintro rfl
      exact hx' hx
    · exact PolyLink.segment_left_subset_carrier_insert hP h C hx
    · exact PolyLink.segment_right_subset_carrier_insert hP h C hx

open Published.PolygonalKnot in
/-- **Triangle moves.** An elementary move changes the point set by a triangle move or the inverse
of one, or not at all. -/
theorem isTriangleMove_carrier (h : IsElementaryMove P P') : P.carrier = P'.carrier ∨
    IsTriangleMove P.carrier P'.carrier ∨ IsTriangleMove P'.carrier P.carrier := by
  have key : ∀ {P P' : PolyLink n}, P.Embedded → AddsVertex P P' →
      P.carrier = P'.carrier ∨ IsTriangleMove P.carrier P'.carrier := by
    rintro P P' hP ⟨Q, ⟨i, A, B, C, l, hl, rfl, hC⟩, hQ⟩
    have hAB := PolyLink.mem_edges_of_isRotated hl
    have hc : P'.carrier = PolyLink.carrier (Function.update P i (A :: C :: B :: l)) := by
      ext x
      exact exists_congr fun e => and_congr_left' (exists_congr fun j =>
        (PolyLink.mem_edgeList_of_isRotated (hQ j)).symm)
    rcases hC with hC | hC
    · rw [hc, PolyLink.carrier_insert_of_mem_segment hP hl (openSegment_subset_segment ℝ A B hC)]
      exact Or.inl rfl
    · exact Or.inr ⟨A, B, C, (isFreeTriangle_iff hAB (hP.fst_ne_snd hAB)).2 hC,
        hc.trans (carrier_update hP hl C)⟩
  rcases h.2.2 with h' | h'
  · exact (key h.1 h').imp_right Or.inl
  · exact (key h.2.1 h').imp Eq.symm Or.inr

open Published.PolygonalKnot in
/-- Pushing an edge of a polygonal link across a free triangle is an elementary move. -/
theorem exists_isElementaryMove (hP : P.Embedded) {A B C : EuclideanSpace ℝ (Fin 3)}
    (hAB : (A, B) ∈ P.edges) (hC : IsFreeTriangle P.carrier A B C) :
    ∃ P', IsElementaryMove P P' ∧ P'.carrier = pushEdge P.carrier A B C := by
  obtain ⟨i, l, hl⟩ := hP.exists_isRotated hAB
  have hm : P.Move (Function.update P i (A :: C :: B :: l)) :=
    ⟨i, A, B, C, l, hl, rfl, Or.inr ((isFreeTriangle_iff hAB (hP.fst_ne_snd hAB)).1 hC)⟩
  exact ⟨_, ⟨hP, hm.embedded hP, Or.inl ⟨_, hm, fun _ => List.IsRotated.refl _⟩⟩,
    carrier_update hP hl C⟩

/-! ### Two triangles -/

/-- Two triangles that are not linked: the first in the plane `z = 0`, the second upright. -/
noncomputable def apartTriangles : PolyLink 2 :=
  polyLink 2 1 [[(-2, -2, 0), (2, -2, 0), (0, -3, 0)], [(0, 0, -1), (0, 0, 1), (0, 5, 0)]]

/-- The upright triangle, and the flat one with the further vertex `(0, y, 0)` on the way from its
first vertex to its second. -/
noncomputable def withVertex (y : ℤ) : PolyLink 2 :=
  polyLink 2 1 [[(-2, -2, 0), (0, y, 0), (2, -2, 0), (0, -3, 0)],
    [(0, 0, -1), (0, 0, 1), (0, 5, 0)]]

/-- The two triangles are disjoint simple polygons. -/
theorem embedded_apartTriangles : apartTriangles.Embedded :=
  IsValid.embedded one_pos (by decide) rfl

/-- With the vertex `(0, 2, 0)` the flat polygon is simple and disjoint from the upright one. -/
theorem embedded_withVertex_two : (withVertex 2).Embedded :=
  IsValid.embedded one_pos (by decide) rfl

/-- Pushing an edge across a triangle that meets nothing else is an elementary move. -/
theorem isElementaryMove_withVertex_neg_one :
    IsElementaryMove apartTriangles (withVertex (-1)) := by
  have hm : apartTriangles.Move (Function.update apartTriangles 0 [point 1 (-2, -2, 0),
      point 1 (0, -1, 0), point 1 (2, -2, 0), point 1 (0, -3, 0)]) :=
    CanInsert.move one_pos (by decide) (List.IsRotated.refl _)
  have he : Function.update apartTriangles 0 [point 1 (-2, -2, 0), point 1 (0, -1, 0),
      point 1 (2, -2, 0), point 1 (0, -3, 0)] = withVertex (-1) :=
    (polyLink_set (n := 2) (s := 1)
      (S := [[(-2, -2, 0), (2, -2, 0), (0, -3, 0)], [(0, 0, -1), (0, 0, 1), (0, 5, 0)]]) rfl 0
      [(-2, -2, 0), (0, -1, 0), (2, -2, 0), (0, -3, 0)]).symm
  exact ⟨embedded_apartTriangles, he ▸ hm.embedded embedded_apartTriangles,
    Or.inl ⟨_, hm, fun i => by rw [he]⟩⟩

/-- Pushing an edge across another component is no elementary move, although the result is again a
polygonal link, with its two components linked. -/
theorem not_isElementaryMove_withVertex_two :
    ¬ IsElementaryMove apartTriangles (withVertex 2) := by
  have hinj := point_injective (s := 1) one_pos
  rintro ⟨-, -, ⟨Q, ⟨i, A, B, C, l, hr, rfl, hC⟩, hQ⟩ | ⟨Q, ⟨i, A, B, C, l, hr, rfl, hC⟩, hQ⟩⟩
  · have hi : i = 0 := by
      by_contra hi
      have h0 := (hQ 0).perm.length_eq
      rw [Function.update_of_ne (Ne.symm hi)] at h0
      simp [apartTriangles, withVertex, polyLink] at h0
    subst hi
    have h0 := hQ 0
    rw [Function.update_self] at h0
    obtain ⟨k, hk⟩ := h0.symm
    have hk4 := Nat.mod_lt k (show 0 < 4 by norm_num)
    rw [← List.rotate_mod] at hk
    change (withVertex 2 0).rotate (k % 4) = _ at hk
    have hmem : ∀ X ∈ A :: B :: l, X ∈ apartTriangles 0 := fun X hX => hr.mem_iff.2 hX
    have hno : point 1 (0, 2, 0) ∉ apartTriangles 0 := by
      simp [apartTriangles, polyLink, hinj.eq_iff]
    have hw : withVertex 2 0 = [point 1 (-2, -2, 0), point 1 (0, 2, 0), point 1 (2, -2, 0),
      point 1 (0, -3, 0)] := rfl
    rw [hw] at hk
    interval_cases hkk : k % 4
    · simp at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      rcases hC with hC | ⟨-, hC⟩
      · obtain ⟨a, b, -, -, hab, h⟩ := hC
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
        simp at h1
        linarith
      · have h1 := hC 0 ⟨1 / 4, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          ⟨(point 1 (0, 0, -1), point 1 (0, 0, 1)), ⟨1, ?_⟩, 1 / 2, 1 / 2, by norm_num, by norm_num,
            by norm_num, ?_⟩
        · obtain ⟨a, b, -, -, hab, h⟩ := h1
          have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
          simp at h1
          linarith
        · ext j
          fin_cases j <;> simp
          norm_num
        · simp [apartTriangles, polyLink, PolyLink.edgeList]
        · ext j
          fin_cases j <;> simp
    · simp [List.rotate] at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      exact hno (hmem _ (by simp))
    · simp [List.rotate] at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      exact hno (hmem _ (by simp))
    · simp [List.rotate] at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      exact hno (hmem _ (by simp))
  · have h0 := (hQ 0).perm.length_eq
    by_cases hi : i = 0
    · subst hi
      have h1 : 4 = l.length + 2 := hr.perm.length_eq
      rw [Function.update_self] at h0
      have h2 : l.length + 3 = 3 := h0
      omega
    · rw [Function.update_of_ne (Ne.symm hi)] at h0
      simp [apartTriangles, withVertex, polyLink] at h0

end Published3.PolygonalLink
