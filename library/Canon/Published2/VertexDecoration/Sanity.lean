/-
Tests for decorations of glued tetrahedra by vectors.
-/
import Canon.Lemmas.Links2.VertexDecoration.FigureEight
import Canon.Lemmas.Links2.VertexDecoration.ShapeParameter
import Canon.Models.DoubledTetrahedronLink
import Canon.Ptolemy.Decoration
import Canon.Published2.VertexDecoration

/-!
# Tests for decorations of glued tetrahedra by vectors

* Example: the two regular ideal tetrahedra of the figure-eight knot complement.
* Non-example: a tetrahedron with an edge at which two of its faces are glued to each other.
* Properties: the vectors determine the matrices up to sign; around an edge the matrices multiply
  to `± 1`; the shapes are neither `0` nor `1`.
* Link: the decorated representations in `SL(2, ℂ)` of `Ptolemy`.
-/

namespace Published2.VertexDecoration.Sanity

open Matrix
open scoped MatrixGroups

/-- A vector that is a unit of the integers times another one is equal to it up to sign. -/
theorem eq_or_eq_neg_of_units {v w : Fin 2 → ℂ} {s : ℤˣ} (h : v = ((s : ℤ) : ℂ) • w) :
    v = w ∨ v = -w := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- Example.  The complement of the figure-eight knot, with its complete hyperbolic structure. -/
noncomputable def figureEight : VertexDecoration FigureEightKnot.gluing where
  vector := figureEightVector
  transition f :=
    if f.1 = 0 then figureEightMatrix f.2 else (figureEightMatrix (![0, 1, 3, 2] f.2))⁻¹
  transition_mulVec := by
    rintro ⟨t, j⟩ i h
    obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    · exact eq_or_eq_neg_of_units (figureEightMatrix_mulVec j i h)
    · have hj : ∀ j, FigureEightKnot.gluingPerm (![0, 1, 3, 2] j) (![0, 1, 3, 2] j) = j := by decide
      obtain ⟨k, rfl⟩ := (FigureEightKnot.gluingPerm (![0, 1, 3, 2] j)).surjective i
      have hk : k ≠ ![0, 1, 3, 2] j := fun hk => h (hk ▸ hj j)
      have h1 := inv_mulVec_eq (figureEightMatrix_mulVec (![0, 1, 3, 2] j) k hk)
      have h2 : FigureEightKnot.gluing.vertexMap (1, j)
          (FigureEightKnot.gluingPerm (![0, 1, 3, 2] j) k) = k :=
        (FigureEightKnot.gluingPerm (![0, 1, 3, 2] j)).symm_apply_apply k
      rw [h2]
      exact eq_or_eq_neg_of_units h1
  det_ne_zero := det_figureEightVector_ne_zero

/-- Example.  The two tetrahedra of the figure-eight knot complement are regular: their shapes are
the sixth root of unity in the upper half-plane, and no other numbers. -/
theorem exists_hasShapes_figureEight :
    ∃ d : VertexDecoration FigureEightKnot.gluing, d.vector = figureEightVector ∧
      ∀ z, d.HasShapes z ↔ z = fun _ => omega := by
  have h (t : Fin 2) : Hyperbolic.shapeParameter (figureEight.point t) = omega :=
    (shapeParameter_eq_div _ _).trans (figureEightVector_shape t)
  refine ⟨figureEight, rfl, fun z => ?_⟩
  simp only [HasShapes, h, funext_iff, eq_comm]

variable {τ : Type*} {g : TetrahedralGluing τ} (d : VertexDecoration g)

/-- Property.  The shapes as quotients of determinants of the vectors. -/
theorem hasShapes_iff (z : τ → ℂ) : d.HasShapes z ↔ ∀ t,
    (of ![d.vector t 0, d.vector t 2]).det * (of ![d.vector t 1, d.vector t 3]).det =
      z t * ((of ![d.vector t 0, d.vector t 3]).det * (of ![d.vector t 1, d.vector t 2]).det) :=
  forall_congr' fun t => by
    rw [← div_eq_iff (mul_ne_zero (d.det_ne_zero t 0 3 (by decide))
      (d.det_ne_zero t 1 2 (by decide))), ← shapeParameter_eq_div _ (d.vector_ne_zero t)]
    rfl

/-- Property.  The shapes are neither `0` nor `1`. -/
theorem ne_zero_and_ne_one {z : τ → ℂ} (h : d.HasShapes z) (t : τ) : z t ≠ 0 ∧ z t ≠ 1 := by
  have h1 := (hasShapes_iff d z).1 h t
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0, zero_mul] at h1
    exact mul_ne_zero (d.det_ne_zero t 0 2 (by decide)) (d.det_ne_zero t 1 3 (by decide)) h1
  · refine mul_ne_zero (d.det_ne_zero t 0 1 (by decide)) (d.det_ne_zero t 2 3 (by decide)) ?_
    rw [h0, one_mul] at h1
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at h1 ⊢
    linear_combination h1

/-- Property.  The vectors determine the matrices up to sign. -/
theorem transition_eq_or_eq_neg (d' : VertexDecoration g) (h : d'.vector = d.vector)
    (f : τ × Fin 4) : d'.transition f = d.transition f ∨ d'.transition f = -d.transition f := by
  have key (i : Fin 4) (hi : i ≠ f.2) :
      (d'.transition f).1 *ᵥ d.vector f.1 i = (d.transition f).1 *ᵥ d.vector f.1 i ∨
        (d'.transition f).1 *ᵥ d.vector f.1 i = -((d.transition f).1 *ᵥ d.vector f.1 i) := by
    have h1 := d'.transition_mulVec f i hi
    have h2 := d.transition_mulVec f i hi
    rw [h] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 4, i ≠ j ∧ i ≠ f.2 ∧ j ≠ f.2 := by
    generalize f.2 = k
    revert k
    decide
  exact eq_or_eq_neg_of_mulVec (key i hi) (key j hj) (d.det_ne_zero f.1 i j hij)

/-- Property.  Along the tetrahedra around an edge, with the ends `i k` and `j k` in the `k`-th one,
the matrices multiply to `± 1`. -/
theorem prod_around_edge (f : ℕ → τ × Fin 4) (i j : ℕ → Fin 4)
    (hf : ∀ k, (f (k + 1)).1 = (g.partner (f k)).1)
    (hi : ∀ k, i k ≠ (f k).2 ∧ i (k + 1) = g.vertexMap (f k) (i k))
    (hj : ∀ k, j k ≠ (f k).2 ∧ j (k + 1) = g.vertexMap (f k) (j k)) (hij : i 0 ≠ j 0)
    {n : ℕ} (hn : (f n).1 = (f 0).1 ∧ i n = i 0 ∧ j n = j 0) :
    ((List.range n).map fun k => d.transition (f k)).reverse.prod = 1 ∨
      ((List.range n).map fun k => d.transition (f k)).reverse.prod = -1 := by
  have key (i : ℕ → Fin 4) (hi : ∀ k, i k ≠ (f k).2 ∧ i (k + 1) = g.vertexMap (f k) (i k))
      (n : ℕ) : ((List.range n).map fun k => d.transition (f k)).reverse.prod.1 *ᵥ
          d.vector (f 0).1 (i 0) = d.vector (f n).1 (i n) ∨
        ((List.range n).map fun k => d.transition (f k)).reverse.prod.1 *ᵥ
          d.vector (f 0).1 (i 0) = -d.vector (f n).1 (i n) := by
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
        List.reverse_singleton, List.singleton_append, List.prod_cons,
        Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hf, (hi n).2]
      have h1 := d.transition_mulVec (f n) (i n) (hi n).1
      rcases ih with ih | ih <;> rcases h1 with h1 | h1 <;> rw [ih] <;>
        simp only [mulVec_neg, h1, neg_neg, true_or, or_true]
  have h1 := key i hi n
  have h2 := key j hj n
  rw [hn.1, hn.2.1] at h1
  rw [hn.1, hn.2.2] at h2
  refine eq_or_eq_neg_of_mulVec ?_ ?_ (d.det_ne_zero (f 0).1 _ _ hij) <;>
    simpa only [Matrix.SpecialLinearGroup.coe_one, one_mulVec]

/-- Non-example.  If two faces of a tetrahedron are glued by the exchange of the two vertices off
their common edge, the matrix fixes the lines of the edge and so is `± 1`, but it has to carry one
of the other two vertices to the other one. -/
theorem isEmpty_foldGluing : IsEmpty (VertexDecoration TetrahedralGluing.foldGluing) := by
  refine ⟨fun d => ?_⟩
  have h (i : Fin 4) (hi : i ≠ 0) :
      (d.transition (0, 0)).1 *ᵥ d.vector 0 i = d.vector 0 (Equiv.swap 0 1 i) ∨
        (d.transition (0, 0)).1 *ᵥ d.vector 0 i = -d.vector 0 (Equiv.swap 0 1 i) :=
    d.transition_mulVec (0, 0) i hi
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [Equiv.swap_apply_right] at h1
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h2 h3
  have h4 : d.vector 0 1 = d.vector 0 0 ∨ d.vector 0 1 = -d.vector 0 0 := by
    rcases eq_or_eq_neg_of_mulVec (B := 1) (by simpa using h2) (by simpa using h3)
      (d.det_ne_zero 0 2 3 (by decide)) with h | h <;> rw [h] at h1
    · simpa only [Matrix.SpecialLinearGroup.coe_one, one_mulVec] using h1
    · simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_mulVec,
        one_mulVec, neg_inj, neg_eq_iff_eq_neg, neg_neg, or_comm] using h1
  refine d.det_ne_zero 0 0 1 (by decide) ?_
  rcases h4 with h4 | h4 <;> rw [h4, det_fin_two] <;> simp [mul_comm]

/-- The first columns of two representatives of a coset agree. -/
theorem mulVec_eq_of_mk_eq {A B : SL(2, ℂ)}
    (h : (A : SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) = B) : A.1 *ᵥ ![1, 0] = B.1 *ᵥ ![1, 0] := by
  obtain ⟨u, hu, huB⟩ := Subgroup.mem_map.1 (QuotientGroup.eq.1 h)
  have h0 : u.1.1 *ᵥ ![1, 0] = ![1, 0] := by
    have h1 : u.1.1 0 0 = 1 := congrFun (MonoidHom.mem_ker.1 hu) 0
    have h2 : u.1.1 1 0 = 0 := u.2 (show id (0 : Fin 2) < id 1 by decide)
    ext i
    fin_cases i <;> simp [h1, h2]
  have hB : B = A * u.1 := (mul_inv_cancel_left A B).symm.trans (congrArg (A * ·) huB.symm)
  rw [hB, Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h0]

/-- Link.  A generic decorated representation in `SL(2, ℂ)`, with a lift `ξ t` of every tetrahedron,
gives a decoration by vectors: the first columns of representatives of its cosets.  The matrix of a
face is the value of the representation at the loop through that face. -/
theorem exists_of_decoratedRepresentation {Y : Type*} [TopologicalSpace Y]
    {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} (D : Ptolemy.DecoratedRepresentation g ι y₀ 2)
    (hD : D.IsGeneric) (ξ : ∀ t, Path.Homotopic.Quotient y₀ (ι (g.centre t))) :
    ∃ d : VertexDecoration g,
      (∀ t i (A : SL(2, ℂ)), (A : SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) = D.coset t (ξ t) i →
        d.vector t i = A.1 *ᵥ ![1, 0]) ∧
      ∀ f, d.transition f = D.rep (FundamentalGroup.fromPath
        (((ξ f.1).trans ⟦(g.crossing f).map ι.continuous⟧).trans (ξ (g.partner f).1).symm)) := by
  have hA (t : τ) (i : Fin 4) : (((D.coset t (ξ t) i).out : SL(2, ℂ)) :
      SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) = D.coset t (ξ t) i := QuotientGroup.out_eq' _
  refine ⟨{
    vector := fun t i => (D.coset t (ξ t) i).out.1 *ᵥ ![1, 0]
    transition := fun f => D.rep (FundamentalGroup.fromPath
      (((ξ f.1).trans ⟦(g.crossing f).map ι.continuous⟧).trans (ξ (g.partner f).1).symm))
    transition_mulVec := fun f i hi => Or.inl ?_
    det_ne_zero := fun t i j hij => ?_ }, fun t i A h => mulVec_eq_of_mk_eq ((hA t i).trans h.symm),
    fun f => rfl⟩
  · set q : FundamentalGroup Y y₀ := FundamentalGroup.fromPath
      (((ξ f.1).trans ⟦(g.crossing f).map ι.continuous⟧).trans (ξ (g.partner f).1).symm) with hq
    have h1 := D.coset_equivariant q⁻¹ (g.partner f).1 (ξ (g.partner f).1) (g.vertexMap f i)
    have h2 : (FundamentalGroup.toPath q⁻¹⁻¹).trans (ξ (g.partner f).1) =
        (ξ f.1).trans ⟦(g.crossing f).map ι.continuous⟧ := by
      simp [hq, Path.Homotopic.Quotient.trans_assoc]
    rw [h2, D.coset_crossing f (ξ f.1) i hi] at h1
    rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]
    refine mulVec_eq_of_mk_eq ?_
    rw [hA]
    change D.rep q • (((D.coset f.1 (ξ f.1) i).out : SL(2, ℂ)) :
      SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) = _
    rw [hA, h1, map_inv, smul_inv_smul]
  · have key (i j : Fin 4) (hij : i < j) : (of ![(D.coset t (ξ t) i).out.1 *ᵥ ![1, 0],
        (D.coset t (ξ t) j).out.1 *ᵥ ![1, 0]]).det ≠ 0 := by
      have h := hD t (ξ t) _ (hA t) (fun k => if k = i ∨ k = j then 1 else 0)
        (by revert i j; decide)
      rw [← det_transpose] at h
      refine fun h0 => h ?_
      rw [← h0]
      congr 1
      ext k l
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (fin_cases k <;> fin_cases l <;> simp <;> rfl)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · refine fun h0 => key j i h ?_
      rw [det_fin_two] at h0 ⊢
      simp only [of_apply, cons_val_zero, cons_val_one] at h0 ⊢
      linear_combination -h0

end Published2.VertexDecoration.Sanity
