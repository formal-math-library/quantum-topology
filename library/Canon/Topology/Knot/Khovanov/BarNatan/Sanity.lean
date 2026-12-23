/-
Tests of the cobordisms of flat tangles.
-/
import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.Associator
import Canon.Lemmas.FlatTangle.RoundCircle
import Canon.Lemmas.TopManifold.KleinBottle
import Canon.Manifold.Models.ClosedBall
import Canon.TopManifold.Orientation.Sanity
import Canon.Topology.Knot.Khovanov.BarNatan

/-!
# Tests of the cobordisms of flat tangles
-/

noncomputable section

open FlatTangle Set Topology TopManifold
open Manifold (ClosedBall)
open scoped ContDiff Manifold

namespace ComplementaryLemmas.AbstractCobordism

/-- The closed disc is orientable: its inside is an open subset of the plane. -/
theorem nonempty_orientation_closedDisc : Nonempty (Orientation 2 (ClosedBall 2)) := by
  have h : ∀ s : Set (ClosedBall 2), s = {x | ‖x.val‖ < 1} →
      IsOpenEmbedding fun x : ↥s => x.1.val := by
    rintro s rfl
    refine ⟨ClosedBall.isEmbedding_val.comp IsEmbedding.subtypeVal, ?_⟩
    have : range (fun x : ↥{x : ClosedBall 2 | ‖x.val‖ < 1} => x.1.val) = Metric.ball 0 1 := by
      ext v
      simp only [mem_range, Subtype.exists, mem_ball_zero_iff]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hv => ⟨.mk v hv.le, hv, rfl⟩⟩
    rw [this]
    exact Metric.isOpen_ball
  exact nonempty_orientation_of_isOpenEmbedding _
    (h _ (manifoldInterior_eq_modelInterior.trans ClosedBall.interior_eq))

/-- The boundary of the closed disc is the unit circle. -/
theorem mem_boundary_closedDisc_iff (x : ClosedBall 2) :
    x ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.val
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  rw [ClosedBall.boundary_eq, mem_ofPred_eq, ← h,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The disc is an abstract cobordism from the empty tangle to a round circle. -/
def disc : FlatTangle.AbstractCobordism emptyTangle roundCircle where
  Surface := ClosedBall 2
  orientable := nonempty_orientation_closedDisc
  boundaryMap x := ((x.1.val 0 / 4, 1 / 2 + x.1.val 1 / 4), 1)
  isEmbedding := by
    have : IsEmbedding fun v : EuclideanSpace ℝ (Fin 2) =>
        (((v 0 / 4, 1 / 2 + v 1 / 4), 1) : (ℝ × ℝ) × ℝ) := by
      refine IsEmbedding.of_leftInverse
        (f := fun p : (ℝ × ℝ) × ℝ => !₂[4 * p.1.1, 4 * (p.1.2 - 1 / 2)]) (fun v => ?_)
        (by fun_prop) (by fun_prop)
      ext i
      fin_cases i <;> simp <;> ring
    exact this.comp (ClosedBall.isEmbedding_val.comp IsEmbedding.subtypeVal)
  range_boundaryMap := by
    ext ⟨⟨x, y⟩, t⟩
    simp only [carrier_emptyTangle, markedPoints_zero_zero, mem_empty_iff_false, and_false,
      ofPred_false, empty_union, union_empty, mem_ofPred_eq, mem_carrier_roundCircle, mem_range,
      Subtype.exists, mem_boundary_closedDisc_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hv, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, h⟩
      have hv : ‖!₂[4 * x, 4 * (y - 1 / 2)]‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      refine ⟨.mk !₂[4 * x, 4 * (y - 1 / 2)]
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv).le, ?_, ?_⟩
      · simp
        linarith
      · simp

/-- The Klein bottle is not the surface of an abstract cobordism. -/
theorem isEmpty_homeomorph_kleinBottle {m n : ℕ} {a b : FlatTangle m n}
    (C : FlatTangle.AbstractCobordism a b) :
    IsEmpty (C.Surface ≃ₜ MappingTorusB (Homeomorph.inv Circle)) := by
  refine ⟨fun h => ?_⟩
  have hchart (x : C.Surface) :
      ∃ e : OpenPartialHomeomorph C.Surface (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := by
    obtain ⟨e, he⟩ := exists_chart_kleinBottle (h x)
    exact ⟨h.toOpenPartialHomeomorph.trans e, by simpa⟩
  obtain ⟨ν⟩ := (nonempty_orientation_iff_nonempty_rOrientation hchart).1 C.orientable
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq h.symm h.symm.isOpenEmbedding ν
  exact isEmpty_rOrientation_kleinBottle.false ρ

end ComplementaryLemmas.AbstractCobordism

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle.Cobordism

variable {m n : ℕ} {a b : FlatTangle m n}

/-- The product surface is swept out by the tangle that stands still. -/
theorem isIsotopyTrace_of_carrier_eq_product {S : Cobordism a a}
    (hS : S.carrier = product a.carrier) : S.IsIsotopyTrace :=
  ⟨fun _ y => y, contDiff_snd, fun _ _ => by simp, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, by
    ext ⟨⟨x, y⟩, t⟩
    simp [hS, product, and_comm]⟩

/-- Three flat tangles can be composed in two ways. The surface between the two composites, which
represents the associator, is swept out. -/
theorem exists_isIsotopyTrace_assoc {k l : ℕ} (a : FlatTangle m n) (b : FlatTangle k m)
    (c : FlatTangle l k) {P Q : FlatTangle l n}
    (hP : P.carrier = FlatTangle.comp c.carrier (FlatTangle.comp b.carrier a.carrier))
    (hQ : Q.carrier = FlatTangle.comp (FlatTangle.comp c.carrier b.carrier) a.carrier) :
    ∃ S : Cobordism P Q, S.IsIsotopyTrace := by
  obtain ⟨φ, hφ, S, hS⟩ := exists_cobordism_assoc a b c hP hQ
  exact ⟨S, φ, hφ.contDiff, hφ.deriv_pos, hφ.apply_ends, hφ.zero_apply, hS⟩

/-- The surface of a unitor, from the composite with vertical segments to the tangle, is swept
out. -/
theorem exists_isIsotopyTrace_unitor (a : FlatTangle m n) {P : FlatTangle m n}
    (hP : P.carrier = FlatTangle.comp a.carrier (FlatTangle.vert n)) :
    ∃ S : Cobordism P a, S.IsIsotopyTrace := by
  obtain ⟨φ, hφ, S, hS⟩ := exists_cobordism_comp_vert a hP
  exact ⟨S, φ, hφ.contDiff, hφ.deriv_pos, hφ.apply_ends, hφ.zero_apply, hS⟩

/-- Nothing is swept out by the empty tangle: a torus or a sphere does not count, although it may
meet every level in circles. -/
theorem carrier_eq_empty_of_isIsotopyTrace {b : FlatTangle 0 0} (S : Cobordism emptyTangle b)
    (h : S.IsIsotopyTrace) : S.carrier = ∅ := by
  obtain ⟨φ, -, -, -, -, h⟩ := h
  simp [h, carrier_emptyTangle]

/-- Every point of the tangle moves along a smooth path on its vertical line. -/
theorem exists_path_of_isIsotopyTrace {S : Cobordism a b} (h : S.IsIsotopyTrace) {x y : ℝ}
    (hxy : (x, y) ∈ a.carrier) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, ((x, f t), t) ∈ S.carrier := by
  obtain ⟨φ, hφ, -, -, h0, h⟩ := h
  exact ⟨fun t => φ t y, hφ.comp (contDiff_id.prodMk contDiff_const), h0 y, fun t ht => by
    rw [h]; exact ⟨ht, y, hxy, rfl⟩⟩

end ComplementaryLemmas.IsotopyTrace

end
