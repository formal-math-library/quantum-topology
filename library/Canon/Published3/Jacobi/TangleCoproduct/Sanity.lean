import Canon.Jacobi.Algebra
import Canon.Jacobi.Coproduct
import Canon.Jacobi.Splitting
import Canon.Lemmas.Jacobi.SplitSumUnion
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Published3.Jacobi.TangleCoproduct
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for the coproduct of Jacobi diagrams on a skeleton

* Values: the diagram without vertices goes to `1 ⊗ 1`, a connected diagram `D` to `D ⊗ 1 + 1 ⊗ D`,
  and a closed diagram with two components to a sum of four terms. Examples are one and two chords.
* Properties: the coproduct is cocommutative, keeps the degree, has the coefficient of the diagram
  without vertices as its counit, and is multiplicative on closed diagrams.
* Links: for one free colour it is the coproduct of open diagrams, and on chord diagrams the one
  that splits the set of chords.
-/

noncomputable section

namespace Published3.TangleCoproductSanity

open Jacobi TensorProduct TangleSpace TangleDiagram

section Module

variable (k : Type*) [CommRing k] {S : Type} {κ : S → SiteKind}
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- Value. The coproduct of the diagram without vertices is this diagram on both sides. -/
theorem tangleCoproduct_empty :
    tangleCoproduct k κ hκ (of k κ (empty S)) = of k κ (empty S) ⊗ₜ of k κ (empty S) :=
  (splitMap_of _ _ _).trans (splitSum_empty _)

/-- Value. A connected diagram is primitive. -/
theorem tangleCoproduct_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) :
    tangleCoproduct k κ hκ (of k κ D) =
      of k κ D ⊗ₜ of k κ (empty S) + of k κ (empty S) ⊗ₜ of k κ D :=
  (splitMap_of _ _ _).trans (splitSum_of_connected _ D hD)

/-- Property. The coproduct is cocommutative. -/
theorem comm_tangleCoproduct (x : TangleSpace k κ) :
    TensorProduct.comm k _ _ (tangleCoproduct k κ hκ x) = tangleCoproduct k κ hκ x := by
  refine LinearMap.congr_fun (f := (TensorProduct.comm k _ _).toLinearMap.comp
    (tangleCoproduct k κ hκ)) (hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, tangleCoproduct, splitMap_of]
  conv_rhs => rw [← splitSum_flip]
  unfold splitSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

/-- Property. The functional that is `1` at the diagram without vertices and `0` at every other
diagram is a counit. -/
theorem rTensor_vertexFree_tangleCoproduct (x : TangleSpace k κ) :
    LinearMap.rTensor _ (vertexFree k κ 0) (tangleCoproduct k κ hκ x) = 1 ⊗ₜ x := by
  refine LinearMap.congr_fun (f := (LinearMap.rTensor _ (vertexFree k κ 0)).comp
    (tangleCoproduct k κ hκ)) (g := TensorProduct.mk k k _ 1) (hom_ext fun D => ?_) x
  refine (TensorProduct.lid k (TangleSpace k κ)).injective ?_
  rw [LinearMap.comp_apply, tangleCoproduct, splitMap_of, TensorProduct.mk_apply,
    TensorProduct.lid_tmul, one_smul, ← splitSum_vertexFree_smul (k := k) (κ := κ) D]
  unfold splitSum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · rw [map_zero, map_zero]

/-- Property. The coproduct keeps the degree: an element of degree `n` goes to a sum of tensors of
elements whose degrees add up to `n`. -/
theorem tangleCoproduct_mem_tensorDegreePart {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ n) : tangleCoproduct k κ hκ x ∈ tensorDegreePart k κ n := by
  have h : degreePart k κ n ≤ (tensorDegreePart k κ n).comap (tangleCoproduct k κ hκ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, tangleCoproduct, splitMap_of]
    refine Submodule.sum_mem _ fun c _ => ?_
    split_ifs with hc
    · rw [← D.degree_part_add c hc]
      exact tmul_mem_tensorDegreePart (Submodule.subset_span ⟨_, rfl, rfl⟩)
        (Submodule.subset_span ⟨_, rfl, rfl⟩)
    · exact Submodule.zero_mem _
  exact h hx

/-- Link. For one free colour this is the coproduct of open diagrams. -/
theorem tangleCoproduct_asterisk :
    tangleCoproduct k (fun _ : Unit => SiteKind.asterisk) (fun _ => by decide) =
      OpenSpace.coproduct k :=
  rfl

open SkeinStructure.LoopExpansion in
/-- Link. On chord diagrams this is the coproduct that splits the set of chords. -/
theorem tangleCoproduct_strandClass {ι : Type} [DecidableEq ι] {κ : ι → SiteKind}
    (h : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hκ : ∀ i, κ i ≠ SiteKind.circledAsterisk) (x : StrandChord.ChordAlgebra k ι) :
    tangleCoproduct k κ hκ (strandClass k κ h x) =
      TensorProduct.map (strandClass k κ h) (strandClass k κ h)
        (StrandChord.ChordAlgebra.comul k ι x) := by
  refine (splitMap_strandClass h hκ (TensorProduct.mk k (TangleSpace k κ) (TangleSpace k κ))
    x).trans ?_
  rw [TensorProduct.lift_mk, LinearMap.id_apply]

end Module

section Closed

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- Property. On closed diagrams the coproduct is compatible with the connected sum. -/
theorem tangleCoproduct_mul_circle (x y : ClosedSpace k) :
    tangleCoproduct k (fun _ : Unit => SiteKind.circle) (fun _ => by decide) (x * y) =
      tangleCoproduct k (fun _ : Unit => SiteKind.circle) (fun _ => by decide) x *
        tangleCoproduct k (fun _ : Unit => SiteKind.circle) (fun _ => by decide) y := by
  have hof : ∀ D : TangleDiagram Unit,
      tangleCoproduct k (fun _ : Unit => SiteKind.circle) (fun _ => by decide) (of k _ D) =
        splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)) D := splitMap_of _ _
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
    | hof E =>
      rw [ClosedSpace.of_mul_of, hof, hof, hof, splitSum_unionAt]
      unfold splitSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he]
          simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul,
            ClosedSpace.of_mul_of]
        · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]

/-- Value. The coproduct of a closed diagram with the two components `D` and `E`, which stand one
after the other on the circle, has one term for each of the four sets of components. -/
theorem tangleCoproduct_two_components (D E : TangleDiagram Unit) (hD : D.graph.Connected)
    (hE : E.graph.Connected) :
    tangleCoproduct k (fun _ : Unit => SiteKind.circle) (fun _ => by decide)
        ((of k _ D : ClosedSpace k) * of k _ E) =
      1 ⊗ₜ (of k _ D * of k _ E) + of k _ D ⊗ₜ of k _ E + of k _ E ⊗ₜ of k _ D +
        (of k _ D * of k _ E) ⊗ₜ 1 := by
  rw [tangleCoproduct_mul_circle, tangleCoproduct_of_connected k _ D hD,
    tangleCoproduct_of_connected k _ E hE, ← ClosedSpace.one_def, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- Value. One chord on a circle is primitive. -/
theorem tangleCoproduct_chord :
    tangleCoproduct ℚ (fun _ : Unit => SiteKind.circle) (fun _ => by decide)
        (of ℚ _ SmallDiagram.strut) =
      of ℚ _ SmallDiagram.strut ⊗ₜ (1 : ClosedSpace ℚ) +
        (1 : ClosedSpace ℚ) ⊗ₜ of ℚ _ SmallDiagram.strut :=
  tangleCoproduct_of_connected ℚ _ _ SmallDiagram.connected_strut

/-- Value. Two chords side by side on a circle are not primitive: their coproduct has the further
term `2 (θ ⊗ θ)` for the chord `θ`, which is not zero. -/
theorem tangleCoproduct_two_chords_ne :
    tangleCoproduct ℚ (fun _ : Unit => SiteKind.circle) (fun _ => by decide)
        ((of ℚ _ SmallDiagram.strut : ClosedSpace ℚ) * of ℚ _ SmallDiagram.strut) ≠
      (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ⊗ₜ 1 +
        1 ⊗ₜ (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) := by
  intro h
  rw [tangleCoproduct_two_components ℚ _ _ SmallDiagram.connected_strut
    SmallDiagram.connected_strut, add_comm (_ ⊗ₜ 1), add_left_inj, add_assoc, add_eq_left,
    ← two_smul ℚ] at h
  exact SmallDiagram.of_strut_tmul_of_strut_ne_zero ℚ _
    ((smul_eq_zero.mp h).resolve_left two_ne_zero)

end Closed

end Published3.TangleCoproductSanity

end
