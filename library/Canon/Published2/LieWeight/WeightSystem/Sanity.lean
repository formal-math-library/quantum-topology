import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.Links2.LieWeight.Labelling
import Canon.Published2.LieWeight.Tensor.Sanity
import Canon.Published2.LieWeight.WeightSystem

/-!
# Tests for the weight systems of a metrized Lie algebra
-/

noncomputable section

namespace Published2.LieWeight.WeightSystemSanity

open Jacobi SmallDiagram TensorSanity

section General

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (B : LinearMap.BilinForm R g) (hs : B.IsSymm) (hi : B.lieInvariant g)
  (b : Module.Basis ι R g) (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A chord on the line goes to the quadratic Casimir element of `U(g)`. -/
theorem universal_strut :
    universal B hs hi b hb (TangleSpace.of R _ strut) =
      ∑ i, ∑ j, (LinearMap.BilinForm.toMatrix b B)⁻¹ i j •
        (UniversalEnvelopingAlgebra.ι R (b i) * UniversalEnvelopingAlgebra.ι R (b j)) := by
  rw [universal_of, tensor_strut]
  simp only [map_sum, map_smul, map_mul]
  rfl

/-- A free edge goes to the element of `S(g)` dual to the form. -/
theorem symmetric_strut :
    symmetric B hs hi b hb (TangleSpace.of R _ strut) =
      ∑ i, ∑ j, (LinearMap.BilinForm.toMatrix b B)⁻¹ i j •
        (SymmetricAlgebra.ι R g (b i) * SymmetricAlgebra.ι R g (b j)) := by
  rw [symmetric_of, tensor_strut]
  simp only [map_sum, map_smul, map_mul]
  rfl

end General

section CrossProduct

attribute [local instance] Cross.lieRing crossLieAlgebra

/-- The dot product is a metric for three-space with the cross product. -/
theorem metric_cross : dotForm.IsSymm ∧ dotForm.lieInvariant (Fin 3 → ℚ) ∧
    IsUnit (LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) dotForm).det := by
  refine ⟨⟨fun x y => dotProduct_comm x y⟩, fun x y z => ?_, ?_⟩
  · change crossProduct x y ⬝ᵥ z = -(y ⬝ᵥ crossProduct x z)
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    ring
  · have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) dotForm = 1 := by
      ext i j
      simp [dotForm, LinearMap.BilinForm.toMatrix_apply, dotProductBilin, Matrix.one_apply, Pi.single_apply]
    rw [h, Matrix.det_one]
    exact isUnit_one

/-- For `so(3)`, three-space with the cross product and the dot product, a tripod on the line goes
to minus the Casimir element. -/
theorem universal_tripod_cross :
    let e : Fin 3 → UniversalEnvelopingAlgebra ℚ (Fin 3 → ℚ) := fun i =>
      UniversalEnvelopingAlgebra.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (Pi.single i 1))
    universal dotForm metric_cross.1 metric_cross.2.1 (Pi.basisFun ℚ (Fin 3))
        metric_cross.2.2 (TangleSpace.of ℚ _ tripod) =
      -(e 0 * e 0 + e 1 * e 1 + e 2 * e 2) := by
  intro e
  have h : ∀ i j k : Fin 3, crossProduct (Pi.single i 1) (Pi.single j 1) = (Pi.single k 1 : Fin 3 → ℚ) →
      e k = e i * e j - e j * e i := fun i j k hk => by
    rw [← mkAlgHom_lie]
    exact congrArg _ (congrArg _ hk.symm)
  rw [universal_of, tensor_tripod_cross]
  simp only [map_add, map_sub, map_neg, map_mul]
  change -(e 0 * e 1 * e 2) - e 1 * e 2 * e 0 - e 2 * e 0 * e 1 + e 1 * e 0 * e 2 + e 2 * e 1 * e 0 +
    e 0 * e 2 * e 1 = _
  calc _ = -((e 1 * e 2 - e 2 * e 1) * e 0 + (e 2 * e 0 - e 0 * e 2) * e 1 +
        (e 0 * e 1 - e 1 * e 0) * e 2) := by noncomm_ring
    _ = _ := by
      rw [← h 1 2 0 (by ext i; fin_cases i <;> simp [cross_apply]),
        ← h 2 0 1 (by ext i; fin_cases i <;> simp [cross_apply]),
        ← h 0 1 2 (by ext i; fin_cases i <;> simp [cross_apply])]

end CrossProduct

section PBW

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (B : LinearMap.BilinForm K g) (hs : B.IsSymm) (hi : B.lieInvariant g)
  (b : Module.Basis ι K g) (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two weight systems correspond under the symmetrization maps of the diagrams and of the Lie
algebra, which average over the orders of the legs and of the factors. -/
theorem symmetric_symmetrization (β : SymmetricAlgebra K g →ₗ[K] UniversalEnvelopingAlgebra K g)
    (hβ : ∀ l : List g, β (l.map (SymmetricAlgebra.ι K g)).prod = (l.length.factorial : K)⁻¹ •
      (l.permutations.map fun p => (p.map (UniversalEnvelopingAlgebra.ι K)).prod).sum)
    (x : OpenSpace K) :
    β (symmetric B hs hi b hb x) = universal B hs hi b hb
      (symmetrizationAt K () _ _ (Or.inl ⟨rfl, rfl⟩) (fun _ ht => absurd rfl ht) x) := by
  have hm := isMetrized_ofLieAlgebra hs hi hb
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    have hκ : symmetrizationAt K () _ _ (Or.inl ⟨rfl, rfl⟩) (fun _ ht => absurd rfl ht)
        (TangleSpace.of K (fun _ => SiteKind.asterisk) D) = ((D.legs ()).length.factorial : K)⁻¹ •
          ((D.legs ()).permutations.map fun l =>
            TangleSpace.of K (fun _ => SiteKind.interval) (D.setLegs () l)).sum :=
      TangleSpace.lift_of _ _ _ _ _ _ D
    have hU : ∀ p ∈ (D.legs ()).permutations,
        universal B hs hi b hb (TangleSpace.of K _ (D.setLegs () p)) =
          ∑ l : HalfEdge D.V D.L → ι, labellingWeight B b D l •
            (p.map fun x => UniversalEnvelopingAlgebra.ι K (b (l (Sum.inr x)))).prod := fun p hp => by
      have hp := List.mem_permutations.1 hp
      have hl : (D.setLegs () p).legs () = p := by
        change Function.update D.legs () (D.reorder () p) () = p
        rw [Function.update_self, D.reorder_of_perm hp]
      rw [universal_of, map_tensor_eq_sum _ hm hb, hl]
      exact Finset.sum_congr rfl fun l _ => congrArg (· • _) (labellingWeight_setLegs hm hb D hp l)
    have hsum : ∀ (L : List (List D.L)) (f : (HalfEdge D.V D.L → ι) → List D.L →
        UniversalEnvelopingAlgebra K g), (L.map fun p => ∑ l, f l p).sum = ∑ l, (L.map (f l)).sum :=
      fun L f => by
        induction L with
        | nil => simp
        | cons p L ih => simp [ih, Finset.sum_add_distrib]
    rw [hκ, map_smul, map_list_sum, List.map_map, symmetric_of, map_tensor_eq_sum _ hm hb, map_sum]
    simp only [Function.comp_def]
    rw [List.map_congr_left hU, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hβ ((D.legs ()).map fun x => b (l (Sum.inr x)))
    rw [List.length_map, List.map_map, ← List.map_permutations, List.map_map] at h
    refine ((map_smul β _ _).trans (congrArg _ h)).trans ?_
    rw [smul_comm, List.smul_sum, List.map_map]
    simp only [Function.comp_def, List.map_map]

/-- On a closed diagram, cut at a base point, the weight system is that of the Lie superalgebra
without odd elements. -/
theorem universal_eq_closedUniversalWeightSystem [FiniteDimensional K g]
    (e : _root_.LieSuper.UniversalEnveloping (LieSuper.ofLieAlgebra K g) →ₐ[K]
      UniversalEnvelopingAlgebra K g)
    (he : ∀ x, e (_root_.LieSuper.UniversalEnveloping.ι _ x) = UniversalEnvelopingAlgebra.ι K x)
    (x : LineSpace K) :
    universal B hs hi b hb x =
      e ((LieSuper.ofLieAlgebra K g).closedUniversalWeightSystem B (lineClosure K x)) := by
  have hm := isMetrized_ofLieAlgebra hs hi hb
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    rw [lineClosure_of, LieSuperalgebraB.closedUniversalWeightSystem_eq_envelopingValue hm
      ⟨b, fun _ => 0, fun i => by simp [LieSuper.ofLieAlgebra]⟩ D (Fintype.equivFin D.V),
      LieSuperalgebraB.algHom_envelopingValue, universal_of, map_tensor]
    exact Finset.sum_congr rfl fun a _ => congrArg _ <| by simp only [he]; rfl

end PBW

end Published2.LieWeight.WeightSystemSanity

end
