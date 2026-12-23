import Canon.Lemmas.Links2.NilHecke.Differential
import Canon.Lemmas.Links2.NilHecke.PolynomialAction
import Canon.Published2.NilHecke.StrandInclusion
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# Tests for the inclusions of nilHecke algebras

The inclusion takes generators to generators and adds degrees, commutes with the differentials and
is injective over a field.  It is the map by which the juxtaposition of diagrams is described
elsewhere in the library.  A crossing of the last strand of the first diagram with the first strand
of the second one is not in its image.
-/

namespace Published2.NilHecke.StrandInclusionSanity

open _root_.NilHecke

open scoped TensorProduct

section Values

variable (k : Type*) [CommSemiring k] {n m : ℕ}

/-- Value. The dot on the strand `i` of the first diagram. -/
theorem strandInclusion_dot_tmul_one (i : Fin n) :
    strandInclusion k n m (dot k i ⊗ₜ 1) = dot k (Fin.castAdd m i) := by
  rw [strandInclusion, Algebra.TensorProduct.lift_tmul, map_one, mul_one, strandShift_dot]
  exact congrArg _ (Fin.ext (zero_add _))

/-- Value. The crossing of the strands `j` and `j + 1` of the first diagram. -/
theorem strandInclusion_crossing_tmul_one (j : Fin (n - 1)) :
    strandInclusion k n m (crossing k j ⊗ₜ 1) = crossing k ⟨j, by omega⟩ := by
  rw [strandInclusion, Algebra.TensorProduct.lift_tmul, map_one, mul_one, strandShift_crossing]
  exact congrArg _ (Fin.ext (zero_add _))

/-- Value. The dot on the strand `i` of the second diagram. -/
theorem strandInclusion_one_tmul_dot (i : Fin m) :
    strandInclusion k n m (1 ⊗ₜ dot k i) = dot k (Fin.natAdd n i) := by
  rw [strandInclusion, Algebra.TensorProduct.lift_tmul, map_one, one_mul, strandShift_dot]
  rfl

/-- Value. The crossing of the strands `j` and `j + 1` of the second diagram. -/
theorem strandInclusion_one_tmul_crossing (j : Fin (m - 1)) :
    strandInclusion k n m (1 ⊗ₜ crossing k j) = crossing k ⟨n + j, by omega⟩ := by
  rw [strandInclusion, Algebra.TensorProduct.lift_tmul, map_one, one_mul, strandShift_crossing]
  rfl

/-- The diagrams do not interact: the first may be applied before the second. -/
theorem strandInclusion_tmul (x : StrandAlgebra k n) (y : StrandAlgebra k m) :
    strandInclusion k n m (x ⊗ₜ y) =
      strandInclusion k n m (x ⊗ₜ 1) * strandInclusion k n m (1 ⊗ₜ y) := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Values

/-- Example. Two strands with a dot on each. -/
theorem strandInclusion_dot_tmul_dot :
    strandInclusion ℚ 1 1 (dot ℚ 0 ⊗ₜ dot ℚ 0) = dot ℚ 0 * dot ℚ 1 := by
  rw [strandInclusion_tmul, strandInclusion_dot_tmul_one, strandInclusion_one_tmul_dot]
  rfl

/-- The crossing of two strands is not made of two diagrams on one strand each. -/
theorem crossing_notMem_range : crossing ℚ 0 ∉ Set.range (strandInclusion ℚ 1 1) := by
  rintro ⟨z, hz⟩
  -- the algebra on one strand is commutative, so the image commutes with the dots
  have h1 (x : StrandAlgebra ℚ 1) : Commute (dot ℚ 0) x := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute
      (adjoin_range_dot_union_range_crossing ℚ 1 ▸ Algebra.mem_top) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Subsingleton.elim 0 i ▸ .refl _
    · exact j.elim0
  have h2 (z : StrandAlgebra ℚ 1 ⊗[ℚ] StrandAlgebra ℚ 1) : Commute z (dot ℚ 0 ⊗ₜ 1) := by
    induction z with
    | zero => exact .zero_left _
    | add y z hy hz => exact hy.add_left hz
    | tmul x y =>
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, (h1 x).eq]
  have h3 := (h2 z).map (strandInclusion ℚ 1 1)
  rw [hz, strandInclusion_dot_tmul_one] at h3
  obtain ⟨ρ, -, hx, hu, hv⟩ := exists_polynomialAction ℚ 2
  have h4 := LinearMap.congr_fun (congrArg ρ h3.eq) 1
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu, hx, map_zero, mul_one] at h4
  exact one_ne_zero ((hv 0).symm.trans h4)

section Properties

variable {k : Type*} [CommRing k] {n m : ℕ}

/-- The inclusion is homogeneous. -/
theorem strandInclusion_mem_strandGrading {d e : ℤ} {x : StrandAlgebra k n} {y : StrandAlgebra k m}
    (hx : x ∈ strandGrading k n d) (hy : y ∈ strandGrading k m e) :
    strandInclusion k n m (x ⊗ₜ y) ∈ strandGrading k (n + m) (d + e) := by
  have key {n N o : ℕ} (h : o + n ≤ N) {d : ℤ} {x : StrandAlgebra k n}
      (hx : x ∈ strandGrading k n d) : strandShift k n N o h x ∈ strandGrading k N d := by
    refine (Submodule.span_le.2 ?_ : _ ≤ (strandGrading k N d).comap
      (strandShift k n N o h).toLinearMap) hx
    rintro _ ⟨l, rfl, rfl⟩
    refine Submodule.subset_span ⟨l.map (Sum.map (blockStrand n N o h) (blockCrossing n N o h)),
      ?_, ?_⟩
    · simp [Function.comp_def, Sum.elim_map]
    · rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun g _ => ?_)
      rcases g with i | j
      · exact (strandShift_dot k n N o h i).symm
      · exact (strandShift_crossing k n N o h j).symm
  rw [strandInclusion, Algebra.TensorProduct.lift_tmul]
  exact (gradedMonoid_strandGrading k _).mul_mem (key _ hx) (key _ hy)

private theorem strandShift_differential (a : k) {N : ℕ} (o : ℕ) (h : o + n ≤ N)
    (z : StrandAlgebra k n) :
    strandShift k n N o h (differential a z) = differential a (strandShift k n N o h z) := by
  induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
      z ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
    using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [differential_dot, map_pow, strandShift_dot, differential_dot]
    · rw [strandShift_crossing, differential_crossing, differential_crossing]
      simp only [map_add, map_sub, map_smul, map_mul, AlgHom.commutes, strandShift_dot,
        strandShift_crossing, leftStrand_blockCrossing, rightStrand_blockCrossing]
  | algebraMap r => rw [AlgHom.commutes, differential_algebraMap, differential_algebraMap, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | mul y z _ _ hy hz =>
    rw [isLeibniz_differential, map_mul, isLeibniz_differential, map_add, map_mul, map_mul, hy, hz]

/-- The inclusion commutes with the differentials. -/
theorem differential_strandInclusion (a : k) (x : StrandAlgebra k n) (y : StrandAlgebra k m) :
    differential a (strandInclusion k n m (x ⊗ₜ y)) =
      strandInclusion k n m (differential a x ⊗ₜ y + x ⊗ₜ differential a y) := by
  simp only [strandInclusion, map_add, Algebra.TensorProduct.lift_tmul, strandShift_differential]
  exact isLeibniz_differential a _ _

/-- Over a field the inclusion is injective. -/
theorem injective_strandInclusion (k : Type*) [Field k] (n m : ℕ) :
    Function.Injective (strandInclusion k n m) := by
  obtain ⟨ι, hι, hx, hu, hy, hv⟩ := exists_juxtaposition k n m
  convert hι
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (strandInclusion_dot_tmul_one k i).trans (hx i).symm
    · exact (strandInclusion_crossing_tmul_one k j).trans (hu j).symm
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k m) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (strandInclusion_one_tmul_dot k i).trans (hy i).symm
    · exact (strandInclusion_one_tmul_crossing k j).trans (hv j).symm

/-- Agreement. The map by which `NilHecke.IsJuxtaposition` describes the juxtaposition of diagrams
for algebras with a differential is this inclusion. -/
theorem juxtaposition_eq {p : ℕ} [Fact p.Prime] [CharP k p] {A B C : PDG.Alg k p 2}
    {φA : StrandAlgebra k n ≃ₐ[k] A.carrier} {φB : StrandAlgebra k m ≃ₐ[k] B.carrier}
    {φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier} {ι : PDG.AlgHom (PDG.Alg.tensor A B) C}
    (h : IsJuxtaposition φA φB φC ι) (x : StrandAlgebra k n) (y : StrandAlgebra k m) :
    ι.toNonUnitalAlgHom (φA x ⊗ₜ[k] φB y) = φC (strandInclusion k n m (x ⊗ₜ y)) := by
  let f : A.carrier ⊗[k] B.carrier →ₐ[k] C.carrier :=
    AlgHom.ofLinearMap (ι.toNonUnitalAlgHom : (PDG.Alg.tensor A B).carrier →ₗ[k] C.carrier)
      h.map_one (map_mul ι.toNonUnitalAlgHom)
  suffices hf : f.comp (Algebra.TensorProduct.map φA.toAlgHom φB.toAlgHom) =
      φC.toAlgHom.comp (strandInclusion k n m) from AlgHom.congr_fun hf (x ⊗ₜ y)
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine Eq.trans ?_ ((h.dot_left i).trans
        (congrArg φC (strandInclusion_dot_tmul_one k i).symm))
      exact congrArg (fun b => f (φA (dot k i) ⊗ₜ b)) (map_one φB)
    · refine Eq.trans ?_ ((h.crossing_left j _ rfl).trans
        (congrArg φC (strandInclusion_crossing_tmul_one k j).symm))
      exact congrArg (fun b => f (φA (crossing k j) ⊗ₜ b)) (map_one φB)
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k m) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine Eq.trans ?_ ((h.dot_right i).trans
        (congrArg φC (strandInclusion_one_tmul_dot k i).symm))
      exact congrArg (fun b => f (b ⊗ₜ φB (dot k i))) (map_one φA)
    · refine Eq.trans ?_ ((h.crossing_right j _ rfl).trans
        (congrArg φC (strandInclusion_one_tmul_crossing k j).symm))
      exact congrArg (fun b => f (b ⊗ₜ φB (crossing k j))) (map_one φA)

end Properties

end Published2.NilHecke.StrandInclusionSanity
