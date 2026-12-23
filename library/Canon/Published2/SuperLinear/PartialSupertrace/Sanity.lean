/-
Tests for the partial supertrace.
-/
import Canon.LieSuper.Classical
import Canon.LieSuper.Supertrace.Sanity
import Canon.Published2.SuperLinear.Coordinates.Sanity
import Canon.Published2.SuperLinear.PartialSupertrace
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super.Sanity

/-!
# Tests for the partial supertrace

The value on a tensor product of maps, the formula in a homogeneous basis, the trace of the partial
supertrace, the signed exchange of two factors, and the identity over the odd line.
-/

namespace Published2.SuperLinear.PartialSupertraceSanity

open scoped TensorProduct

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] (part : ZMod 2 → Submodule R V) (h : IsCompl (part 0) (part 1))
  [AddCommGroup W] [Module R W] [Module.Projective R W] [Module.Finite R W]

/-- Value. The partial supertrace of `f ⊗ g` is the supertrace of `f` times `g`. -/
theorem partialSupertrace_map (f : Module.End R V) (g : Module.End R W) :
    partialSupertrace part h W (TensorProduct.map f g) = LieSuper.supertrace part h f • g := by
  have hmap : (TensorProduct.comm R V W).conj
      ((LieSuper.parityOperator part h).rTensor W * TensorProduct.map f g) =
      TensorProduct.map g (LieSuper.parityOperator part h * f) :=
    TensorProduct.ext' fun w v => by simp [LinearEquiv.conj_apply]
  change LinearMap.partialTrace R W V ((TensorProduct.comm R V W).conj _) = _
  rw [LinearMap.mulLeft_apply, hmap, EnhancedYangBaxterSanity.partialTrace_map]
  rfl

/-- Value. In a basis of `V` of homogeneous vectors `b a` of degree `ε a`, the partial supertrace of
`F` is the sum over `a` of `(-1)^(ε a)` times the component along `b a` of `F (b a ⊗ w)`. -/
theorem partialSupertrace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V)
    (ε : ι → ZMod 2) (hb : ∀ a, b a ∈ part (ε a)) (F : Module.End R (V ⊗[R] W)) (w : W) :
    partialSupertrace part h W F w = ∑ a, (-1 : R) ^ (ε a).val •
      TensorProduct.lid R W ((b.coord a).rTensor W (F (b a ⊗ₜ w))) := by
  obtain ⟨F, rfl⟩ := (homTensorHomEquiv R V W V W).surjective F
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add F G hF hG =>
    simp only [map_add, LinearMap.add_apply, hF, hG, smul_add, Finset.sum_add_distrib]
  | tmul f g =>
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply, partialSupertrace_map,
      LieSuper.SupertraceSanity.supertrace_eq_matrix_supertrace_toMatrix part h b ε hb]
    simp [Matrix.supertrace, LinearMap.toMatrix_apply, Finset.sum_smul, smul_smul]

/-- Property. The trace of the partial supertrace of `F` is the trace of `F` composed with the
parity operator of the first factor. -/
theorem trace_partialSupertrace [Module.Free R W] (F : Module.End R (V ⊗[R] W)) :
    LinearMap.trace R W (partialSupertrace part h W F) =
      LinearMap.trace R (V ⊗[R] W) ((LieSuper.parityOperator part h).rTensor W * F) := by
  change LinearMap.trace R W (LinearMap.partialTrace R W V ((TensorProduct.comm R V W).conj _)) = _
  rw [EnhancedYangBaxterSanity.trace_partialTrace, LinearMap.trace_conj']
  rfl

/-- Property. The partial supertrace of the signed exchange of two factors is the identity. -/
theorem partialSupertrace_superSwap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : SuperVectorSpace K V) [DirectSum.Decomposition S.part] :
    partialSupertrace S.part S.isCompl V (TensorProduct.superSwap S.part) = 1 := by
  let b := ((Module.finBasis K (S.part 0)).prod (Module.finBasis K (S.part 1))).map
    (Submodule.prodEquivOfIsCompl _ _ S.isCompl)
  let ε := LieSuperalgebraB.blockParity (Fin (Module.finrank K (S.part 0)))
    (Fin (Module.finrank K (S.part 1)))
  have hb : ∀ a, b a ∈ S.part (ε a) := by
    rintro (a | a) <;> simp [b, ε, LieSuperalgebraB.blockParity]
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hswap : ∀ j, ∀ w ∈ S.part j, ∀ a, TensorProduct.superSwap S.part (b a ⊗ₜ w) =
      (-1 : K) ^ ((ε a).val * j.val) • (w ⊗ₜ[K] b a) := by
    intro j w hw a
    rw [LieSuperWeightSanity.superSwap_tmul _ (hb a) hw]
    rcases two (ε a) with h0 | h0 <;> rcases two j with rfl | rfl <;> simp [h0, ZMod.val_one]
  refine LieSuper.linearMap_ext_of_parts S.part S.isCompl fun j w hw => ?_
  rw [partialSupertrace_apply S.part S.isCompl b ε hb, Module.End.one_apply]
  simp only [LinearEquiv.coe_coe, hswap j w hw, map_smul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, smul_smul]
  rcases two j with rfl | rfl
  · conv_rhs => rw [← LieSuper.parityOperator_apply_of_mem_zero S.part S.isCompl hw,
      ← b.sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, LieSuper.parityOperator_apply_of_mem S.part S.isCompl (hb a), smul_smul]
    simp [mul_comm]
  · conv_rhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases two (ε a) with h0 | h0 <;> simp [h0, ZMod.val_one]

/-- Value. Over the odd line the partial supertrace of the identity is minus the identity. -/
theorem partialSupertrace_one_odd_line :
    partialSupertrace (coordinateSpace ℚ ![1]).part (coordinateSpace ℚ ![1]).isCompl ℚ 1 = -1 := by
  rw [← TensorProduct.map_one, partialSupertrace_map, LieSuper.SupertraceSanity.supertrace_one_eq]
  have h0 : Fintype.card {a // (![1] : Fin 1 → ZMod 2) a = 0} = 0 := by decide
  have h1 : Fintype.card {a // (![1] : Fin 1 → ZMod 2) a = 1} = 1 := by decide
  rw [CoordinatesSanity.finrank_part, CoordinatesSanity.finrank_part, h0, h1]
  simp

end Published2.SuperLinear.PartialSupertraceSanity
