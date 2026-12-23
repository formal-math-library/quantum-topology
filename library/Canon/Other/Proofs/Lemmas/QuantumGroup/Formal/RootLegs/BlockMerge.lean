import Canon.Other.Proofs.Lemmas.Algebra.BlockProd
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Blocks
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegProd
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegTensor

/-!
# Multiplying the legs of the completed tensor powers of `U_√ℏ` in blocks

For a map `f` cutting the legs into blocks, the block product multiplies the legs of each block in
their order into the leg named by `f`. It closes the strands of a plat into the components they
belong to.

## Main definitions

* `Canon.FormalQuantumGroup.blockMerge`: the ordered products of the blocks, as a linear map.

## Main results

* `Canon.FormalQuantumGroup.blockMerge_legTensor`, `blockMerge_legProd`: the value on tensors
  over the legs.
* `Canon.FormalQuantumGroup.blockMerge_rootMerge`: merging inside a block first changes nothing.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {m n : ℕ}

variable (a d) in
/-- The block product respects the relations. -/
theorem coeffwise_mergeBlocks_mem (f : Fin m → Fin n)
    {u : PowerSeries (⨂[k] _ : Fin m, Free I k)} (hu : u ∈ rootRelationIdeal a d m) :
    coeffwise (mergeBlocks k (Free I k) f) u ∈ rootRelationIdeal a d n := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun M ↦ ?_
  set G := HAdic.squareParameter (k := k) ''
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x}
  set U := TwoSidedIdeal.span (G ∪ {(X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ M})
  refine mem_of_span (U := U) (N := M) (TwoSidedIdeal.subset_span (Or.inr rfl))
    (coeffwise (mergeBlocks k (Free I k) f)) (coeffwise_X_mul _) (fun g hg x y ↦ ?_)
    ((TwoSidedIdeal.mem_iInf _).1 hu M)
  rcases hg with hg | rfl
  · obtain ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩ := hg
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' => rw [map_add, add_mul, add_mul, map_add]; exact U.add_mem hx hx'
    | smul_tprod c g =>
      rw [C_smul, smul_mul_assoc, smul_mul_assoc, map_smul]
      refine HAdic.smul_mem_ideal U c ?_
      induction y using PiTensorProduct.induction_on with
      | add y y' hy hy' => rw [map_add, mul_add, map_add]; exact U.add_mem hy hy'
      | smul_tprod c g' =>
        rw [C_smul, mul_smul_comm, map_smul]
        refine HAdic.smul_mem_ideal U c ?_
        obtain ⟨u, v, e⟩ := exists_mergeBlocks_sandwich (k := k) f g g' i
        have e' : coeffwise (mergeBlocks k (Free I k) f)
            (C (PiTensorProduct.tprod k g) * HAdic.squareParameter (k := k)
              (legSeries (k := k) i r) *
              C (PiTensorProduct.tprod k g')) =
            C u * HAdic.squareParameter (k := k) (legSeries (k := k) (f i) r) * C v := by
          ext l
          simp only [coeffwise, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul_C, coeff_C_mul,
            HAdic.coeff_squareParameter]
          split_ifs
          · simpa [legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply] using e _
          · simp
        rw [e']
        exact U.mul_mem_right _ _ (U.mul_mem_left _ _
          (TwoSidedIdeal.subset_span (Or.inl ⟨_, ⟨f i, r, hr, rfl⟩, rfl⟩)))
  · have key : ∀ (l : ℕ) (z : PowerSeries (⨂[k] _ : Fin m, Free I k)),
        coeffwise (mergeBlocks k (Free I k) f) (X ^ l * z) =
          X ^ l * coeffwise (mergeBlocks k (Free I k) f) z := fun l z ↦ by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ', pow_succ', mul_assoc, coeffwise_X_mul, ih, mul_assoc]
    rw [(PowerSeries.commute_X_pow (C x) M).eq, mul_assoc, key]
    exact U.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))

omit [Algebra ℚ k] in
/-- A map of coefficients commutes with scalar series. -/
theorem coeffwise_scalarSeries_mul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (g : A →ₗ[k] B) (r : PowerSeries k) (u : PowerSeries A) :
    coeffwise g (scalarSeries r * u) = scalarSeries r * coeffwise g u := by
  ext l
  simp [coeffwise, scalarSeries, coeff_mul, map_sum, ← Algebra.smul_def]

variable (a d) in
/-- The legs of each block of `f` multiplied in their order, into the leg named by `f`. -/
def blockMerge (f : Fin m → Fin n) : RootPower a d m →ₗ[PowerSeries k] RootPower a d n where
  toFun := Quotient.lift (fun u ↦ rootMk a d n (coeffwise (mergeBlocks k (Free I k) f) u))
    fun u v huv ↦ by
      refine rootMk_eq_rootMk_iff.2 ?_
      rw [← map_sub]
      exact coeffwise_mergeBlocks_mem a d f ((TwoSidedIdeal.rel_iff _ _ _).1 huv)
  map_add' x y := by
    obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
    obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) y
    change rootMk a d n (coeffwise (mergeBlocks k (Free I k) f) (u + v)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
    rw [Algebra.smul_def r, algebraMap_rootPower, ← map_mul, RingHom.id_apply]
    change rootMk a d n (coeffwise (mergeBlocks k (Free I k) f) (scalarSeries r * u)) =
      r • rootMk a d n (coeffwise (mergeBlocks k (Free I k) f) u)
    rw [coeffwise_scalarSeries_mul, Algebra.smul_def, algebraMap_rootPower, map_mul]

theorem blockMerge_rootMk (f : Fin m → Fin n) (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    blockMerge a d f (rootMk a d m u) = rootMk a d n (coeffwise (mergeBlocks k (Free I k) f) u) :=
  rfl

theorem blockMerge_one (f : Fin m → Fin n) : blockMerge a d f 1 = 1 := by
  rw [← map_one (rootMk a d m), blockMerge_rootMk, ← map_one (rootMk a d n)]
  congr 1
  ext (_ | l) <;> simp [coeffwise, mergeBlocks_one]

/-- The block product is multiplicative on elements whose legs are in order in each block. -/
theorem blockMerge_mul (f : Fin m → Fin n) {S T : Finset (Fin m)}
    (hST : ∀ s ∈ S, ∀ t ∈ T, f s = f t → s ≤ t) {y z : RootPower a d m}
    (hy : y ∈ legSupp a d S) (hz : z ∈ legSupp a d T) :
    blockMerge a d f (y * z) = blockMerge a d f y * blockMerge a d f z := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_legSupp.1 hz
  rw [← map_mul, blockMerge_rootMk, blockMerge_rootMk, blockMerge_rootMk, ← map_mul]
  congr 1
  ext l
  simp [coeffwise, coeff_mul, map_sum, mergeBlocks_mul f hST (hu _) (hv _)]

/-- The block product renames the leg of an element in one leg. -/
theorem blockMerge_singleLeg (f : Fin m → Fin n) (i : Fin m) (x : RootPower a d 1) :
    blockMerge a d f (rootPlace a d (singleLeg i) x) = rootPlace a d (singleLeg (f i)) x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  rw [rootPlace_rootMk, rootPlace_rootMk, blockMerge_rootMk]
  congr 1
  ext l
  simp only [coeffwise, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, mapAlgHom_apply, coeff_map,
    RingHom.coe_coe]
  refine linear_ext (g := mergeBlocks k (Free I k) f ∘ₗ (placeLegs (singleLeg i)).toLinearMap)
    (g' := (placeLegs (singleLeg (f i))).toLinearMap) (fun g ↦ ?_) _
  simp [placeLegs, tensorPowerLift, mergeBlocks_inLeg, -PiTensorProduct.singleAlgHom_apply]

/-- The block product of a tensor over the legs is the product of its factors in their blocks. -/
theorem blockMerge_legTensor_eq_prod (f : Fin m → Fin n) (x : Fin m → RootPower a d 1) :
    blockMerge a d f (legTensor a d m x) =
      ((List.finRange m).map fun i ↦ rootPlace a d (singleLeg (f i)) (x i)).prod := by
  rw [legTensor_apply, List.ofFn_eq_map]
  suffices ∀ L : List (Fin m), L.Pairwise (· < ·) →
      blockMerge a d f (L.map fun i ↦ rootPlace a d (singleLeg i) (x i)).prod =
        (L.map fun i ↦ rootPlace a d (singleLeg (f i)) (x i)).prod from
    this _ (List.pairwise_lt_finRange m)
  intro L hL
  induction hL with
  | nil => exact blockMerge_one f
  | @cons i L hi _ ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, blockMerge_mul f
      (S := Finset.univ.image (singleLeg i)) (T := L.toFinset) (fun s hs t ht _ ↦ ?_)
      (rootPlace_mem_legSupp _ _) (list_prod_mem fun y hy ↦ ?_), blockMerge_singleLeg, ih]
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hs
      exact (hi t (List.mem_toFinset.1 ht)).le
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact legSupp_mono (fun s hs ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hs
        exact List.mem_toFinset.2 hj) (rootPlace_mem_legSupp _ _)

/-- The block product of a tensor over the legs is the tensor of the ordered products of the
blocks. -/
theorem blockMerge_legTensor (f : Fin m → Fin n) (x : Fin m → RootPower a d 1) :
    blockMerge a d f (legTensor a d m x) =
      legTensor a d n fun i ↦ (((List.finRange m).filter (f · = i)).map x).prod := by
  rw [blockMerge_legTensor_eq_prod]
  induction List.finRange m with
  | nil =>
    rw [List.map_nil, List.prod_nil, legTensor_apply, List.prod_eq_one fun y hy ↦ ?_]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp
  | cons j L ih =>
    have e : rootPlace a d (singleLeg (f j)) (x j) =
        legTensor a d n (Pi.mulSingle (f j) (x j)) := by
      rw [legTensor_apply, show (fun i ↦ rootPlace a d (singleLeg i)
          ((Pi.mulSingle (f j) (x j) : Fin n → RootPower a d 1) i)) =
            Pi.mulSingle (f j) (rootPlace a d (singleLeg (f j)) (x j)) from funext fun i ↦ by
          rcases eq_or_ne i (f j) with rfl | hi <;> simp [*],
        FiniteType.EnvelopingPower.prod_ofFn_mulSingle]
    rw [List.map_cons, List.prod_cons, ih, e, legTensor_mul]
    congr 1
    funext i
    by_cases h : f j = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The block product of a product over the legs is the product over the legs of the `blockProd`. -/
theorem blockMerge_legProd (f : Fin m → Fin n) (x : Fin m → RootPower a d 1) :
    blockMerge a d f (legProd a d m x) = legProd a d n (blockProd f x) := by
  rw [legProd_apply, legProd_apply, ← legTensor_apply, ← legTensor_apply, blockMerge_legTensor]
  congr 1
  funext i
  rw [blockProd, List.ofFn_eq_map]
  induction List.finRange m with
  | nil => simp
  | cons j L ih => by_cases h : f j = i <;> simp [h, ih]

/-- Merging two neighbours of one block first does not change the block product. -/
theorem blockMerge_rootMerge (f : Fin m → Fin n) {p q : Fin m} (hq : (q : ℕ) = p + 1)
    (hf : f p = f q) (x : RootPower a d m) :
    blockMerge a d f (rootMerge a d p q x) = blockMerge a d f x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  rw [rootMerge_rootMk, blockMerge_rootMk, blockMerge_rootMk]
  congr 1
  ext l
  simp [coeffwise, mergeBlocks_legMerge f hq hf]

end Canon.FormalQuantumGroup

end
