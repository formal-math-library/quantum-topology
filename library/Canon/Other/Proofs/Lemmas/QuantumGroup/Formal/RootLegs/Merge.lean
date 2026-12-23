import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BeadCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete

/-!
# The legs of the completed tensor powers of `U_√ℏ`

The elements that are `1` outside a set of legs, and the map multiplying one leg behind another,
with the rules of merging legs.

## Main definitions

* `Canon.FormalQuantumGroup.legSupp`: the elements that are `1` outside a set of legs.
* `Canon.FormalQuantumGroup.rootMerge`: the leg `b` multiplied behind the leg `a`.

## Main statements

* `Canon.FormalQuantumGroup.rootMerge_mul_left`, `rootMerge_mul_right`: the module rules.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

/-- A linear map applied to every coefficient. -/
def coeffwise {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (g : A →ₗ[k] B) :
    PowerSeries A →ₗ[k] PowerSeries B where
  toFun u := PowerSeries.mk fun m ↦ g (coeff m u)
  map_add' u v := by ext; simp
  map_smul' r u := by ext; simp

omit [Algebra ℚ k] in
theorem coeffwise_X_mul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (g : A →ₗ[k] B) (u : PowerSeries A) : coeffwise g (X * u) = X * coeffwise g u := by
  ext (_ | m) <;> simp [coeffwise, coeff_succ_X_mul]

variable (k I N) in
/-- The series whose coefficients lie on the legs `S`. -/
def seriesSupp (S : Finset (Fin N)) : Subring (PowerSeries (⨂[k] _ : Fin N, Free I k)) where
  carrier := {u | ∀ m, coeff m u ∈ legSubalgebra k (Free I k) S}
  zero_mem' m := by simp
  one_mem' m := by
    rcases m with _ | m <;> simp [one_mem, zero_mem]
  add_mem' hu hv m := by rw [map_add]; exact add_mem (hu m) (hv m)
  neg_mem' hu m := by rw [map_neg]; exact neg_mem (hu m)
  mul_mem' hu hv m := by
    rw [coeff_mul]
    exact sum_mem fun p _ ↦ mul_mem (hu p.1) (hv p.2)

variable (a d) in
/-- The elements of a power of `U_√ℏ` that are `1` outside the legs `S`. -/
def legSupp (S : Finset (Fin N)) : Subring (RootPower a d N) :=
  (seriesSupp k I N S).map (rootMk a d N).toRingHom

theorem mem_legSupp {S : Finset (Fin N)} {x : RootPower a d N} :
    x ∈ legSupp a d S ↔ ∃ u, (∀ m, coeff m u ∈ legSubalgebra k (Free I k) S) ∧
      rootMk a d N u = x :=
  Iff.rfl

theorem legSupp_mono : Monotone (legSupp a d : Finset (Fin N) → _) := fun _ _ h _ hx ↦ by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hx
  exact mem_legSupp.2 ⟨u, fun m ↦ legSubalgebra_mono h (hu m), rfl⟩

/-- Elements on disjoint sets of legs commute. -/
theorem commute_of_mem_legSupp {S T : Finset (Fin N)} {x y : RootPower a d N} (h : Disjoint S T)
    (hx : x ∈ legSupp a d S) (hy : y ∈ legSupp a d T) : Commute x y := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_legSupp.1 hy
  exact (HAdic.commute_of_coeff fun p q ↦ LegMerge.commute_of_disjoint h (hu p) (hv q)).map _

theorem rootLeg_mem_legSupp (i : Fin N) (x : FormalQuantumGroup a d) :
    rootLeg a d i x ∈ legSupp a d {i} := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change rootLeg a d i (mk a d u) ∈ _
  rw [rootLeg_mk]
  refine mem_legSupp.2 ⟨_, fun m ↦ ?_, rfl⟩
  rw [HAdic.coeff_squareParameter]
  split_ifs
  · simpa [legSeries, mapAlgHom_apply] using inLeg_mem (Finset.mem_singleton_self i) _
  · exact zero_mem _

theorem algebraMap_mem_legSupp (S : Finset (Fin N)) (r : PowerSeries k) :
    algebraMap (PowerSeries k) (RootPower a d N) r ∈ legSupp a d S :=
  mem_legSupp.2 ⟨scalarSeries r, fun m ↦ by
    simp [scalarSeries], (algebraMap_rootPower r).symm⟩

omit [Algebra ℚ k] in
/-- The merge of legs takes a relator between constants into the relations. -/
theorem coeffwise_legMerge_sandwich {p q : Fin N} (hpq : p ≠ q) (i : Fin N)
    (f g : Fin N → Free I k) (r : PowerSeries (Free I k)) :
    ∃ (j : Fin N) (u v : ⨂[k] _ : Fin N, Free I k),
      coeffwise (legMerge k (Free I k) p q)
          (C (PiTensorProduct.tprod k f) *
            HAdic.squareParameter (k := k) (legSeries (k := k) i r) *
            C (PiTensorProduct.tprod k g)) =
        C u * HAdic.squareParameter (k := k) (legSeries (k := k) j r) * C v := by
  refine ⟨if i = q then p else i,
    PiTensorProduct.tprod k (Function.update
      (Function.update f p (if i = q then f p * g p * f q else f p)) q 1),
    PiTensorProduct.tprod k (Function.update
      (Function.update g p (if i = q then g q else g p * f q * g q)) q 1), ?_⟩
  ext m
  simp only [coeffwise, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul_C, coeff_C_mul,
    HAdic.coeff_squareParameter]
  split_ifs with hm hiq
  all_goals try simp
  all_goals
    simp only [legSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe,
      PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.tprod_mul_tprod, legMerge_tprod hpq]
    congr 1
    funext l
    simp only [mergeFactors_apply, Pi.mul_apply, Pi.mulSingle_apply, Function.update_apply]
    by_cases hlq : l = q <;> by_cases hlp : l = p <;> by_cases hip : i = p <;>
      by_cases hil : l = i <;> simp [*, mul_assoc] at * <;> grind [mul_assoc]

variable (a d) in
/-- Merging legs respects the relations. -/
theorem coeffwise_legMerge_mem {p q : Fin N} (hpq : p ≠ q)
    {u : PowerSeries (⨂[k] _ : Fin N, Free I k)} (hu : u ∈ rootRelationIdeal a d N) :
    coeffwise (legMerge k (Free I k) p q) u ∈ rootRelationIdeal a d N := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun M ↦ ?_
  set G := HAdic.squareParameter (k := k) ''
    {x | ∃ (i : Fin N) (r : _), Rel d a r ∧ legSeries (k := k) i r = x}
  set U := TwoSidedIdeal.span (G ∪ {(X : PowerSeries (⨂[k] _ : Fin N, Free I k)) ^ M})
  refine mem_of_span (U := U) (N := M) (TwoSidedIdeal.subset_span (Or.inr rfl))
    (coeffwise (legMerge k (Free I k) p q)) (coeffwise_X_mul _) (fun g hg x y ↦ ?_)
    ((TwoSidedIdeal.mem_iInf _).1 hu M)
  rcases hg with hg | rfl
  · obtain ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩ := hg
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' => rw [map_add, add_mul, add_mul, map_add]; exact U.add_mem hx hx'
    | smul_tprod c f =>
      rw [C_smul, smul_mul_assoc, smul_mul_assoc, map_smul]
      refine HAdic.smul_mem_ideal U c ?_
      induction y using PiTensorProduct.induction_on with
      | add y y' hy hy' => rw [map_add, mul_add, map_add]; exact U.add_mem hy hy'
      | smul_tprod c g =>
        rw [C_smul, mul_smul_comm, map_smul]
        refine HAdic.smul_mem_ideal U c ?_
        obtain ⟨j, u, v, e⟩ := coeffwise_legMerge_sandwich hpq i f g r
        rw [e]
        exact U.mul_mem_right _ _ (U.mul_mem_left _ _
          (TwoSidedIdeal.subset_span (Or.inl ⟨_, ⟨j, r, hr, rfl⟩, rfl⟩)))
  · have key : ∀ (l : ℕ) (z : PowerSeries (⨂[k] _ : Fin N, Free I k)),
        coeffwise (legMerge k (Free I k) p q) (X ^ l * z) =
          X ^ l * coeffwise (legMerge k (Free I k) p q) z := fun l z ↦ by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ', mul_assoc, coeffwise_X_mul, ih, mul_assoc]
    rw [(PowerSeries.commute_X_pow (C x) M).eq, mul_assoc, key]
    exact U.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))

variable (a d) in
/-- The leg `q` multiplied behind the leg `p`, with `1` left in `q`. -/
def rootMerge (p q : Fin N) : RootPower a d N →+ RootPower a d N where
  toFun := Quotient.lift (fun u ↦ rootMk a d N (coeffwise (legMerge k (Free I k) p q) u))
    fun u v huv ↦ by
      by_cases hpq : p = q
      · have e : ∀ z, coeffwise (legMerge k (Free I k) p q) z = z := fun z ↦ by
          ext m
          simp [legMerge, hpq, coeffwise]
        simp only [e]
        exact Quotient.sound' huv
      · refine rootMk_eq_rootMk_iff.2 ?_
        rw [← map_sub]
        exact coeffwise_legMerge_mem a d hpq ((TwoSidedIdeal.rel_iff _ _ _).1 huv)
  map_zero' := by
    change rootMk a d N (coeffwise (legMerge k (Free I k) p q) 0) = 0
    simp
  map_add' x y := by
    obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
    obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) y
    change rootMk a d N (coeffwise (legMerge k (Free I k) p q) (u + v)) = _
    rw [map_add, map_add]
    rfl

theorem rootMerge_rootMk (p q : Fin N) (u : PowerSeries (⨂[k] _ : Fin N, Free I k)) :
    rootMerge a d p q (rootMk a d N u) = rootMk a d N (coeffwise (legMerge k (Free I k) p q) u) :=
  rfl

theorem rootMerge_one (p q : Fin N) : rootMerge a d p q 1 = 1 := by
  rw [← map_one (rootMk a d N), rootMerge_rootMk]
  congr 1
  ext m
  rcases m with _ | m <;> simp [coeffwise, legMerge_one]

variable {p q : Fin N}

theorem rootMerge_mem {S : Finset (Fin N)} (hpq : p ≠ q) {x : RootPower a d N}
    (hx : x ∈ legSupp a d S) : rootMerge a d p q x ∈ legSupp a d (insert p (S.erase q)) := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hx
  exact mem_legSupp.2 ⟨_, fun m ↦ by simpa [coeffwise] using legMerge_mem hpq (hu m), rfl⟩

/-- Merging is linear over the elements missing `q` on the left. -/
theorem rootMerge_mul_left {S : Finset (Fin N)} {y : RootPower a d N} (z : RootPower a d N)
    (hpq : p ≠ q) (hy : y ∈ legSupp a d S) (hq : q ∉ S) :
    rootMerge a d p q (y * z) = y * rootMerge a d p q z := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hy
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) z
  rw [← map_mul, rootMerge_rootMk, rootMerge_rootMk, ← map_mul]
  congr 1
  ext m
  simp [coeffwise, coeff_mul, map_sum, legMerge_mul_left hpq hq (hu _)]

/-- Merging is linear over the elements missing `p` on the right, after renaming. -/
theorem rootMerge_mul_right {S : Finset (Fin N)} {y : RootPower a d N} (z : RootPower a d N)
    (hpq : p ≠ q) (hy : y ∈ legSupp a d S) (hp : p ∉ S) :
    rootMerge a d p q (z * y) = rootMerge a d p q z * rootMerge a d p q y := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hy
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) z
  rw [← map_mul, rootMerge_rootMk, rootMerge_rootMk, rootMerge_rootMk, ← map_mul]
  congr 1
  ext m
  simp [coeffwise, coeff_mul, map_sum, legMerge_mul_right hpq hp (hu _)]

/-- Merging twice is merging in one step, the factors in their order. -/
theorem rootMerge_assoc {r : Fin N} (z : RootPower a d N) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    rootMerge a d p r (rootMerge a d p q z) = rootMerge a d p q (rootMerge a d q r z) := by
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) z
  simp only [rootMerge_rootMk]
  congr 1
  ext m
  simp [coeffwise, legMerge_assoc hpq hpr hqr]

/-- Moving a leg to an empty one and back does nothing. -/
theorem rootMerge_rootMerge {S : Finset (Fin N)} {z : RootPower a d N} (hpq : p ≠ q)
    (hz : z ∈ legSupp a d S) (hq : q ∉ S) : rootMerge a d p q (rootMerge a d q p z) = z := by
  obtain ⟨v, hv, rfl⟩ := mem_legSupp.1 hz
  simp only [rootMerge_rootMk]
  congr 1
  ext m
  simp [coeffwise, legMerge_legMerge hpq hq (hv m)]

/-- Merging commutes with scalar series. -/
theorem rootMerge_smul (hpq : p ≠ q) (r : PowerSeries k) (x : RootPower a d N) :
    rootMerge a d p q (r • x) = r • rootMerge a d p q x := by
  rw [Algebra.smul_def, Algebra.smul_def,
    rootMerge_mul_left x hpq (algebraMap_mem_legSupp ∅ r) (Finset.notMem_empty q)]

/-- Merging renames the leg of a single-leg element. -/
theorem rootMerge_rootLeg (hpq : p ≠ q) {i : Fin N} (hi : i ≠ p) (x : FormalQuantumGroup a d) :
    rootMerge a d p q (rootLeg a d i x) = rootLeg a d (if i = q then p else i) x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change rootMerge a d p q (rootLeg a d i (mk a d u)) = rootLeg a d _ (mk a d u)
  rw [rootLeg_mk, rootLeg_mk, rootMerge_rootMk]
  congr 1
  ext m
  simp only [coeffwise, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, HAdic.coeff_squareParameter]
  split_ifs with hm hiq
  all_goals try simp
  all_goals
    simp only [legSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
    rw [legMerge_inLeg hpq hi]
    simp [*]

end Canon.FormalQuantumGroup

end
