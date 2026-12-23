import Canon.Other.Proofs.Lemmas.Algebra.CompletedPowerMap
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Words
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.InvariantCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Merge

/-!
# Tensors of polynomials in the legs of the completed tensor powers of `U_√ℏ`

Tensors of polynomials over the symbols have classes in the completed tensor powers of `U_√ℏ`,
compatibly with merging legs and with placing; congruences modulo powers of `√ℏ` are recorded for
them, and the universal invariant is congruent to the classes of its truncations.

## Main definitions

* `Canon.FormalQuantumGroup.rootTensorValue`: the class of a tensor of polynomials.
* `Canon.FormalQuantumGroup.rootJoin`: one leg joined to another.
* `Canon.FormalQuantumGroup.powerMultiples`: the multiples of a power of `√ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.rootMerge_rootTensorValue`: merging commutes with taking classes.
* `Canon.FormalQuantumGroup.rootPlace_invariant_sub_mem`: the invariant and its truncations.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

variable (a d N) in
/-- The class of a tensor of polynomials over the symbols in a power of `U_√ℏ`. -/
def rootTensorValue : (⨂[k] _ : Fin N, Polynomial (Free I k)) →ₐ[k] RootPower a d N :=
  (rootMk a d N).comp
    ((HAdic.squareParameter (k := k)).comp (powerMap (polySeries (Free I k)) N))

/-- The class of a polynomial in one leg. -/
theorem rootTensorValue_inLeg (i : Fin N) (p : Polynomial (Free I k)) :
    rootTensorValue a d N (LegMerge.inLeg i p) = rootLeg a d i
      (mk a d (p : PowerSeries (Free I k))) := by
  simp only [rootTensorValue, AlgHom.comp_apply, HAdic.powerMap_single, rootLeg_mk]
  rfl

/-- Classes lie on the legs of their tensors. -/
theorem rootTensorValue_mem {S : Finset (Fin N)} {x : ⨂[k] _ : Fin N, Polynomial (Free I k)}
    (hx : x ∈ legSubalgebra k _ S) : rootTensorValue a d N x ∈ legSupp a d S := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨i, hi, p, rfl⟩ := Set.mem_iUnion₂.1 hg
    rw [rootTensorValue_inLeg]
    exact legSupp_mono (Finset.singleton_subset_iff.2 hi) (rootLeg_mem_legSupp i _)
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (PowerSeries k) (RootPower a d N)]
    exact algebraMap_mem_legSupp S _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂

/-- Placing legs commutes with taking classes. -/
theorem rootPlace_rootTensorValue {m : ℕ} (σ : Fin m ↪ Fin N)
    (x : ⨂[k] _ : Fin m, Polynomial (Free I k)) :
    rootPlace a d σ (rootTensorValue a d m x) = rootTensorValue a d N (placeLegs σ x) := by
  refine AlgHom.congr_fun (φ₁ := ((rootPlace a d σ).restrictScalars k).comp (rootTensorValue a d m))
    (φ₂ := (rootTensorValue a d N).comp (placeLegs σ))
    (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun p ↦ ?_) x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rw [rootTensorValue_inLeg, show placeLegs σ (LegMerge.inLeg i p) = LegMerge.inLeg (σ i) p from
    tensorPowerLift_single _ _ i p, rootTensorValue_inLeg, rootPlace_rootLeg]

/-- Merging legs commutes with taking classes. -/
theorem rootMerge_rootTensorValue {p q : Fin N} (hpq : p ≠ q)
    (x : ⨂[k] _ : Fin N, Polynomial (Free I k)) :
    rootMerge a d p q (rootTensorValue a d N x) = rootTensorValue a d N (legMerge k _ p q x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy]
  | smul_tprod r f =>
    rw [AlgHom.map_smul_of_tower, LinearMap.map_smul, AlgHom.map_smul_of_tower,
      algebra_compatible_smul (PowerSeries k) r, rootMerge_smul hpq,
      algebra_compatible_smul (PowerSeries k) r]
    congr 1
    set z := PiTensorProduct.tprod k (Function.update f q 1)
    have hz : z ∈ legSubalgebra k (Polynomial (Free I k)) (Finset.univ.erase q) :=
      tprod_mem fun i hi ↦ by
        obtain rfl : i = q := by simpa using hi
        simp
    have e : PiTensorProduct.tprod k f = z * LegMerge.inLeg q (f q) := by
      rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.tprod_mul_tprod]
      congr 1
      funext i
      rcases eq_or_ne i q with rfl | hi <;> simp [*]
    rw [e, map_mul, legMerge_mul_inLeg hpq hpq.symm, if_pos rfl,
      rootMerge_mul_right _ hpq (rootTensorValue_mem (inLeg_mem (Finset.mem_singleton_self q) _))
        (by simp [hpq]), rootTensorValue_inLeg, rootMerge_rootLeg hpq hpq.symm, if_pos rfl, map_mul,
      rootTensorValue_inLeg]
    congr 1
    have h₁ := rootMerge_mul_left (1 : RootPower a d N) hpq (rootTensorValue_mem hz) (by simp)
    have h₂ := legMerge_mul_left hpq (Finset.notMem_erase q _) hz
      (1 : ⨂[k] _ : Fin N, Polynomial (Free I k))
    rw [mul_one, rootMerge_one, mul_one] at h₁
    rw [mul_one, legMerge_one, mul_one] at h₂
    rw [h₁, h₂]

variable (a d) in
/-- The leg `q` joined to the leg `p`: in front of it if `up`, behind it otherwise. -/
def rootJoin (up : Bool) (p q : Fin N) : RootPower a d N →+ RootPower a d N :=
  if up then (rootMerge a d p q).comp (rootMerge a d q p) else rootMerge a d p q

/-- Joins commute with taking classes. -/
theorem rootJoin_rootTensorValue {p q : Fin N} (hpq : p ≠ q) (up : Bool)
    (x : ⨂[k] _ : Fin N, Polynomial (Free I k)) :
    rootJoin a d up p q (rootTensorValue a d N x) = rootTensorValue a d N
      (joinLeg k _ up p q x) := by
  cases up
  · simp [rootJoin, joinLeg, rootMerge_rootTensorValue hpq]
  · simp [rootJoin, joinLeg, rootMerge_rootTensorValue hpq, rootMerge_rootTensorValue hpq.symm]

variable (a d N) in
/-- The multiples of a power of `√ℏ`. -/
def powerMultiples (j : ℕ) : Submodule (PowerSeries k) (RootPower a d N) :=
  LinearMap.range (LinearMap.lsmul (PowerSeries k) (RootPower a d N) ((X : PowerSeries k) ^ j))

theorem mem_powerMultiples {j : ℕ} {x : RootPower a d N} :
    x ∈ powerMultiples a d N j ↔ ∃ y, (X : PowerSeries k) ^ j • y = x :=
  Iff.rfl

theorem mul_mem_powerMultiples {j : ℕ} (y : RootPower a d N) {x : RootPower a d N}
    (hx : x ∈ powerMultiples a d N j) :
    y * x ∈ powerMultiples a d N j ∧ x * y ∈ powerMultiples a d N j := by
  obtain ⟨z, rfl⟩ := mem_powerMultiples.1 hx
  exact ⟨⟨y * z, (mul_smul_comm _ y z).symm⟩, ⟨z * y, (smul_mul_assoc _ z y).symm⟩⟩

theorem rootJoin_mem_powerMultiples {p q : Fin N} (hpq : p ≠ q) (up : Bool) {j : ℕ}
    {x : RootPower a d N} (hx : x ∈ powerMultiples a d N j) :
    rootJoin a d up p q x ∈ powerMultiples a d N j := by
  obtain ⟨z, rfl⟩ := mem_powerMultiples.1 hx
  refine mem_powerMultiples.2 ⟨rootJoin a d up p q z, ?_⟩
  cases up <;> simp [rootJoin, rootMerge_smul hpq, rootMerge_smul hpq.symm]

theorem rootPlace_mem_powerMultiples {m j : ℕ} (σ : Fin m ↪ Fin N) {x : RootPower a d m}
    (hx : x ∈ powerMultiples a d m j) : rootPlace a d σ x ∈ powerMultiples a d N j := by
  obtain ⟨z, rfl⟩ := mem_powerMultiples.1 hx
  exact mem_powerMultiples.2 ⟨rootPlace a d σ z, (map_smul _ _ _).symm⟩

/-- Series that agree below `ℏ ^ K` have classes congruent modulo `√ℏ ^ (2 K)`. -/
theorem rootMk_squareParameter_sub_mem {K : ℕ} {u v : PowerSeries (⨂[k] _ : Fin N, Free I k)}
    (h : ∀ m < K, coeff m u = coeff m v) :
    rootMk a d N (HAdic.squareParameter (k := k) u) -
      rootMk a d N (HAdic.squareParameter (k := k) v) ∈ powerMultiples a d N (2 * K) := by
  obtain ⟨w, hw⟩ := (X_pow_dvd_iff (n := K) (φ := u - v)).2 fun m hm ↦ by
    rw [map_sub, h m hm, sub_self]
  rw [← map_sub, ← map_sub, hw, map_mul, HAdic.squareParameter_X_pow, ← X_pow_smul_rootMk]
  exact ⟨_, rfl⟩

/-- Elements of `U_ℏ` congruent modulo `ℏ ^ K` in a leg. -/
theorem rootLeg_sub_mem {K : ℕ} (i : Fin N) {u v : PowerSeries (Free I k)}
    (h : ∀ m < K, coeff m u = coeff m v) :
    rootLeg a d i (mk a d u) - rootLeg a d i (mk a d v) ∈ powerMultiples a d N (2 * K) := by
  rw [rootLeg_mk, rootLeg_mk]
  exact rootMk_squareParameter_sub_mem fun m hm ↦ by simp [legSeries, mapAlgHom_apply, h m hm]

section Invariant

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) {w : List I} (hS : IsStandardData D d w)

/-- The universal invariant, placed in legs, is congruent to the classes of its truncations. -/
theorem rootPlace_invariant_sub_mem {n : ℕ} (T : BottomTangleDiagram n) (K : ℕ)
    (π : Fin T.diagram.strandTrace.numPieces ↪ Fin N) :
    rootPlace D.a d ((Equiv.ofBijective _ T.bijective_component).toEmbedding.trans π)
        (rootUniversalInvariant D d w hS T) -
      rootTensorValue D.a d N (placeWords k _ π (BeadCalculus.decorate (legTrunc d K)
        (crossingTrunc D d w hS K) (cupTrunc D d w K) (capTrunc D d w K) T.diagram)) ∈
      powerMultiples D.a d N (2 * K) := by
  set e := Equiv.ofBijective _ T.bijective_component
  set W := BeadCalculus.decorate (legTrunc d K) (crossingTrunc D d w hS K) (cupTrunc D d w K)
    (capTrunc D d w K) T.diagram with hW
  have key : ∀ x, rootPlace D.a d (e.toEmbedding.trans π)
      (rootMk D.a d n (HAdic.squareParameter (k := k) (wordValue T x))) =
        rootTensorValue D.a d N (placeWords k _ π x) := fun x ↦ by
    change rootPlace D.a d (e.toEmbedding.trans π) (rootTensorValue D.a d n
      ((PiTensorProduct.reindex k _ e.symm).toLinearMap
        (PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom 0) x))) = _
    induction x using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod r f =>
      simp only [map_smul]
      rw [AlgHom.map_smul_of_tower]
      congr 1
      rw [PiTensorProduct.map_tprod, LinearEquiv.coe_coe]
      erw [PiTensorProduct.reindex_tprod]
      rw [rootPlace_rootTensorValue, placeWords_tprod, placeLegs_tprod_extend]
      refine congrArg _ (congrArg (PiTensorProduct.tprod k) (funext fun j ↦ ?_))
      by_cases hj : ∃ i, π i = j
      · obtain ⟨i, rfl⟩ := hj
        obtain ⟨l, rfl⟩ := e.surjective i
        rw [π.injective.extend_apply]
        exact ((e.toEmbedding.trans π).injective.extend_apply _ _ l).trans
          (by simp [BeadCalculus.readFrom_zero, letters])
      · rw [Function.extend_apply' _ _ _ hj,
          Function.extend_apply' _ _ _ fun ⟨l, hl⟩ ↦ hj ⟨_, hl⟩]
  rw [← key, ← map_sub]
  refine rootPlace_mem_powerMultiples _ (rootMk_squareParameter_sub_mem fun m hm ↦ ?_)
  exact coeff_universalInvariantSeries d D hS T hm

end Invariant

end Canon.FormalQuantumGroup

end
