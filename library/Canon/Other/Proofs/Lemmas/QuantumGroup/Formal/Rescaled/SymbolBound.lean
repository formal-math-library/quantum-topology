import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Symbol

/-!
# Elements with divisible defects have divisible coordinates

If every rescaled monomial `ℏ ^ ‖J‖ e(J)` has divisible defects then an element has divisible
defects only if its coordinate at each `e(J)` is divisible by `ℏ ^ ‖J‖`: otherwise the defect at
as many legs as the largest offending degree has a non-zero symbol at `ℏ = 0`. So the rescaled
lattice of every word is the lattice of elements with divisible defects.

## Main definitions

* `Canon.FormalQuantumGroup.tensorClassicalHom`: the constant term on the completed tensor powers.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.X_pow_dvd_coordinate_of_mem_defectLattice`
* `Canon.FormalQuantumGroup.IsStandardData.rescaledLattice_one_eq_defectLattice`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup

section ConstantTerm

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

variable (a n) in
/-- The legwise quotient map to the tensor power of the classical limit. -/
def classicalPowerMk : (⨂[k] _ : Fin n, Free I k) →ₐ[k] ⨂[k] _ : Fin n, Classical a k :=
  tensorPowerLift
    (fun l ↦ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Classical a k) l).comp
      (Classical.mk a k))
    fun _ _ hij _ _ ↦ commute_singleAlgHom hij _ _

variable (a n) in
/-- The constant term in the tensor power of the classical limit, on series. -/
def classicalPowerConst :
    PowerSeries (⨂[k] _ : Fin n, Free I k) →ₐ[k] ⨂[k] _ : Fin n, Classical a k where
  __ := (classicalPowerMk a n).toRingHom.comp
    (PowerSeries.constantCoeff (R := ⨂[k] _ : Fin n, Free I k))
  commutes' r := by simp [PowerSeries.algebraMap_apply]

omit [Algebra ℚ k] in
/-- The value of `classicalPowerConst`. -/
theorem classicalPowerConst_apply (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    classicalPowerConst a n u = classicalPowerMk a n (PowerSeries.constantCoeff u) := rfl

/-- The relations have vanishing constant terms. -/
theorem classicalPowerConst_eq_zero {x : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hx : x ∈ relationIdeal d a n) : classicalPowerConst a n x = 0 := by
  refine (TwoSidedIdeal.mem_ker (f := classicalPowerConst (k := k) a n)).1
    (TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.mem_iInf _).1 hx 1))
  rintro y (⟨l, r, hr, rfl⟩ | rfl) <;> refine (TwoSidedIdeal.mem_ker _).2 ?_
  · rw [classicalPowerConst_apply, legSeries, mapAlgHom_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, classicalPowerMk, RingHom.coe_coe,
      coeff_zero_eq_constantCoeff_apply]
    exact (tensorPowerLift_single _ _ _ _).trans (by
      rw [AlgHom.comp_apply, Classical.mk_constantCoeff_rel d hr, map_zero])
  · simp [classicalPowerConst_apply]

variable (a d n) in
/-- The constant term of a completed tensor power in that of the classical limit. -/
def tensorClassicalHom : TensorPower a d n →ₐ[k] ⨂[k] _ : Fin n, Classical a k :=
  (relationIdeal d a n).ringCon.liftₐ (classicalPowerConst a n) fun x y h ↦ by
    change classicalPowerConst a n x = classicalPowerConst a n y
    rw [← sub_eq_zero]
    exact (map_sub (classicalPowerConst a n) x y).symm.trans
      (classicalPowerConst_eq_zero ((TwoSidedIdeal.rel_iff _ _ _).1 h))

/-- The value on the class of a series. -/
@[simp] theorem tensorClassicalHom_tensorMk (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    tensorClassicalHom a d n (tensorMk a d u) =
      classicalPowerMk a n (PowerSeries.constantCoeff u) := rfl

/-- Series of scalars act through their constant terms. -/
theorem tensorClassicalHom_smul (r : PowerSeries k) (x : TensorPower a d n) :
    tensorClassicalHom a d n (r • x) =
      PowerSeries.constantCoeff r • tensorClassicalHom a d n x := by
  obtain ⟨u, rfl⟩ := tensorMk_surjective x
  rw [smul_tensorMk, tensorClassicalHom_tensorMk, tensorClassicalHom_tensorMk, map_mul,
    scalarSeries, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ r), coeff_map,
    coeff_zero_eq_constantCoeff_apply, map_mul, AlgHom.commutes, Algebra.smul_def]

end ConstantTerm

namespace IsStandardData

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k] {D : CartanDatum I}
  {d : I → kˣ} {w : List I} {n : ℕ}

/-- At `ℏ = 0` the iterated comultiplication into a set of legs is that of the classical limit. -/
theorem tensorClassicalHom_legsComul (h : IsStandardData D d w) (T : Finset (Fin n))
    (x : FormalQuantumGroup D.a d) :
    tensorClassicalHom D.a d n (h.legsComul T x) =
      Classical.comulOn D k T (classicalHom D.a d x) := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [legsComul_mk, tensorClassicalHom_tensorMk, classicalHom_mk,
    ← coeff_zero_eq_constantCoeff_apply (HAdic.extend _ u), HAdic.coeff_zero_extend,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  suffices e : (classicalPowerConst D.a n).comp (legsComulSymbol d T) =
      (Classical.comulOn D k T).comp (Classical.mk D.a k) from
    AlgHom.congr_fun e (constantCoeff u)
  refine FreeAlgebra.hom_ext (funext fun g ↦ ?_)
  have hmem : Classical.mk D.a k (FreeAlgebra.ι k g) ∈ Classical.lieAlgebra D.a k := by
    refine LieSubalgebra.subset_lieSpan ?_
    rcases g with i | i | i
    exacts [Or.inr ⟨i, rfl⟩, Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩)]
  have hexp : ∀ z : ⨂[k] _ : Fin n, Free I k,
      PowerSeries.constantCoeff (expSeries (k := k) z) = 1 := fun z ↦ by
    rw [expSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  simp only [Function.comp_apply, AlgHom.comp_apply, Classical.comulOn_of_mem_lieAlgebra T hmem]
  rcases g with i | i | i <;>
    simp [classicalPowerConst_apply, legsComulSymbol, freeH, freeE, freeF, hexp,
      classicalPowerMk, -PiTensorProduct.singleAlgHom_apply] <;>
    exact Finset.sum_congr rfl fun l _ ↦ tensorPowerLift_single _ _ _ _

end IsStandardData

namespace IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- If the rescaled monomials have divisible defects, the coordinates of an element with divisible
defects are divisible by the powers of `ℏ` of the degrees. -/
theorem X_pow_dvd_coordinate_of_mem_defectLattice (h : IsStandardData D d w)
    (hmem : ∀ J : PBWIndex w,
      (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 ∈ h.defectLattice)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice) {c : PBWIndex w → PowerSeries k}
    (hc : ∀ N : ℕ, ∃ s : Finset (PBWIndex w), (∀ J ∉ s, (X : PowerSeries k) ^ N ∣ c J) ∧
      ∃ y, x - ∑ J ∈ s, c J • pbwMonomial D d w J.1 J.2.1 J.2.2 = (X : PowerSeries k) ^ N • y)
    (J : PBWIndex w) : (X : PowerSeries k) ^ J.degree ∣ c J := by
  classical
  suffices key : ∀ M (J : PBWIndex w), (X : PowerSeries k) ^ min M J.degree ∣ c J by
    simpa using key J.degree J
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    intro J
    choose c' hc' using ih
    obtain ⟨s, hs, y, hy⟩ := hc (M + 1)
    by_contra hJ
    set e := fun J : PBWIndex w ↦ pbwMonomial D d w J.1 J.2.1 J.2.2
    -- the members of `s` above `M` whose coefficient of `ℏ ^ M` does not vanish
    set B := s.filter fun J ↦ M < J.degree ∧ constantCoeff (c' J) ≠ 0
    have hJB : J ∈ B := by
      have hMJ : M < J.degree := by
        by_contra hle
        exact hJ (by rw [min_eq_right (by omega), ← min_eq_right (not_lt.1 hle)]; exact ⟨_, hc' J⟩)
      refine Finset.mem_filter.2 ⟨?_, hMJ, fun h0 ↦ hJ ?_⟩
      · by_contra hJs
        exact hJ (by rw [min_eq_left hMJ]; exact hs J hJs)
      · obtain ⟨v, hv⟩ := X_dvd_iff.2 h0
        refine ⟨v, ?_⟩
        rw [min_eq_left hMJ, hc' J, min_eq_left hMJ.le, hv, pow_succ, mul_assoc]
    obtain ⟨J₀, hJ₀, hmax⟩ := B.exists_max_image PBWIndex.degree ⟨J, hJB⟩
    obtain ⟨hJ₀s, hMD, hJ₀c⟩ := Finset.mem_filter.1 hJ₀
    -- the part above `M` is `ℏ ^ M z`
    set z : FormalQuantumGroup D.a d :=
      ∑ J ∈ s.filter (fun J ↦ M < J.degree), c' J • e J + (X : PowerSeries k) • y with hz
    have hzmem : (X : PowerSeries k) ^ M • z ∈ h.defectLattice := by
      have hsplit : (X : PowerSeries k) ^ M • z =
          x - ∑ J ∈ s.filter (fun J ↦ ¬ M < J.degree), c J • e J := by
        rw [hz, smul_add, Finset.smul_sum, smul_smul, ← pow_succ, ← hy,
          ← Finset.sum_filter_add_sum_filter_not s (fun J ↦ M < J.degree)]
        simp only [e]
        rw [Finset.sum_congr rfl fun K hK ↦ show (X : PowerSeries k) ^ M • c' K • e K = c K • e K by
          rw [smul_smul, hc' K, min_eq_left (Finset.mem_filter.1 hK).2.le]]
        abel
      rw [hsplit]
      refine sub_mem hx (sum_mem fun K hK ↦ ?_)
      rw [hc' K, min_eq_right (not_lt.1 (Finset.mem_filter.1 hK).2), mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (hmem K)
    obtain ⟨v, hv⟩ := mem_defectLattice_iff.1 hzmem J₀.degree Finset.univ
    rw [map_smul, Finset.card_univ, Fintype.card_fin] at hv
    have hdz : h.defect Finset.univ z = (X : PowerSeries k) ^ (J₀.degree - M) • v :=
      h.tensorPower_X_pow_smul_cancel (m := M) (by
        rw [hv, smul_smul, ← pow_add, Nat.add_sub_cancel' hMD.le])
    have h0 : tensorClassicalHom D.a d J₀.degree
        (h.defect (Finset.univ : Finset (Fin J₀.degree)) z) = 0 := by
      rw [hdz, tensorClassicalHom_smul, map_pow, constantCoeff_X, zero_pow (by omega), zero_smul]
    obtain ⟨Φ, hzero, hne⟩ := exists_symbolFunctional h J₀
    have hch : classicalHom D.a d z = ∑ K ∈ s.filter (fun J ↦ M < J.degree),
        constantCoeff (c' K) • classicalHom D.a d (e K) := by
      simp [hz, Algebra.smul_def, classicalHom_algebraMap]
    have hterm : ∀ T : Finset (Fin J₀.degree), Φ (Classical.comulOn D k T (classicalHom D.a d z)) =
        if T = Finset.univ then constantCoeff (c' J₀) *
          Φ (Classical.comulOn D k Finset.univ (classicalHom D.a d (e J₀))) else 0 := by
      intro T
      rw [hch, map_sum, map_sum, Finset.sum_eq_single J₀]
      · rw [map_smul, map_smul, smul_eq_mul]
        split_ifs with hT
        · rw [hT]
        · rw [hzero T J₀ le_rfl fun h ↦ hT h.1, mul_zero]
      · intro K hK hne'
        rw [map_smul, map_smul, smul_eq_mul]
        by_cases hKc : constantCoeff (c' K) = 0
        · rw [hKc, zero_mul]
        · obtain ⟨hKs, hKM⟩ := Finset.mem_filter.1 hK
          rw [hzero T K (hmax K (Finset.mem_filter.2 ⟨hKs, hKM, hKc⟩)) fun h ↦ hne' h.2, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_filter.2 ⟨hJ₀s, hMD⟩) h
    refine mul_ne_zero hJ₀c hne ?_
    have hsum := congrArg Φ h0
    rw [defect_apply, subsetDefect, map_sum, map_sum, map_zero,
      Finset.sum_eq_single Finset.univ] at hsum
    · rw [map_zsmul, map_zsmul, tensorClassicalHom_legsComul, hterm, if_pos rfl] at hsum
      simpa using hsum
    · intro T _ hT
      rw [map_zsmul, map_zsmul, tensorClassicalHom_legsComul, hterm, if_neg hT, smul_zero]
    · simp

/-- An element of `U_ℏ` has divisible defects exactly when it lies in the rescaled lattice. -/
theorem mem_defectLattice_iff_tensorLeg_mem (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} :
    x ∈ h.defectLattice ↔
      tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w h 1 := by
  refine ⟨fun hx ↦ ?_, h.mem_defectLattice_of_tensorLeg_mem h⟩
  obtain ⟨c, hc, -⟩ := h.isTopologicalBasis.existsUnique x
  have hmem : ∀ J : PBWIndex w,
      (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 ∈ h.defectLattice :=
    h.isRescaledSubring_defectSubring.X_pow_smul_pbwMonomial_mem
  choose c' hc' using h.X_pow_dvd_coordinate_of_mem_defectLattice hmem hx hc
  refine (mem_rescaledLattice_iff h).2 ⟨fun J ↦ c' (J 0), fun N ↦ ?_⟩
  classical
  obtain ⟨s, hs, y, hy⟩ := hc N
  let e := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  refine ⟨s.map e.toEmbedding, fun s' hs' ↦ ?_⟩
  set s₁ := s'.map e.symm.toEmbedding with hs₁
  have hsub : s ⊆ s₁ := fun J hJ ↦ Finset.mem_map.2
    ⟨e J, hs' (Finset.mem_map.2 ⟨J, hJ, rfl⟩), e.symm_apply_apply J⟩
  choose g hg using fun J ↦ show ∀ _ : J ∉ s, (X : PowerSeries k) ^ N ∣ c J from hs J
  refine ⟨tensorLeg D.a d (0 : Fin 1) (y - ∑ J ∈ (s₁ \ s).attach,
    g J.1 (Finset.mem_sdiff.1 J.2).2 • pbwMonomial D d w J.1.1 J.1.2.1 J.1.2.2), ?_⟩
  have hrest : (X : PowerSeries k) ^ N • ∑ J ∈ (s₁ \ s).attach,
      g J.1 (Finset.mem_sdiff.1 J.2).2 • pbwMonomial D d w J.1.1 J.1.2.1 J.1.2.2 =
      ∑ J ∈ s₁ \ s, c J • pbwMonomial D d w J.1 J.2.1 J.2.2 := by
    rw [← Finset.sum_attach (s₁ \ s), Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [smul_smul, ← hg]
  rw [← map_smul, smul_sub, ← hy, hrest, sub_sub, add_comm, Finset.sum_sdiff hsub, map_sub,
    map_sum, hs₁, Finset.sum_map]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun J _ ↦ ?_)
  change _ = tensorLeg D.a d (0 : Fin 1) (c (J 0) • pbwMonomial D d w _ _ _)
  simp [pbwTensor, hc' (J 0), mul_comm]
  rfl

/-- The rescaled lattice of a word is the lattice of elements with divisible defects. -/
theorem rescaledLattice_one_eq_defectLattice (h : IsStandardData D d w) :
    (rescaledLattice D d w h 1).comap (tensorLeg D.a d (0 : Fin 1)).toLinearMap = h.defectLattice :=
  SetLike.ext fun _ ↦ h.mem_defectLattice_iff_tensorLeg_mem.symm

/-- The rescaled lattice of `U_ℏ` does not depend on the word. -/
theorem rescaledLattice_one_eq {w' : List I} (h : IsStandardData D d w)
    (h' : IsStandardData D d w') : rescaledLattice D d w h 1 = rescaledLattice D d w' h' 1 := by
  refine Submodule.comap_injective_of_surjective
    (f := (tensorLeg D.a d (0 : Fin 1)).toLinearMap) tensorLeg_bijective.2 ?_
  rw [rescaledLattice_one_eq_defectLattice, rescaledLattice_one_eq_defectLattice]
  rfl

end IsStandardData

end Canon.FormalQuantumGroup

end
