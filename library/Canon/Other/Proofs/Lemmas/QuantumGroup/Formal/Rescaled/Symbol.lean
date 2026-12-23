import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra

/-!
# Symbols of the PBW monomials at `ℏ = 0`

In the classical limit the comultiplication placed in a set of legs takes an element of the Lie
algebra to the sum of its copies in those legs. So, on a monomial of degree at most the number of
legs, a product of dual functionals of the root vectors, one in each leg, sees only the monomial
with those letters, and only when all the legs are used.

## Main definitions

* `Canon.FormalQuantumGroup.Classical.comulOn`: the comultiplication placed in a set of legs.

## Main statements

* `Canon.FormalQuantumGroup.exists_symbolFunctional`: the separating functional.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup

open CartanDatum.ChevalleyRelations

-- equality of letters is decided by their decidable equality
attribute [local instance 1100] instBEqOfDecidableEq

section Word

variable {I : Type*} [Fintype I] {w : List I}

variable (w) in
/-- The letters of PBW monomials: a root vector `F`, a Cartan element or a root vector `E`. -/
abbrev PBWLetter : Type _ := Fin w.length ⊕ I ⊕ Fin w.length

variable (w) in
/-- The exponents of an index, as a function of the letter. -/
def pbwExponents : PBWIndex w ≃ (PBWLetter w → ℕ) :=
  ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow I (Fin w.length) ℕ).symm).trans
    (Equiv.sumArrowEquivProdArrow (Fin w.length) (I ⊕ Fin w.length) ℕ).symm

omit [Fintype I] in
/-- The exponent of a root vector `F`. -/
@[simp] theorem pbwExponents_inl (J : PBWIndex w) (r : Fin w.length) :
    pbwExponents w J (Sum.inl r) = J.1 r := rfl

omit [Fintype I] in
/-- The exponent of a Cartan element. -/
@[simp] theorem pbwExponents_inr_inl (J : PBWIndex w) (i : I) :
    pbwExponents w J (Sum.inr (Sum.inl i)) = J.2.1 i := rfl

omit [Fintype I] in
/-- The exponent of a root vector `E`. -/
@[simp] theorem pbwExponents_inr_inr (J : PBWIndex w) (r : Fin w.length) :
    pbwExponents w J (Sum.inr (Sum.inr r)) = J.2.2 r := rfl

variable (w) in
/-- The order of the letters in a monomial. -/
def letterOrder : List (PBWLetter w) :=
  (List.finRange w.length).reverse.map Sum.inl ++
    Finset.univ.toList.map (Sum.inr ∘ Sum.inl) ++
    (List.finRange w.length).reverse.map (Sum.inr ∘ Sum.inr)

/-- Each letter occurs once in the order. -/
theorem nodup_letterOrder : (letterOrder w).Nodup := by
  simp [letterOrder, List.nodup_append, List.nodup_map_iff, Sum.inl_injective,
    Sum.inr_injective.comp Sum.inl_injective, Sum.inr_injective.comp Sum.inr_injective,
    List.nodup_finRange, Finset.nodup_toList]

/-- Every letter occurs in the order. -/
theorem mem_letterOrder (b : PBWLetter w) : b ∈ letterOrder w := by
  rcases b with r | i | r <;> simp [letterOrder]

/-- The letters of a monomial with repetition, in their order. -/
def pbwLetters (J : PBWIndex w) : List (PBWLetter w) :=
  (letterOrder w).flatMap fun b ↦ List.replicate (pbwExponents w J b) b

/-- A letter occurs as often as its exponent says. -/
theorem count_pbwLetters [DecidableEq I] (J : PBWIndex w) (b : PBWLetter w) :
    (pbwLetters J).count b = pbwExponents w J b := by
  have huniv : (letterOrder w).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun b ↦ List.mem_toFinset.2 (mem_letterOrder b)
  rw [pbwLetters, List.count_flatMap, Function.comp_def,
    ← List.sum_toFinset _ nodup_letterOrder, huniv]
  simp [List.count_replicate]

/-- The letters of a monomial are as many as its degree. -/
theorem length_pbwLetters (J : PBWIndex w) : (pbwLetters J).length = J.degree := by
  classical
  have huniv : (letterOrder w).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun b ↦ List.mem_toFinset.2 (mem_letterOrder b)
  rw [pbwLetters, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ nodup_letterOrder, huniv]
  simp [PBWIndex.degree, Fintype.sum_sum_type,
    add_assoc]

/-- Monomials with the same letters, in any order, have the same index. -/
theorem eq_of_perm_pbwLetters [DecidableEq I] {J J' : PBWIndex w}
    (h : (pbwLetters J).Perm (pbwLetters J')) : J = J' := by
  refine (pbwExponents w).injective (funext fun b ↦ ?_)
  have := List.perm_iff_count.1 h b
  rwa [count_pbwLetters, count_pbwLetters] at this

end Word

namespace Classical

variable {I : Type*} [DecidableEq I] (D : CartanDatum I) (k : Type*) [CommRing k] {N : ℕ}

/-- An element in one leg of a tensor power of the classical limit. -/
abbrev inTensorLeg (l : Fin N) :
    Classical D.a k →ₐ[k] ⨂[k] _ : Fin N, Classical D.a k :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ Classical D.a k) l

variable {D k} in
omit [DecidableEq I] in
/-- Copies in distinct legs commute, so a commutator of sums of copies is the sum of the copies of
the commutator. -/
theorem sum_inTensorLeg_commutator (S : Finset (Fin N)) (x y : Classical D.a k) :
    (∑ l ∈ S, inTensorLeg D k l x) * (∑ l ∈ S, inTensorLeg D k l y) -
        (∑ l ∈ S, inTensorLeg D k l y) * (∑ l ∈ S, inTensorLeg D k l x) =
      ∑ l ∈ S, inTensorLeg D k l (x * y - y * x) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := S) (t := S)
    (f := fun i j ↦ inTensorLeg D k i y * inTensorLeg D k j x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
  · rw [map_sub, map_mul, map_mul]
  · exact fun m _ hm ↦ sub_eq_zero.2 (Canon.commute_singleAlgHom hm.symm _ _).eq
  · exact fun h ↦ absurd hl h

/-- The sum of the copies of an element in a set of legs, on Serre's Lie algebra. -/
def diagOn (S : Finset (Fin N)) :
    D.lieAlgebra k →ₗ⁅k⁆ ⨂[k] _ : Fin N, Classical D.a k where
  toLinearMap := (∑ l ∈ S, (inTensorLeg D k l).toLinearMap) ∘ₗ
    (serreToClassical D k : D.lieAlgebra k →ₗ[k] Classical D.a k)
  map_lie' {x y} := by
    simpa [LinearMap.sum_apply, Ring.lie_def] using
      (sum_inTensorLeg_commutator S (serreToClassical D k x) (serreToClassical D k y)).symm

variable {D k} in
/-- The value of `diagOn`. -/
theorem diagOn_apply (S : Finset (Fin N)) (u : D.lieAlgebra k) :
    diagOn D k S u = ∑ l ∈ S, inTensorLeg D k l (serreToClassical D k u) := by
  change (∑ l ∈ S, (inTensorLeg D k l).toLinearMap) (serreToClassical D k u) = _
  rw [LinearMap.sum_apply]
  rfl

/-- The comultiplication placed in a set of legs, with the counit in the others. -/
def comulOn (S : Finset (Fin N)) :
    Classical D.a k →ₐ[k] ⨂[k] _ : Fin N, Classical D.a k :=
  (UniversalEnvelopingAlgebra.lift k (diagOn D k S)).comp (envelopingEquiv D k).toAlgHom

variable {D k}

/-- The elements of the Lie algebra of the symbols go to the sums of their copies. -/
theorem comulOn_of_mem_lieAlgebra (S : Finset (Fin N)) {x : Classical D.a k}
    (hx : x ∈ lieAlgebra D.a k) : comulOn D k S x = ∑ l ∈ S, inTensorLeg D k l x := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
      simp [comulOn, diagOn_apply, classicalGen, -PiTensorProduct.singleAlgHom_apply]
  | zero => simp [-PiTensorProduct.singleAlgHom_apply]
  | add x y _ _ hx hy =>
    simp [hx, hy, Finset.sum_add_distrib, -PiTensorProduct.singleAlgHom_apply]
  | smul r x _ hx => simp [hx, Finset.smul_sum, -PiTensorProduct.singleAlgHom_apply]
  | lie x y _ _ hx hy =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul, hx, hy, sum_inTensorLeg_commutator]

end Classical

/-- The product of functionals on the tensor factors. -/
def legFunctional {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A] {N : ℕ}
    (f : Fin N → A →ₗ[k] k) : (⨂[k] _ : Fin N, A) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin N) k).compLinearMap f)

/-- The value on a pure tensor. -/
@[simp] theorem legFunctional_tprod {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    {N : ℕ} (f : Fin N → A →ₗ[k] k) (x : Fin N → A) :
    legFunctional f (PiTensorProduct.tprod k x) = ∏ l, f l (x l) := by
  simp [legFunctional]

/-- Dual functionals killing `1`, one in each leg, count, on a product of at most as many sums of
copies as there are legs, the bijections between factors and legs which match the letters. -/
theorem legFunctional_prod_sum {k A β : Type*} [CommRing k] [Ring A] [Algebra k A] [DecidableEq β]
    (y : β → A) {φ : β → A →ₗ[k] k} (h1 : ∀ b, φ b 1 = 0)
    (hy : ∀ b b', φ b (y b') = if b' = b then 1 else 0) {N p : ℕ} (hp : p ≤ N)
    (S : Finset (Fin N)) (b₀ : Fin N → β) (g : Fin p → β) :
    legFunctional (fun l ↦ φ (b₀ l)) (List.ofFn fun j ↦ ∑ l ∈ S,
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ A) l (y (g j))).prod =
      (Finset.card {r ∈ Fintype.piFinset fun _ : Fin p ↦ S |
        Function.Bijective r ∧ b₀ ∘ r = g} : k) := by
  classical
  have hexp : (List.ofFn fun j ↦ ∑ l ∈ S,
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ A) l (y (g j))).prod =
      ∑ r ∈ Fintype.piFinset fun _ : Fin p ↦ S, PiTensorProduct.tprod k
        (List.ofFn fun j ↦ (Pi.mulSingle (r j) (y (g j)) : Fin N → A)).prod := by
    refine ((MultilinearMap.mkPiAlgebraFin k p (⨂[k] _ : Fin N, A)).map_sum_finset
      (fun j l ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ A) l (y (g j)))
      (fun _ ↦ S)).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [MultilinearMap.mkPiAlgebraFin_apply, ← PiTensorProduct.tprodMonoidHom_apply,
      map_list_prod, List.map_ofFn]
    rfl
  rw [hexp, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [legFunctional_tprod]
  simp only [Pi.list_prod_apply, List.map_ofFn, Function.comp_def]
  by_cases hb : Function.Bijective r
  · have hv : ∀ j, (List.ofFn fun j' ↦
        (Pi.mulSingle (r j') (y (g j')) : Fin N → A) (r j)).prod = y (g j) := fun j ↦ by
      rw [← FiniteType.EnvelopingPower.prod_ofFn_mulSingle j (y (g j))]
      congr 2
      funext j'
      rcases eq_or_ne j' j with rfl | h
      · simp
      · simp [h, hb.1.ne (Ne.symm h)]
    rw [← hb.prod_comp fun l ↦ φ (b₀ l)
      (List.ofFn fun j' ↦ (Pi.mulSingle (r j') (y (g j')) : Fin N → A) l).prod]
    simp only [hv, hy]
    rw [Finset.prod_boole]
    simp only [hb, Finset.mem_univ, forall_const, true_and, funext_iff,
      eq_comm, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  · obtain ⟨l, hl⟩ : ∃ l, ∀ j, r j ≠ l := by
      by_contra hc
      push Not at hc
      refine hb ((Fintype.bijective_iff_surjective_and_card r).2 ⟨hc, ?_⟩)
      exact le_antisymm (by simpa using hp) (Fintype.card_le_of_surjective r hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ l)]
    · rw [if_neg fun h ↦ hb h.1, Nat.cast_zero]
    · rw [List.prod_eq_one, h1]
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact Pi.mulSingle_eq_of_ne (hl j).symm _

section Symbol

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  (D : CartanDatum I) {d : I → kˣ} (w : List I)

/-- The element of the Lie algebra named by a letter. -/
def letterValue : PBWLetter w → Classical D.a k :=
  Sum.elim (fun r ↦ wordApply (Classical.symmetry D k) (w.take r) (Classical.F D.a k (w.get r)))
    (Sum.elim (Classical.H D.a k)
      fun r ↦ wordApply (Classical.symmetry D k) (w.take r) (Classical.E D.a k (w.get r)))

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The letters name elements of the Lie algebra. -/
theorem letterValue_mem (b : PBWLetter w) :
    letterValue (k := k) D w b ∈ Classical.lieAlgebra D.a k := by
  have hσ : ∀ i, ∀ x ∈ Set.range (Classical.E D.a k) ∪ Set.range (Classical.F D.a k) ∪
      Set.range (Classical.H D.a k), Classical.symmetry D k i x ∈ Classical.lieAlgebra D.a k :=
    fun i x hx ↦ (Classical.symmetry_mem_lieSpan D k i x hx).1
  rcases b with r | i | r
  · exact wordApply_mem_lieSpan hσ
      (LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨_, rfl⟩))) _
  · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  · exact wordApply_mem_lieSpan hσ
      (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨_, rfl⟩))) _

variable {D w}

/-- At `ℏ = 0` a monomial is a non-zero multiple of the product of its letters. -/
theorem exists_classicalHom_eq_smul_letters (J : PBWIndex w) :
    ∃ c : k, c ≠ 0 ∧ classicalHom D.a d (pbwMonomial D d w J.1 J.2.1 J.2.2) =
      c • ((pbwLetters J).map (letterValue D w)).prod := by
  obtain ⟨c, hc, e⟩ := exists_classicalHom_pbwMonomial_eq_smul D d w J
  refine ⟨c, hc, e.trans (congrArg (c • ·) ?_)⟩
  simp [pbwLetters, letterOrder, letterValue, List.flatMap_def,
    List.prod_flatten, List.map_map, Function.comp_def, List.ofFn_eq_map, List.map_reverse,
    mul_assoc]

/-- The coordinates in the PBW monomials induce dual functionals in the classical limit. -/
theorem exists_classicalCoordinate (h : IsStandardData D d w) (J : PBWIndex w) :
    ∃ φ : Classical D.a k →ₗ[k] k, ∀ J' : PBWIndex w,
      φ (classicalHom D.a d (pbwMonomial D d w J'.1 J'.2.1 J'.2.2)) = if J' = J then 1 else 0 := by
  classical
  obtain ⟨χ, hχ⟩ := h.isTopologicalBasis.exists_coordinate J
  have hsurj : Function.Surjective (classicalHom (k := k) D.a d).toLinearMap := fun z ↦ by
    obtain ⟨x, rfl⟩ := Classical.mk_surjective D.a k z
    exact ⟨mk D.a d (C x), by simp⟩
  obtain ⟨s, hs⟩ := (classicalHom (k := k) D.a d).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let cc : FormalQuantumGroup D.a d →ₗ[k] k :=
    (PowerSeries.coeff (R := k) 0) ∘ₗ (χ.restrictScalars k)
  refine ⟨cc ∘ₗ s, fun J' ↦ ?_⟩
  set u := pbwMonomial D d w J'.1 J'.2.1 J'.2.2
  have hu : classicalHom D.a d (u - s (classicalHom D.a d u)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (LinearMap.congr_fun hs (classicalHom D.a d u)).symm
  obtain ⟨y, hy⟩ := exists_eq_X_smul_of_classicalHom_eq_zero d hu
  have := congrArg (fun z ↦ constantCoeff (χ z)) hy
  simp only [map_sub, map_smul, hχ, apply_ite constantCoeff, map_one, map_zero, smul_eq_mul,
    map_mul, constantCoeff_X, zero_mul, sub_eq_zero, u] at this
  simpa [cc] using this.symm

/-- A functional on as many legs as an index has letters, which among the monomials of at most
that degree, comultiplied in any set of legs, sees only that index in all the legs. -/
theorem exists_symbolFunctional (h : IsStandardData D d w) (J₀ : PBWIndex w) :
    ∃ Φ : (⨂[k] _ : Fin J₀.degree, Classical D.a k) →ₗ[k] k,
      (∀ S J, J.degree ≤ J₀.degree → ¬(S = Finset.univ ∧ J = J₀) →
        Φ (Classical.comulOn D k S
          (classicalHom D.a d (pbwMonomial D d w J.1 J.2.1 J.2.2))) = 0) ∧
      Φ (Classical.comulOn D k Finset.univ
          (classicalHom D.a d (pbwMonomial D d w J₀.1 J₀.2.1 J₀.2.2))) ≠ 0 := by
  classical
  let single : PBWLetter w → PBWIndex w := fun b ↦ (pbwExponents w).symm (Pi.single b 1)
  have hsingle : ∀ b, pbwLetters (single b) = [b] := fun b ↦ by
    refine List.perm_singleton.1 (List.perm_iff_count.2 fun b' ↦ ?_)
    rw [count_pbwLetters]
    rcases eq_or_ne b' b with rfl | hne <;> simp [single, *, Ne.symm]
  choose φ hχ using exists_classicalCoordinate h
  choose c hc he using exists_classicalHom_eq_smul_letters (D := D) (d := d) (w := w)
  have hφ : ∀ b J, φ (single b) ((pbwLetters J).map (letterValue D w)).prod =
      if J = single b then (c J)⁻¹ else 0 := fun b J ↦ by
    have := hχ (single b) J
    rw [he, map_smul, smul_eq_mul] at this
    rw [← inv_mul_cancel_left₀ (hc J) (φ _ _), this]
    simp
  let ψ : PBWLetter w → Classical D.a k →ₗ[k] k := fun b ↦ c (single b) • φ (single b)
  have hψ1 : ∀ b, ψ b 1 = 0 := fun b ↦ by
    have h0 : pbwLetters ((pbwExponents w).symm 0) = [] := by simp [pbwLetters]
    have hne : (pbwExponents w).symm 0 ≠ single b := fun e ↦ by
      simpa [single] using congrArg (fun J ↦ pbwExponents w J b) e
    have := hφ b ((pbwExponents w).symm 0)
    rw [h0, if_neg hne] at this
    simpa [ψ] using Or.inr this
  have hψ : ∀ b b', ψ b (letterValue D w b') = if b' = b then 1 else 0 := fun b b' ↦ by
    have := hφ b (single b')
    rw [hsingle, List.map_singleton, List.prod_singleton] at this
    have hinj : Function.Injective single :=
      (pbwExponents w).symm.injective.comp fun a b e ↦ by
        by_contra hne; simpa [Pi.single_apply, hne] using congrFun e a
    rw [LinearMap.smul_apply, this, smul_eq_mul]
    rcases eq_or_ne b' b with rfl | hne
    · simp [hc]
    · simp [hne, hinj.ne hne]
  let b₀ : Fin J₀.degree → PBWLetter w := fun l ↦
    (pbwLetters J₀)[(l : ℕ)]'(by rw [length_pbwLetters]; exact l.2)
  refine ⟨legFunctional fun l ↦ ψ (b₀ l), ?_⟩
  have hval : ∀ S J, J.degree ≤ J₀.degree →
      legFunctional (fun l ↦ ψ (b₀ l)) (Classical.comulOn D k S
        (classicalHom D.a d (pbwMonomial D d w J.1 J.2.1 J.2.2))) = c J *
      (Finset.card {r ∈ Fintype.piFinset fun _ : Fin (pbwLetters J).length ↦ S |
        Function.Bijective r ∧ b₀ ∘ r = fun j : Fin (pbwLetters J).length ↦
          (pbwLetters J)[(j : ℕ)]} : k) := by
    intro S J hJ
    rw [he, map_smul, map_smul, smul_eq_mul, map_list_prod, List.map_map,
      ← List.ofFn_getElem_eq_map,
      ← legFunctional_prod_sum (letterValue D w) hψ1 hψ (by rwa [length_pbwLetters]) S b₀]
    congr 4
    funext j
    exact Classical.comulOn_of_mem_lieAlgebra S (letterValue_mem D w _)
  have hperm : ∀ J (r : Fin (pbwLetters J).length → Fin J₀.degree), Function.Bijective r →
      (b₀ ∘ r = fun j : Fin (pbwLetters J).length ↦ (pbwLetters J)[(j : ℕ)]) →
        J = J₀ := fun J r hr e ↦ by
    refine eq_of_perm_pbwLetters (Multiset.coe_eq_coe.1 ?_)
    have h0 : (pbwLetters J₀ : Multiset _) = Finset.univ.val.map b₀ := by
      rw [Fin.univ_val_map]
      congr 1
      exact List.ext_getElem (by simp [length_pbwLetters]) fun i _ _ ↦ by simp [b₀]
    rw [h0, ← List.ofFn_getElem (xs := pbwLetters J), ← Fin.univ_val_map, ← e,
      ← Multiset.map_map]
    exact congrArg _ (Multiset.map_univ_val_equiv (Equiv.ofBijective r hr))
  refine ⟨fun S J hJ hne ↦ ?_, ?_⟩
  · rw [hval S J hJ]
    convert mul_zero (c J)
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r hr ⟨hb, e⟩
    refine hne ⟨Finset.eq_univ_iff_forall.2 fun l ↦ ?_, hperm J r hb e⟩
    obtain ⟨j, rfl⟩ := hb.2 l
    exact Fintype.mem_piFinset.1 hr j
  · rw [hval _ _ le_rfl]
    refine mul_ne_zero (hc J₀) (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
      ⟨Fin.cast (length_pbwLetters J₀), ?_⟩))
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and]
    exact ⟨(finCongr (length_pbwLetters J₀)).bijective, funext fun j ↦ by simp [b₀]⟩

end Symbol

end Canon.FormalQuantumGroup

end
