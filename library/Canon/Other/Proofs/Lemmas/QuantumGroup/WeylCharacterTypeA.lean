import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Weyl characters in type A

The weight lattice of type `A m` is the quotient of `ℤ^(m+1)` by the constant tuples; its Weyl
group permutes the entries. The alternating sums are then alternants, so each of them is a
multiple of the Weyl denominator, and the characters form a basis of the Weyl invariants.
-/

noncomputable section

namespace Canon.CartanDatum.TypeA

open Equiv AddMonoidAlgebra Polynomial

variable {m : ℕ}

/-- The projection of `ℤ^(m+1)` to the weight lattice of type `A m`. -/
def proj : (Fin (m + 1) → ℤ) →ₗ[ℤ] (Fin m → ℤ) where
  toFun x j := x j.castSucc - x j.succ
  map_add' x y := by funext j; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext j; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

lemma proj_apply (x : Fin (m + 1) → ℤ) (j : Fin m) : proj x j = x j.castSucc - x j.succ := rfl

/-- The tuple with last entry zero over a weight. -/
def sect : (Fin m → ℤ) →ₗ[ℤ] (Fin (m + 1) → ℤ) where
  toFun μ i := ∑ j : Fin m, if (i : ℕ) ≤ j then μ j else 0
  map_add' μ ν := by
    funext i; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  map_smul' c μ := by
    funext i; simp [Finset.mul_sum]

lemma proj_sect (μ : Fin m → ℤ) : proj (sect μ) = μ := by
  funext j
  show (∑ l : Fin m, if (j.castSucc : ℕ) ≤ l then μ l else 0) -
    (∑ l : Fin m, if (j.succ : ℕ) ≤ l then μ l else 0) = μ j
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have : (l : ℕ) ≠ j := fun e => hl (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp

lemma proj_eq_iff {x y : Fin (m + 1) → ℤ} :
    proj x = proj y ↔ ∀ i, x i - y i = x (Fin.last m) - y (Fin.last m) := by
  refine ⟨fun h i => ?_, fun h => funext fun j => ?_⟩
  · induction i using Fin.reverseInduction with
    | last => rfl
    | cast j ih =>
      have := congrFun h j
      rw [proj_apply, proj_apply] at this
      omega
  · have h1 := h j.castSucc
    have h2 := h j.succ
    rw [proj_apply, proj_apply]
    omega

lemma proj_comp_perm {x y : Fin (m + 1) → ℤ} (h : proj x = proj y) (σ : Perm (Fin (m + 1))) :
    proj (x ∘ σ) = proj (y ∘ σ) := by
  rw [proj_eq_iff] at h ⊢
  intro i
  simp only [Function.comp_apply]
  rw [h (σ i), h (σ (Fin.last m))]

/-- The linear map by which a permutation acts on weights. -/
def actLin (σ : Perm (Fin (m + 1))) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  proj ∘ₗ LinearMap.funLeft ℤ ℤ σ.symm ∘ₗ sect

lemma actLin_proj (σ : Perm (Fin (m + 1))) (x : Fin (m + 1) → ℤ) :
    actLin σ (proj x) = proj (x ∘ σ.symm) :=
  proj_comp_perm (proj_sect (proj x)) σ.symm

lemma actLin_mul (σ τ : Perm (Fin (m + 1))) (μ : Fin m → ℤ) :
    actLin σ (actLin τ μ) = actLin (σ * τ) μ := by
  rw [← proj_sect μ, actLin_proj, actLin_proj, actLin_proj]
  rfl

lemma actLin_one (μ : Fin m → ℤ) : actLin 1 μ = μ := by
  conv_lhs => rw [← proj_sect μ, actLin_proj]
  exact proj_sect μ

/-- The action of the symmetric group on the weight lattice. -/
def act : Perm (Fin (m + 1)) →* ((Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)) where
  toFun σ := LinearEquiv.ofLinearMap (actLin σ) (actLin σ⁻¹)
    (LinearMap.ext fun μ => by simp [actLin_mul, actLin_one])
    (LinearMap.ext fun μ => by simp [actLin_mul, actLin_one])
  map_one' := LinearEquiv.ext actLin_one
  map_mul' σ τ := LinearEquiv.ext fun μ => (actLin_mul σ τ μ).symm

lemma act_proj (σ : Perm (Fin (m + 1))) (x : Fin (m + 1) → ℤ) :
    act σ (proj x) = proj (x ∘ σ.symm) :=
  actLin_proj σ x

lemma act_swap (k : Fin m) :
    act (swap k.castSucc k.succ) = (typeA m).weightLattice.reflection k := by
  refine LinearEquiv.ext fun μ => ?_
  obtain ⟨x, rfl⟩ : ∃ x, proj x = μ := ⟨_, proj_sect μ⟩
  rw [act_proj, symm_swap, RootDatum.reflection_apply]
  funext j
  show _ = proj x j - proj x k * CartanMatrix.A m j k
  simp only [proj_apply, Function.comp_apply, swap_apply_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ, CartanMatrix.A, Matrix.of_apply]
  split_ifs <;> first
    | omega
    | (have e : j = k := Fin.ext (by omega); subst e; ring)
    | (have e : j.castSucc = k.succ := Fin.ext (by simp; omega); rw [e]; ring)
    | (have e : j.succ = k.castSucc := Fin.ext (by simp; omega); rw [e]; ring)

lemma act_injective : Function.Injective (act (m := m)) := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ => ?_
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    exact hne (Equiv.ext (not_exists_not.1 h))
  have h := LinearEquiv.congr_fun hσ (proj (Pi.single i 1))
  rw [act_proj] at h
  have h1 := proj_eq_iff.1 h i
  have h2 := proj_eq_iff.1 h (σ i)
  have hi' : σ.symm i ≠ i := fun e => hi ((congrArg σ e).symm.trans (apply_symm_apply σ i))
  simp only [Function.comp_apply, symm_apply_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi,
    Pi.single_eq_of_ne hi'] at h1 h2
  omega

lemma range_act : (act (m := m)).range = (typeA m).weightLattice.weylGroup := by
  apply le_antisymm
  · rw [MonoidHom.range_eq_map]
    rintro _ ⟨σ, -, rfl⟩
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; rw [act_swap]; exact Subgroup.subset_closure ⟨k, rfl⟩
    | one => rw [map_one]; exact one_mem _
    | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  · rw [RootDatum.weylGroup, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, act_swap k⟩

lemma det_reflection (k : Fin m) :
    (LinearEquiv.det ((typeA m).weightLattice.reflection k) : ℤ) = -1 := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  have e : LinearMap.toMatrix' ((typeA m).weightLattice.reflection k).toLinearMap =
      1 + Matrix.replicateCol Unit (fun j => -(typeA m).a j k) *
        Matrix.replicateRow Unit (Pi.single k (1 : ℤ)) := by
    ext j l
    rw [LinearMap.toMatrix'_apply]
    show (Pi.single l 1 : Fin m → ℤ) j - (Pi.single l 1 : Fin m → ℤ) k * (typeA m).a j k = _
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply,
      Pi.single_apply]
    by_cases hj : j = l
    · subst hj
      by_cases hk : k = j
      · subst hk; simp; ring
      · simp [hk, Ne.symm hk]
    · by_cases hk : k = l
      · subst hk; simp [hj]
      · simp [hj, hk, Ne.symm hk]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [(typeA m).a_self]

lemma det_act (σ : Perm (Fin (m + 1))) :
    (LinearEquiv.det (act σ) : ℤˣ) = Perm.sign σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    rw [act_swap, Perm.sign_swap Fin.castSucc_lt_succ.ne]
    exact Units.ext (by rw [det_reflection]; rfl)
  | one => simp
  | mul _ _ _ _ h1 h2 => simp [h1, h2]

lemma alternatingSum_eq (μ : Fin m → ℤ) :
    (typeA m).alternatingSum μ =
      ∑ σ : Perm (Fin (m + 1)), single (act σ μ) (Perm.sign σ : ℤ) := by
  let e : Perm (Fin (m + 1)) → (typeA m).weightLattice.weylGroup :=
    fun σ => ⟨act σ, by rw [← range_act]; exact ⟨σ, rfl⟩⟩
  have he : Function.Bijective e :=
    ⟨fun σ τ h => act_injective (congrArg Subtype.val h), fun w => by
      obtain ⟨σ, hσ⟩ : w.1 ∈ (act (m := m)).range := by rw [range_act]; exact w.2
      exact ⟨σ, Subtype.ext hσ⟩⟩
  rw [alternatingSum, ← finsum_comp e he, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun σ _ => by simp [e, det_act]

/-! ### Finite type -/

/-- The simple root with index `j` as a tuple. -/
def root (j : Fin m) : Fin (m + 1) → ℤ := Pi.single j.castSucc 1 - Pi.single j.succ 1

lemma sum_root_mul (i j : Fin m) :
    ∑ k, root i k * root j k = (typeA m).dot i j := by
  simp only [root, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [CartanDatum.dot, typeA, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma isFiniteType : (typeA m).IsFiniteType := by
  refine ⟨inferInstance, fun x hx => ?_⟩
  let e : (Fin m →₀ ℤ) →ₗ[ℤ] (Fin (m + 1) → ℤ) := Finsupp.linearCombination ℤ root
  have key : ∀ y z, (typeA m).form y z = ∑ k, e y k * e z k := by
    intro y z
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂, add_mul, Finset.sum_add_distrib]
    | single i a =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, mul_add, Finset.sum_add_distrib]
      | single j b =>
        simp only [form_single, e, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul,
          ← sum_root_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  obtain ⟨k, hk⟩ : ∃ k, e x k ≠ 0 := by
    by_contra h
    push Not at h
    refine hx (Finsupp.ext fun j => ?_)
    have hval : ∀ k : Fin (m + 1), e x k =
        (∑ l, if l.castSucc = k then x l else 0) - ∑ l, if l.succ = k then x l else 0 := by
      intro k
      simp [e, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply, root,
        Pi.single_apply, mul_sub, eq_comm]
    obtain ⟨v, hv⟩ := j
    induction v with
    | zero =>
      have := (hval (Fin.castSucc ⟨0, hv⟩)).symm.trans (h _)
      rwa [Finset.sum_eq_single ⟨0, hv⟩, if_pos rfl, Finset.sum_eq_zero, sub_zero] at this
      all_goals simp +contextual [Fin.ext_iff]
    | succ v ih =>
      have := (hval (Fin.castSucc ⟨v + 1, hv⟩)).symm.trans (h _)
      rw [Finset.sum_eq_single ⟨v + 1, hv⟩, if_pos rfl, Finset.sum_eq_single ⟨v, by omega⟩,
        if_pos (Fin.ext (by simp)), ih (by omega), Finsupp.zero_apply, sub_zero] at this
      · exact this
      all_goals simp +contextual [Fin.ext_iff]
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, mul_self_pos.2 hk⟩

/-! ### Alternants -/

/-- The weight lattice vector of the `i`-th coordinate. -/
def eps (i : Fin (m + 1)) : Fin m → ℤ := proj (Pi.single i 1)

/-- The exponential of the `i`-th coordinate. -/
def expEps (i : Fin (m + 1)) : AddMonoidAlgebra ℤ (Fin m → ℤ) := single (eps i) 1

lemma prod_expEps_pow (σ : Perm (Fin (m + 1))) (a : Fin (m + 1) → ℕ) :
    ∏ i, expEps (σ i) ^ a i = single (act σ (proj fun i => (a i : ℤ))) 1 := by
  classical
  have h : act σ (proj fun i => (a i : ℤ)) = ∑ i, a i • eps (σ i) := by
    rw [act_proj]
    have e : (fun i => (a i : ℤ)) ∘ σ.symm = ∑ i, a i • Pi.single (σ i) (1 : ℤ) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm k)]
      · simp
      · intro i _ hi
        have : k ≠ σ i := fun e => hi (by rw [e, symm_apply_apply])
        simp [this]
      · simp
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul _ _ _
  rw [h]
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => rfl
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, expEps, single_pow, single_mul_single,
      one_pow, one_mul]

lemma det_pow_eq (a : Fin (m + 1) → ℕ) :
    (Matrix.of fun i j => expEps i ^ a j).det =
        (typeA m).alternatingSum (proj fun i => (a i : ℤ)) := by
  rw [Matrix.det_apply, alternatingSum_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [prod_expEps_pow, Units.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma proj_rev : proj (fun i : Fin (m + 1) => ((m - i : ℕ) : ℤ)) = (typeA m).weylVector := by
  funext j
  have := j.isLt
  show ((m - (j.castSucc : ℕ) : ℕ) : ℤ) - ((m - (j.succ : ℕ) : ℕ) : ℤ) = 1
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- Every alternant is a multiple of the Weyl denominator. -/
lemma exists_mul_eq_alternatingSum (a : Fin (m + 1) → ℕ) :
    ∃ χ, χ * (typeA m).alternatingSum (typeA m).weylVector =
      (typeA m).alternatingSum (proj fun i => (a i : ℤ)) := by
  let P : (AddMonoidAlgebra ℤ (Fin m → ℤ))[X] := ∏ i, (X - C (expEps i))
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : P.natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  let K : Matrix (Fin (m + 1)) (Fin (m + 1)) (AddMonoidAlgebra ℤ (Fin m → ℤ)) :=
    Matrix.of fun k j => ((X ^ a j) %ₘ P).coeff (m - k)
  refine ⟨K.det, ?_⟩
  rw [mul_comm, ← proj_rev, ← det_pow_eq, ← det_pow_eq, ← Matrix.det_mul]
  congr 1
  funext i j
  have hroot : P.eval (expEps i) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hlt : ((X ^ a j) %ₘ P).natDegree < m + 1 := by
    have h1 : P ≠ 1 := fun e => by simp [e] at hdeg
    simpa [hdeg] using natDegree_modByMonic_lt (X ^ a j) hP h1
  have h : expEps i ^ a j = ∑ t ∈ Finset.range (m + 1),
      ((X ^ a j) %ₘ P).coeff t * expEps i ^ t := by
    rw [← eval_eq_sum_range' hlt]
    have := congrArg (Polynomial.eval (expEps i)) (modByMonic_add_div (X ^ a j) P)
    simpa [hroot] using this.symm
  rw [Matrix.mul_apply]
  show ∑ k : Fin (m + 1), expEps i ^ (m - (k : ℕ)) * ((X ^ a j) %ₘ P).coeff (m - k) = expEps i ^ a j
  rw [h, ← Fin.sum_univ_eq_sum_range (fun t => ((X ^ a j) %ₘ P).coeff t * expEps i ^ t),
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : m - (m - (k : ℕ)) = k := by have := k.isLt; omega
  simp [mul_comm, hk]

lemma exists_isWeylCharacter {l : Fin m → ℤ} (hl : (typeA m).weightLattice.IsDominant l) :
    ∃ χ, (typeA m).IsWeylCharacter l χ := by
  let a : Fin (m + 1) → ℕ := fun i => (sect (l + (typeA m).weylVector) i).toNat
  have ha : proj (fun i => (a i : ℤ)) = l + (typeA m).weylVector := by
    conv_rhs => rw [← proj_sect (l + (typeA m).weylVector)]
    congr 1
    funext i
    refine Int.toNat_of_nonneg ?_
    show 0 ≤ ∑ j : Fin m, if (i : ℕ) ≤ j then (l + (typeA m).weylVector) j else 0
    refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ l j := hl j
    split_ifs
    · show 0 ≤ l j + 1; omega
    · rfl
  obtain ⟨χ, hχ⟩ := exists_mul_eq_alternatingSum a
  exact ⟨χ, isFiniteType, hl, hχ.trans (by rw [ha])⟩

/-! ### Antisymmetric elements and invariants -/

/-- The ring automorphism of the group ring induced by a permutation. -/
def transport (σ : Perm (Fin (m + 1))) :
    AddMonoidAlgebra ℤ (Fin m → ℤ) →+* AddMonoidAlgebra ℤ (Fin m → ℤ) :=
  mapDomainRingHom ℤ (act σ).toAddMonoidHom

lemma coeff_transport (σ : Perm (Fin (m + 1))) (f : AddMonoidAlgebra ℤ (Fin m → ℤ))
    (μ : Fin m → ℤ) : (transport σ f).coeff (act σ μ) = f.coeff μ :=
  Finsupp.mapDomain_apply (act σ).injective f.coeff μ

lemma transport_alternatingSum (τ : Perm (Fin (m + 1))) (μ : Fin m → ℤ) :
    transport τ ((typeA m).alternatingSum μ) =
      (Perm.sign τ : ℤ) • (typeA m).alternatingSum μ := by
  rw [alternatingSum_eq, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  show mapDomain _ (single (act σ μ) (Perm.sign σ : ℤ)) =
    (Perm.sign τ : ℤ) • single (act (τ * σ) μ) (Perm.sign (τ * σ) : ℤ)
  rw [mapDomain_single, AddMonoidAlgebra.smul_single, map_mul, map_mul, Units.val_mul, smul_eq_mul,
    ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rfl

lemma strictAnti_sect {μ : Fin m → ℤ} (hμ : ∀ j, 0 < μ j) : StrictAnti (sect μ) :=
  Fin.strictAnti_iff_succ_lt.2 fun j => by
    have := congrFun (proj_sect μ) j
    rw [proj_apply] at this
    have := hμ j
    omega

lemma eq_one_of_act_eq {μ ν : Fin m → ℤ} (hμ : ∀ j, 0 < μ j) (hν : ∀ j, 0 < ν j)
    {σ : Perm (Fin (m + 1))} (h : act σ μ = ν) : σ = 1 := by
  have e : proj (sect μ ∘ σ.symm) = proj (sect ν) := by
    rw [← act_proj, proj_sect, h, proj_sect]
  rw [proj_eq_iff] at e
  have hanti := strictAnti_sect hμ
  have hs : StrictMono σ.symm := fun i j hij => by
    by_contra hc
    rw [not_lt] at hc
    have h1 := hanti.antitone hc
    have h2 := strictAnti_sect hν hij
    have h3 := e i
    have h4 := e j
    simp only [Function.comp_apply] at h3 h4
    omega
  refine Equiv.ext fun i => ?_
  have he : ⇑σ.symm = id := (hs.range_inj strictMono_id).1 (by simp [σ.symm.surjective.range_eq])
  exact ((σ.symm_apply_apply i).symm.trans (congrFun he (σ i))).symm

lemma coeff_alternatingSum {μ ν : Fin m → ℤ} (hμ : ∀ j, 0 < μ j) (hν : ∀ j, 0 < ν j) :
    ((typeA m).alternatingSum μ).coeff ν = if μ = ν then 1 else 0 := by
  classical
  rw [alternatingSum_eq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 1]
  · simp [Finsupp.single_apply]
  · intro σ _ hσ
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => hσ (eq_one_of_act_eq hμ hν e.symm)
  · simp

/-- An antisymmetric element is a combination of alternating sums at strictly dominant weights. -/
lemma eq_sum_alternatingSum {g : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hg : ∀ σ, transport σ g = (Perm.sign σ : ℤ) • g) :
    g = ∑ μ ∈ g.coeff.support.filter fun μ => ∀ j, 0 < μ j,
      g.coeff μ • (typeA m).alternatingSum μ := by
  classical
  set S := g.coeff.support.filter fun μ => ∀ j, 0 < μ j
  set h := ∑ μ ∈ S, g.coeff μ • (typeA m).alternatingSum μ
  have hh : ∀ σ, transport σ h = (Perm.sign σ : ℤ) • h := fun σ => by
    simp only [h, map_sum, map_zsmul, transport_alternatingSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
  have anti : ∀ {f : AddMonoidAlgebra ℤ (Fin m → ℤ)},
      (∀ σ, transport σ f = (Perm.sign σ : ℤ) • f) →
      ∀ σ ν, (Perm.sign σ : ℤ) * f.coeff (act σ ν) = f.coeff ν := fun hf σ ν => by
    rw [← coeff_transport σ _ ν, hf σ, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  refine coeff_injective (Finsupp.ext fun ν => ?_)
  let y : Fin (m + 1) → ℤ := fun i => -sect ν i
  by_cases hinj : Function.Injective y
  · have hmono := (Tuple.monotone_sort y).strictMono_of_injective
      (hinj.comp (Tuple.sort y).injective)
    set σ := (Tuple.sort y).symm
    have hpos : ∀ j, 0 < act σ ν j := fun j => by
      rw [← proj_sect ν, act_proj, proj_apply]
      have := hmono (Fin.castSucc_lt_succ (i := j))
      simp only [Function.comp_apply, y, σ, symm_symm] at this ⊢
      omega
    rw [← anti hg σ ν, ← anti hh σ ν]
    congr 1
    simp only [h, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun μ hμ => by
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_alternatingSum (Finset.mem_filter.1 hμ).2 hpos]]
    by_cases h0 : g.coeff (act σ ν) = 0
    · simp [S, h0]
    · simp [S, h0, hpos]
  · obtain ⟨i, k, hik, hne⟩ : ∃ i k, y i = y k ∧ i ≠ k := by
      simpa [Function.Injective] using hinj
    have hfix : act (swap i k) ν = ν := by
      conv_rhs => rw [← proj_sect ν]
      conv_lhs => rw [← proj_sect ν, act_proj, symm_swap]
      congr 1
      funext t
      simp only [y, neg_inj] at hik
      simp only [Function.comp_apply, swap_apply_def]
      split_ifs <;> simp_all
    have hz : ∀ {f : AddMonoidAlgebra ℤ (Fin m → ℤ)},
        (∀ σ, transport σ f = (Perm.sign σ : ℤ) • f) → f.coeff ν = 0 := fun hf => by
      have := anti hf (swap i k) ν
      rw [hfix, Perm.sign_swap hne] at this
      simp at this
      omega
    rw [hz hg, hz hh]

lemma transport_eq_of_forall_mem {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hf : ∀ w ∈ (typeA m).weightLattice.weylGroup,
      mapDomainRingHom ℤ w.toAddMonoidHom f = f) (σ : Perm (Fin (m + 1))) :
    transport σ f = f :=
  hf _ (by rw [← range_act]; exact ⟨σ, rfl⟩)

/-- An invariant element is a combination of Weyl characters. -/
lemma exists_eq_sum {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : ∀ σ, transport σ f = f)
    (χ : ∀ l, (typeA m).weightLattice.IsDominant l → AddMonoidAlgebra ℤ (Fin m → ℤ))
    (hχ : ∀ l hl, (typeA m).IsWeylCharacter l (χ l hl)) :
    f ∈ Submodule.span ℤ (Set.range fun l : {l // (typeA m).weightLattice.IsDominant l} =>
      χ l.1 l.2) := by
  classical
  set ρ := (typeA m).weylVector
  have hg : ∀ σ, transport σ (f * (typeA m).alternatingSum ρ) =
      (Perm.sign σ : ℤ) • (f * (typeA m).alternatingSum ρ) := fun σ => by
    rw [map_mul, hf, transport_alternatingSum, mul_smul_comm]
  have hex := eq_sum_alternatingSum hg
  set S := (f * (typeA m).alternatingSum ρ).coeff.support.filter fun μ => ∀ j, 0 < μ j
  have hdom : ∀ μ ∈ S, (typeA m).weightLattice.IsDominant (μ - ρ) := fun μ hμ j => by
    have := (Finset.mem_filter.1 hμ).2 j
    show 0 ≤ μ j - 1
    omega
  have hne : (typeA m).alternatingSum ρ ≠ 0 := fun e => by
    simpa [ρ, e] using (isFiniteType (m := m)).alternatingSum_coeff_weylVector
  have hsum : f = ∑ μ ∈ S.attach, (f * (typeA m).alternatingSum ρ).coeff μ.1 •
      χ (μ.1 - ρ) (hdom μ.1 μ.2) := by
    refine mul_right_cancel₀ hne ?_
    rw [Finset.sum_mul]
    conv_lhs => rw [hex, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, (hχ _ _).2.2, sub_add_cancel]
  rw [hsum]
  exact sum_mem fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨μ.1 - ρ, hdom μ.1 μ.2⟩, rfl⟩)

lemma transport_weylCharacter {l : Fin m → ℤ} {χ : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hχ : (typeA m).IsWeylCharacter l χ) (σ : Perm (Fin (m + 1))) : transport σ χ = χ := by
  have hs : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine IsWeylCharacter.unique ⟨hχ.1, hχ.2.1, ?_⟩ hχ
  have e := congrArg (transport σ) hχ.2.2
  rw [map_mul, transport_alternatingSum, transport_alternatingSum, mul_smul_comm] at e
  have e' := congrArg (fun p => (Perm.sign σ : ℤ) • p) e
  simp only [smul_smul, hs, one_smul] at e'
  exact e'

lemma linearIndependent_weylCharacter
    {χ : {l // (typeA m).weightLattice.IsDominant l} → AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hχ : ∀ l, (typeA m).IsWeylCharacter l.1 (χ l)) : LinearIndependent ℤ χ := by
  classical
  rw [linearIndependent_iff']
  intro t c hc l hl
  have h := congrArg (fun p => (p * (typeA m).alternatingSum (typeA m).weylVector).coeff
    (l.1 + (typeA m).weylVector)) hc
  simp only [zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_mul, smul_mul_assoc, (hχ _).2.2, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply] at h
  have pos : ∀ l : {l // (typeA m).weightLattice.IsDominant l}, ∀ j,
      0 < (l.1 + (typeA m).weylVector) j := fun l j => by
    have : 0 ≤ l.1 j := l.2 j
    show 0 < l.1 j + 1
    omega
  simpa [coeff_alternatingSum (pos _) (pos l), hl, Subtype.val_inj] using h

lemma alternatingSum_eq_zero {μ : Fin m → ℤ} (j : Fin m) (hj : μ j = 0) :
    (typeA m).alternatingSum μ = 0 := by
  have hs : act (swap j.castSucc j.succ) μ = μ := by
    rw [act_swap, RootDatum.reflection_apply]
    show μ - μ j • _ = μ
    rw [hj, zero_smul, sub_zero]
  have h : (typeA m).alternatingSum μ = -(typeA m).alternatingSum μ := by
    rw [alternatingSum_eq, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (swap j.castSucc j.succ)) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, map_mul, LinearEquiv.mul_apply, hs,
      Perm.sign_swap Fin.castSucc_lt_succ.ne, mul_neg, mul_one, Units.val_neg, single_neg, neg_neg]
  refine coeff_injective (Finsupp.ext fun ν => ?_)
  have := congrArg (fun p => p.coeff ν) h
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  omega

lemma sum_expEps_mul (μ : Fin m → ℤ) :
    (∑ i, expEps i) * (typeA m).alternatingSum μ =
      ∑ i, (typeA m).alternatingSum (μ + eps i) := by
  have h : ∀ (σ : Perm (Fin (m + 1))) (i : Fin (m + 1)), act σ (eps i) = eps (σ i) := by
    intro σ i
    rw [eps, act_proj]
    congr 1
    funext k
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  rw [alternatingSum_eq, Finset.mul_sum,
    Finset.sum_congr rfl fun i _ => alternatingSum_eq (μ + eps i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv σ.symm _ _ fun i => ?_
  rw [expEps, single_mul_single, one_mul, map_add, h, apply_symm_apply, add_comm]

/-- The character of the defining representation is the sum of the `n` coordinate exponentials. -/
lemma isWeylCharacter_defining :
    (typeA (m + 1)).IsWeylCharacter (Pi.single 0 1) (∑ i, expEps i) := by
  refine ⟨isFiniteType, fun i => ?_, ?_⟩
  · show (0 : ℤ) ≤ (Pi.single 0 1 : Fin (m + 1) → ℤ) i
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · rw [sum_expEps_mul, Finset.sum_eq_single 0]
    · congr 1
      funext j
      simp only [eps, proj_apply, Pi.single_apply, Fin.ext_iff, weylVector, Pi.add_apply,
        Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
      simp only [Nat.succ_ne_zero, if_false, sub_zero]
      exact add_comm _ _
    · intro i _ hi
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      refine alternatingSum_eq_zero k ?_
      simp [eps, proj_apply, weylVector, Fin.ext_iff]
    · simp

end Canon.CartanDatum.TypeA

end
