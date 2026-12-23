import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PermutationTrace
import Canon.Other.Proofs.QuantumInvariant.YangBaxter
import Mathlib.Data.Finset.Sym
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Traces of signed permutations of tensor factors

When some summands of a module are odd, a permutation of the factors of a tensor power gets the
sign of its action on the odd factors, as for super vector spaces. Cut down on every factor to one
summand, it has as trace the product over its cycles of the dimensions, negated for every odd
summand on a cycle of even length.
-/

noncomputable section

open TensorProduct Module

namespace Canon

variable {n : ℕ}

/-- The sign `-1` on the pairs whose order a permutation reverses. -/
private def crossingSign (π : Equiv.Perm (Fin n)) : Sym2 (Fin n) → ℤˣ :=
  Sym2.lift ⟨fun p q => if (p < q ↔ π p < π q) then 1 else -1, fun p q => by
    rcases eq_or_ne p q with rfl | h
    · rfl
    refine if_congr ?_ rfl rfl
    have h' := π.injective.ne h
    rw [← Fin.val_ne_iff] at h h'
    simp only [Fin.lt_def]
    omega⟩

/-- The sign of a permutation on a set of odd places: `-1` to the number of pairs in the set whose
order it reverses. -/
def koszulSign (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : ℤˣ :=
  ∏ s ∈ A.sym2, crossingSign π s

lemma koszulSign_one (A : Finset (Fin n)) : koszulSign A 1 = 1 :=
  Finset.prod_eq_one fun s _ => s.ind fun p q => by simp [crossingSign]

lemma koszulSign_mul (A : Finset (Fin n)) (π' π : Equiv.Perm (Fin n)) :
    koszulSign A (π' * π) = koszulSign (A.map π.toEmbedding) π' * koszulSign A π := by
  simp only [koszulSign]
  rw [Finset.sym2_map, Finset.prod_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => s.ind fun p q => ?_
  simp only [crossingSign, Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.lift_mk,
    Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
  by_cases h₀ : p < q <;> by_cases h₁ : π p < π q <;> by_cases h₂ : π' (π p) < π' (π q) <;>
    simp [h₀, h₁, h₂]

lemma koszulSign_congr {A : Finset (Fin n)} {π π' : Equiv.Perm (Fin n)}
    (h : ∀ p ∈ A, π p = π' p) : koszulSign A π = koszulSign A π' :=
  Finset.prod_congr rfl fun s hs => by
    induction s using Sym2.ind with
    | _ p q =>
      simp [crossingSign, h p (Finset.mk_mem_sym2_iff.1 hs).1, h q (Finset.mk_mem_sym2_iff.1 hs).2]

/-- Exchanging two places with no odd place between them changes the sign when both are odd. -/
lemma koszulSign_swap {A : Finset (Fin n)} {l r : Fin n} (hlr : l < r)
    (hmid : ∀ p ∈ A, ¬(l < p ∧ p < r)) :
    koszulSign A (Equiv.swap l r) = if l ∈ A ∧ r ∈ A then -1 else 1 := by
  rw [if_congr (Finset.mk_mem_sym2_iff (s := A) (a := l) (b := r)).symm rfl rfl,
    ← Finset.prod_ite_eq' A.sym2 s(l, r) fun _ => (-1 : ℤˣ)]
  refine Finset.prod_congr rfl fun s hs => ?_
  induction s using Sym2.ind with
  | _ p q =>
    have hp := hmid p (Finset.mk_mem_sym2_iff.1 hs).1
    have hq := hmid q (Finset.mk_mem_sym2_iff.1 hs).2
    simp only [Fin.lt_def] at hlr hp hq
    simp only [crossingSign, Sym2.lift_mk, Equiv.swap_apply_def, Sym2.eq_iff, Fin.ext_iff,
      Fin.lt_def]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- On the permutations that keep the odd places, the sign is the sign of the action on them. -/
lemma koszulSign_eq_sign {A : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hA : ∀ p, π p ∈ A ↔ p ∈ A) :
    koszulSign A π = Equiv.Perm.sign (π.subtypePerm hA : Equiv.Perm {p // p ∈ A}) := by
  have hmap : ∀ σ : Equiv.Perm {p // p ∈ A},
      A.map (Equiv.Perm.ofSubtype σ).toEmbedding = A := fun σ => by
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) (Finset.card_map _).ge
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    rw [Equiv.coe_toEmbedding, Equiv.Perm.ofSubtype_apply_of_mem σ hq]
    exact Subtype.prop _
  let φ : Equiv.Perm {p // p ∈ A} →* ℤˣ :=
    MonoidHom.mk' (fun σ => koszulSign A (Equiv.Perm.ofSubtype σ)) fun σ σ' => by
      rw [map_mul, koszulSign_mul, hmap]
  have hφ : φ (π.subtypePerm hA) = koszulSign A π := koszulSign_congr fun p hp => by
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hp]
    rfl
  rw [← hφ]
  rcases le_or_gt A.card 1 with h | h
  · have : Subsingleton {p // p ∈ A} :=
      ⟨fun p q => Subtype.ext (Finset.card_le_one.1 h _ p.2 _ q.2)⟩
    rw [Subsingleton.elim (π.subtypePerm hA) 1, map_one, map_one]
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  set p := A.min' hne
  have hne' : (A.erase p).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (A.min'_mem hne)]; omega)
  set q := (A.erase p).min' hne'
  have hq := Finset.mem_erase.1 ((A.erase p).min'_mem hne')
  have hpq : p < q := lt_of_le_of_ne (A.min'_le q hq.2) (Ne.symm hq.1)
  have hswap : φ (Equiv.swap ⟨p, A.min'_mem hne⟩ ⟨q, hq.2⟩) = -1 := by
    show koszulSign A _ = -1
    rw [koszulSign_congr (π' := Equiv.swap p q) fun r hr => ?_, koszulSign_swap hpq fun r hr h =>
      absurd ((A.erase p).min'_le r (Finset.mem_erase.2 ⟨h.1.ne', hr⟩)) (not_le.2 h.2),
      if_pos ⟨A.min'_mem hne, hq.2⟩]
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hr]
    simp only [Equiv.swap_apply_def, Subtype.ext_iff]
    split_ifs <;> rfl
  rw [Equiv.Perm.eq_sign_of_surjective_hom (s := φ) fun u => ?_]
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one φ⟩
  · exact ⟨_, hswap⟩

variable {J : Type*}

/-- The sign of a permutation on the union of some of its cycles is the product of their signs. -/
lemma sign_subtypePerm_cycles {c : Fin n → J} {π : Equiv.Perm (Fin n)}
    (hc : ∀ p, c (π p) = c p) (hcycle : ∀ p q, c p = c q → π.SameCycle p q) [DecidableEq J]
    (S : Finset J) :
    Equiv.Perm.sign (π.subtypePerm (fun p => by rw [hc]) : Equiv.Perm {p // c p ∈ S}) =
      ∏ j ∈ S, (-1) ^ ((Finset.univ.filter fun p => c p = j).card - 1) := by
  rw [← Equiv.Perm.sign_ofSubtype]
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact (congrArg _ (Equiv.ext fun p => Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp))).trans
      Equiv.Perm.sign_one
  | insert j S hj ih =>
    let σ : Equiv.Perm {p // c p = j} := π.subtypePerm fun p => by rw [hc]
    have hsplit : Equiv.Perm.ofSubtype (π.subtypePerm (fun p => by rw [hc]) :
        Equiv.Perm {p // c p ∈ insert j S}) = Equiv.Perm.ofSubtype σ *
          Equiv.Perm.ofSubtype (π.subtypePerm (fun p => by rw [hc]) :
            Equiv.Perm {p // c p ∈ S}) := Equiv.ext fun p => by
      rw [Equiv.Perm.mul_apply]
      by_cases h : c p ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun x => c x ∈ insert j S) _
            (Finset.mem_insert_of_mem h),
          Equiv.Perm.ofSubtype_apply_of_mem (p := fun x => c x ∈ S) _ h,
          Equiv.Perm.ofSubtype_apply_of_not_mem]
        · rfl
        · exact fun e => hj (((hc p).symm.trans e) ▸ h)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun p => c p ∈ S) _ h]
      by_cases h' : c p = j
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun x => c x ∈ insert j S) _ (by simp [h']),
          Equiv.Perm.ofSubtype_apply_of_mem (p := fun x => c x = j) _ h']
        rfl
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x => c x ∈ insert j S) _
            (by simp [h, h']),
          Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x => c x = j) _ h']
    rw [hsplit, map_mul, ih, Finset.prod_insert hj, Equiv.Perm.sign_ofSubtype]
    refine congrArg (· * _) ?_
    rw [← Fintype.card_subtype]
    rcases subsingleton_or_nontrivial {p // c p = j} with h | h
    · rw [Subsingleton.elim σ 1, map_one,
        Nat.sub_eq_zero_of_le (Fintype.card_le_one_iff_subsingleton.2 h), pow_zero]
    have hfix : ∀ x : {p // c p = j}, σ x ≠ x := fun x e => by
      obtain ⟨y, hy⟩ := exists_ne x
      have := (hcycle x y (x.2.trans y.2.symm)).eq_of_left (congrArg Subtype.val e)
      exact hy (Subtype.ext this.symm)
    have hσ : σ.IsCycle := by
      obtain ⟨x⟩ : Nonempty {p // c p = j} := inferInstance
      exact ⟨x, hfix x, fun y _ => (hcycle x y (x.2.trans y.2.symm)).subtypePerm⟩
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun x =>
      Equiv.Perm.mem_support.2 (hfix x)
    rw [hσ.sign, hsupp, Finset.card_univ]
    conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := {p // c p = j}))]
    simp [pow_succ]

variable {k : Type*} [Field k] [Fintype J] [DecidableEq J] {U : J → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)] [∀ j, FiniteDimensional k (U j)]
  (odd : J → Prop) [DecidablePred odd]

variable (k U) in
/-- The adapted basis of a tensor power of a sum. -/
private def powerBasis (n : ℕ) :
    Basis (Fin n → Σ j, Fin (finrank k (U j))) k (⨂[k] _ : Fin n, ∀ j, U j) :=
  Basis.piTensorProduct fun _ => Pi.basis fun j => Module.finBasis k (U j)

variable (k U) in
/-- The permutations of the factors of a tensor power of a sum with some summands odd, each with
its sign on the odd factors. -/
def signedPermutation (n : ℕ) :
    Equiv.Perm (Fin n) →* (Module.End k (⨂[k] _ : Fin n, ∀ j, U j))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun π => (powerBasis k U n).constr k fun g =>
        ((koszulSign (Finset.univ.filter fun p => odd (g p).1) π : ℤ) : k) •
          powerBasis k U n (fun p => g (π.symm p))
      map_one' := (powerBasis k U n).ext fun g => by simp [koszulSign_one, ← Equiv.Perm.inv_def]
      map_mul' := fun π π' => (powerBasis k U n).ext fun g => by
        rw [Module.End.mul_apply, Basis.constr_basis, Basis.constr_basis, map_smul,
          Basis.constr_basis, smul_smul]
        have hA : (Finset.univ.filter fun p => odd (g p).1).map π'.toEmbedding =
            Finset.univ.filter fun p => odd (g (π'.symm p)).1 := by
          ext p
          simp [Finset.mem_map_equiv]
        rw [koszulSign_mul, hA, Units.val_mul, Int.cast_mul, mul_comm]
        rfl }

private lemma signedPermutation_basis (π : Equiv.Perm (Fin n))
    (g : Fin n → Σ j, Fin (finrank k (U j))) :
    (signedPermutation k U odd n π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j))
        (powerBasis k U n g) =
      ((koszulSign (Finset.univ.filter fun p => odd (g p).1) π : ℤ) : k) •
        powerBasis k U n (fun p => g (π.symm p)) :=
  Basis.constr_basis _ _ _ _

/-- A signed transposition of neighbours is the flip after the sign on the pairs of odd summands. -/
lemma signedPermutation_swap {l r : Fin n} (h : l ≠ r) (hlr : (r : ℕ) = l + 1) :
    (signedPermutation k U odd n (Equiv.swap l r) : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) =
      pairMap ((TensorProduct.comm k (∀ j, U j) (∀ j, U j)).toLinearMap ∘ₗ
        LusztigSpecialisation.piRMatrix
          fun i j => (if odd i ∧ odd j then (-1 : k) else 1) • LinearMap.id) h := by
  refine (powerBasis k U n).ext fun g => ?_
  have hR : ∀ a b : Σ j, Fin (finrank k (U j)),
      LusztigSpecialisation.piRMatrix (V := U)
          (fun i j => (if odd i ∧ odd j then (-1 : k) else 1) • LinearMap.id)
          ((Pi.basis fun j => Module.finBasis k (U j)) a ⊗ₜ[k]
            (Pi.basis fun j => Module.finBasis k (U j)) b) =
        (if odd a.1 ∧ odd b.1 then (-1 : k) else 1) •
          ((Pi.basis fun j => Module.finBasis k (U j)) a ⊗ₜ[k]
            (Pi.basis fun j => Module.finBasis k (U j)) b) := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    simp only [Pi.basis_apply, LusztigSpecialisation.piRMatrix, LinearMap.sum_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.proj_apply]
    rw [Fintype.sum_eq_single i fun a ha => Finset.sum_eq_zero fun b _ => by simp [ha],
      Fintype.sum_eq_single j fun b hb => by simp [hb]]
    simp only [Pi.single_eq_same, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      TensorProduct.map_tmul, LinearMap.coe_single]
  rw [signedPermutation_basis, koszulSign_swap (show l < r by rw [Fin.lt_def]; omega)
    fun p _ hp => by simp only [Fin.lt_def] at hp; omega]
  simp only [powerBasis, Basis.piTensorProduct_apply, pairMap_tprod, LinearMap.comp_apply, hR,
    map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, insertPair_tmul, Finset.mem_filter,
    Finset.mem_univ, true_and]
  congr 1
  · split_ifs <;> simp
  refine congrArg _ (funext fun p => ?_)
  rcases eq_or_ne p r with rfl | hr
  · simp
  rcases eq_or_ne p l with rfl | hl
  · simp [Function.update_of_ne hr]
  simp [Function.update_of_ne hr, Function.update_of_ne hl, Equiv.swap_apply_of_ne_of_ne hl hr]

/-- A signed permutation of the factors, cut down to the summand `c p` on the factor `p`, has the
trace `∏ j, ± dim U j`, the sign `-1` being that of an odd `j` on a cycle of even length, when the
fibres of `c` are the cycles of the permutation. -/
lemma trace_signedPermutation_mul_projection (π : Equiv.Perm (Fin n)) (c : Fin n → J)
    (hc : ∀ p, c (π p) = c p) (hsurj : Function.Surjective c)
    (hcycle : ∀ p q, c p = c q → π.SameCycle p q) :
    LinearMap.trace k (⨂[k] _ : Fin n, ∀ j, U j)
        ((signedPermutation k U odd n π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) *
          PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p)) =
      ∏ j, (if odd j then (-1) ^ ((Finset.univ.filter fun p => c p = j).card - 1) else 1) *
        (finrank k (U j) : k) := by
  have hop : (signedPermutation k U odd n π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) *
        (PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p)) =
      ((koszulSign (Finset.univ.filter fun p => odd (c p)) π : ℤ) : k) •
        ((factorPermutation k (∀ j, U j) (Fin n) π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) *
          PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p)) := by
    refine (powerBasis k U n).ext fun g => ?_
    have hPg : (PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p))
        (powerBasis k U n g) = if ∀ p, (g p).1 = c p then powerBasis k U n g else 0 := by
      rw [powerBasis, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
      split_ifs with hg
      · refine congrArg _ (funext fun p => ?_)
        rcases hx : g p with ⟨j, x⟩
        obtain rfl : j = c p := by simpa [hx] using hg p
        simp [Pi.basis_apply]
      · obtain ⟨p, hp⟩ := not_forall.1 hg
        refine MultilinearMap.map_coord_zero _ p ?_
        simp [Pi.basis_apply, Ne.symm hp]
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hPg]
    split_ifs with hg
    · simp only [signedPermutation_basis, hg]
      rw [powerBasis, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
        factorPermutation_tprod]
    · simp
  rw [hop, map_smul, smul_eq_mul, trace_factorPermutation_mul_projection π c hc hsurj hcycle,
    Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  rw [koszulSign_eq_sign (fun p => by simp [hc]),
    ← Finset.prod_filter, ← Equiv.Perm.sign_eq_sign_of_equiv
      (π.subtypePerm (fun p => by rw [hc]) : Equiv.Perm {p // c p ∈ Finset.univ.filter odd}) _
      (Equiv.subtypeEquivRight fun p => by simp) (fun p => rfl),
    sign_subtypePerm_cycles hc hcycle]
  simp

end Canon

end
