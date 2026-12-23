/-
Tests for truncated q-characters.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.TruncatedIso
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherTheorems.HernandezLeclerc.Sanity
import Canon.Published2.HernandezLeclerc.Truncation
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffineQCharacter.Sanity

/-!
# Tests for truncated q-characters

* The terms that the truncation keeps, for q-characters of modules in `C_1`, and for a module of
  `𝔰𝔩₂`.
* The variables `z_i` are the printed cluster variables, and they form a cluster.
* The isomorphism `ι` of the cluster algebra onto the ring of truncated q-characters exists and is
  unique; its values at the elements `ŷ_j`, and at the variables of the cluster algebra of `𝔰𝔩₂`.
-/

namespace Published2.HernandezLeclerc.TruncationSanity

open QuantumGroup QuantumGroup.QuantumAffine

section

variable {I : Type*} (q : ℂˣ) (ξ : I → ℤ)

/-- Value. The variables of `C_1` are the `Y_{i,q^ξ_i}` and `Y_{i,q^(ξ_i+2)}`. -/
theorem mem_categoryVariables_one {x : I × ℂˣ} :
    x ∈ categoryVariables q ξ 1 ↔ x.2 = q ^ ξ x.1 ∨ x.2 = q ^ (ξ x.1 + 2) := by
  constructor
  · rintro ⟨k, hk, h⟩
    interval_cases k
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa [add_comm] using h)
  · rintro (h | h)
    · exact ⟨0, zero_le_one, by simpa using h⟩
    · exact ⟨1, le_rfl, by simpa [add_comm] using h⟩

open Classical in
/-- Property. The truncation keeps or removes each term as a whole. -/
theorem coeff_truncate (χ : QCharacterRing I) (m : I × ℂˣ →₀ ℤ) :
    (truncate q ξ χ).coeff m =
      if ↑m.support ⊆ categoryVariables q ξ 1 then χ.coeff m else 0 :=
  Finsupp.filter_apply _ _ _

open Classical in
/-- Value. The truncation of a multiple of a monomial. -/
theorem truncate_single (m : I × ℂˣ →₀ ℤ) (c : ℤ) :
    truncate q ξ (.single m c) =
      if ↑m.support ⊆ categoryVariables q ξ 1 then .single m c else 0 := by
  refine AddMonoidAlgebra.ext ?_
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

end

section

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {ξ : I → ℤ}

/-- Value. The exponents of `A_{j,ξ_j+1}`. -/
theorem aVariable_apply (hd : C.IsSymmetric) (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j)
    (j i : I) (a : ℂˣ) :
    aVariable q ξ C j (i, a) =
      if i = j then (if a = q ^ ξ j then 1 else 0) + (if a = q ^ (ξ j + 2) then 1 else 0)
      else if C.cartan i j = -1 ∧ a = q ^ (ξ j + 1) then -1 else 0 := by
  have h1 : q ^ (ξ j + 1) * q⁻¹ = q ^ ξ j := by rw [zpow_add_one, mul_inv_cancel_right]
  have h2 : q ^ (ξ j + 1) * q = q ^ (ξ j + 2) := by rw [← zpow_add_one, add_assoc]; rfl
  have h3 : ∀ l : I, (if C.cartan l j = -1 then Finsupp.single (l, q ^ (ξ j + 1)) (1 : ℤ) else 0)
      (i, a) = if l = i then if C.cartan i j = -1 ∧ a = q ^ (ξ j + 1) then 1 else 0 else 0 := by
    intro l
    split_ifs <;> simp_all [eq_comm]
  rw [aVariable, aExponent_eq_of_isSymmetric hd hlaced, h1, h2, Finsupp.sub_apply,
    Finsupp.finsetSum_apply, Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_ite_eq']
  by_cases hij : i = j
  · subst hij
    simp [Finsupp.single_apply, eq_comm]
  · simp only [Finset.mem_erase, Finset.mem_univ, hij, ne_eq, not_false_eq_true, and_self,
      if_true, if_false, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Ne.symm hij,
      false_and]
    split_ifs <;> rfl

/-- Property. The `A_{j,ξ_j+1}` are monomials in the variables of `C_1`. -/
theorem support_aVariable_subset (hd : C.IsSymmetric) (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j)
    (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1) (hadj : ∀ i j, C.cartan j i < 0 → ξ i ≠ ξ j) (j : I) :
    ↑(aVariable q ξ C j).support ⊆ categoryVariables q ξ 1 := by
  rintro ⟨i, a⟩ hA
  rw [Finset.mem_coe, Finsupp.mem_support_iff, aVariable_apply hd hlaced] at hA
  rw [mem_categoryVariables_one]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hA
    grind
  · rw [if_neg hij] at hA
    obtain ⟨h1, rfl⟩ := of_not_not fun h => hA (if_neg h)
    have h2 := hadj j i (by omega)
    rcases hξ i with hi | hi <;> rcases hξ j with hj | hj <;> simp_all

/-- Comparison with the source. Let `m` be a monomial in the variables of `C_1`.  The truncation
keeps `m ∏ A_{i,a}⁻¹` if and only if all the factors are inverses of the `A_{i,ξ_i+1}`. -/
theorem support_subset_iff (hq : ¬ IsOfFinOrder q) (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    (hadj : ∀ i j, C.cartan j i < 0 → ξ i ≠ ξ j) {m : I × ℂˣ →₀ ℤ}
    (hm : ↑m.support ⊆ categoryVariables q ξ 1) (v : I × ℂˣ →₀ ℕ) :
    ↑(m - v.sum fun x n => n • aExponent C q x.1 x.2).support ⊆ categoryVariables q ξ 1 ↔
      ∀ x ∈ v.support, x.2 = q ^ (ξ x.1 + 1) := by
  constructor
  · intro h
    refine snd_eq_of_forall_extreme hq hξ fun {i c y} hc hy h0 => ?_
    refine (show (i, y) ∈ categoryVariables q ξ 1 from ?_)
    by_cases hmy : m (i, y) = 0
    · refine h (Finsupp.mem_support_iff.2 ?_)
      have := le_sum_aExponent_apply (q := q) hd hlaced v (i := i) hy h0
      rw [Finsupp.sub_apply, hmy]
      have : (0 : ℤ) < v (i, c) := by exact_mod_cast Nat.pos_of_ne_zero hc
      omega
    · exact hm (Finsupp.mem_support_iff.2 hmy)
  · intro h x hx
    by_cases hmx : m x = 0
    · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply, hmx, zero_sub, neg_ne_zero,
        Finsupp.sum, Finsupp.finsetSum_apply] at hx
      obtain ⟨p, hp, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      refine support_aVariable_subset hd hlaced hξ hadj p.1 (Finsupp.mem_support_iff.2 fun h0 =>
        hpx ?_)
      rw [Finsupp.smul_apply, h p hp, ← aVariable, h0, smul_zero]
    · exact hm (Finsupp.mem_support_iff.2 hmx)

/-- **Example.** The truncation of a q-character of `𝔰𝔩₂`: of the two terms `Y_{q²} + Y_{q⁴}⁻¹` it
keeps the first. -/
theorem truncate_evaluation {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
    (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0) :
    truncate q (fun _ => 0) (qCharacter CartanDatum.slTwo q
      (RepModule (evalEnd CartanDatum.slTwo q (q ^ 3) hv))) = .single (.single (0, q ^ 2) 1) 1 := by
  classical
  have h1 : qPow CartanDatum.slTwo q 0 = q := by
    simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]
  have h2 : q ^ 3 * q⁻¹ = q ^ 2 := by rw [pow_succ, mul_inv_cancel_right]
  have h4 : ∀ k : ℕ, k ≠ 4 → q ^ 4 ≠ q ^ k := fun k hk h =>
    hk (injective_pow_iff_not_isOfFinOrder.2 hq h).symm
  rw [QuantumAffineQCharacterSanity.eval_qCharacter _ _ _ hv (by rwa [h1]), h1, h2, ← pow_succ,
    map_add, truncate_single, truncate_single, if_pos, if_neg, add_zero]
  · intro h
    have := h (show ((0 : Fin 1), q ^ 4) ∈ _ by simp)
    rw [mem_categoryVariables_one] at this
    rcases this with h | h
    · exact h4 0 (by norm_num) (by simpa using h)
    · exact h4 2 (by norm_num) (by simpa using h)
  · intro x hx
    obtain rfl : x = (0, q ^ 2) := by simpa using hx
    exact (mem_categoryVariables_one _ _).2 (.inr (by simp))

end

section Cluster

open Cluster Cluster.SkewSymmetrizableSeed FurtherTheorems.HernandezLeclerc Published3.Cluster

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- Value. The variable `z_i` is `x[-α_i]` for `i` in `I₀` and `x[α_i]` for the other `i`. -/
theorem isRootVariable_zVariable (hADE : C.IsADE)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i : Fin n) :
    IsRootVariable C.cartan I₀ (Pi.single i (if i ∈ I₀ then -1 else 1))
      (zVariable C.cartan I₀ i) := by
  rw [zVariable_eq_upperValue hADE.2 hADE.1.1, upperValue]
  split_ifs with h
  · rw [Pi.single_neg]
    exact FurtherTheorems.HernandezLeclercSanity.isRootVariable_neg_simple _ _ i
  · exact FurtherTheorems.HernandezLeclercSanity.isRootVariable_neighbourVariable hI₀ i

/-- Property. The `z_i` are a cluster: with the frozen variables they form an extended cluster, with
the matrix of the quiver that is mutated at all vertices outside `I₀`. -/
theorem labelledReachable_zVariable (hADE : C.IsADE)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    LabelledReachable (initialSeed C.cartan I₀)
      (Fin.append (zVariable C.cartan I₀) (fun i => (initialSeed C.cartan I₀).1 (Fin.natAdd n i)),
        sourceMutatedMatrix C.cartan I₀ᶜ) := by
  have hI₁ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ᶜ ↔ j ∉ I₀ᶜ) := fun i j h => by
    have := hI₀ i j h
    simp only [Finset.mem_compl]
    tauto
  rw [append_zVariable hADE.2 hADE.1.1,
    ← partlyMutatedMatrix_self (cartan_eq_neg_one_of_neg hADE.2 hADE.1.1) hI₁]
  exact labelledReachable_zCluster hI₀

/-- **Example.** For type `A₃` with `I₀ = {1, 3}`, numbered `{0, 2}` here, the variables are
`z₁ = x₁`, `z₂ = (f₂ + x₁ x₃) / x₂` and `z₃ = x₃`. -/
theorem zVariable_typeA_three :
    let y := (initialSeed (CartanDatum.typeA 3).cartan {0, 2}).1
    zVariable (CartanDatum.typeA 3).cartan {0, 2} =
      ![y 0, (y 4 + y 0 * y 2) / y 1, y 2] := by
  intro y
  ext1 i
  fin_cases i
  · rfl
  · change adjacentVariable _ (fun j => y (Fin.castAdd 3 j)) (fun j => y (Fin.natAdd 3 j)) 1 = _
    rw [adjacentVariable, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      Finset.prod_pair (by decide), show (CartanDatum.typeA 3).cartan 1 0 = -1 by decide,
      show (CartanDatum.typeA 3).cartan 1 2 = -1 by decide, neg_neg, zpow_one, zpow_one]
    rfl
  · rfl

/-- **Existence.** The isomorphism `ι` onto the Grothendieck ring of `C_1`, followed by the
truncated q-character, is the isomorphism onto the ring that the truncated q-characters generate. -/
theorem exists_isTruncatedIso (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    ∃ Φ φ, IsFundamentalIso C q I₀ Φ ∧ IsTruncatedIso C q I₀ φ ∧
      ∀ a (V : TypeOneModule C q), Φ a = RepGroup.of C q V →
        (φ a : QCharacterRing (Fin n)) = truncate q (bipartiteHeight I₀) (qCharacter C q V) := by
  obtain ⟨Φ, φ, hΦ, hval, hφ, -, h⟩ :=
    HernandezLeclerc.exists_isTruncatedIso hADE.2 hsimple hADE.1.1 hI₀ hq
  refine ⟨Φ, φ, ⟨hΦ, fun i s => ?_⟩, hφ, h⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).2
    exact ⟨a, V, ha ▸ FurtherTheorems.HernandezLeclercSanity.isRootVariable_neighbourVariable hI₀ i,
      (FurtherTheorems.HernandezLeclercSanity.isRootModule_simple_iff i V).1.2 hV, hΦa⟩
  · obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).1
    rw [Units.val_neg, Units.val_one, Pi.single_neg]
    exact ⟨a, V, ha ▸ FurtherTheorems.HernandezLeclercSanity.isRootVariable_neg_simple _ _ i,
      (FurtherTheorems.HernandezLeclercSanity.isRootModule_simple_iff i V).2.2 hV, hΦa⟩

/-- Property. There is only one such isomorphism, so its composite with an automorphism of the
cluster algebra other than the identity is not one. -/
theorem not_isTruncatedIso_trans (hADE : C.IsADE)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {φ : clusterSubring (initialSeed C.cartan I₀) ≃+* truncatedRing C q (bipartiteHeight I₀)}
    (h : IsTruncatedIso C q I₀ φ)
    {e : clusterSubring (initialSeed C.cartan I₀) ≃+* clusterSubring (initialSeed C.cartan I₀)}
    (he : e ≠ .refl _) : ¬ IsTruncatedIso C q I₀ (e.trans φ) := fun h' =>
  he (RingEquiv.ext fun a =>
    φ.injective (RingEquiv.congr_fun (h'.unique hADE.2 hADE.1.1 hI₀ h) a))

/-- Value. The isomorphism takes `ŷ_j` to the inverse of `A_{j,ξ_j+1}`: if `a = b ŷ_j`, then
`ι(a) = ι(b) A_{j,ξ_j+1}⁻¹`. -/
theorem apply_yHat (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {φ : clusterSubring (initialSeed C.cartan I₀) ≃+* truncatedRing C q (bipartiteHeight I₀)}
    (h : IsTruncatedIso C q I₀ φ) (j : Fin n) (a b : clusterSubring (initialSeed C.cartan I₀))
    (hab : (a : FractionRing (MvPolynomial (Fin (n + n)) ℚ)) = (b : FractionRing _) *
      yHat (Fin.append (zVariable C.cartan I₀) fun i =>
        (initialSeed C.cartan I₀).1 (Fin.natAdd n i)) (sourceMutatedMatrix C.cartan I₀ᶜ)
          (mutableEquiv n j)) :
    (φ a : QCharacterRing (Fin n)) =
      φ b * .single (-aVariable q (bipartiteHeight I₀) C j) 1 := by
  have hd := hADE.1.1
  have hfin := hADE.2
  rw [append_zVariable hfin hd, yHat_eq_rootValue hfin hd hI₀] at hab
  refine ((h.eq_apply_iff hfin hsimple hd hI₀ hq (fun _ => support_subset_of_coeff_mul
    (support_subset_of_mem_truncatedRing (φ b).2) fun e he => ?_) a).2 ?_).symm
  · obtain rfl : e = -aVariable q (bipartiteHeight I₀) C j := by
      by_contra h0
      exact he (Finsupp.single_eq_of_ne h0)
    rw [Finsupp.support_neg]
    exact support_aVariable_subset hd (fun i j => neg_one_le_cartan_of_isSymmetric hfin hd)
      (fun i => bipartiteHeight_eq_zero_or_one i) (fun i j => bipartiteHeight_ne hI₀ i j) j
  · rw [hab, map_mul, valueHom_single, h.valueHom_apply hfin hsimple hd hI₀ hq, aVariable,
      truncatedValue_neg_aExponent hfin hd hI₀ hq, Int.cast_one, one_mul]

/-- **Example.** For `𝔰𝔩₂` the initial variable `x` has the image `Y_{q²}`, and the other cluster
variable `(f + 1) / x` has the image `Y_1 + Y_{q²}⁻¹`. -/
theorem apply_slTwo {φ : clusterSubring (initialSeed CartanDatum.slTwo.cartan Finset.univ) ≃+*
      truncatedRing CartanDatum.slTwo q (bipartiteHeight Finset.univ)}
    (h : IsTruncatedIso CartanDatum.slTwo q Finset.univ φ)
    (a : clusterSubring (initialSeed CartanDatum.slTwo.cartan Finset.univ)) :
    let y := (initialSeed CartanDatum.slTwo.cartan Finset.univ).1
    ((a : FractionRing _) = y 0 →
      (φ a : QCharacterRing (Fin 1)) = .single (.single (0, q ^ 2) 1) 1) ∧
    ((a : FractionRing _) = (y 1 + 1) / y 0 → (φ a : QCharacterRing (Fin 1)) =
      .single (.single (0, 1) 1) 1 + .single (.single (0, q ^ 2) (-1)) 1) := by
  intro y
  obtain ⟨x, hx, hφx⟩ := (h 0).1
  obtain ⟨f, hf, hφf⟩ := (h 0).2
  have hx : (x : FractionRing _) = y 0 := hx
  have hf : (f : FractionRing _) = y 1 := hf
  have h0 : bipartiteHeight Finset.univ (0 : Fin 1) = 0 := rfl
  rw [h0, zero_add] at hφx hφf
  refine ⟨fun ha => ?_, fun ha =>
    (isUnit_single_one (.single (0, q ^ (2 : ℤ)) 1)).mul_right_cancel ?_⟩
  · rw [show a = x from Subtype.ext (ha.trans hx.symm), hφx]
    rfl
  · have hax : a * x = f + 1 := Subtype.ext <| by
      rw [Subring.coe_mul, Subring.coe_add, ha, hx, hf,
        div_mul_cancel₀ _ (show y 0 ≠ 0 from indeterminates_ne_zero _), Subring.coe_one]
    rw [← hφx, ← Subring.coe_mul, ← map_mul, hax, map_add, map_one, Subring.coe_add, hφf, hφx,
      add_mul, zpow_zero, zpow_ofNat, Subring.coe_one]
    refine congrArg _ ?_
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]
    simp [AddMonoidAlgebra.one_def]

/-- **Example.** For `𝔰𝔩₂` the truncated q-characters generate the ring of the polynomials in
`Y_{q²}` and `Y_1 + Y_{q²}⁻¹`. -/
theorem truncatedRing_slTwo (hq : ¬ IsOfFinOrder q) :
    truncatedRing CartanDatum.slTwo q (fun _ => 0) = Subring.closure
      {.single (.single (0, q ^ 2) 1) 1,
        .single (.single (0, 1) 1) 1 + .single (.single (0, q ^ 2) (-1)) 1} := by
  have hd : ∀ i j, CartanDatum.slTwo.cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim j i, CartanDatum.slTwo.cartan_diag]
  have hI₀ : ∀ i j, CartanDatum.slTwo.cartan i j < 0 →
      (i ∈ (Finset.univ : Finset (Fin 1)) ↔ j ∉ Finset.univ) := fun i j h => by
    rw [hd] at h
    norm_num at h
  have hξ : bipartiteHeight (Finset.univ : Finset (Fin 1)) = fun _ => 0 :=
    funext fun i => if_pos (Finset.mem_univ i)
  obtain ⟨-, φ, -, -, h, -⟩ := HernandezLeclerc.exists_isTruncatedIso (C := CartanDatum.slTwo)
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 (fun _ => rfl) hI₀ hq
  have hring : (neighbourHom CartanDatum.slTwo.cartan).range =
      clusterSubring (initialSeed CartanDatum.slTwo.cartan Finset.univ) :=
    (range_neighbourHom (fun i j => by rw [hd, hd]) hI₀ fun i => by rw [hd]; norm_num).trans
      (clusterSubring_neg _ _)
  let ψ := ((Subring.subtype _).comp φ.toRingHom).comp
    ((neighbourHom CartanDatum.slTwo.cartan).codRestrict _ fun p => hring.le ⟨p, rfl⟩)
  have hl : ψ (.X (.inl 0)) = .single (.single (0, q ^ 2) 1) 1 :=
    (apply_slTwo h _).1 (by simp [neighbourHom]; rfl)
  have hr : ψ (.X (.inr 0)) =
      .single (.single (0, 1) 1) 1 + .single (.single (0, q ^ 2) (-1)) 1 :=
    (apply_slTwo h _).2 (by simp [neighbourHom, neighbourVariable, neighbourVertices, hd]; rfl)
  rw [← hξ]
  refine le_antisymm (fun P hP => ?_) (Subring.closure_le.2 ?_)
  · obtain ⟨a, ha⟩ := φ.surjective ⟨P, hP⟩
    obtain ⟨p, hp⟩ := hring.ge a.2
    rw [← show ψ p = P from (congrArg (fun a => (φ a).1) (Subtype.ext hp)).trans (by rw [ha])]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact (map_intCast (ψ.comp MvPolynomial.C) a).symm ▸ intCast_mem _ a
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a s ha =>
      rw [map_mul]
      refine mul_mem ha (Subring.subset_closure ?_)
      rcases s with i | i <;> rw [Subsingleton.elim i 0]
      exacts [.inl hl, .inr hr]
  · rintro _ (rfl | rfl)
    exacts [hl ▸ (φ _).2, hr ▸ (φ _).2]

end Cluster

end Published2.HernandezLeclerc.TruncationSanity
