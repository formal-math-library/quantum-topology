import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.HighestWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Nondegenerate

/-!
# The finite-dimensional simple module of a dominant weight

The quotient of the Verma module of a dominant weight `l` by its singular vectors
`θ_i ^ (l_i + 1)`. It is integrable, so its weights are stable under simple reflections and hence
finite in number; it is simple and every simple finite-dimensional module of type 1 is isomorphic
to exactly one of them.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

omit [Module k V] [IsScalarTower k (QuantumGroup D.rootLattice q) V] in
/-- A power of `F i` passes an element on which the q-commutator with `θ_i` is nilpotent. -/
lemma F_pow_negHom_smul (i : I) : ∀ (N r s : ℕ) {y : Pos D q} {x : V}, r + s ≤ N →
    (Pos.qComm D q i ^ r) y = 0 → (F i : QuantumGroup D.rootLattice q) ^ s • x = 0 →
    (F i : QuantumGroup D.rootLattice q) ^ N • negHom D q y • x = 0
  | 0, r, s, y, x, h, hy, _ => by
    obtain rfl : r = 0 := by omega
    simp_all
  | N + 1, 0, s, y, x, _, hy, _ => by simp_all
  | N + 1, r + 1, 0, y, x, _, _, hx => by simp_all
  | N + 1, r + 1, s + 1, y, x, h, hy, hx => by
    have e : (F i : QuantumGroup D.rootLattice q) • negHom D q y • x =
        negHom D q (Pos.qComm D q i y) • x + negHom D q (Pos.twist D q (single i 1) y) •
          (F i : QuantumGroup D.rootLattice q) • x := by
      rw [smul_smul, smul_smul, ← add_smul, ← negHom_theta, ← map_mul, ← map_mul, ← map_add,
        Pos.qComm_apply, sub_add_cancel]
    have hy' := hy
    have hx' := hx
    rw [pow_succ, Module.End.mul_apply] at hy'
    rw [pow_succ, mul_smul] at hx'
    rw [pow_succ, mul_smul, e, smul_add, F_pow_negHom_smul i N r (s + 1) (by omega) hy' hx,
      F_pow_negHom_smul i N (r + 1) s (by omega) (Pos.qComm_pow_twist _ _ _ hy) hx', add_zero]

lemma rootHom_single_one (i : I) :
    D.weightLattice.rootHom (single i 1) = D.weightLattice.root i := by simp

section Reflection

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- A power of `F i` or `E i` maps a weight space of an integrable module injectively to that of
the reflected weight. -/
lemma exists_injective_weightSpace_reflection (hint : IsIntegrable D q V) (μ : I → ℤ) (i : I) :
    ∃ f : weightSpace D q V μ →ₗ[k] weightSpace D q V (μ - μ i • D.weightLattice.root i),
      Function.Injective f := by
  have hp := Pos.not_isOfFinOrder_qi D hq i
  have ht := inv_ne_zero (qi_sub_inv_ne_zero D hq i)
  have hiter : ∀ (n : ℕ) {v : V}, v ∈ weightSpace D q V μ →
      (F i : QuantumGroup D.rootLattice q) ^ n • v ∈
          weightSpace D q V (μ - (n : ℤ) • D.weightLattice.root i) ∧
        (E i : QuantumGroup D.rootLattice q) ^ n • v ∈
          weightSpace D q V (μ + (n : ℤ) • D.weightLattice.root i) := by
    intro n v hv
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_smul, Nat.cast_succ, add_smul, one_smul, ← sub_sub,
        ← add_assoc]
      exact ⟨F_smul_mem_weightSpace ih.1 i, E_smul_mem_weightSpace ih.2 i⟩
  rcases Int.eq_nat_or_neg (μ i) with ⟨m, hm | hm⟩
  · refine ⟨((actBy D q V ((F i : QuantumGroup D.rootLattice q) ^ m)).comp
      (weightSpace D q V μ).subtype).codRestrict _ fun v => hm ▸ (hiter m v.2).1, ?_⟩
    refine (injective_iff_map_eq_zero _).2 fun v h0 => Subtype.ext ?_
    obtain ⟨s, hs⟩ := (hint.2 i v).1
    exact (isQuantumSl2Action_EF (V := V) i).eq_zero_of_f_pow_weight_eq_zero hp ht s m
      (hm ▸ mem_kiSpace_of_mem_weightSpace v.2 i) (by rw [actBy_pow_apply, hs])
      (by rw [actBy_pow_apply]; exact congrArg Subtype.val h0)
  · refine ⟨((actBy D q V ((E i : QuantumGroup D.rootLattice q) ^ m)).comp
      (weightSpace D q V μ).subtype).codRestrict _ fun v => ?_, ?_⟩
    · rw [hm, neg_smul, sub_neg_eq_add]
      exact (hiter m v.2).2
    refine (injective_iff_map_eq_zero _).2 fun v h0 => Subtype.ext ?_
    obtain ⟨s, hs⟩ := (hint.2 i v).2
    exact ((isQuantumSl2Action_EF (V := V) i).swap).eq_zero_of_f_pow_weight_eq_zero hp ht s m
      (hm ▸ mem_kiSpace_of_mem_weightSpace v.2 i) (by rw [actBy_pow_apply, hs])
      (by rw [actBy_pow_apply]; exact congrArg Subtype.val h0)

/-- The weights of an integrable module are stable under the simple reflections. -/
lemma weightSpace_reflection_ne_bot (hint : IsIntegrable D q V) {μ : I → ℤ}
    (hμ : weightSpace D q V μ ≠ ⊥) (i : I) :
    weightSpace D q V (μ - μ i • D.weightLattice.root i) ≠ ⊥ := by
  obtain ⟨f, hf⟩ := exists_injective_weightSpace_reflection hq hint μ i
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  exact (Submodule.ne_bot_iff _).2 ⟨_, (f ⟨v, hv⟩).2, fun e =>
    hv0 (congrArg Subtype.val ((map_eq_zero_iff f hf).1 (Subtype.ext e)))⟩

/-- Below a dominant weight of an integrable module the norm of a weight is bounded. -/
lemma form_le_of_weight [Finite I] (hD : D.IsFiniteType) (hint : IsIntegrable D q V) {l : I → ℤ}
    (hl : D.weightLattice.IsDominant l) (hbelow : HasWeightsBelow D q V l) (η : I →₀ ℤ)
    (hη : 0 ≤ η) (hne : weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥) :
    D.form η η ≤ 2 * D.weightPairing l η := by
  induction hn : (η.sum fun _ n => n).toNat using Nat.strong_induction_on generalizing η with
  | _ N ih =>
  set μ := l - D.weightLattice.rootHom η with hμ
  by_cases hdom : D.weightLattice.IsDominant μ
  · have h1 : 0 ≤ D.weightPairing (l + μ) η := by
      simp only [CartanDatum.weightPairing, Finsupp.linearCombination_apply]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (hη j) (mul_nonneg (by positivity) ?_)
      exact add_nonneg (hl j) (hdom j)
    rw [hμ, CartanDatum.weightPairing_add_left, CartanDatum.weightPairing_sub_left,
      CartanDatum.weightPairing_rootHom] at h1
    linarith
  · obtain ⟨i, hi⟩ := not_forall.1 hdom
    have hneg : μ i < 0 := not_le.1 hi
    obtain ⟨η', hη', e⟩ := hbelow _ (weightSpace_reflection_ne_bot hq hint hne i)
    obtain rfl : η' = η + single i (μ i) := hD.rootHom_injective (by
      rw [map_add, RootDatum.rootHom_single]
      linear_combination (norm := module) e)
    have hlt : ((η + single i (μ i)).sum fun _ n => n).toNat < N := by
      have h0 : 0 ≤ (η + single i (μ i)).sum fun _ n => n :=
        Finset.sum_nonneg fun j _ => hη' j
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl] at h0 ⊢
      omega
    have key := ih _ hlt (η + single i (μ i)) hη' (by
      rw [map_add, RootDatum.rootHom_single, ← sub_sub, ← hμ]
      exact weightSpace_reflection_ne_bot hq hint hne i) rfl
    have hv : (D.d i : ℤ) * μ i =
        (D.d i : ℤ) * l i - (D.d i : ℤ) * D.rootLattice.coroot i η := by
      rw [hμ, Pi.sub_apply, CartanDatum.weightLattice_rootHom_apply, mul_sub]
    simp only [map_add, LinearMap.add_apply, D.weightPairing_single] at key
    rw [D.form_comm η (single i (μ i)), show single i (μ i) = μ i • single i (1 : ℤ) by simp,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, D.form_single_one_left,
      D.form_single_one_left, D.rootLattice_coroot_single, D.a_self] at key
    simp only [smul_eq_mul] at key
    linear_combination key - 2 * μ i * hv

end Reflection

variable (D q) in
/-- The singular vector `θ_i ^ (l_i + 1)` of the Verma module. -/
def singularVector (l : I → ℤ) (i : I) : Verma D q l :=
  Verma.mk D q l (theta D q i ^ ((l i).toNat + 1))

variable (D q) in
/-- The submodule generated by the singular vectors `θ_i ^ (l_i + 1)`. -/
def singularSubmodule (l : I → ℤ) : Submodule (QuantumGroup D.rootLattice q) (Verma D q l) :=
  Submodule.span _ (Set.range (singularVector D q l))

variable (D q) in
/-- The quotient of the Verma module by its singular vectors. -/
abbrev DominantModule (l : I → ℤ) : Type _ := Verma D q l ⧸ singularSubmodule D q l

variable {l : I → ℤ}

lemma negHom_theta_pow (i : I) (n : ℕ) :
    negHom D q (theta D q i ^ n) = (F i : QuantumGroup D.rootLattice q) ^ n := by
  rw [map_pow, negHom_theta]

variable (hl : D.weightLattice.IsDominant l) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hl hq

lemma singularVector_spec (i : I) :
    singularVector D q l i ∈ weightSpace D q (Verma D q l)
        (l - D.weightLattice.rootHom (((l i).toNat + 1 : ℕ) • single i 1)) ∧
      ∀ j, (E j : QuantumGroup D.rootLattice q) • singularVector D q l i = 0 := by
  set n := (l i).toNat
  have hdeg : ∀ m : ℕ, theta D q i ^ m ∈ Pos.degreePart D q (m • single i 1) := by
    intro m
    induction m with
    | zero => simpa using Pos.one_mem_degreePart
    | succ m ih =>
      rw [pow_succ', succ_nsmul']
      exact Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) ih
  refine ⟨Verma.mk_mem_weightSpace (hdeg _), fun j => ?_⟩
  have e : singularVector D q l i =
      (F i : QuantumGroup D.rootLattice q) ^ (n + 1) • Verma.mk D q l 1 := by
    rw [← negHom_theta_pow, Verma.negHom_smul, mul_one]
    rfl
  rw [e]
  rcases eq_or_ne j i with rfl | hji
  · have hw := mem_kiSpace_of_mem_weightSpace (Verma.mk_one_mem_weightSpace (D := D) (q := q)
      (l := l)) j
    have key := (isQuantumSl2Action_EF (V := Verma D q l) j).e_f_pow hw n
    have hn : l j = (n : ℤ) := (Int.toNat_of_nonneg (hl j)).symm
    simp only [actBy_pow_apply, actBy_apply, Verma.E_smul_mk_one, smul_zero, hn, sub_self,
      neg_zero, zpow_zero, mul_zero, zero_smul, add_zero] at key
    exact (smul_eq_zero.1 key).resolve_left
      (sub_inv_ne_zero_of_not_isOfFinOrder (Pos.not_isOfFinOrder_qi D hq j))
  · have hcomm : Commute (E j : QuantumGroup D.rootLattice q) (F i) := E_mul_F_of_ne hji
    rw [smul_smul, (hcomm.pow_right (n + 1)).eq, mul_smul, Verma.E_smul_mk_one, smul_zero]

lemma counit_eq_zero_of_mem_singularSubmodule {x : Verma D q l}
    (hx : x ∈ singularSubmodule D q l) : Pos.counit D q ((Verma.mk D q l).symm x) = 0 := by
  have hle : singularSubmodule D q l ≤
      ⨆ i, LinearMap.range (Verma.desc (singularVector_spec hl hq i).1
        (singularVector_spec hl hq i).2) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨Verma.mk D q _ 1, by simp [Verma.desc_mk]⟩
  refine Submodule.iSup_induction _
    (motive := fun z => Pos.counit D q ((Verma.mk D q l).symm z) = 0) (hle hx) ?_ (by simp) ?_
  · rintro i _ ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := (Verma.mk D q _).surjective z
    rw [Verma.desc_mk, singularVector, Verma.negHom_smul, LinearEquiv.symm_apply_apply, map_mul,
      map_pow, Pos.counit_theta, zero_pow (Nat.succ_ne_zero _), mul_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]

omit hl hq in
lemma generator_spec :
    (singularSubmodule D q l).mkQ (Verma.mk D q l 1) ∈
        weightSpace D q (DominantModule D q l) l ∧
      (∀ i, (E i : QuantumGroup D.rootLattice q) •
        (singularSubmodule D q l).mkQ (Verma.mk D q l 1) = 0) ∧
      Submodule.span (QuantumGroup D.rootLattice q)
        {(singularSubmodule D q l).mkQ (Verma.mk D q l 1)} = ⊤ := by
  refine ⟨smul_mem_weightSpace_map _ Verma.mk_one_mem_weightSpace,
    fun i => by rw [← map_smul, Verma.E_smul_mk_one, map_zero], ?_⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := (singularSubmodule D q l).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (Verma.mk D q l).surjective x
  refine Submodule.mem_span_singleton.2 ⟨negHom D q y, ?_⟩
  rw [← map_smul, Verma.negHom_smul, mul_one]

lemma generator_ne_zero :
    (singularSubmodule D q l).mkQ (Verma.mk D q l 1) ≠ 0 := fun h => by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  simpa using counit_eq_zero_of_mem_singularSubmodule hl hq h

omit hl hq in
/-- Every `F i` acts locally nilpotently on the quotient by the singular vectors, for every
datum. -/
lemma exists_F_pow_smul_dominantModule (i : I) (x : DominantModule D q l) :
    ∃ n, (F i : QuantumGroup D.rootLattice q) ^ n • x = 0 := by
  set v := (singularSubmodule D q l).mkQ (Verma.mk D q l 1) with hvdef
  obtain ⟨u, rfl⟩ : ∃ y, negHom D q y • v = x := by
    obtain ⟨x, rfl⟩ := (singularSubmodule D q l).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (Verma.mk D q l).surjective x
    exact ⟨y, by rw [hvdef, ← map_smul, Verma.negHom_smul, mul_one]⟩
  have hv0 : (F i : QuantumGroup D.rootLattice q) ^ ((l i).toNat + 1) • v = 0 := by
    rw [hvdef, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← negHom_theta_pow, Verma.negHom_smul, mul_one]
    exact Submodule.subset_span ⟨i, rfl⟩
  suffices H : ∀ z : DominantModule D q l,
      (∃ n, (F i : QuantumGroup D.rootLattice q) ^ n • z = 0) →
      ∃ n, (F i : QuantumGroup D.rootLattice q) ^ n • negHom D q u • z = 0 from H v ⟨_, hv0⟩
  clear hv0
  induction u using Pos.induction with
  | algebraMap r =>
    rintro z ⟨n, hn⟩
    exact ⟨n, by rw [AlgHom.commutes, algebraMap_smul, smul_algebra_smul, hn, smul_zero]⟩
  | theta j =>
    rintro z ⟨n, hn⟩
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨n, by
        rw [negHom_theta, smul_smul, ← pow_succ, pow_succ', mul_smul, hn, smul_zero]⟩
    · refine ⟨(1 - D.a i j).toNat + n, F_pow_negHom_smul i _ _ n le_rfl ?_ hn⟩
      rw [(Pos.qComm_pow_theta hj _).1, ← D.quantumSerre_eq_qCommIter q _ hj.symm,
        quantumSerre_theta q hj.symm]
  | mul a b ha hb =>
    intro z hz
    rw [map_mul, mul_smul]
    exact ha _ (hb _ hz)
  | add a b ha hb =>
    intro z hz
    obtain ⟨n, hn⟩ := ha z hz
    obtain ⟨m, hm⟩ := hb z hz
    exact ⟨m + n, by rw [map_add, add_smul, smul_add, pow_add, mul_smul, hn, smul_zero,
      zero_add, ← pow_add, add_comm m, pow_add, mul_smul, hm, smul_zero]⟩

omit hl in
/-- The quotient by the singular vectors is integrable. -/
lemma isIntegrable_dominantModule (hD : D.IsFiniteType) :
    IsIntegrable D q (DominantModule D q l) := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  set v := (singularSubmodule D q l).mkQ (Verma.mk D q l 1) with hvdef
  have hV := isTypeOne_of_generated hv hE hgen
  refine ⟨hV, fun i x => ⟨?_, ?_⟩⟩
  · have hx : x ∈ ⨆ μ, weightSpace D q (DominantModule D q l) μ := by
      rw [show ⨆ μ, weightSpace D q (DominantModule D q l) μ = ⊤ from hV]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      by_contra! hne
      have hiter : ∀ n : ℕ, (E i : QuantumGroup D.rootLattice q) ^ n • x ∈
          weightSpace D q (DominantModule D q l) (μ +
              D.weightLattice.rootHom (n • single i 1)) := by
        intro n
        induction n with
        | zero => simpa using hx
        | succ n ih =>
          rw [pow_succ', mul_smul, succ_nsmul, map_add, ← add_assoc, rootHom_single_one]
          exact E_smul_mem_weightSpace ih i
      have hb := hasWeightsBelow_of_generated hv hE hgen hq
      obtain ⟨η₀, -, e₀⟩ := hb μ ((Submodule.ne_bot_iff _).2
        ⟨x, hx, fun h => hne 0 (by simpa using h)⟩)
      set n := (η₀ i).toNat + 1
      obtain ⟨η, hη, e⟩ := hb _ ((Submodule.ne_bot_iff _).2 ⟨_, hiter n, hne n⟩)
      have : η + n • single i 1 = η₀ := hD.rootHom_injective (by
        rw [e₀] at e
        rw [map_add]
        linear_combination (norm := module) e)
      have h1 := congrArg (fun z : I →₀ ℤ => z i) this
      have h2 := hη i
      simp only [coe_add, Pi.add_apply, Finsupp.smul_apply, single_eq_same, nsmul_eq_mul,
        mul_one, coe_zero, Pi.zero_apply, n] at h1 h2
      omega
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      exact ⟨m + n, by rw [smul_add, pow_add, mul_smul, hn, smul_zero, zero_add, ← pow_add,
        add_comm m, pow_add, mul_smul, hm, smul_zero]⟩
  · exact exists_F_pow_smul_dominantModule i x

/-- The quotient by the singular vectors is finite-dimensional. -/
lemma finiteDimensional_dominantModule (hD : D.IsFiniteType) :
    FiniteDimensional k (DominantModule D q l) := by
  have := hD.1
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have hV := isTypeOne_of_generated hv hE hgen
  have hint := isIntegrable_dominantModule (l := l) hq hD
  have hb := hasWeightsBelow_of_generated hv hE hgen hq
  set S : Set (I →₀ ℤ) := {η | 0 ≤ η ∧
    weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η) ≠ ⊥}
  have hS : S.Finite := (hD.finite_setOf_levelExponent_nonneg (l - D.weylVector)).subset
    fun η hη => by
      have := form_le_of_weight hq hD hint hl hb η hη.1 hη.2
      simp only [Set.mem_ofPred_eq, CartanDatum.levelExponent, sub_add_cancel]
      linarith
  have := hS.to_subtype
  have hfd : ∀ η : I →₀ ℤ, FiniteDimensional k
      (weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η)) := by
    intro η
    set φ : Pos D q →ₗ[k] DominantModule D q l :=
      ((singularSubmodule D q l).mkQ.restrictScalars k).comp (Verma.mk D q l).toLinearMap
    refine Submodule.finiteDimensional_of_le (S₂ := (Pos.degreePart D q η).map φ) fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := exists_negHom_smul hv hE hgen hD hq hw
    refine ⟨y, hy, ?_⟩
    rw [← map_smul, Verma.negHom_smul, mul_one]
    rfl
  have htop : (⊤ : Submodule k (DominantModule D q l)) ≤ ⨆ η : S,
      weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η.1) := by
    rw [← show ⨆ μ, weightSpace D q (DominantModule D q l) μ = ⊤ from hV]
    refine iSup_le fun μ => ?_
    by_cases hμ : weightSpace D q (DominantModule D q l) μ = ⊥
    · rw [hμ]; exact bot_le
    obtain ⟨η, hη, rfl⟩ := hb μ hμ
    exact le_iSup (fun η : S => weightSpace D q (DominantModule D q l)
      (l - D.weightLattice.rootHom η.1)) ⟨η, hη, hμ⟩
  have := Submodule.finiteDimensional_of_le htop
  exact Module.Finite.equiv (Submodule.topEquiv (R := k) (M := DominantModule D q l))

/-- The module of a dominant weight is simple. -/
lemma isSimpleModule_dominantModule (hD : D.IsFiniteType) :
    IsSimpleModule (QuantumGroup D.rootLattice q) (DominantModule D q l) := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  exact isSimpleModule_of_generated hv hE hgen hD hq (generator_ne_zero hl hq)

omit hl in
/-- Two highest weights of one module are equal. -/
lemma eq_of_generated (hD : D.IsFiniteType) {μ μ' : I → ℤ} {v v' : V}
    (hv : IsHighestWeightVector D q V μ v)
    (hgen : Submodule.span (QuantumGroup D.rootLattice q) {v} = ⊤)
    (hv' : IsHighestWeightVector D q V μ' v')
    (hgen' : Submodule.span (QuantumGroup D.rootLattice q) {v'} = ⊤) : μ = μ' := by
  obtain ⟨η, hη, e⟩ := hasWeightsBelow_of_generated hv.2.1 hv.2.2 hgen hq μ'
    ((Submodule.ne_bot_iff _).2 ⟨_, hv'.2.1, hv'.1⟩)
  obtain ⟨η', hη', e'⟩ := hasWeightsBelow_of_generated hv'.2.1 hv'.2.2 hgen' hq μ
    ((Submodule.ne_bot_iff _).2 ⟨_, hv.2.1, hv.1⟩)
  have h0 : η + η' = 0 := hD.rootHom_injective (by
    rw [map_add, map_zero]
    linear_combination (norm := module) e + e')
  have : η = 0 := le_antisymm (h0 ▸ le_add_of_nonneg_right hη') hη
  rw [e, this, map_zero, sub_zero]

omit hl in
/-- A simple finite-dimensional module of type 1 is the module of the weight of its singular
vector. -/
lemma nonempty_equiv_dominantModule (hD : D.IsFiniteType) [FiniteDimensional k V]
    [IsSimpleModule (QuantumGroup D.rootLattice q) V] {v : V}
    (hv : IsHighestWeightVector D q V l v) :
    Nonempty (V ≃ₗ[QuantumGroup D.rootLattice q] DominantModule D q l) := by
  have hdom := isDominant_of_singular hq hv
  have hgen : Submodule.span (QuantumGroup D.rootLattice q) {v} = ⊤ :=
    IsSimpleModule.span_singleton_eq_top _ hv.1
  have hker : singularSubmodule D q l ≤ LinearMap.ker (Verma.desc hv.2.1 hv.2.2) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_contra hne
    have hu : IsHighestWeightVector D q V _ (Verma.desc hv.2.1 hv.2.2 (singularVector D q l i)) :=
      ⟨hne, smul_mem_weightSpace_map _ (singularVector_spec hdom hq i).1, fun j => by
        rw [← map_smul, (singularVector_spec hdom hq i).2 j, map_zero]⟩
    have e := eq_of_generated hq hD hv hgen hu (IsSimpleModule.span_singleton_eq_top _ hu.1)
    have h0 : ((l i).toNat + 1 : ℕ) • single i (1 : ℤ) = 0 := hD.rootHom_injective (by
      rw [map_zero]
      linear_combination (norm := module) e)
    have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
    simp only [Finsupp.smul_apply, single_eq_same, nsmul_eq_mul, mul_one, coe_zero,
      Pi.zero_apply] at h1
    omega
  have := isSimpleModule_dominantModule hdom hq hD
  have hne : (singularSubmodule D q l).liftQ _ hker ≠ 0 := fun h => hv.1 (by
    have e := LinearMap.congr_fun h ((singularSubmodule D q l).mkQ (Verma.mk D q l 1))
    simpa [Verma.desc_mk] using e)
  exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hne)).symm⟩

end Canon.QuantumGroup

end
