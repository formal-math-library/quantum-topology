import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.StringDecomposition

/-!
# Strings in `f` and in integrable modules

The hypotheses of the two string decompositions, checked for `e'_i` on `f` and for an index `i` of
an integrable module, and the integrability of `V(λ)`.
-/

noncomputable section

namespace Canon

variable {I : Type*} {D : CartanDatum I}

lemma qi_zpow_injective (D : CartanDatum I) (i : I) :
    Function.Injective fun k : ℤ => ((qVar ^ D.d i) ^ k : (RatFunc ℚ)ˣ) := fun a b h => by
  simp only [← zpow_natCast qVar (D.d i), ← zpow_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne') (qVar_zpow_injective h)

namespace NegativeHalf

variable (i : I)

lemma skewDerivation_theta_mul_self (x : NegativeHalf D) :
    skewDerivation i (theta i * x) =
      x + (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (theta i * skewDerivation i x) := by
  rw [skewDerivation_mul, skewDerivation_theta, if_pos rfl, one_mul, twist_theta, D.dot_self,
    smul_mul_assoc, ← zpow_natCast qVar (D.d i), ← zpow_mul]
  congr 4
  ring

lemma sum_qi_pow_ne_zero (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1),
      (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ s ≠ 0 := by
  intro h
  have hsum := geom_sum_mul
    ((((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) (n + 1)
  rw [h, zero_mul, eq_comm, sub_eq_zero, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
    ← zpow_natCast ((qVar ^ D.d i) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_zero (qVar ^ D.d i)] at hsum
  have := qi_zpow_injective D i hsum
  omega

lemma exists_skewDerivation_pow_eq_zero (x : NegativeHalf D) :
    ∃ m, ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ m) x = 0 := by
  set e : Module.End (RatFunc ℚ) (NegativeHalf D) := skewDerivation i
  induction x using induction_left with
  | one => exact ⟨1, by simp [e]⟩
  | theta l x ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, ?_⟩
    induction m generalizing x with
    | zero => rw [show x = 0 from hm, mul_zero, map_zero]
    | succ m ih =>
      have hex : (e ^ m) (e x) = 0 := by rwa [pow_succ, Module.End.mul_apply] at hm
      have hx1 : (e ^ (m + 1)) (theta l * e x) = 0 := ih (e x) hex
      rw [pow_succ, Module.End.mul_apply]
      show (e ^ (m + 1)) (skewDerivation i (theta l * x)) = 0
      rw [skewDerivation_mul, skewDerivation_theta, twist_theta, map_add, smul_mul_assoc,
        map_smul]
      split_ifs with h
      · rw [one_mul, hm, zero_add]
        show _ • (e ^ (m + 1)) (theta l * e x) = 0
        rw [hx1, smul_zero]
      · rw [zero_mul, map_zero, zero_add]
        show _ • (e ^ (m + 1)) (theta l * e x) = 0
        rw [hx1, smul_zero]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, add_comm a b, pow_add, Module.End.mul_apply, ha, map_zero, zero_add, ← pow_add,
      add_comm b a, pow_add, Module.End.mul_apply, hb, map_zero]
  | smul c x hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [map_smul, ha, smul_zero]⟩

end NegativeHalf

namespace QuantumGroup

open VermaModule StringDecomposition

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (QuantumGroup D.rootLattice qVar) V]
  [IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) V] (i : I)

variable (V) in
/-- The action of an element of the quantum group as a linear map. -/
abbrev actionMap (u : QuantumGroup D.rootLattice qVar) : Module.End (RatFunc ℚ) V :=
  Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V u

variable (D V) in
/-- The eigenspace of `K_i` for `q_i ^ k`. -/
def weightLine (k : ℤ) : Submodule (RatFunc ℚ) V :=
  Module.End.eigenspace (actionMap V (Ki i : QuantumGroup D.rootLattice qVar))
      (((qVar ^ D.d i) ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ)

lemma mem_weightLine {k : ℤ} {v : V} : v ∈ weightLine D V i k ↔
    (Ki i : QuantumGroup D.rootLattice qVar) • v =
      (((qVar ^ D.d i) ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v :=
  Module.End.mem_eigenspace_iff

lemma iSupIndep_weightLine : iSupIndep (weightLine D V i) :=
  (Module.End.eigenspaces_iSupIndep _).comp
    (Units.val_injective.comp (qi_zpow_injective D i))

lemma weightSpace_le_weightLine (μ : I → ℤ) :
    weightSpace D qVar V μ ≤ weightLine D V i (μ i) := fun _ hv =>
  (mem_weightLine i).2 (mem_weightSpace.1 hv i)

lemma iSup_weightLine (h : IsTypeOne D qVar V) : ⨆ k, weightLine D V i k = ⊤ :=
  eq_top_iff.2 (h.symm.le.trans (iSup_le fun μ =>
    le_iSup_of_le (μ i) (weightSpace_le_weightLine i μ)))

lemma E_mem_weightLine (k : ℤ) {v : V} (hv : v ∈ weightLine D V i k) :
    actionMap (D := D) V (E i) v ∈ weightLine D V i (k + 2) := by
  rw [mem_weightLine] at hv ⊢
  show (Ki i : QuantumGroup D.rootLattice qVar) • (E i : QuantumGroup D.rootLattice qVar) • v = _
  rw [← mul_smul, Ki_mul_E, smul_assoc, mul_smul, hv, smul_comm (E i : QuantumGroup _ _),
    smul_smul, ← Units.val_mul, ← zpow_add, D.a_self, add_comm]
  rfl

lemma F_mem_weightLine (k : ℤ) {v : V} (hv : v ∈ weightLine D V i k) :
    actionMap (D := D) V (F i) v ∈ weightLine D V i (k - 2) := by
  rw [mem_weightLine] at hv ⊢
  show (Ki i : QuantumGroup D.rootLattice qVar) • (F i : QuantumGroup D.rootLattice qVar) • v = _
  rw [← mul_smul, Ki_mul_F, smul_assoc, mul_smul, hv, smul_comm (F i : QuantumGroup _ _),
    smul_smul, ← Units.val_mul, ← zpow_add, D.a_self, add_comm, sub_eq_add_neg]
  rfl

variable (D) in
/-- The scalar by which `E_i F_i - F_i E_i` acts on the eigenspace for `q_i ^ k`. -/
def weightBracket (k : ℤ) : RatFunc ℚ :=
  commutatorScalar D i * ((((qVar ^ D.d i) ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
    (((qVar ^ D.d i) ^ (-k) : (RatFunc ℚ)ˣ) : RatFunc ℚ))

lemma E_F_weightLine (k : ℤ) {v : V} (hv : v ∈ weightLine D V i k) :
    actionMap (D := D) V (E i) (actionMap (D := D) V (F i) v) =
      actionMap (D := D) V (F i) (actionMap (D := D) V (E i) v) + weightBracket D i k • v := by
  rw [mem_weightLine] at hv
  have hinv : (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • v =
      (((qVar ^ D.d i) ^ (-k) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
    have h := congrArg ((K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • ·) hv
    simp only [← mul_smul, Ki_eq, K_neg_mul_K, one_smul] at h
    rw [smul_comm] at h
    conv_rhs => rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  show (E i : QuantumGroup D.rootLattice qVar) • (F i : QuantumGroup D.rootLattice qVar) • v =
    (F i : QuantumGroup D.rootLattice qVar) • (E i : QuantumGroup D.rootLattice qVar) • v + _
  rw [← mul_smul, ← mul_smul, ← sub_eq_iff_eq_add', ← sub_smul, E_mul_F_self, smul_assoc,
    sub_smul, hv, hinv, ← sub_smul, smul_smul]
  rfl

lemma sum_weightBracket_mul (t : (RatFunc ℚ)ˣ) (k : ℤ) (n : ℕ) :
    ((t : RatFunc ℚ) - ((t ^ (-1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
      ∑ s ∈ Finset.range n, (((t ^ (k - 2 * s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((t ^ (-(k - 2 * s)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
    (((t ^ (n : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((t ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
      (((t ^ (k + 1 - n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((t ^ (-(k + 1 - n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e : ∀ a b : ℤ, ((t ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ((t ^ b : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        = ((t ^ (a + b) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := fun a b => by
      rw [← Units.val_mul, ← zpow_add]
    rw [show ((t : RatFunc ℚ)) = ((t ^ (1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) by rw [zpow_one]]
    simp only [mul_sub, sub_mul, e]
    push_cast
    ring_nf

lemma weightBracket_sum_eq_zero (k : ℤ) (n : ℕ)
    (h : ∑ s ∈ Finset.range (n + 1), weightBracket D i (k - 2 * s) = 0) : (n : ℤ) = k := by
  have hd : commutatorScalar D i ≠ 0 := by
    have := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
    rw [zpow_one, zpow_neg, zpow_one] at this
    exact inv_ne_zero this
  simp only [weightBracket, ← Finset.mul_sum, mul_eq_zero, hd, false_or] at h
  have h' := sum_weightBracket_mul (qVar ^ D.d i) k (n + 1)
  rw [h, mul_zero, eq_comm, mul_eq_zero] at h'
  rcases h' with h' | h'
  · exact absurd h' (qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) (by omega))
  · by_contra hne
    exact qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) (n := k +
      1 - ((n + 1 : ℕ) : ℤ))
      (by omega) h'

lemma actionMap_pow (u : QuantumGroup D.rootLattice qVar) (m : ℕ) (v : V) :
    (actionMap V u ^ m) v = u ^ m • v := by
  rw [actionMap, ← map_pow]
  rfl

/-- The string decomposition of an integrable module at the index `i`. -/
lemma stringMap_integrable_bijective (h : IsIntegrable D qVar V) :
    Function.Bijective (stringMap (actionMap (D := D) V (E i)) (actionMap (D := D) V (F i))
      (qFactorial (qVar ^ D.d i)) (weightLine D V i)) := by
  have hfac : ∀ n, qFactorial (qVar ^ D.d i) n ≠ (0 : RatFunc ℚ) :=
    qFactorial_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i)
  refine stringMap_bijective (b := weightBracket D i) (fun k x hx => E_mem_weightLine i k hx)
    (fun k x hx => F_mem_weightLine i k hx) (fun k x hx => E_F_weightLine i k hx)
    (weightBracket_sum_eq_zero i) (fun x => ?_) hfac (iSupIndep_weightLine i)
    (iSup_weightLine i h.1) (fun x => ?_)
  · obtain ⟨m, hm⟩ := (h.2 i x).2
    exact ⟨m, by rw [actionMap_pow]; exact hm⟩
  · obtain ⟨m, hm⟩ := (h.2 i x).1
    exact ⟨m, by rw [actionMap_pow]; exact hm⟩

variable {n : I → ℕ}

lemma opE_pow_opK_eq_zero (γ : I →₀ ℤ) :
    ∀ (m : ℕ) (x : NegativeHalf D), (opE D (fun l => (n l : ℤ)) i ^ m) x = 0 →
      (opE D (fun l => (n l : ℤ)) i ^ m) (opK D (fun l => (n l : ℤ)) γ x) = 0
  | 0, x, hx => by rw [show x = 0 from hx]; simp
  | m + 1, x, hx => by
    rw [pow_succ, Module.End.mul_apply] at hx ⊢
    have h := LinearMap.congr_fun (opK_opE (n := fun l => (n l : ℤ)) γ i) x
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    have := opE_pow_opK_eq_zero γ m _ hx
    rw [h, map_smul, smul_eq_zero] at this
    exact this.resolve_left (Units.ne_zero _)

lemma exists_opE_pow_eq_zero (x : NegativeHalf D) :
    ∃ m, (opE D (fun l => (n l : ℤ)) i ^ m) x = 0 := by
  classical
  set e := opE D (fun l => (n l : ℤ)) i with he
  induction x using NegativeHalf.induction_left with
  | one => exact ⟨1, by simp [he, opE_one]⟩
  | theta l x ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, ?_⟩
    induction m generalizing x with
    | zero => rw [show x = 0 from hm, mul_zero, map_zero]
    | succ m ih =>
      have hex : (e ^ m) (e x) = 0 := by rwa [pow_succ, Module.End.mul_apply] at hm
      rw [pow_succ, Module.End.mul_apply, he, opE_theta_mul, ← he, map_add, ih (e x) hex,
        zero_add]
      split_ifs
      · rw [map_smul, map_sub, opE_pow_opK_eq_zero i _ _ _ hm,
          opE_pow_opK_eq_zero i _ _ _ hm, sub_zero, smul_zero]
      · exact map_zero _
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, add_comm a b, pow_add, Module.End.mul_apply, ha, map_zero, zero_add, ← pow_add,
      add_comm b a, pow_add, Module.End.mul_apply, hb, map_zero]
  | smul c x hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [map_smul, ha, smul_zero]⟩

lemma F_pow_F_smul_eq_zero {l : I} (h : i ≠ l) :
    ∀ (m : ℕ) (v : V), (F i : QuantumGroup D.rootLattice qVar) ^ m • v = 0 →
      (F i : QuantumGroup D.rootLattice qVar) ^ (m * (1 - D.a i l).toNat) •
        (F l : QuantumGroup D.rootLattice qVar) • v = 0
  | 0, v, hv => by rw [pow_zero, one_smul] at hv; simp [hv]
  | m + 1, v, hv => by
    have hs := congrArg (· • v) (quantumSerre_F (R := D.rootLattice) (q := qVar) h)
    simp only [CartanDatum.quantumSerre, Finset.sum_smul, zero_smul] at hs
    have hr : 0 < (1 - D.a i l).toNat := by have := D.a_nonpos h; omega
    have ih := F_pow_F_smul_eq_zero h m
    generalize (1 - D.a i l).toNat = r at hs hr ih
    rw [Finset.sum_range_succ'] at hs
    simp only [pow_zero, mul_one, Nat.sub_zero, qBinom_zero_right, one_smul] at hs
    rw [Nat.succ_mul, pow_add, mul_smul, ← mul_smul ((F i : QuantumGroup D.rootLattice qVar) ^ r),
      eq_neg_of_add_eq_zero_right hs, smul_neg, Finset.smul_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hsv : (F i : QuantumGroup D.rootLattice qVar) ^ m •
        ((F i : QuantumGroup D.rootLattice qVar) ^ (s + 1) • v) = 0 := by
      rw [← mul_smul, ← pow_add, show m + (s + 1) = s + (m + 1) by omega, pow_add, mul_smul, hv,
        smul_zero]
    rw [smul_assoc, smul_comm _ (_ : RatFunc ℚ), mul_smul, mul_smul,
      mul_smul (_ ^ (r - (s + 1)))]
    rw [← mul_smul ((F i : QuantumGroup D.rootLattice qVar) ^ (m * r))
        ((F i : QuantumGroup D.rootLattice qVar) ^ (r - (s + 1))),
      ← pow_add, show m * r + (r - (s + 1)) = (r - (s + 1)) + m * r from add_comm _ _,
      pow_add (F i : QuantumGroup D.rootLattice qVar) (r - (s + 1)), mul_smul, ih _ hsv, smul_zero,
      smul_zero, smul_zero]

variable (D n) in
/-- `V(λ)` is integrable. -/
lemma highestWeightModule_isIntegrable : IsIntegrable D qVar (HighestWeightModule D n) := by
  refine ⟨Submodule.eq_top_iff'.2 fun v => ?_, fun i v => ?_⟩
  · obtain ⟨x, rfl⟩ := projHighestWeight_surjective v
    induction x using NegativeHalf.induction_left with
    | one =>
      rw [projHighestWeight_one]
      exact Submodule.mem_iSup_of_mem (fun j => (n j : ℤ))
        (mem_weightSpace.2 fun j => Ki_smul_highestWeightVector j)
    | theta l x ih =>
      rw [projHighestWeight_theta_mul]
      refine Submodule.iSup_induction (motive := fun w =>
        (F l : QuantumGroup D.rootLattice qVar) • w ∈ ⨆ μ, weightSpace D qVar _ μ) _ ih
        (fun μ w hw => Submodule.mem_iSup_of_mem (fun j => μ j + -D.a j l)
          (mem_weightSpace.2 fun j => ?_)) (by simp) fun a b ha hb => ?_
      · rw [← mul_smul, Ki_mul_F, smul_assoc, mul_smul, mem_weightSpace.1 hw j,
          smul_comm (F l : QuantumGroup _ _), smul_smul, ← Units.val_mul, ← zpow_add, add_comm]
      · rw [smul_add]; exact add_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  · obtain ⟨x, rfl⟩ := projHighestWeight_surjective v
    constructor
    · obtain ⟨m, hm⟩ := exists_opE_pow_eq_zero (n := n) i x
      refine ⟨m, ?_⟩
      rw [← projHighestWeight_action, map_pow, action_E, hm, map_zero]
    · induction x using NegativeHalf.induction_left with
      | one => exact ⟨n i + 1, by simp⟩
      | theta l x ih =>
        obtain ⟨m, hm⟩ := ih
        rw [projHighestWeight_theta_mul]
        rcases eq_or_ne i l with rfl | h
        · exact ⟨m, by rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, hm, smul_zero]⟩
        · exact ⟨_, F_pow_F_smul_eq_zero i h m _ hm⟩
      | add a b ha hb =>
        obtain ⟨p, hp⟩ := ha
        obtain ⟨r, hr⟩ := hb
        refine ⟨p + r, ?_⟩
        rw [map_add, smul_add, add_comm p r, pow_add, mul_smul, hp, smul_zero, zero_add,
          ← pow_add, add_comm r p, pow_add, mul_smul, hr, smul_zero]
      | smul c a ha =>
        obtain ⟨p, hp⟩ := ha
        exact ⟨p, by rw [map_smul, smul_comm, hp, smul_zero]⟩

end QuantumGroup

end Canon
