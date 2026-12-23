import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.TiltingFour.Raising

/-!
# Homology of `E` on modules with a Weyl filtration

At `ζ² = -1` every cycle of `E` on the Weyl module of highest weight `n` of a weight other than `n`
is a boundary. On a module with a Weyl filtration every cycle of negative weight is a boundary, and
a cycle of weight zero is one as soon as every invariant functional kills it.
-/

noncomputable section

open Canon.CartanDatum (typeA)

namespace Canon.LusztigSpecialisation.FourthRoot

universe u

variable {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

variable (ζ) in
/-- The functionals on a module which turn the action into the counit. -/
def invariantFunctionals (M : Type*) [AddCommGroup M] [Module k M]
    [Module (LusztigSpecialisation (typeA 1) ζ) M] : Submodule k (Module.Dual k M) where
  carrier := {b | ∀ (a : LusztigSpecialisation (typeA 1) ζ) (x : M),
    b (a • x) = Coalgebra.counit (R := k) a * b x}
  add_mem' hb hc a x := by simp [hb a x, hc a x, mul_add]
  zero_mem' a x := by simp
  smul_mem' c b hb a x := by simp [hb a x, mul_left_comm]

variable (ζ) in
/-- Cycles of negative weight are boundaries, and so are cycles of weight zero which all invariant
functionals kill. -/
def HomologyAbove (M : Type*) [AddCommGroup M] [Module k M]
    [Module (LusztigSpecialisation (typeA 1) ζ) M]
    [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) M] : Prop :=
  (∀ μ : Fin 1 → ℤ, μ 0 < 0 → ∀ v ∈ weightSpace (typeA 1) ζ M μ, raising ζ • v = 0 →
    ∃ y, raising ζ • y = v) ∧
  ∀ v ∈ weightSpace (typeA 1) ζ M 0, raising ζ • v = 0 →
    (∀ b ∈ invariantFunctionals ζ M, b v = 0) → ∃ y, raising ζ • y = v

variable {M N : Type u} [AddCommGroup M] [Module k M]
  [Module (LusztigSpecialisation (typeA 1) ζ) M]
  [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) M] [AddCommGroup N] [Module k N]
  [Module (LusztigSpecialisation (typeA 1) ζ) N]
  [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) N]

lemma HomologyAbove.of_equiv (e : M ≃ₗ[LusztigSpecialisation (typeA 1) ζ] N)
    (h : HomologyAbove ζ M) : HomologyAbove ζ N := by
  have key : ∀ v, (∃ y, raising ζ • y = e.symm v) → ∃ y, raising ζ • y = v := fun v ⟨y, hy⟩ =>
    ⟨e y, by rw [← map_smul, hy, e.apply_symm_apply]⟩
  refine ⟨fun μ hμ v hv hEv => key v (h.1 μ hμ _ (map_mem_weightSpace e.symm.toLinearMap hv)
      (by rw [← map_smul, hEv, map_zero])),
    fun v hv hEv hb => key v (h.2 _ (map_mem_weightSpace e.symm.toLinearMap hv)
      (by rw [← map_smul, hEv, map_zero]) fun b hb' => ?_)⟩
  exact hb (b ∘ₗ (e.symm.restrictScalars k).toLinearMap)
    fun a x => by simpa using hb' a (e.symm x)

section Weyl

variable {n : Fin 1 → ℕ}

variable (ζ n) in
/-- The vector `F^(r) v_n`. -/
abbrev lowered (r : ℕ) : WeylModule (typeA 1) ζ n :=
  ofForm (typeA 1) ζ (lusztigForm.dividedF (typeA 1) 0 r) • weylVector (typeA 1) ζ n

lemma raising_smul_dividedF (r : ℕ) (hr : r + 1 ≤ n 0) :
    raising ζ • lowered ζ n (r + 1) = qBinom ζ (n 0 - r) 1 • lowered ζ n r := by
  have hv : weylVector (typeA 1) ζ n ∈
      weightSpace (typeA 1) ζ (WeylModule (typeA 1) ζ n) fun _ => (n 0 : ℤ) :=
    mem_weightSpace_nat weylVector_mem_weightSpace
  rw [raising, dividedE_dividedF_smul (i := 0) hv
    (fun r hr => dividedE_smul_weylVector 0 hr), if_pos (by omega), Nat.add_sub_cancel,
    show (n 0 : ℤ) + ((1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = ((n 0 - r : ℕ) : ℤ) by omega,
    qChoose_natCast, show (typeA 1).d 0 = 1 from rfl, pow_one]

variable (hζ : (ζ : k) ^ 2 = -1)
include hζ

/-- A cycle of a weight other than the highest one is a boundary. -/
lemma exists_raising_eq_weylModule {μ : Fin 1 → ℤ} (hμ : μ 0 ≠ n 0)
    {x : WeylModule (typeA 1) ζ n} (hx : x ∈ weightSpace (typeA 1) ζ _ μ)
    (hEx : raising ζ • x = 0) :
    ∃ y ∈ weightSpace (typeA 1) ζ (WeylModule (typeA 1) ζ n) (μ - 2), raising ζ • y = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, zero_mem _, smul_zero _⟩
  obtain ⟨r, hr, hμr⟩ := exists_weight_weylModule (D := typeA 1) (ζ := ζ) (n := n) (0 : Fin 1)
    (μ := μ) fun hb => hx0 (by rw [hb] at hx; exact (Submodule.mem_bot k).1 hx)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hμ (by
    subst h; simpa using hμr)
  have hFmem : ∀ t : ℕ, lowered ζ n t ∈ weightSpace (typeA 1) ζ (WeylModule (typeA 1) ζ n)
      fun _ => (n 0 : ℤ) - 2 * (t : ℤ) := fun (t : ℕ) =>
    dividedF_smul_mem_weightSpace 0 (mem_weightSpace_nat (i := 0) weylVector_mem_weightSpace) t
  have hμ' : μ = fun _ => (n 0 : ℤ) - 2 * ((s + 1 : ℕ) : ℤ) :=
    funext fun j => by rw [Subsingleton.elim j 0]; exact hμr
  have := finite_weylModule (D := typeA 1) (n := n) ζ (0 : Fin 1)
  obtain ⟨u, -, hzero, hfix⟩ :=
    (isTypeOne_weylModule (D := typeA 1) (ζ := ζ) (n := n)).exists_projection μ
  obtain ⟨c, rfl⟩ : ∃ c : k, c • lowered ζ n (s + 1) = x := by
    obtain ⟨f, hf⟩ := Submodule.mem_span_range_iff_exists_fun k |>.1
      ((span_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ) (n := n) (0 : Fin 1)).ge
        (Submodule.mem_top (x := x)))
    refine ⟨f ⟨s + 1, by omega⟩, ?_⟩
    conv_rhs => rw [← hfix _ x hx, ← hf, Finset.smul_sum]
    rw [Finset.sum_eq_single (⟨s + 1, by omega⟩ : Fin (n 0 + 1)) (fun t _ ht => ?_)
      (by simp), smul_comm u, hfix _ _ (hμ' ▸ hFmem (s + 1))]
    rw [smul_comm u, hzero _ (fun e => ht (Fin.ext ?_)) _ (hFmem t), smul_zero]
    have := congrFun e 0
    rw [hμr] at this
    show (t : ℕ) = s + 1
    omega
  rw [smul_comm, raising_smul_dividedF s hr, smul_smul] at hEx
  by_cases h0 : qBinom ζ (n 0 - s) 1 = (0 : k)
  · have hev := (qBinom_one_eq_zero_iff hζ _).1 h0
    have hs2 : s + 2 ≤ n 0 := by
      by_contra h
      rw [show n 0 - s = 1 by omega] at hev
      exact Nat.not_even_one hev
    have h1 : qBinom ζ (n 0 - (s + 1)) 1 ≠ (0 : k) := fun h1 => by
      have := (qBinom_one_eq_zero_iff hζ _).1 h1
      rw [show n 0 - s = n 0 - (s + 1) + 1 by omega, Nat.even_add_one] at hev
      exact hev this
    refine ⟨(c * (qBinom ζ (n 0 - (s + 1)) 1)⁻¹) • lowered ζ n (s + 1 + 1),
      Submodule.smul_mem _ _ ?_, ?_⟩
    · rw [show μ - 2 = fun _ => (n 0 : ℤ) - 2 * ((s + 1 + 1 : ℕ) : ℤ) from funext fun j => by
        rw [Subsingleton.elim j 0, Pi.sub_apply, hμr]; simp; ring]
      exact hFmem _
    · rw [smul_comm, raising_smul_dividedF (s + 1) hs2, smul_smul, mul_assoc, inv_mul_cancel₀ h1,
        mul_one]
  · refine absurd ?_ hx0
    rcases smul_eq_zero.1 hEx with h | h
    · rw [(mul_eq_zero.1 h).resolve_right h0, zero_smul]
    · exact absurd h (dividedF_smul_weylVector_ne_zero 0 (by omega))

end Weyl

section Extension

variable [FiniteDimensional k M] {n : Fin 1 → ℕ}
  (q : M →ₗ[LusztigSpecialisation (typeA 1) ζ] WeylModule (typeA 1) ζ n)

/-- An invariant functional on the kernel of a map onto a Weyl module extends, for a module of
type 1: an extension of a Weyl module by the trivial module splits. -/
lemma exists_extend_invariant (hM : IsTypeOne (typeA 1) ζ M) (hq : Function.Surjective q)
    {b : Module.Dual k (LinearMap.ker q)} (hb : b ∈ invariantFunctionals ζ (LinearMap.ker q)) :
    ∃ b' ∈ invariantFunctionals ζ M, ∀ x : LinearMap.ker q, b' x = b x := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, zero_mem _, fun _ => rfl⟩
  obtain ⟨s₁, hs₁⟩ := DFunLike.ne_iff.1 hb0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, b s₀ = 1 := ⟨(b s₁)⁻¹ • s₁, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hs₁]⟩
  let K : Submodule (LusztigSpecialisation (typeA 1) ζ) (LinearMap.ker q) :=
    { LinearMap.ker b with
      smul_mem' := fun a x hx => by
        change b (a • x) = 0
        rw [hb, show b x = 0 from hx, mul_zero] }
  let K' := K.map (LinearMap.ker q).subtype
  have hK' : K' ≤ LinearMap.ker q := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  let z : M ⧸ K' := Submodule.Quotient.mk (s₀ : M)
  have hline : ∀ x : LinearMap.ker q, (Submodule.Quotient.mk (x : M) : M ⧸ K') = b x • z := by
    intro x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact ⟨x - b x • s₀, show b _ = 0 by simp [hs₀], rfl⟩
  have hz0 : z ≠ 0 := fun h => by
    obtain ⟨x, hx, hxs⟩ := (Submodule.Quotient.mk_eq_zero K').1 h
    rw [show x = s₀ from Subtype.ext hxs] at hx
    exact one_ne_zero (hs₀.symm.trans hx)
  have hz : ∀ a : LusztigSpecialisation (typeA 1) ζ, a • z = Coalgebra.counit (R := k) a • z :=
    fun a => by rw [← Submodule.Quotient.mk_smul, ← Submodule.coe_smul, hline, hb, hs₀, mul_one]
  have hmk : ∀ y : M ⧸ K', K'.liftQ q hK' y = 0 → ∃ c : k, y = c • z := fun y hy => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨_, hline ⟨x, hy⟩⟩
  obtain ⟨w, hw, hwn⟩ := hM.exists_preimage q hq
    (weylVector_mem_weightSpace (D := typeA 1) (ζ := ζ) (n := n))
  have hw' : (Submodule.Quotient.mk w : M ⧸ K') ∈ weightSpace (typeA 1) ζ _ fun l => (n l : ℤ) :=
    map_mem_weightSpace K'.mkQ hw
  have hE : ∀ r, r ≠ 0 → ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 r) •
      (Submodule.Quotient.mk w : M ⧸ K') = 0 := fun r hr => by
    obtain ⟨c, hc⟩ := hmk (ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 r) •
        (Submodule.Quotient.mk w : M ⧸ K')) (by
      rw [map_smul, Submodule.liftQ_apply, hwn, dividedE_smul_weylVector 0 hr])
    refine Submodule.disjoint_def.1 (iSupIndep_weightSpace.pairwiseDisjoint
      (i := fun j => (n j : ℤ) + 2 * (r : ℤ)) (j := (0 : Fin 1 → ℤ)) fun e => ?_) _
      (dividedE_smul_mem_weightSpace 0 hw' r)
      (hc ▸ Submodule.smul_mem _ _ (mem_weightSpace_zero_of_counit hz))
    have := congrFun e 0
    simp only [Pi.zero_apply] at this
    omega
  let S := weylDesc hw' hE
  have hqS : ∀ x, K'.liftQ q hK' (S x) = x := fun x => by
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
    rw [WeylModule.mk_eq_smul, map_smul, weylDesc_weylVector, map_smul, Submodule.liftQ_apply, hwn]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hz0
  let r : M →ₗ[LusztigSpecialisation (typeA 1) ζ] M ⧸ K' := K'.mkQ - S ∘ₗ q
  have hr : ∀ x, ∃ c : k, r x = c • z := fun x => hmk _ (by
    simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hqS, Submodule.mkQ_apply,
      Submodule.liftQ_apply, sub_self])
  refine ⟨(φ z)⁻¹ • φ ∘ₗ r.restrictScalars k, fun a x => ?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := hr x
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      map_smul r, hc, smul_comm a c, hz, map_smul, smul_eq_mul]
    ring
  · have : r x = b x • z := by simp [r, hline]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, this,
      map_smul, smul_eq_mul]
    field_simp

variable (hζ : (ζ : k) ^ 2 = -1)
include hζ

/-- The property passes from the kernel of a map onto a Weyl module to the module. -/
lemma HomologyAbove.of_surjective (hM : IsTypeOne (typeA 1) ζ M) (hq : Function.Surjective q)
    (hU : HomologyAbove ζ (LinearMap.ker q)) : HomologyAbove ζ M := by
  have step : ∀ μ : Fin 1 → ℤ, ∀ v ∈ weightSpace (typeA 1) ζ M μ, raising ζ • v = 0 →
      (μ 0 ≠ n 0 ∨ q v = 0) →
      ∃ (y : M) (u : LinearMap.ker q), (u : M) = v - raising ζ • y ∧
        u ∈ weightSpace (typeA 1) ζ (LinearMap.ker q) μ ∧ raising ζ • u = 0 := by
    intro μ v hv hEv hcase
    obtain ⟨x, hx, hxv⟩ : ∃ x ∈ weightSpace (typeA 1) ζ (WeylModule (typeA 1) ζ n) (μ - 2),
        raising ζ • x = q v := by
      rcases hcase with h | h
      · exact exists_raising_eq_weylModule hζ h (map_mem_weightSpace q hv)
          (by rw [← map_smul, hEv, map_zero])
      · exact ⟨0, zero_mem _, by rw [smul_zero, h]⟩
    obtain ⟨y, hy, rfl⟩ := hM.exists_preimage q hq hx
    refine ⟨y, ⟨v - raising ζ • y, by simp [hxv]⟩, rfl, (mem_weightSpace_submodule _).2 ?_,
      Subtype.ext ?_⟩
    · have := raising_smul_mem hy
      rw [sub_add_cancel] at this
      exact sub_mem hv this
    · simp [smul_sub, hEv, ← mul_smul, raising_mul_raising hζ]
  refine ⟨fun μ hμ v hv hEv => ?_, fun v hv hEv hb => ?_⟩
  · obtain ⟨y, u, hu, huw, hEu⟩ := step μ v hv hEv (Or.inl (by omega))
    obtain ⟨z, hz⟩ := hU.1 μ hμ u huw hEu
    exact ⟨y + z, by rw [smul_add, ← Submodule.coe_smul, hz, hu, add_sub_cancel]⟩
  · have hqv : (0 : Fin 1 → ℤ) 0 ≠ n 0 ∨ q v = 0 := by
      refine or_iff_not_imp_left.2 fun h0 => ?_
      obtain rfl : n = 0 := funext fun j => by
        rw [Subsingleton.elim j 0]
        have h0' := not_not.1 h0
        simp only [Pi.zero_apply] at h0' ⊢
        omega
      refine weylModuleZeroEquiv.injective ((hb ((weylModuleZeroEquiv (D := typeA 1)
        (ζ := ζ)).toLinearMap ∘ₗ q.restrictScalars k) fun a x => ?_).trans (map_zero _).symm)
      simp [weylZero_smul]
    obtain ⟨y, u, hu, huw, hEu⟩ := step 0 v hv hEv hqv
    obtain ⟨z, hz⟩ := hU.2 u huw hEu fun b hb' => by
      obtain ⟨b', hb'', e⟩ := exists_extend_invariant q hM hq hb'
      rw [← e u, hu, map_sub, hb'' (raising ζ) y, counit_raising, zero_mul, sub_zero, hb b' hb'']
    exact ⟨y + z, by rw [smul_add, ← Submodule.coe_smul, hz, hu, add_sub_cancel]⟩

/-- A module of type 1 with a Weyl filtration has homology only in weights above zero, and that of
weight zero is seen by invariant functionals. -/
theorem homologyAbove_of_hasWeylFiltration (hM : IsTypeOne (typeA 1) ζ M)
    (hW : HasWeylFiltration (typeA 1) ζ M) : HomologyAbove ζ M := by
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  suffices h : ∀ j, HomologyAbove ζ ↥(S j) from
    ((h (Fin.last m)).of_equiv (LinearEquiv.ofTop _ hm))
  intro j
  induction j using Fin.induction with
  | zero =>
    have : Subsingleton ↥(S 0) := by rw [h0]; infer_instance
    exact ⟨fun _ _ v _ _ => ⟨0, Subsingleton.elim _ _⟩, fun v _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    obtain ⟨hle, n, ⟨e⟩⟩ := hS j
    let q : ↥(S j.succ) →ₗ[LusztigSpecialisation (typeA 1) ζ] WeylModule (typeA 1) ζ n :=
      e.toLinearMap ∘ₗ ((S j.castSucc).submoduleOf (S j.succ)).mkQ
    have hker : LinearMap.ker q = (S j.castSucc).submoduleOf (S j.succ) := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, ← LinearMap.ker, Submodule.ker_mkQ]
    have : FiniteDimensional k ↥(S j.succ) :=
      inferInstanceAs (FiniteDimensional k ↥((S j.succ).restrictScalars k))
    exact HomologyAbove.of_surjective q hζ (hM.submodule _)
      (e.surjective.comp (Submodule.mkQ_surjective _))
      (ih.of_equiv ((Submodule.submoduleOfEquivOfLe hle).symm.trans
        (LinearEquiv.ofEq _ _ hker.symm)))

end Extension

end Canon.LusztigSpecialisation.FourthRoot

end
