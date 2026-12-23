/-
The unipotent elements of the adjoint group of a Lie algebra of finite type.
-/
import Canon.Lemmas.RingTheory.DerivationPairingGenerators
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.Torus

/-!
# Exponentials of the two nilradicals

For a Cartan datum of finite type the products of sufficiently many `ad x`, `x` in one nilradical,
vanish, so the unipotent elements are the `exp (ad x)`; they fix each root space up to higher
terms, determine `x` and are permuted by the torus.

* `QuantumGroup.CartanDatum.exists_list_prod_ad_eq_zero`: long products of `ad`s vanish.
* `QuantumGroup.CartanDatum.isNilpotent_ad_of_mem`: the nilradicals consist of `ad`-nilpotent
  elements.
* `QuantumGroup.CartanDatum.expAd_injective`: `exp (ad x)` determines `x`.
* `QuantumGroup.CartanDatum.torusAut_mul_expAd`: the conjugate by a torus element.
-/

noncomputable section

open Canon.SerreAlgebra Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I]

/-- The exponential of `ad x`. -/
def expAd {A : Matrix I I ℤ} (x : Matrix.ToLieAlgebra ℂ A) :
    Module.End ℂ (Matrix.ToLieAlgebra ℂ A) :=
  letI : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ A)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  IsNilpotent.exp (LieAlgebra.ad ℂ _ x)

/-- The exponential as a sum. -/
theorem expAd_eq_sum {A : Matrix I I ℤ} {x : Matrix.ToLieAlgebra ℂ A} {N : ℕ}
    (hx : LieAlgebra.ad ℂ _ x ^ N = 0) :
    expAd x = ∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ _ x ^ k := by
  let : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ A)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  refine (IsNilpotent.exp_eq_sum hx).trans (Finset.sum_congr rfl fun k _ => ?_)
  change algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹ • (LieAlgebra.ad ℂ _ x ^ k) = _
  rw [map_inv₀, map_natCast]

/-- The exponential applied to an element. -/
theorem expAd_apply {A : Matrix I I ℤ} {x : Matrix.ToLieAlgebra ℂ A} {N : ℕ}
    (hx : LieAlgebra.ad ℂ _ x ^ N = 0) (z : Matrix.ToLieAlgebra ℂ A) :
    expAd x z = ∑ k ∈ Finset.range N,
      (k.factorial : ℂ)⁻¹ • (LieAlgebra.ad ℂ _ x ^ k) z := by
  rw [expAd_eq_sum hx, LinearMap.sum_apply]
  rfl

variable (C : CartanDatum I)

/-- The root spaces of weight at least `k`. -/
def degreeFiltration (w : (I →₀ ℤ) →+ ℤ) (k : ℤ) :
    Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  ⨆ (γ : I →₀ ℤ) (_ : k ≤ w γ), C.rootSpace γ

/-- A root space lies in the terms of at most its weight. -/
theorem rootSpace_le_degreeFiltration {w : (I →₀ ℤ) →+ ℤ} {k : ℤ} {γ : I →₀ ℤ}
    (h : k ≤ w γ) : C.rootSpace γ ≤ C.degreeFiltration w k :=
  le_iSup₂ (f := fun γ (_ : k ≤ w γ) => C.rootSpace γ) γ h

/-- The filtration decreases. -/
theorem degreeFiltration_mono (w : (I →₀ ℤ) →+ ℤ) {k l : ℤ} (h : k ≤ l) :
    C.degreeFiltration w l ≤ C.degreeFiltration w k :=
  iSup₂_le fun _ hγ => C.rootSpace_le_degreeFiltration (h.trans hγ)

omit [DecidableEq I] in
/-- A non-negative non-zero degree has positive height. -/
theorem degree_pos {γ : I →₀ ℤ} (h : 0 < γ) : 0 < Finsupp.degree γ := by
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra! hcon
    exact h.ne' (Finsupp.ext hcon)
  rw [Finsupp.degree_apply]
  exact Finset.sum_pos' (fun j _ => h.le j) ⟨i, Finsupp.mem_support_iff.2 hi,
    lt_of_le_of_ne (h.le i) (Ne.symm hi)⟩

variable [Fintype I] (hC : C.IsFiniteType)

include hC

/-- The root spaces are independent. -/
theorem iSupIndep_rootSpace : iSupIndep C.rootSpace :=
  iSupIndep_piece (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)

/-- `ad` is injective. -/
theorem ad_injective :
    Function.Injective (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :=
  fun x y h => sub_eq_zero.1 <| C.eq_zero_of_forall_lie hC fun z => by
    have := LinearMap.congr_fun h z
    rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply] at this
    rw [sub_lie, this, sub_self]

variable {w : (I →₀ ℤ) →+ ℤ} {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
  (hn : n.toSubmodule ≤ C.degreeFiltration w 1)

include hn

/-- An element of positive weight raises the weight. -/
theorem lie_mem_degreeFiltration {x z : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ n) {k : ℤ}
    (hz : z ∈ C.degreeFiltration w k) : ⁅x, z⁆ ∈ C.degreeFiltration w (k + 1) := by
  have hx' := hn hx
  clear hx
  rw [degreeFiltration, iSup_subtype'] at hx' hz
  induction hx' using Submodule.iSup_induction' with
  | mem γ a ha =>
    induction hz using Submodule.iSup_induction' with
    | mem δ c hc =>
      refine C.rootSpace_le_degreeFiltration ?_ (C.lie_mem_rootSpace hC ha hc)
      rw [map_add]
      have := γ.2
      have := δ.2
      omega
    | zero => simp
    | add c d _ _ hc hd => rw [lie_add]; exact add_mem hc hd
  | zero => simp
  | add a c _ _ ha hc => rw [add_lie]; exact add_mem ha hc

/-- A product of `ad`s raises the weight by its length. -/
theorem list_prod_ad_mem_degreeFiltration {l : List (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hl : ∀ x ∈ l, x ∈ n) {k : ℤ} {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ C.degreeFiltration w k) :
    (l.map (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan))).prod z ∈
      C.degreeFiltration w (k + l.length) := by
  induction l with
  | nil => simpa using hz
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LieAlgebra.ad_apply,
      List.length_cons, Nat.cast_succ, ← add_assoc]
    exact C.lie_mem_degreeFiltration hC hn (hl x (List.mem_cons_self ..))
      (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- The products of sufficiently many `ad`s of elements of positive weight vanish. -/
theorem exists_list_prod_ad_eq_zero : ∃ N : ℕ,
    ∀ l : List (Matrix.ToLieAlgebra ℂ C.cartan), (∀ x ∈ l, x ∈ n) → N ≤ l.length →
      (l.map (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan))).prod = 0 := by
  have := C.finiteDimensional_lieAlgebra hC
  have hfin : {γ | C.rootSpace γ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (C.iSupIndep_rootSpace hC)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ γ, C.rootSpace γ ≠ ⊥ → |w γ| ≤ B := by
    obtain ⟨B, hB⟩ := (hfin.image fun γ => (w γ).natAbs).bddAbove
    exact ⟨B, fun γ hγ => by
      have := hB ⟨γ, hγ, rfl⟩
      simp only at this
      exact abs_le.2 ⟨by omega, by omega⟩⟩
  refine ⟨2 * B + 1, fun l hl hlen => LinearMap.ext fun z => ?_⟩
  rw [LinearMap.zero_apply]
  refine C.rootSpace_induction
    (p := fun z => (l.map (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan))).prod z = 0) z
    (fun γ y hy => ?_) (map_zero _) fun a c ha hc => by rw [map_add, ha, hc, add_zero]
  by_cases hγ : C.rootSpace γ = ⊥
  · rw [hγ, Submodule.mem_bot] at hy
    rw [hy, map_zero]
  · have h1 := C.list_prod_ad_mem_degreeFiltration hC hn hl
      (C.rootSpace_le_degreeFiltration le_rfl hy : y ∈ C.degreeFiltration w (w γ))
    have h2 : C.degreeFiltration w (w γ + l.length) = ⊥ := by
      refine iSup₂_eq_bot.2 fun δ hδ => by_contra fun hne => ?_
      have := (abs_le.1 (hB δ hne)).2
      have := (abs_le.1 (hB γ hγ)).1
      omega
    rwa [h2, Submodule.mem_bot] at h1

/-- The elements of positive weight have nilpotent `ad`. -/
theorem exists_ad_pow_eq_zero : ∃ N : ℕ, ∀ x ∈ n,
    LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) x ^ N = 0 := by
  obtain ⟨N, hN⟩ := C.exists_list_prod_ad_eq_zero hC hn
  refine ⟨N, fun x hx => ?_⟩
  simpa [List.map_replicate, List.prod_replicate] using hN (List.replicate N x)
    (fun y hy => List.eq_of_mem_replicate hy ▸ hx) (by simp)

/-- An element of positive weight has nilpotent `ad`. -/
theorem isNilpotent_ad_of_mem {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ n) :
    IsNilpotent (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) x) := by
  obtain ⟨N, hN⟩ := C.exists_ad_pow_eq_zero hC hn
  exact ⟨N, hN x hx⟩

/-- The unipotent elements are the exponentials. -/
theorem isUnipotentElement_iff_exists {u : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)} :
    CartanMatrix.IsUnipotentElement C.cartan n u ↔ ∃ x ∈ n, u = expAd x :=
  ⟨fun ⟨x, hx, _, hu⟩ => ⟨x, hx, hu⟩,
    fun ⟨x, hx, hu⟩ => ⟨x, hx, C.isNilpotent_ad_of_mem hC hn hx, hu⟩⟩

/-- An exponential fixes everything up to higher terms. -/
theorem expAd_sub_mem {x z : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ n) {k : ℤ}
    (hz : z ∈ C.degreeFiltration w k) : expAd x z - z ∈ C.degreeFiltration w (k + 1) := by
  obtain ⟨N, hN⟩ := C.exists_ad_pow_eq_zero hC hn
  rw [expAd_apply (N := N + 1) (by rw [pow_succ, hN x hx, zero_mul]), Finset.sum_range_succ',
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Module.End.one_apply,
    add_sub_cancel_right]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
  have h := C.list_prod_ad_mem_degreeFiltration hC hn
    (l := List.replicate (j + 1) x) (fun y hy => List.eq_of_mem_replicate hy ▸ hx) hz
  rw [List.map_replicate, List.prod_replicate, List.length_replicate] at h
  exact C.degreeFiltration_mono w (by push_cast; omega) h

/-- The exponential determines the element. -/
theorem expAd_injective {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ n) (hy : y ∈ n)
    (h : expAd x = expAd y) : x = y := by
  obtain ⟨N, hN⟩ := C.exists_ad_pow_eq_zero hC hn
  obtain ⟨a, ha⟩ := DerivationPairing.exists_eq_sum_smul_pow (K := ℂ) N
  have hN' : ∀ z ∈ n, LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) z ^ (N + 1) = 0 :=
    fun z hz => by rw [pow_succ, hN z hz, zero_mul]
  refine C.ad_injective hC ?_
  rw [ha _ (hN' x hx), ha _ (hN' y hy), ← expAd_eq_sum (hN' x hx), ← expAd_eq_sum (hN' y hy), h]

/-- A torus element conjugates exponentials to exponentials. -/
theorem torusAut_mul_expAd (c : I → ℂˣ) {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ n)
    (hTx : C.torusAut c x ∈ n) :
    C.torusAut c * expAd x = expAd (C.torusAut c x) * C.torusAut c := by
  obtain ⟨N, hN⟩ := C.exists_ad_pow_eq_zero hC hn
  rw [expAd_eq_sum (hN x hx), expAd_eq_sum (hN _ hTx), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have h1 : SemiconjBy (C.torusAut c) (LieAlgebra.ad ℂ _ x)
      (LieAlgebra.ad ℂ _ (C.torusAut c x)) :=
    LinearMap.ext fun z => C.torusAut_lie c x z
  exact (h1.pow_right k).eq

end QuantumGroup.CartanDatum

end
