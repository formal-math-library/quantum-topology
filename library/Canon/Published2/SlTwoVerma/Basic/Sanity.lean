import Canon.Lemmas.Links2.SlTwoVerma.Basis
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Published2.SlTwoVerma.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for the Verma modules of quantum `𝔰𝔩₂`

The module is universal among those with a vector of the given weight that `E` kills, and it has the
basis `v, F v, F² v, …`. For a power `s` of `q` it is the Verma module of the quantum group of the
Cartan datum of `𝔰𝔩₂`. If `q` is not a root of unity, it is irreducible for a negative exponent, and
for a natural number `n` it has an irreducible quotient of dimension `n + 1`.
-/

namespace Published2.SlTwoVerma.BasicTests

open QuantumGroup

variable {k : Type*} [Field k] (q s : kˣ)

/-- Property. The highest weight vector generates the module. -/
theorem span_vac :
    Submodule.span (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) {vac q s} = ⊤ := by
  rw [eq_top_iff]
  rintro m -
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact Submodule.mem_span_singleton.2 ⟨u, congrArg Submodule.Quotient.mk (mul_one u)⟩

/-- Property. The Verma module is universal among the modules with a vector `v` for which `E v = 0`
and `K v = s v`. -/
theorem existsUnique_hom {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V] {v : V}
    (hE : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v = 0)
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) :
    ∃! f : VermaModule q s →ₗ[Uq k q (RootDatum.rootLattice CartanDatum.slTwo)] V,
      f (vac q s) = v := by
  obtain ⟨f, hf⟩ := exists_hom q s hE hK
  refine ⟨f, hf, fun g hg => LinearMap.ext_on (span_vac q s) ?_⟩
  rintro _ rfl
  exact hg.trans hf.symm

/-- Property. For `s = q ^ n` this is the Verma module of the weight `n` of the quantum group of the
Cartan datum of `𝔰𝔩₂`. -/
theorem exists_equiv_vermaModule (n : ℤ) :
    ∃ e : VermaModule q (q ^ n) ≃ₗ[Uq k q (RootDatum.rootLattice CartanDatum.slTwo)]
        VermaModuleB q (RootDatum.rootLattice CartanDatum.slTwo)
          (CartanDatum.slTwo.weight fun _ => n),
      e (vac q (q ^ n)) = vermaVac q _ _ := by
  have hw (m : ℤ) : CartanDatum.slTwo.weight (fun _ => n) (Finsupp.single 0 m) = m * n := by
    simp [CartanDatum.weight, GenericVerma.slTwo_d]
  have hK (μ : Fin 1 →₀ ℤ) : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) μ • vac q (q ^ n) =
      ((q ^ CartanDatum.slTwo.weight (fun _ => n) μ : kˣ) : k) • vac q (q ^ n) := by
    have hμ : μ ∈ AddSubgroup.closure _ :=
      (addSubgroup_closure_range_single_one (Fin 1)).symm ▸ AddSubgroup.mem_top μ
    induction hμ using AddSubgroup.closure_induction with
    | mem μ h =>
      obtain ⟨i, rfl⟩ := h
      rw [Subsingleton.elim i 0, K_smul_vac, hw, one_mul]
    | zero => rw [Uq.K_zero, map_zero, zpow_zero, Units.val_one, one_smul, one_smul]
    | add μ ν _ _ h h' =>
      rw [← Uq.K_mul_K, mul_smul, h', smul_algebra_smul_comm, h, smul_smul, map_add, zpow_add,
        Units.val_mul, mul_comm]
    | neg μ _ h =>
      have h1 := congrArg (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-μ) • ·) h
      beta_reduce at h1
      rw [← mul_smul, Uq.K_neg_mul_K, one_smul, smul_algebra_smul_comm] at h1
      conv_rhs => rw [h1]
      rw [smul_smul, map_neg, zpow_neg, Units.inv_mul, one_smul]
  obtain ⟨f, hf⟩ := exists_hom q (q ^ n)
    (E_smul_vermaVac q (RootDatum.rootLattice CartanDatum.slTwo)
      (CartanDatum.slTwo.weight fun _ => n) 0)
    (by rw [K_smul_vermaVac, hw, one_mul])
  let g := VermaModuleB.lift q (RootDatum.rootLattice CartanDatum.slTwo)
    (CartanDatum.slTwo.weight fun _ => n) (vac q (q ^ n))
    (fun i => Subsingleton.elim i 0 ▸ E_smul_vac q (q ^ n)) hK
  have hg : g (vermaVac q _ _) = vac q (q ^ n) := VermaModuleB.lift_vermaVac
  refine ⟨LinearEquiv.ofLinearMap f g (VermaModuleB.hom_ext ?_)
    (LinearMap.ext_on (span_vac q _) ?_), hf⟩
  · exact (congrArg f hg).trans hf
  · rintro _ rfl
    exact (congrArg g hf).trans hg

/-- Property. The operator `E` kills the highest weight vector, and `K` multiplies it by `s`. -/
theorem smul_vac : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • vac q s = 0 ∧
    Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • vac q s =
      (s : k) • vac q s :=
  ⟨E_smul_vac q s, K_smul_vac q s⟩

/-- Property. The vectors `v, F v, F² v, …` are linearly independent and span the module. -/
theorem linearIndependent_and_span :
    (LinearIndependent k fun j : ℕ =>
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) ∧
      Submodule.span k (Set.range fun j : ℕ =>
        Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) = ⊤ :=
  ⟨linearIndependent_F_pow_smul_vac q s, span_F_pow_smul_vac q s⟩

/-- The basis `F^j v`. -/
private noncomputable def fBasis : Module.Basis ℕ k (VermaModule q s) :=
  Module.Basis.mk (linearIndependent_F_pow_smul_vac q s) (span_F_pow_smul_vac q s).ge

private theorem fBasis_apply (j : ℕ) :
    fBasis q s j = Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s :=
  Module.Basis.mk_apply _ _ j

private theorem fBasis_zero : fBasis q s 0 = vac q s := by rw [fBasis_apply, pow_zero, one_smul]

/-- The coordinates of `E m`. -/
private theorem repr_E_smul (i : ℕ) (m : VermaModule q s) :
    (fBasis q s).repr (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • m) i =
      GenericVerma.lowerCoeff q s i * (fBasis q s).repr m (i + 1) := by
  have h1 : Finsupp.lapply i ∘ₗ (fBasis q s).repr.toLinearMap ∘ₗ Algebra.lsmul k k (VermaModule q s)
      (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0) =
      GenericVerma.lowerCoeff q s i • Finsupp.lapply (i + 1) ∘ₗ (fBasis q s).repr.toLinearMap := by
    refine (fBasis q s).ext fun j => ?_
    change (fBasis q s).repr
        (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • fBasis q s j) i =
      GenericVerma.lowerCoeff q s i * (fBasis q s).repr (fBasis q s j) (i + 1)
    cases j with
    | zero => rw [fBasis_zero, E_smul_vac, ← fBasis_zero, Module.Basis.repr_self]; simp
    | succ j =>
      rw [fBasis_apply q s (j + 1), E_smul_F_pow_succ q s (E_smul_vac q s) (K_smul_vac q s),
        ← fBasis_apply, ← fBasis_apply, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      by_cases hij : j = i <;> simp [hij]
  exact LinearMap.congr_fun h1 m

/-- A submodule contains the highest weight vector if it contains a combination of `F^j v` with
`j ≤ d` that is not zero and `E` kills none of these vectors except `v`. -/
private theorem vac_mem {N : Submodule (Uq k q (RootDatum.rootLattice CartanDatum.slTwo))
    (VermaModule q s)} (d : ℕ) (h : ∀ j < d, GenericVerma.lowerCoeff q s j ≠ 0) :
    ∀ m ∈ N, m ≠ 0 → (∀ i, d < i → (fBasis q s).repr m i = 0) → vac q s ∈ N := by
  induction d with
  | zero =>
    intro m hm h0 hd
    have h1 : m = (fBasis q s).repr m 0 • vac q s := by
      refine (fBasis q s).repr.injective (Finsupp.ext fun i => ?_)
      rw [map_smul, ← fBasis_zero, Module.Basis.repr_self]
      cases i with
      | zero => simp
      | succ i => simp [hd]
    have h2 : (fBasis q s).repr m 0 ≠ 0 := fun h => h0 (by rw [h1, h, zero_smul])
    rw [h1] at hm
    have h3 := N.smul_of_tower_mem ((fBasis q s).repr m 0)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  | succ d ih =>
    intro m hm h0 hd
    have ih := ih fun j hj => h j (by omega)
    by_cases h1 : (fBasis q s).repr m (d + 1) = 0
    · exact ih m hm h0 fun i hi => (Nat.lt_or_eq_of_le hi).elim (hd i) fun h => h ▸ h1
    · refine ih _ (N.smul_mem (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0) hm)
        (fun h2 => ?_) fun i hi => by rw [repr_E_smul, hd _ (by omega), mul_zero]
      have h3 := repr_E_smul q s d m
      rw [h2, map_zero, Finsupp.zero_apply] at h3
      exact mul_ne_zero (h d (by omega)) h1 h3.symm

/-- If `E` kills `F^(n+1) v`, then the vectors `F^j v` with `j > n` span a submodule. -/
private theorem exists_submodule {n : ℕ} (h : GenericVerma.lowerCoeff q s n = 0) :
    ∃ J : Submodule (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (VermaModule q s),
      J.restrictScalars k = Submodule.span k (fBasis q s '' Set.Ioi n) := by
  obtain ⟨f, hf⟩ := exists_hom q (s * q ^ (-2 * ((n + 1 : ℕ) : ℤ)))
    (v := Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ (n + 1) • vac q s)
    (by rw [E_smul_F_pow_succ q s (E_smul_vac q s) (K_smul_vac q s), h, zero_smul])
    (K_smul_F_pow q s (K_smul_vac q s) (n + 1))
  refine ⟨LinearMap.range f, ?_⟩
  have h1 : (LinearMap.range f).restrictScalars k = LinearMap.range (f.restrictScalars k) := rfl
  rw [h1, LinearMap.range_eq_map, ← span_F_pow_smul_vac, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j + (n + 1), Set.mem_Ioi.2 (by omega), ?_⟩
    change _ = f (_ • _)
    rw [map_smul, hf, fBasis_apply, pow_add, mul_smul]
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (Set.mem_Ioi.1 hj)
    refine ⟨i, ?_⟩
    change f (_ • _) = _
    rw [map_smul, hf, fBasis_apply, ← mul_smul, ← pow_add]
    congr 2
    omega

/-- For `q` not a root of unity, `E` kills `F^(j+1) v` in the module of the weight `q ^ n` only for
`j = n`. -/
private theorem lowerCoeff_ne_zero {q : kˣ} (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) {n : ℤ} {j : ℕ}
    (h : n ≠ j) : GenericVerma.lowerCoeff q (q ^ n) j ≠ 0 := by
  have h0 (m : ℤ) (hm : m ≠ 0) : ((q ^ m : kˣ) : k) - ((q ^ (-m) : kˣ) : k) ≠ 0 := fun h => by
    have h1 : q ^ m = q ^ (-m) := Units.ext (sub_eq_zero.1 h)
    have h2 := hq (m + m) (by
      rw [zpow_add]
      nth_rw 2 [h1]
      rw [← zpow_add, add_neg_cancel, zpow_zero])
    omega
  have h1 : q ^ n * q ^ (-(j : ℤ)) = q ^ (n - j) := by rw [← zpow_add, sub_eq_add_neg]
  have h2 : (q ^ n)⁻¹ * q ^ (j : ℤ) = q ^ (-(n - j)) := by
    rw [← zpow_neg, ← zpow_add]
    congr 1
    ring
  have h3 : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by simpa using h0 1 one_ne_zero
  rw [GenericVerma.lowerCoeff, ← Units.val_mul, ← Units.val_mul, h1, h2]
  refine div_ne_zero (mul_ne_zero (fun h4 => h0 (j + 1) (by omega) ?_) (h0 _ (by omega))) h3
  rw [← sub_inv_mul_qInt, h4, mul_zero]

/-- Example. If `q` is not a root of unity, the module of the highest weight `q ^ n` is irreducible
for every negative integer `n`. -/
theorem isSimpleModule_zpow {q : kˣ} (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) {n : ℤ} (hn : n < 0) :
    IsSimpleModule (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (VermaModule q (q ^ n)) := by
  have := (fBasis q (q ^ n)).repr.toEquiv.nontrivial
  refine { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun hN => ?_ }
  obtain ⟨m, hm, h0⟩ := N.ne_bot_iff.1 hN
  rw [← top_le_iff, ← span_vac, Submodule.span_singleton_le_iff_mem]
  exact vac_mem q (q ^ n) (((fBasis q (q ^ n)).repr m).support.sup id)
    (fun j _ => lowerCoeff_ne_zero hq (by omega)) m hm h0 fun i hi => by
      by_contra h1
      exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h1)) (not_le.2 hi)

/-- Example. If `q` is not a root of unity and `n` is a natural number, the vectors `F^j v` with
`j > n` span a submodule of the module of the highest weight `q ^ n`. The quotient is irreducible of
dimension `n + 1`. -/
theorem exists_isSimpleModule_quotient {q : kˣ} (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (n : ℕ) :
    ∃ J : Submodule (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (VermaModule q (q ^ n)),
      J.restrictScalars k = Submodule.span k ((fun j : ℕ =>
        Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q (q ^ n)) '' Set.Ioi n) ∧
      IsSimpleModule (Uq k q (RootDatum.rootLattice CartanDatum.slTwo))
        (VermaModule q (q ^ n) ⧸ J) ∧
      Module.finrank k (VermaModule q (q ^ n) ⧸ J) = n + 1 := by
  obtain ⟨J, hJ⟩ := exists_submodule q (q ^ n) (n := n) (by simp [GenericVerma.lowerCoeff])
  have hb : (fBasis q (q ^ n) : ℕ → VermaModule q (q ^ n)) = fun j : ℕ =>
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q (q ^ n) :=
    funext (fBasis_apply q (q ^ n))
  have hmem (m : VermaModule q (q ^ n)) : m ∈ J ↔ ∀ i ≤ n, (fBasis q (q ^ n)).repr m i = 0 := by
    rw [← Submodule.restrictScalars_mem k, hJ, Module.Basis.mem_span_image]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · by_contra h1
      exact absurd (h (Finsupp.mem_support_iff.2 h1)) (by simpa using hi)
    · by_contra h1
      exact Finsupp.mem_support_iff.1 hi (h i (by simpa using h1))
  refine ⟨J, hb ▸ hJ, ?_, ?_⟩
  · have hv : vac q (q ^ n) ∉ J := fun h => by
      have h1 := (hmem _).1 h 0 n.zero_le
      rw [← fBasis_zero, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
      exact one_ne_zero h1
    have : Nontrivial (VermaModule q (q ^ n) ⧸ J) :=
      ⟨J.mkQ (vac q (q ^ n)), 0, fun h => hv ((Submodule.Quotient.mk_eq_zero J).1 h)⟩
    refine { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun hN => ?_ }
    obtain ⟨x, hx, h0⟩ := N.ne_bot_iff.1 hN
    obtain ⟨m, rfl⟩ := J.mkQ_surjective x
    let m' := (fBasis q (q ^ n)).repr.symm (((fBasis q (q ^ n)).repr m).filter (· ≤ n))
    have hr : (fBasis q (q ^ n)).repr m' = ((fBasis q (q ^ n)).repr m).filter (· ≤ n) :=
      LinearEquiv.apply_symm_apply _ _
    have h1 : m - m' ∈ J := (hmem _).2 fun i hi => by
      rw [map_sub, Finsupp.sub_apply, hr, Finsupp.filter_apply_pos (· ≤ n) _ hi, sub_self]
    have h2 : J.mkQ m' = J.mkQ m := ((Submodule.Quotient.eq J).2 h1).symm
    have h3 : vac q (q ^ n) ∈ N.comap J.mkQ :=
      vac_mem q (q ^ n) n (fun j hj => zpow_natCast q n ▸ lowerCoeff_ne_zero hq (by omega)) m'
        (by rw [Submodule.mem_comap, h2]; exact hx) (fun h => h0 (by rw [← h2, h, map_zero]))
        fun i hi => by rw [hr, Finsupp.filter_apply_neg (· ≤ n) _ (not_le.2 hi)]
    rw [← top_le_iff, ← J.range_mkQ, LinearMap.range_eq_map, Submodule.map_le_iff_le_comap,
      ← span_vac, Submodule.span_singleton_le_iff_mem]
    exact h3
  · let g : VermaModule q (q ^ n) →ₗ[k] Fin (n + 1) → k :=
      LinearMap.pi fun i => Finsupp.lapply (i : ℕ) ∘ₗ (fBasis q (q ^ n)).repr.toLinearMap
    have hg : Function.Surjective g := fun c =>
      ⟨∑ i, c i • fBasis q (q ^ n) i, funext fun i => by
        change (fBasis q (q ^ n)).repr _ (i : ℕ) = _
        simp [Finsupp.single_apply, Fin.val_inj]⟩
    have hk : LinearMap.ker g = J.restrictScalars k := by
      ext m
      rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, hmem, funext_iff]
      exact ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i (by omega)⟩
    rw [← (Submodule.Quotient.restrictScalarsEquiv k J).finrank_eq, ← hk,
      (g.quotKerEquivOfSurjective hg).finrank_eq, Module.finrank_fin_fun]

end Published2.SlTwoVerma.BasicTests
