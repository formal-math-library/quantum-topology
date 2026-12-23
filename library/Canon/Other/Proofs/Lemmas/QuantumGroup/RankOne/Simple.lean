import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dual
import Canon.Other.Proofs.QuantumGroup.TiltingCategory
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Simple Weyl modules of quantum `sl₂`

If the quantum integers `[1], …, [j]` are non-zero then the Weyl module of weight `j` is simple
and tilting, and two such modules have only scalar maps between them.

## Main results

* `Canon.qNat_eq_zero_iff`: vanishing of quantum integers at a root of unity.
* `Canon.LusztigSpecialisation.rankOneWeyl`: the Weyl module of weight `j` as an object.
* `Canon.LusztigSpecialisation.injective_of_apply_rankOneTop_ne_zero`
* `Canon.LusztigSpecialisation.hom_rankOneWeyl_eq_smul`, `hom_rankOneWeyl_eq_zero`
* `Canon.LusztigSpecialisation.tiltingModules_rankOneWeyl`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon

/-- When `q²` is a primitive `ℓ`th root of unity other than one, `[n]` vanishes exactly at the
multiples of `ℓ`. -/
lemma qNat_eq_zero_iff {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hq : IsPrimitiveRoot (q ^ 2) ℓ) (n : ℕ) : qNat q n = 0 ↔ ℓ ∣ n := by
  have h1 : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun h => by
    refine hq.ne_one (by omega) ?_
    rw [pow_two]
    nth_rw 2 [Units.ext (sub_eq_zero.1 h)]
    exact mul_inv_cancel q
  have key := sub_inv_mul_qNat q n
  have e : (q ^ 2) ^ n = 1 ↔ q ^ (n : ℤ) = q ^ (-(n : ℤ)) := by
    rw [← pow_mul, zpow_neg, zpow_natCast, eq_inv_iff_mul_eq_one, ← pow_add, two_mul]
  rw [← hq.pow_eq_one_iff_dvd, e, ← Units.val_inj, ← sub_eq_zero (a := ((q ^ (n : ℤ) : kˣ) : k)),
    ← key, mul_eq_zero, or_iff_right h1]

/-- `[n; 1] = [n]`. -/
lemma qBinom_one {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : qBinom q n 1 = qNat q n := by
  simpa [qNat_one] using qNat_mul_qBinom q n 0

/-- A Gaussian binomial with non-vanishing quantum integers up to its upper entry is non-zero. -/
lemma qBinom_ne_zero {k : Type*} [Field k] {q : kˣ} {n r : ℕ} (hr : r ≤ n)
    (h : ∀ m < n, qNat q (m + 1) ≠ 0) : qBinom q n r ≠ 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine fun h0 => ?_
  have := qBinom_mul_qFactorial q r b
  rw [h0, zero_mul, zero_mul] at this
  have hF : ∀ m ≤ r + b, qFactorial q m ≠ 0 := by
    intro m hm
    induction m with
    | zero => simp [qFactorial_zero]
    | succ m ih =>
      rw [qFactorial_succ]
      exact mul_ne_zero (ih (by omega)) (h m (by omega))
  exact hF _ le_rfl this.symm

namespace LusztigSpecialisation

open CartanDatum (typeA)
open lusztigForm (dividedE dividedF)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

omit [CharZero k] in
/-- Below the order of `ζ²` the quantum integers do not vanish. -/
lemma qNat_succ_ne_zero_of_isPrimitiveRoot {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hq : IsPrimitiveRoot (ζ ^ 2) ℓ) :
    ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0 := fun m hm h =>
  absurd (Nat.le_of_dvd (Nat.succ_pos m) ((qNat_eq_zero_iff hℓ hq _).1 h)) (Nat.not_le.2 hm)

omit [CharZero k] in
/-- The quantum integer of the order of `ζ²` vanishes. -/
lemma qNat_eq_zero_of_isPrimitiveRoot {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hq : IsPrimitiveRoot (ζ ^ 2) ℓ) :
    qNat ζ ℓ = 0 :=
  (qNat_eq_zero_iff hℓ hq ℓ).2 dvd_rfl

variable (ζ) in
/-- The Lusztig form of quantum `sl₂` at the parameter `ζ`. -/
abbrev RankOneAlgebra := LusztigSpecialisation (typeA 1) ζ

variable (ζ) in
/-- The Weyl module of quantum `sl₂` of weight `j`, as a finite-dimensional module. -/
abbrev rankOneWeyl (j : ℕ) : FinDimModule k (RankOneAlgebra ζ) :=
  weylObject (typeA 1) ζ (0 : Fin 1) fun _ => j

variable (ζ) in
/-- The highest weight vector. -/
abbrev rankOneTop (j : ℕ) : rankOneWeyl ζ j :=
  (weylVector (typeA 1) ζ (fun _ : Fin 1 => j) : WeylModule (typeA 1) ζ fun _ => j)

lemma rankOneTop_mem (j : ℕ) :
    rankOneTop ζ j ∈ weightSpace (typeA 1) ζ (rankOneWeyl ζ j) fun _ => (j : ℤ) :=
  weylVector_mem_weightSpace (D := typeA 1) (ζ := ζ) (n := fun _ : Fin 1 => j)

/-- A Weyl module has a Weyl filtration of one step. -/
lemma hasWeylFiltration_rankOneWeyl (j : ℕ) :
    HasWeylFiltration (typeA 1) ζ (rankOneWeyl ζ j) := by
  refine ⟨1, ![⊥, ⊤], rfl, rfl, fun i => ?_⟩
  fin_cases i
  exact ⟨bot_le, fun _ => j, ⟨(Submodule.quotEquivOfEqBot _
    (Submodule.ker_subtype _)).trans Submodule.topEquiv⟩⟩

lemma rankOneTop_ne_zero (j : ℕ) : rankOneTop ζ j ≠ 0 :=
  weylVector_ne_zero (typeA 1) ζ fun _ : Fin 1 => j

lemma dividedE_smul_rankOneTop (j : ℕ) {r : ℕ} (hr : r ≠ 0) :
    ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • rankOneTop ζ j = 0 :=
  dividedE_smul_weylVector (D := typeA 1) (ζ := ζ) (n := fun _ : Fin 1 => j) 0 hr

/-- The highest weight vector generates. -/
lemma exists_smul_rankOneTop {j : ℕ} (v : rankOneWeyl ζ j) :
    ∃ a : RankOneAlgebra ζ, v = a • rankOneTop ζ j := by
  obtain ⟨a, ha⟩ := WeylModule.mk_surjective (D := typeA 1) (ζ := ζ) (n := fun _ : Fin 1 => j) v
  exact ⟨a, ha.symm.trans (WeylModule.mk_eq_smul a)⟩

/-- The vectors `F^(r) w`, `r ≤ j`, form a basis. -/
lemma exists_rankOneWeyl_coeffs {j : ℕ} (v : rankOneWeyl ζ j) :
    ∃ c : Fin (j + 1) → k,
      ∑ r, c r • (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 r) • rankOneTop ζ j) = v :=
  (Submodule.mem_span_range_iff_exists_fun k).1
    ((span_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ)
      (n := fun _ : Fin 1 => j) (0 : Fin 1)).ge (Submodule.mem_top (x := v)))

lemma dividedE_smul_dividedF_smul_rankOneTop (j a b : ℕ) :
    ofForm (typeA 1) ζ (dividedE (typeA 1) 0 a) •
        ofForm (typeA 1) ζ (dividedF (typeA 1) 0 b) • rankOneTop ζ j =
      if a ≤ b then qChoose ζ ((j : ℤ) + a - b) a •
        (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 (b - a)) • rankOneTop ζ j) else 0 := by
  have := dividedE_dividedF_smul (D := typeA 1) (ζ := ζ) (i := (0 : Fin 1)) (rankOneTop_mem j)
    (fun r hr => dividedE_smul_rankOneTop j hr) a b
  simpa [CartanDatum.typeA] using this

variable (ζ) in
/-- The basis `F^(r) w`, `r ≤ j`, of a Weyl module. -/
def rankOneBasis (j : ℕ) : Basis (Fin (j + 1)) k (rankOneWeyl ζ j) :=
  Basis.mk (M := rankOneWeyl ζ j)
    (v := fun r : Fin (j + 1) =>
      ofForm (typeA 1) ζ (dividedF (typeA 1) 0 r) • rankOneTop ζ j)
    (linearIndependent_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ)
      (n := fun _ : Fin 1 => j) (0 : Fin 1))
    (span_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ) (n := fun _ : Fin 1 => j) 0).ge

lemma rankOneBasis_apply (j : ℕ) (r : Fin (j + 1)) :
    rankOneBasis ζ j r = ofForm (typeA 1) ζ (dividedF (typeA 1) 0 r) • rankOneTop ζ j :=
  Basis.mk_apply _ _ r

lemma isTypeOne_rankOneWeyl (j : ℕ) : IsTypeOne (typeA 1) ζ (rankOneWeyl ζ j) := by
  refine top_le_iff.1 ((rankOneBasis ζ j).span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨r, rfl⟩
  refine Submodule.mem_iSup_of_mem (fun _ => (j : ℤ) - 2 * (r : ℕ)) ?_
  rw [rankOneBasis_apply]
  exact dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem j) r

variable {j : ℕ} (hj : ∀ m < j, qNat ζ (m + 1) ≠ 0)
include hj

/-- Below the first vanishing quantum integer `E` kills only the multiples of the highest weight
vector. -/
lemma exists_eq_smul_rankOneTop_of_dividedE_one {v : rankOneWeyl ζ j}
    (hv : ofForm (typeA 1) ζ (dividedE (typeA 1) 0 1) • v = 0) :
    ∃ c : k, v = c • rankOneTop ζ j := by
  obtain ⟨c, rfl⟩ := exists_rankOneWeyl_coeffs v
  rw [Finset.smul_sum, Fin.sum_univ_succ] at hv
  simp only [smul_comm (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 1)) (_ : k),
    dividedE_smul_dividedF_smul_rankOneTop, Fin.val_zero, Fin.val_succ,
    if_neg (by omega : ¬ 1 ≤ 0), smul_zero, zero_add] at hv
  simp only [if_pos (Nat.le_add_left 1 _), smul_smul, Nat.add_sub_cancel] at hv
  have hli := (linearIndependent_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ)
    (n := fun _ : Fin 1 => j) (0 : Fin 1)).comp (Fin.castSucc) (Fin.castSucc_injective _)
  have hc : ∀ r : Fin j, c r.succ = 0 := fun r => by
    have h0 := Fintype.linearIndependent_iff.1 hli _ hv r
    refine (mul_eq_zero.1 h0).resolve_right ?_
    rw [show (j : ℤ) + (1 : ℕ) - ((r : ℕ) + 1 : ℕ) = ((j - r : ℕ) : ℤ) by omega, qChoose_natCast,
      qBinom_one, show j - (r : ℕ) = (j - r - 1) + 1 by omega]
    exact hj _ (by omega)
  refine ⟨c 0, ?_⟩
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun r _ => by rw [hc r, zero_smul], add_zero]
  simp

/-- A non-zero submodule contains the highest weight vector. -/
lemma rankOneTop_mem_of_ne_bot {P : Submodule (RankOneAlgebra ζ) (rankOneWeyl ζ j)} (hP : P ≠ ⊥) :
    rankOneTop ζ j ∈ P := by
  classical
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨c, rfl⟩ := exists_rankOneWeyl_coeffs v
  have hne : (Finset.univ.filter fun r => c r ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv0 (Finset.sum_eq_zero fun r hr => by rw [not_not.1 (h hr), zero_smul])
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image _ (fun r => r) hne
  have hcR : c R ≠ 0 := (Finset.mem_filter.1 hR).2
  have h := P.smul_mem (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 R)) hv
  rw [Finset.smul_sum, Finset.sum_eq_single R (fun r _ hne => ?_) (by simp), smul_comm,
    dividedE_smul_dividedF_smul_rankOneTop, if_pos le_rfl, Nat.sub_self, smul_smul,
    lusztigForm.dividedF_zero, map_one, one_smul] at h
  · rw [show (j : ℤ) + (R : ℕ) - (R : ℕ) = (j : ℤ) by ring, qChoose_natCast] at h
    have h0 := mul_ne_zero hcR (qBinom_ne_zero (q := ζ) (Nat.lt_succ_iff.1 R.2) hj)
    have h1 := Submodule.smul_of_tower_mem P (c R * qBinom ζ j R)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at h1
  · rw [smul_comm, dividedE_smul_dividedF_smul_rankOneTop]
    by_cases hr : (R : ℕ) ≤ (r : ℕ)
    · by_cases hc : c r = 0
      · rw [hc, zero_smul]
      · exact absurd (le_antisymm (hmax r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hc⟩)) hr) hne
    · rw [if_neg hr, smul_zero]

/-- A map out of a simple Weyl module that does not kill its highest weight vector is injective. -/
lemma injective_of_apply_rankOneTop_ne_zero {M : Type*} [AddCommGroup M]
    [Module (RankOneAlgebra ζ) M] (f : rankOneWeyl ζ j →ₗ[RankOneAlgebra ζ] M)
    (hf : f (rankOneTop ζ j) ≠ 0) : Function.Injective f :=
  LinearMap.ker_eq_bot.1 <| by_contra fun h =>
    hf (LinearMap.mem_ker.1 (rankOneTop_mem_of_ne_bot hj h))

/-- A simple Weyl module has no highest weight vector of another weight. -/
lemma eq_zero_of_highest {n : ℤ} (hn : n ≠ j) {v : rankOneWeyl ζ j}
    (hv : v ∈ weightSpace (typeA 1) ζ (rankOneWeyl ζ j) fun _ => n)
    (hE : ofForm (typeA 1) ζ (dividedE (typeA 1) 0 1) • v = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_rankOneTop_of_dividedE_one hj hE
  exact Submodule.disjoint_def.1 ((iSupIndep_weightSpace (D := typeA 1) (ζ := ζ)
    (V := rankOneWeyl ζ j)).pairwiseDisjoint fun h => hn (congrFun h 0)) _ hv
      (Submodule.smul_mem _ c (rankOneTop_mem j))

omit hj in
/-- A linear map of modules out of a Weyl module is determined on the highest weight vector. -/
lemma rankOneWeyl_linearMap_ext {M : Type*} [AddCommGroup M] [Module (RankOneAlgebra ζ) M]
    {f g : rankOneWeyl ζ j →ₗ[RankOneAlgebra ζ] M} (h : f (rankOneTop ζ j) = g (rankOneTop ζ j)) :
    f = g :=
  LinearMap.ext fun v => by
    obtain ⟨a, rfl⟩ := exists_smul_rankOneTop v
    rw [map_smul, map_smul, h]

omit hj in
/-- The linear map of modules under a morphism. -/
def moduleMap {X Y : FinDimModule k (RankOneAlgebra ζ)} (f : X ⟶ Y) :
    X →ₗ[RankOneAlgebra ζ] Y where
  toFun := f.hom.hom.hom
  map_add' := map_add _
  map_smul' a x := FinDimModule.comm_apply f a x

omit hj in
/-- A linear map of modules as a morphism. -/
def ofModuleMap {X Y : FinDimModule k (RankOneAlgebra ζ)}
    (f : X →ₗ[RankOneAlgebra ζ] Y) : X ⟶ Y :=
  ⟨FGModuleCat.ofHom (f.restrictScalars k), fun a => LinearMap.ext fun x => f.map_smul a x⟩

omit hj in
lemma moduleMap_injective {X Y : FinDimModule k (RankOneAlgebra ζ)} :
    Function.Injective (moduleMap (X := X) (Y := Y)) := fun _ _ h =>
  FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun h x))

/-- The endomorphisms of a simple Weyl module are the scalars. -/
theorem hom_rankOneWeyl_eq_smul (f : rankOneWeyl ζ j ⟶ rankOneWeyl ζ j) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := exists_eq_smul_rankOneTop_of_dividedE_one hj
    (v := moduleMap f (rankOneTop ζ j))
    (by rw [← map_smul, dividedE_smul_rankOneTop j one_ne_zero, map_zero])
  exact ⟨c, moduleMap_injective (rankOneWeyl_linearMap_ext hc)⟩

/-- There are no maps into a simple Weyl module from a Weyl module of another weight. -/
theorem hom_rankOneWeyl_eq_zero {i : ℕ} (hij : i ≠ j) (f : rankOneWeyl ζ i ⟶ rankOneWeyl ζ j) :
    f = 0 := by
  refine moduleMap_injective (rankOneWeyl_linearMap_ext ?_)
  exact eq_zero_of_highest hj (n := i) (by omega)
    (map_mem_weightSpace (moduleMap f) (rankOneTop_mem i))
    (by rw [← map_smul, dividedE_smul_rankOneTop i one_ne_zero, map_zero])

omit hj in
/-- The weights of the dual of a Weyl module are at most its highest weight. -/
lemma exists_dual_top (j : ℕ) :
    ∃ φ : ((rankOneWeyl ζ j)ᘁ : FinDimModule k (RankOneAlgebra ζ)), φ ≠ 0 ∧
      φ ∈ weightSpace (typeA 1) ζ ((rankOneWeyl ζ j)ᘁ : FinDimModule k (RankOneAlgebra ζ))
        (fun _ => (j : ℤ)) ∧
      ∀ r, r ≠ 0 → ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • φ = 0 := by
  let b := rankOneBasis ζ j
  have hX := isTypeOne_rankOneWeyl (ζ := ζ) j
  refine ⟨b.coord (Fin.last j), fun h => ?_, ?_, fun r hr => ?_⟩
  · refine one_ne_zero (α := k) (Eq.trans ?_ (LinearMap.congr_fun h (b (Fin.last j))))
    exact (b.repr_self (Fin.last j) ▸ Finsupp.single_eq_same).symm
  · have hw := mem_weightSpace_rightDual (φ := b.coord (Fin.last j)) hX
      (μ := fun _ => -(j : ℤ)) fun ρ hρ x hx => by
      obtain ⟨u, -, hkill, hfix⟩ := hX.exists_projection (fun _ => -(j : ℤ))
      obtain ⟨c, rfl⟩ := exists_rankOneWeyl_coeffs x
      have h0 := hkill ρ hρ _ hx
      have hF := dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem (ζ := ζ) j)
      rw [Finset.smul_sum, Finset.sum_eq_single (Fin.last j) (fun r _ hr => ?_) (by simp),
        smul_comm, Fin.val_last, hfix _ _ (by convert hF j using 2; ring_nf)] at h0
      · have hlast : c (Fin.last j) = 0 := (smul_eq_zero.1 h0).resolve_right
          (dividedF_smul_weylVector_ne_zero (D := typeA 1) (ζ := ζ) (0 : Fin 1) le_rfl)
        simp only [map_sum, map_smul]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [show ofForm (typeA 1) ζ (dividedF (typeA 1) 0 r) • rankOneTop ζ j = b r from
          (rankOneBasis_apply j r).symm, Basis.coord_apply, b.repr_self, Finsupp.single_apply]
        split_ifs with e
        · rw [e, hlast, zero_smul]
        · rw [smul_zero]
      · rw [smul_comm, hkill _ (fun e => hr ?_) _ (hF r), smul_zero]
        refine Fin.ext ?_
        have := congrFun e 0
        simp only [Fin.val_last]
        omega
    simpa [Pi.neg_def] using hw
  · set g : Module.Dual k (rankOneWeyl ζ j) := b.coord (Fin.last j)
    refine LinearMap.ext fun x => ?_
    show g (HopfAlgebra.antipode k (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r)) • x) = 0
    have hx : x ∈ ⨆ μ, weightSpace (typeA 1) ζ (rankOneWeyl ζ j) μ := by
      rw [show ⨆ μ, weightSpace (typeA 1) ζ (rankOneWeyl ζ j) μ = ⊤ from hX]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => rw [smul_zero, map_zero]
    | add a a' _ _ ha ha' => rw [smul_add, map_add, ha, ha', add_zero]
    | mem μ x hx =>
      obtain ⟨c, rfl⟩ := exists_rankOneWeyl_coeffs x
      rw [antipode_dividedE_smul_of_mem hx, map_smul, Finset.smul_sum, map_sum,
        Finset.sum_eq_zero fun l _ => ?_, smul_zero]
      rw [smul_comm, map_smul, dividedE_smul_dividedF_smul_rankOneTop]
      split_ifs with h
      · have hl : (l : ℕ) - r < j + 1 := by omega
        rw [map_smul, show ofForm (typeA 1) ζ (dividedF (typeA 1) 0 ((l : ℕ) - r)) •
            rankOneTop ζ j = b ⟨(l : ℕ) - r, hl⟩ from (rankOneBasis_apply j ⟨(l : ℕ) - r, hl⟩).symm,
          Basis.coord_apply, b.repr_self, Finsupp.single_apply, if_neg, smul_zero, smul_zero]
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_last] at this
        omega
      · rw [map_zero, smul_zero]

/-- A simple Weyl module is tilting. -/
theorem tiltingModules_rankOneWeyl : tiltingModules (typeA 1) ζ (rankOneWeyl ζ j) := by
  have hD : (typeA 1).IsFiniteType := CartanDatum.TypeA.isFiniteType (m := 1)
  have hfin : ∀ n : Fin 1 → ℕ, Module.Finite k (WeylModule (typeA 1) ζ n) :=
    fun n => finite_weylModule ζ (0 : Fin 1)
  obtain ⟨φ, hφ0, hφ, hE⟩ := exists_dual_top (ζ := ζ) j
  let f : rankOneWeyl ζ j →ₗ[RankOneAlgebra ζ]
      ((rankOneWeyl ζ j)ᘁ : FinDimModule k (RankOneAlgebra ζ)) :=
    weylDesc (D := typeA 1) (ζ := ζ) (i := (0 : Fin 1)) (n := fun _ => j) hφ hE
  have hinj : Function.Injective f := injective_of_apply_rankOneTop_ne_zero hj f
    (by rw [show f (rankOneTop ζ j) = φ from weylDesc_weylVector hφ hE]; exact hφ0)
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.restrictScalars k) (Subspace.dual_finrank_eq (K := k)
        (V := rankOneWeyl ζ j)).symm).1 hinj⟩
  refine ⟨isTypeOne_rankOneWeyl j, ?_, ?_⟩
  · exact hasWeylFiltration_rankOneWeyl j
  · exact (hasWeylFiltration_rightDual_iff (isPivotalElement_pivotalElement hD) hfin).1
      ((hasWeylFiltration_rankOneWeyl j).of_linearEquiv (LinearEquiv.ofBijective f hbij))

end LusztigSpecialisation

end Canon

end
