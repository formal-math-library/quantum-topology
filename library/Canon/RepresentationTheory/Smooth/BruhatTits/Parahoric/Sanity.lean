import Canon.AlgebraicGeometry.Shimura.Siegel
import Canon.Lemmas.ComplementaryLemmas.BruhatTits.CongruenceGm
import Canon.Lemmas.ComplementaryLemmas.BruhatTits.IntegralPoints
import Canon.RepresentationTheory.Smooth.BruhatTits.Parahoric
import Canon.RepresentationTheory.Smooth.Parahoric.Sanity
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

noncomputable section

namespace BruhatTitsParahoricSanity

open Pointwise HopfAlgebra WithConv ValuativeRel IsNonarchimedeanLocalField Matrix MatrixGroups

section MoyPrasad

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Γ : Type*} [Group Γ] {Γ₀ : Subgroup Γ} {T : Type*} [Group T] [MulDistribMulAction T Γ]
  {γ : T →* Kˣ}

theorem valuationFiltration_le {m n : ℤ} (h : m ≤ n) :
    valuationFiltration K n ≤ valuationFiltration K m := by
  intro x hx
  change valuation K x ≤ _ at hx ⊢
  exact hx.trans (OrderHomClass.mono (valueGroupWithZeroIsoInt K).symm
    (WithZero.exp_le_exp.mpr (neg_le_neg h)))

theorem one_mem_valuationFiltration_zero : (1 : K) ∈ valuationFiltration K 0 := by
  change valuation K 1 ≤ _
  rw [map_one, neg_zero, WithZero.exp_zero, map_one]

theorem not_mem_valuationFiltration_of_le {x : K} {n : ℤ} (h0 : 0 < n)
    (hx : (valueGroupWithZeroIsoInt K) (valuation K x) = WithZero.exp 0) :
    x ∉ valuationFiltration K n := by
  intro h
  change valuation K x ≤ _ at h
  rw [← map_le_map_iff (valueGroupWithZeroIsoInt K), OrderMonoidIso.apply_symm_apply, hx,
    WithZero.exp_le_exp] at h
  omega

/-- Normalisation (the source's `U_{γ+0} := G(R) ∩ U_γ`): `U_{γ+0} = x_γ(k) ∩ Γ₀`.
Catalogue: nt-def-moy-prasad-filtration. -/
theorem filtration_zero (u : RootParametrisation K Γ₀ γ) : u.filtration 0 = u.toHom.range ⊓ Γ₀ := by
  rw [RootParametrisation.filtration, ← u.comap_eq, Subgroup.map_comap_eq]

/-- The filtration decreases: `U_{γ+n+1} ⊆ U_{γ+n}`.
Catalogue: nt-def-moy-prasad-filtration. -/
theorem filtration_succ_le (u : RootParametrisation K Γ₀ γ) (n : ℤ) :
    u.filtration (n + 1) ≤ u.filtration n :=
  Subgroup.map_mono fun x hx => show Multiplicative.toAdd x ∈ valuationFiltration K n from
    valuationFiltration_le (K := K) (show n ≤ n + 1 by omega) hx

/-- The filtration is strict: `x_γ(1) ∈ U_{γ+0} \ U_{γ+1}` (`U_{γ+1} ⊊ U_{γ+0}`).
Catalogue: nt-def-moy-prasad-filtration. -/
theorem filtration_one_lt_zero (u : RootParametrisation K Γ₀ γ) :
    u.toHom (Multiplicative.ofAdd 1) ∈ u.filtration 0 ∧
      u.toHom (Multiplicative.ofAdd 1) ∉ u.filtration 1 := by
  refine ⟨⟨Multiplicative.ofAdd 1, one_mem_valuationFiltration_zero (K := K), rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  obtain rfl := u.injective hyx
  refine not_mem_valuationFiltration_of_le (K := K) (x := 1) one_pos ?_ hy
  rw [map_one, map_one, WithZero.exp_zero]

/-- A parametrisation with range inside that of `u'` is `u'` precomposed with a scalar of `𝒪`:
`x(a) = y(b a)`, `b ∈ 𝒪` (helper; uses `t • x(a) = x(γ(t) a)` and that `γ(T)` generates `k`). -/
theorem exists_toHom_eq_mul (u u' : RootParametrisation K Γ₀ γ)
    (h : u.toHom.range ≤ u'.toHom.range) : ∃ b ∈ valuationFiltration K 0, ∀ a : K,
      u.toHom (Multiplicative.ofAdd a) = u'.toHom (Multiplicative.ofAdd (b * a)) := by
  let S : Subring K :=
    { carrier := {c | ∀ a b : K, u'.toHom (.ofAdd b) = u.toHom (.ofAdd a) →
        u'.toHom (.ofAdd (c * b)) = u.toHom (.ofAdd (c * a))}
      mul_mem' := fun {c d} hc hd a b hab => by
        rw [mul_assoc, mul_assoc]; exact hc _ _ (hd a b hab)
      one_mem' := fun a b hab => by rwa [one_mul, one_mul]
      add_mem' := fun {c d} hc hd a b hab => by
        have e : ∀ x y : K, Multiplicative.ofAdd (x + y) =
            Multiplicative.ofAdd x * Multiplicative.ofAdd y := fun _ _ => rfl
        rw [add_mul, add_mul, e, e, map_mul u'.toHom, map_mul u.toHom, hc a b hab, hd a b hab]
      zero_mem' := fun a b _ => by simp only [zero_mul, ofAdd_zero, map_one]
      neg_mem' := fun {c} hc a b hab => by
        have e : ∀ x : K, Multiplicative.ofAdd (-x) = (Multiplicative.ofAdd x)⁻¹ := fun _ => rfl
        rw [neg_mul, neg_mul, e, e, map_inv u'.toHom, map_inv u.toHom, hc a b hab] }
  have hS : ∀ c : K, c ∈ S := by
    have hle : Subring.closure (Set.range fun t => (γ t : K)) ≤ S :=
      Subring.closure_le.mpr <| by
        rintro _ ⟨t, rfl⟩ a b hab
        rw [← u'.smul_apply, ← u.smul_apply, hab]
    rw [u.closure_range] at hle
    exact fun c => hle (Subring.mem_top c)
  obtain ⟨y, hy⟩ := h ⟨Multiplicative.ofAdd (1 : K), rfl⟩
  have h1 : Multiplicative.ofAdd (1 : K) ∈ Γ₀.comap u.toHom := by
    rw [u.comap_eq]; exact one_mem_valuationFiltration_zero (K := K)
  have hy0 : y ∈ Γ₀.comap u'.toHom := show u'.toHom y ∈ Γ₀ from hy ▸ h1
  rw [u'.comap_eq] at hy0
  refine ⟨Multiplicative.toAdd y, hy0, fun a => ?_⟩
  have key := hS a 1 (Multiplicative.toAdd y) hy
  rw [mul_one] at key
  rw [← key, mul_comm]

/-- Monotonicity in the range: `x(k) ⊆ y(k)` gives `U_{γ+n}(x) ⊆ U_{γ+n}(y)`. -/
theorem filtration_le_of_range_le (u u' : RootParametrisation K Γ₀ γ)
    (h : u.toHom.range ≤ u'.toHom.range) (n : ℤ) : u.filtration n ≤ u'.filtration n := by
  obtain ⟨b, hb, hab⟩ := exists_toHom_eq_mul u u' h
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨Multiplicative.ofAdd (b * Multiplicative.toAdd a), ?_, (hab _).symm⟩
  change valuation K b ≤ _ at hb
  change valuation K (Multiplicative.toAdd a) ≤ _ at ha
  change valuation K (b * Multiplicative.toAdd a) ≤ _
  rw [neg_zero, WithZero.exp_zero, map_one] at hb
  rw [map_mul]
  exact (mul_le_of_le_one_left' hb).trans ha

/-- Characterisation (independence of the normalised parametrisation): two root
parametrisations of `U_γ` for the same root `γ` with the same range (so differing by an
`𝒪ˣ`-scaling) have the same filtration `U_{γ+n}`.
Catalogue: nt-def-moy-prasad-filtration. -/
theorem filtration_eq_of_range_eq (u u' : RootParametrisation K Γ₀ γ)
    (h : u.toHom.range = u'.toHom.range) (n : ℤ) : u.filtration n = u'.filtration n :=
  le_antisymm (filtration_le_of_range_le u u' h.le n) (filtration_le_of_range_le u' u h.ge n)

end MoyPrasad

section Lattice

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The lattice `Λ_i` as a set. -/
abbrev lat (n : ℕ) (i : Fin n) : Set (Fin n → K) :=
  ((Submodule.pi Set.univ fun j : Fin n => valuationFiltration K (if j < i then -1 else 0) :
    Submodule 𝒪[K] (Fin n → K)) : Set (Fin n → K))

theorem mem_lat {n : ℕ} {i : Fin n} {v : Fin n → K} :
    v ∈ lat n i ↔ ∀ j, v j ∈ valuationFiltration K (if j < i then -1 else 0) := by
  simp [lat]

theorem mem_lat_two {i : Fin 2} {v : Fin 2 → K} :
    v ∈ lat 2 i ↔ v 0 ∈ valuationFiltration K (if (0 : Fin 2) < i then -1 else 0) ∧
      v 1 ∈ valuationFiltration K 0 := by
  have h1 : ¬ ((1 : Fin 2) < i) := by fin_cases i <;> decide
  rw [mem_lat, Fin.forall_fin_two, if_neg h1]

theorem mem_latticeStabilizer_of {n : ℕ} {i : Fin n} {g : GL (Fin n) K}
    (h1 : ∀ v ∈ lat n i, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ lat n i)
    (h2 : ∀ v ∈ lat n i, ∃ w ∈ lat n i, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = v) :
    g ∈ latticeStabilizer K n i := by
  change Matrix.GeneralLinearGroup.toLin g • lat n i = lat n i
  refine Set.Subset.antisymm (fun x hx => ?_) fun v hv => ?_
  · obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hx
    exact h1 v hv
  · obtain ⟨w, hw, hwv⟩ := h2 v hv
    exact Set.mem_smul_set.mpr ⟨w, hw, hwv⟩

theorem not_mem_latticeStabilizer_of {n : ℕ} {i : Fin n} {g : GL (Fin n) K} (v : Fin n → K)
    (hv : v ∈ lat n i) (hgv : (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∉ lat n i) :
    g ∉ latticeStabilizer K n i := by
  intro h
  change Matrix.GeneralLinearGroup.toLin g • lat n i = lat n i at h
  exact hgv (h ▸ Set.mem_smul_set.mpr ⟨v, hv, rfl⟩)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mulVec_two (a b c d : K) (v : Fin 2 → K) :
    !![a, b; c, d] *ᵥ v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- There is `y ∈ 𝔭^{-1} \ 𝒪` (a `π⁻¹`); makes `upper_nonintegral_not_mem_iwahoriSubgroup`
non-vacuous. -/
theorem exists_mem_neg_one_not_mem_zero :
    ∃ y : K, y ∈ valuationFiltration K (-1) ∧ y ∉ valuationFiltration K 0 := by
  obtain ⟨y, hy⟩ := valuation_surjective ((valueGroupWithZeroIsoInt K).symm (WithZero.exp 1))
  refine ⟨y, ?_, fun h => ?_⟩
  · change valuation K y ≤ _
    rw [hy, neg_neg]
  · change valuation K y ≤ _ at h
    rw [hy, ← map_le_map_iff (valueGroupWithZeroIsoInt K), OrderMonoidIso.apply_symm_apply,
      OrderMonoidIso.apply_symm_apply, WithZero.exp_le_exp] at h
    omega

/-- Test (`I` is upper triangular mod `𝔭`): `(1 1; 0 1)` lies in the Iwahori subgroup of `GL₂`.
Catalogue: nt-def-iwahori-subgroup-2. -/
theorem upper_mem_iwahoriSubgroup (g : GL (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, 1; 0, 1]) : g ∈ iwahoriSubgroup K 2 := by
  refine Subgroup.mem_iInf.mpr fun i => mem_latticeStabilizer_of (fun v hv => ?_) fun v hv => ?_
  all_goals
    have hc : valuationFiltration K 0 ≤ valuationFiltration K (if (0 : Fin 2) < i then -1 else 0) :=
      valuationFiltration_le (by split_ifs <;> norm_num)
    rw [mem_lat_two] at hv
  · rw [hg, mulVec_two, mem_lat_two]
    simp only [cons_val_zero, cons_val_one, one_mul, zero_mul, zero_add]
    exact ⟨add_mem hv.1 (hc hv.2), hv.2⟩
  · refine ⟨![v 0 - v 1, v 1], ?_, ?_⟩
    · rw [mem_lat_two]
      simp only [cons_val_zero, cons_val_one]
      exact ⟨sub_mem hv.1 (hc hv.2), hv.2⟩
    · rw [hg, mulVec_two]
      ext j; fin_cases j <;> simp

/-- Non-instance (orientation of the chain): `(1 0; 1 1) ∉ I`, since it moves `π⁻¹e₁ ∈ Λ₁` out of
`Λ₁` (here `π⁻¹` is any `y ∈ 𝔭^{-1} \ 𝒪`).
Catalogue: nt-def-iwahori-subgroup-2. -/
theorem lower_not_mem_iwahoriSubgroup (g : GL (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, 0; 1, 1]) : g ∉ iwahoriSubgroup K 2 := by
  obtain ⟨y, hy1, hy0⟩ := exists_mem_neg_one_not_mem_zero (K := K)
  intro h
  refine not_mem_latticeStabilizer_of ![y, 0] ?_ ?_ (Subgroup.mem_iInf.mp h 1)
  · rw [mem_lat_two]
    exact ⟨by simpa using hy1, by simp⟩
  · rw [hg, mulVec_two, mem_lat_two]
    simpa using fun _ => hy0

/-- Non-instance (`I ⊆ Stab(Λ₀) = GL₂(𝒪)`): `(1 x; 0 1) ∉ I` for `x ∉ 𝒪`, though it stabilises `Λ₁`.
Catalogue: nt-def-iwahori-subgroup-2. -/
theorem upper_nonintegral_not_mem_iwahoriSubgroup (x : K) (hx : x ∉ valuationFiltration K 0)
    (g : GL (Fin 2) K) (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1]) :
    g ∉ iwahoriSubgroup K 2 := by
  intro h
  refine not_mem_latticeStabilizer_of ![0, 1] ?_ ?_ (Subgroup.mem_iInf.mp h 0)
  · rw [mem_lat_two]
    exact ⟨by simp, by simpa using one_mem_valuationFiltration_zero⟩
  · rw [hg, mulVec_two, mem_lat_two]
    simpa using fun h' => absurd h' hx

/-- Characterisation: `P_{{0,…,n-1}}` is the Iwahori subgroup.
Catalogue: nt-def-parahoric-subgroup-2. -/
theorem latticeChainParahoric_univ (n : ℕ) :
    latticeChainParahoric K n Finset.univ = iwahoriSubgroup K n := by
  simp [latticeChainParahoric, iwahoriSubgroup]

/-- Degenerate case decided in the module: `P_∅ = GL_n(F)`.
Catalogue: nt-def-parahoric-subgroup-2. -/
theorem latticeChainParahoric_empty (n : ℕ) : latticeChainParahoric K n ∅ = ⊤ := by
  simp [latticeChainParahoric]

/-- `P_{{0}} = GL₂(𝒪)` contains `(1 0; 1 1)`, which is not in `I = P_{{0,1}}`.
Catalogue: nt-def-parahoric-subgroup-2. -/
theorem lower_mem_latticeChainParahoric_zero (g : GL (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, 0; 1, 1]) :
    g ∈ latticeChainParahoric K 2 {0} := by
  simp only [latticeChainParahoric, Finset.mem_singleton, iInf_iInf_eq_left]
  refine mem_latticeStabilizer_of (fun v hv => ?_) fun v hv => ?_
  all_goals rw [mem_lat_two] at hv; simp only [lt_self_iff_false, if_false] at hv
  · rw [hg, mulVec_two, mem_lat_two]
    simp only [lt_self_iff_false, if_false, cons_val_zero, cons_val_one, one_mul, zero_mul,
      add_zero]
    exact ⟨hv.1, add_mem hv.1 hv.2⟩
  · refine ⟨![v 0, v 1 - v 0], ?_, ?_⟩
    · rw [mem_lat_two]
      simp only [lt_self_iff_false, if_false, cons_val_zero, cons_val_one]
      exact ⟨hv.1, sub_mem hv.2 hv.1⟩
    · rw [hg, mulVec_two]
      ext j; fin_cases j <;> simp

/-- `GSp₂ = GL₂`: every `g` satisfies `gᵀ J g = det(g) J` for the form `J = (0 1; -1 0)` (an
alternating form; a symmetric one would fail).
Catalogue: nt-def-iwahori-subgroup-3. -/
theorem antidiagonalSymplecticSimilitudeGroup_one (R : Type*) [CommRing R] :
    Matrix.antidiagonalSymplecticSimilitudeGroup 1 R = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ⟨Matrix.GeneralLinearGroup.det g, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antidiagonalSymplecticForm, mul_apply, Fin.sum_univ_succ, det_succ_row_zero] <;> ring

/-- For `n = 1` the Iwahori subgroup of `GSp₂ = GL₂` is that of `GL₂`.
Catalogue: nt-def-iwahori-subgroup-3. -/
theorem iwahoriSubgroupGSp_one : iwahoriSubgroupGSp K 1 = iwahoriSubgroup K (2 * 1) := by
  rw [iwahoriSubgroupGSp, antidiagonalSymplecticSimilitudeGroup_one, top_inf_eq]

/-- Non-instance: `diag(1, 1, 1, u)` with `u ≠ 1` is no symplectic similitude (`J₀₃` scales by
`u`, `J₁₂` by `1`), so it is not in the Iwahori subgroup of `GSp₄` (it is in that of `GL₄` for
`u ∈ 𝒪ˣ`).
Catalogue: nt-def-iwahori-subgroup-3. -/
theorem diag_not_mem_iwahoriSubgroupGSp (u : K) (hu : u ≠ 1) (g : GL (Fin (2 * 2)) K)
    (hg : (g : Matrix (Fin (2 * 2)) (Fin (2 * 2)) K) = diagonal ![1, 1, 1, u]) :
    g ∉ iwahoriSubgroupGSp K 2 := by
  intro h
  obtain ⟨c, hc⟩ := h.1
  have e03 := congrFun (congrFun hc ⟨0, by norm_num⟩) ⟨3, by norm_num⟩
  have e12 := congrFun (congrFun hc ⟨1, by norm_num⟩) ⟨2, by norm_num⟩
  simp [hg, antidiagonalSymplecticForm, mul_apply, Fin.sum_univ_succ, diagonal] at e03 e12
  exact hu (e03.trans e12.symm)

/-- Agreement with the library's similitude group (`Shimura.Siegel`): `g ∈ GSp_{2n}(R)` iff
`(g, c) ∈ similitudeGroup J` for some multiplier `c`, `J = antidiagonalSymplecticForm n R`.
Catalogue: nt-def-iwahori-subgroup-3. -/
theorem mem_antidiagonalSymplecticSimilitudeGroup_iff (n : ℕ) (R : Type*) [CommRing R]
    (g : GL (Fin (2 * n)) R) :
    g ∈ Matrix.antidiagonalSymplecticSimilitudeGroup n R ↔
      ∃ c : Rˣ, (g, c) ∈ Matrix.similitudeGroup (Matrix.antidiagonalSymplecticForm n R) :=
  Iff.rfl

end Lattice

section Gx

open ParahoricSanity

/-- Degenerate case (a torus, no roots): `G_x = A(R)`.
Catalogue: nt-def-parahoric-subgroup. -/
theorem parahoric_of_isEmpty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) [IsEmpty ι] {Γ : Type*} [Group Γ]
    (D : RootPairing.AffineRootGroups (ι := ι) Γ) (T : Subgroup Γ) (x : N) :
    D.parahoric P T x = T := by
  rw [RootPairing.AffineRootGroups.parahoric, iSup_of_empty, sup_bot_eq]

/-- Characterisation: `G_x^+ ⊆ G_x` (when `A(R)^+ ⊆ A(R)`).
Catalogue: nt-def-parahoric-subgroup. -/
theorem proUnipotentRadical_le_parahoric {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) {Γ : Type*} [Group Γ]
    (D : RootPairing.AffineRootGroups (ι := ι) Γ) (T : Subgroup Γ) (hT : D.torusPlus ≤ T)
    (x : N) : D.proUnipotentRadical P x ≤ D.parahoric P T x :=
  sup_le_sup hT (iSup₂_mono fun _ _ => iSup_mono' fun hm => ⟨hm.le, le_rfl⟩)

section SL2

/-- `SL₂(ℤ₃) ⊆ SL₂(ℚ₃)`: all entries of norm `≤ 1`. -/
def integralSL2 : Subgroup SL(2, ℚ_[3]) where
  carrier := {g | ∀ i j, ‖g i j‖ ≤ 1}
  mul_mem' {a b} ha hb i j := by
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
      exact mul_le_one₀ (ha _ _) (norm_nonneg _) (hb _ _)
  one_mem' i j := by
    fin_cases i <;> fin_cases j <;> simp
  inv_mem' {a} ha i j := by
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha 0 0, ha 0 1, ha 1 0, ha 1 1]

/-- The integral torus `A(R) = diag(ℤ₃ˣ)`. -/
def integralTorus : Subgroup SL(2, ℚ_[3]) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1 ∧ ‖g 1 1‖ = 1}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, hb0, hb1, mul_zero, zero_mul, add_zero, zero_add, norm_mul, ha2, ha3, hb2, hb3,
      mul_one, and_self]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha0, ha1, ha2, ha3]

/-- `(1 0; t 1)`. -/
def lowerMat (t : ℚ_[3]) : SL(2, ℚ_[3]) := ⟨!![1, 0; t, 1], by simp [det_fin_two]⟩

/-- `(1 s; 0 1)`. -/
def upperMat (s : ℚ_[3]) : SL(2, ℚ_[3]) := ⟨!![1, s; 0, 1], by simp [det_fin_two]⟩

/-- `diag(a, a⁻¹)`. -/
def diagMat (a : ℚ_[3]) (ha : a ≠ 0) : SL(2, ℚ_[3]) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two, ha]⟩

@[simp] theorem coe_lowerMat (t : ℚ_[3]) :
    (lowerMat t : Matrix (Fin 2) (Fin 2) ℚ_[3]) = !![1, 0; t, 1] := rfl

@[simp] theorem coe_upperMat (s : ℚ_[3]) :
    (upperMat s : Matrix (Fin 2) (Fin 2) ℚ_[3]) = !![1, s; 0, 1] := rfl

@[simp] theorem coe_diagMat (a : ℚ_[3]) (ha : a ≠ 0) :
    (diagMat a ha : Matrix (Fin 2) (Fin 2) ℚ_[3]) = !![a, 0; 0, a⁻¹] := rfl

/-- `G_0` for the `SL₂(ℚ₃)` data with `A(R) = diag(ℤ₃ˣ)`. -/
abbrev G0 : Subgroup SL(2, ℚ_[3]) := sl2Q3ClayRootGroups.parahoric a1 integralTorus 0

theorem rootGroup_le_G0 (i : Bool) : sl2Q3ClayRootGroups.rootGroup i 0 ≤ G0 :=
  le_sup_of_le_right (le_iSup₂_of_le i 0 (le_iSup_of_le (by simp) le_rfl))

theorem lowerMat_mem (t : ℚ_[3]) (ht : ‖t‖ ≤ 1) : lowerMat t ∈ G0 :=
  rootGroup_le_G0 true ⟨rfl, rfl, rfl, by simpa [lowerMat] using ht⟩

theorem upperMat_mem (s : ℚ_[3]) (hs : ‖s‖ ≤ 1) : upperMat s ∈ G0 :=
  rootGroup_le_G0 false ⟨rfl, rfl, rfl, by simpa [upperMat] using hs⟩

theorem diagMat_mem (a : ℚ_[3]) (ha : ‖a‖ = 1) :
    diagMat a (norm_ne_zero_iff.mp (by simp [ha])) ∈ G0 :=
  le_sup_left (b := ⨆ (i : Bool) (m : ℤ) (_ : 0 ≤ a1.root' i 0 + m),
    sl2Q3ClayRootGroups.rootGroup i m) ⟨rfl, rfl, ha, by simp [diagMat, ha]⟩

theorem mem_G0_of_unit (g : SL(2, ℚ_[3])) (hg : g ∈ integralSL2) (h0 : ‖g 0 0‖ = 1) : g ∈ G0 := by
  have ha : g 0 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h0]; exact one_ne_zero)
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  have h11 : g 1 1 = (1 + g 0 1 * g 1 0) / g 0 0 := by
    rw [eq_div_iff ha]; linear_combination hdet
  have e : g = lowerMat (g 1 0 / g 0 0) * diagMat (g 0 0) ha * upperMat (g 0 1 / g 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, h11] <;>
      first | (field_simp; done) | (field_simp; ring)
  rw [e]
  refine mul_mem (mul_mem (lowerMat_mem _ ?_) (diagMat_mem _ h0)) (upperMat_mem _ ?_) <;>
    rw [norm_div, h0, div_one]
  exacts [hg 1 0, hg 0 1]

theorem G0_le_integralSL2 : G0 ≤ integralSL2 := by
  refine sup_le ?_ (iSup_le fun i => iSup_le fun m => iSup_le fun hm => ?_)
  · rintro g ⟨h01, h10, h00, h11⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h00, h11]
  · have hm' : (0 : ℝ) ≤ m := by simpa using hm
    have hr : (3 : ℝ) ^ (-m) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (by exact_mod_cast hm'))
    intro g hg r c
    cases i
    · change g ∈ upperRootGroup 3 m at hg
      obtain ⟨h0, h1, h2, h3⟩ := hg
      fin_cases r <;> fin_cases c <;> simp [h0, h1, h2, h3.trans hr]
    · change g ∈ lowerRootGroup 3 m at hg
      obtain ⟨h0, h1, h2, h3⟩ := hg
      fin_cases r <;> fin_cases c <;> simp [h0, h1, h2, h3.trans hr]

theorem integralSL2_le_G0 : integralSL2 ≤ G0 := by
  intro g hg
  by_cases h0 : ‖g 0 0‖ = 1
  · exact mem_G0_of_unit g hg h0
  have hlt : ‖g 0 0‖ < 1 := lt_of_le_of_ne (hg 0 0) h0
  have hdet : g 0 1 * g 1 0 = g 0 0 * g 1 1 - 1 := by
    have := g.2; rw [det_fin_two] at this; linear_combination -this
  have hprod : ‖g 0 1 * g 1 0‖ = 1 := by
    have hne : ‖g 0 0 * g 1 1‖ ≠ ‖(-1 : ℚ_[3])‖ := by
      rw [norm_neg, norm_one, norm_mul]
      exact (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hg 1 1)) hlt).ne
    have hle : ‖g 0 0 * g 1 1‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ (hg 0 0) (norm_nonneg _) (hg 1 1)
    rw [hdet, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg,
      norm_one, max_eq_right hle]
  have h10 : ‖g 1 0‖ = 1 := by
    rw [norm_mul] at hprod
    refine le_antisymm (hg 1 0) ?_
    by_contra hc
    have := mul_lt_one_of_nonneg_of_lt_one_right (hg 0 1) (norm_nonneg _) (not_le.mp hc)
    linarith
  have hu : upperMat 1 * g ∈ integralSL2 :=
    integralSL2.mul_mem (show ∀ i j, ‖(upperMat 1) i j‖ ≤ 1 from fun i j => by
      fin_cases i <;> fin_cases j <;> simp) hg
  have h00 : ‖(upperMat 1 * g) 0 0‖ = 1 := by
    have hne : ‖g 0 0‖ ≠ ‖g 1 0‖ := by rw [h10]; exact hlt.ne
    have e00 : (upperMat 1 * g) 0 0 = g 0 0 + g 1 0 := by
      simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    rw [e00, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, h10, max_eq_right hlt.le]
  have := mul_mem (inv_mem (upperMat_mem 1 (by simp))) (mem_G0_of_unit _ hu h00)
  rwa [inv_mul_cancel_left] at this

/-- Test (Clay §3.2: `G_o = G(R)` at the origin): for `SL₂(ℚ₃)`, `G_0 = SL₂(ℤ₃)`.
Catalogue: nt-def-parahoric-subgroup. -/
theorem parahoric_sl2Q3_origin : G0 = integralSL2 :=
  le_antisymm G0_le_integralSL2 integralSL2_le_G0

end SL2

end Gx

section MoyPrasadSL2

/-- On `ℚ_[p]` the valuative order is the order of norms. -/
lemma valuation_lt_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    valuation ℚ_[p] a < valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (valuation ℚ_[p]).vlt_iff_lt, (Padic.mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, hb]
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀ h1p]
  simp only [Padic.mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, if_false]
  exact WithZero.exp_lt_exp

/-- The metric topology of `ℚ_[p]` is the valuative one. -/
instance isValuativeTopology {p : ℕ} [Fact p.Prime] : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      have hy : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((valuation_lt_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      show valuation ℚ_[p] (w - x) < γ
      rw [← hy, valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- `ℚ_[p]` is a non-archimedean local field. -/
instance isNonarchimedeanLocalField {p : ℕ} [Fact p.Prime] : IsNonarchimedeanLocalField ℚ_[p] where

/-- `‖3‖ = 3⁻¹` in `ℚ₃`. -/
theorem norm_three : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  simpa using Padic.norm_p (p := 3)

/-- The norms of `ℚ₃` below `1` are at most `‖3‖`. -/
theorem norm_le_norm_three_of_lt_one {z : ℚ_[3]} (hz : ‖z‖ < 1) : ‖z‖ ≤ ‖(3 : ℚ_[3])‖ := by
  rw [norm_three]
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  rw [Padic.norm_eq_zpow_neg_valuation h0] at hz ⊢
  have hv : 0 < z.valuation := by
    by_contra hc
    have : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (-z.valuation) := one_le_zpow₀ (by norm_num) (by omega)
    linarith
  calc ((3 : ℕ) : ℝ) ^ (-z.valuation) ≤ ((3 : ℕ) : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 3⁻¹ := by norm_num

/-- The normalisation of `ℚ₃`: `valuation 3` is the generator `exp (-1)` of `ℤᵐ⁰`. -/
theorem valueGroupWithZeroIsoInt_valuation_three :
    valueGroupWithZeroIsoInt ℚ_[3] (valuation ℚ_[3] 3) = WithZero.exp (-1) := by
  set ι := valueGroupWithZeroIsoInt ℚ_[3]
  have h31 : valuation ℚ_[3] 3 < valuation ℚ_[3] 1 := (valuation_lt_iff _ _).mpr (by
    rw [norm_one, norm_three]; norm_num)
  have hw1 : ι (valuation ℚ_[3] 3) < 1 := by
    rw [← map_one ι, ← map_one (valuation ℚ_[3])]; exact (map_lt_map_iff ι).mpr h31
  refine le_antisymm ?_ ?_
  · generalize ι (valuation ℚ_[3] 3) = w at hw1
    rcases eq_or_ne w 0 with rfl | hw0
    · exact zero_le
    · rw [← WithZero.exp_log hw0] at hw1 ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hw1
      exact WithZero.exp_le_exp.mpr (by omega)
  · obtain ⟨z, hz⟩ := valuation_surjective (ι.symm (WithZero.exp (-1)))
    have hz1 : valuation ℚ_[3] z < valuation ℚ_[3] 1 := by
      rw [hz, map_one, ← map_one ι.symm]
      exact (map_lt_map_iff ι.symm).mpr
        (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num))
    have hzn : ‖z‖ < 1 := by simpa using (valuation_lt_iff z 1).mp hz1
    have hz3 : ¬ valuation ℚ_[3] 3 < valuation ℚ_[3] z := fun hc =>
      (not_lt.mpr (norm_le_norm_three_of_lt_one hzn)) ((valuation_lt_iff _ _).mp hc)
    rw [not_lt, hz] at hz3
    calc WithZero.exp (-1) = ι (ι.symm (WithZero.exp (-1))) := (ι.apply_symm_apply _).symm
      _ ≤ ι (valuation ℚ_[3] 3) := (map_le_map_iff ι).mpr hz3

/-- The Moy–Prasad indexing on `ℚ₃`: `𝔭^n = {s : ‖s‖ ≤ 3^{-n}}`. -/
theorem padic_mem_valuationFiltration_iff (s : ℚ_[3]) (n : ℤ) :
    s ∈ valuationFiltration ℚ_[3] n ↔ ‖s‖ ≤ (3 : ℝ) ^ (-n) := by
  have h : (valueGroupWithZeroIsoInt ℚ_[3]).symm (WithZero.exp (-n)) =
      valuation ℚ_[3] ((3 : ℚ_[3]) ^ n) := by
    apply EquivLike.injective (valueGroupWithZeroIsoInt ℚ_[3])
    rw [OrderMonoidIso.apply_symm_apply, map_zpow₀, map_zpow₀,
      valueGroupWithZeroIsoInt_valuation_three, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul,
      mul_one]
  change valuation ℚ_[3] s ≤ _ ↔ _
  rw [h, ← not_lt, valuation_lt_iff, not_lt, norm_zpow, norm_three, _root_.inv_zpow']

/-- The torus `a ↦ diag(a, a⁻¹)` of `SL₂(ℚ₃)`. -/
def sl2Torus : ℚ_[3]ˣ →* SL(2, ℚ_[3]) where
  toFun a := diagMat a a.ne_zero
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, mul_comm]

/-- The torus `A(ℚ₃)` acts on `SL₂(ℚ₃)` by conjugation. -/
abbrev sl2TorusAction : MulDistribMulAction ℚ_[3]ˣ SL(2, ℚ_[3]) :=
  MulDistribMulAction.compHom _ (MulAut.conj.comp sl2Torus)

attribute [local instance] sl2TorusAction

/-- The root `γ(diag(a, a⁻¹)) = a²` of the upper root group. -/
abbrev sl2Root : ℚ_[3]ˣ →* ℚ_[3]ˣ := powMonoidHom 2

/-- The root homomorphism `x(t) = (1 t; 0 1)`, `ℚ₃ → SL₂(ℚ₃)`. -/
def upperRootHom : Multiplicative ℚ_[3] →* SL(2, ℚ_[3]) where
  toFun t := upperMat t.toAdd
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, add_comm]

theorem sl2Torus_smul_upperRootHom (t : ℚ_[3]ˣ) (a : ℚ_[3]) :
    t • upperRootHom (Multiplicative.ofAdd a) =
      upperRootHom (Multiplicative.ofAdd ((sl2Root t : ℚ_[3]) * a)) := by
  change sl2Torus t * upperMat a * (sl2Torus t)⁻¹ = upperMat ((sl2Root t : ℚ_[3]) * a)
  have ht : (t : ℚ_[3]) ≠ 0 := t.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Torus, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      mul_apply, Fin.sum_univ_two, ht] <;> ring

theorem closure_range_sl2Root :
    Subring.closure (Set.range fun t => (sl2Root t : ℚ_[3])) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hsq : ∀ c : ℚ_[3], c ^ 2 ∈ Subring.closure (Set.range fun t => (sl2Root t : ℚ_[3])) := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_pow two_ne_zero]; exact zero_mem _
    · exact Subring.subset_closure ⟨Units.mk0 c hc, by simp⟩
  have hx : x = ((x + 1) / 2) ^ 2 - ((x - 1) / 2) ^ 2 := by ring
  rw [hx]
  exact sub_mem (hsq _) (hsq _)

/-- The upper root group `U_{-α}` of `SL₂` over `ℚ₃`, `x(t) = (1 t; 0 1)`, normalised by
`x⁻¹(SL₂(ℤ₃)) = ℤ₃` (Clay §3.2, `G = SL₂`, `k = ℚ₃`, `G(R) = SL₂(ℤ₃)`), for the torus
`diag(a, a⁻¹)` acting by conjugation through `γ(a) = a²`. Witness. -/
def sl2UpperRootParametrisation : RootParametrisation ℚ_[3] integralSL2 sl2Root where
  toHom := upperRootHom
  injective a b h := by
    have h01 := congrArg (fun g : SL(2, ℚ_[3]) => g 0 1) h
    simpa [upperRootHom] using h01
  comap_eq := by
    ext t
    change upperMat t.toAdd ∈ integralSL2 ↔ t.toAdd ∈ valuationFiltration ℚ_[3] 0
    rw [padic_mem_valuationFiltration_iff, neg_zero, zpow_zero]
    constructor
    · intro h
      simpa using h 0 1
    · intro h i j
      have h' : ‖t‖ ≤ 1 := h
      fin_cases i <;> fin_cases j <;> simp [h']
  smul_apply := sl2Torus_smul_upperRootHom
  closure_range := closure_range_sl2Root

/-- Test (Moy–Prasad filtration of `U_{-α} ⊆ SL₂(ℚ₃)`):
`U_{-α+n} = {(1 t; 0 1) : ‖t‖ ≤ 3^{-n}}` for every `n ∈ ℤ`.
Catalogue: nt-def-moy-prasad-filtration. -/
theorem sl2UpperRootParametrisation_filtration (n : ℤ) :
    (sl2UpperRootParametrisation.filtration n : Set SL(2, ℚ_[3])) =
      upperMat '' {t | ‖t‖ ≤ (3 : ℝ) ^ (-n)} := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Multiplicative.toAdd a, (padic_mem_valuationFiltration_iff _ n).mp ha, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Multiplicative.ofAdd t, (padic_mem_valuationFiltration_iff t n).mpr ht, rfl⟩

end MoyPrasadSL2

section BruhatTits

open IsLocalRing IntermediateField

variable {O F Fs HF HΔ : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [Field Fs] [Algebra F Fs] [Algebra O Fs] [IsScalarTower O F Fs]
  [IsSepClosure F Fs] [CommRing HF] [HopfAlgebra F HF] [Algebra O HF] [IsScalarTower O F HF]
  [CommRing HΔ] [HopfAlgebra O HΔ] {P : Subgroup (Points F HF (maxUnramified O F Fs))}

/-- The model determines the fixer: two Bruhat–Tits data with the same `φ` have the same `P`.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem fixer_eq_of_toAlgHom_eq {P' : Subgroup (Points F HF (maxUnramified O F Fs))}
    (B : BruhatTitsGroupScheme O F Fs HF HΔ P) (B' : BruhatTitsGroupScheme O F Fs HF HΔ P')
    (h : B.toAlgHom = B'.toAlgHom) : P = P' := by
  ext g; rw [B.mem_iff, B'.mem_iff, h]

/-- The generic fibre is injective on coordinate rings (a smooth algebra is flat). -/
theorem toAlgHom_injective (B : BruhatTitsGroupScheme O F Fs HF HΔ P) :
    Function.Injective B.toAlgHom := by
  have := B.smooth
  have h := B.bijective.injective.comp (Algebra.TensorProduct.includeRight_injective (R := O)
    (A := F) (B := HΔ) (IsFractionRing.injective O F))
  intro x y hxy
  exact h (by simpa using hxy)

/-- Tits 3.4.1, the characterisation in the source: over a complete discrete valuation ring with
perfect residue field the facet determines its group scheme.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem exists_equiv [IsAdicComplete (maximalIdeal O) O] [PerfectField (ResidueField O)]
    {HΔ' : Type*} [CommRing HΔ'] [HopfAlgebra O HΔ'] (B : BruhatTitsGroupScheme O F Fs HF HΔ P)
    (B' : BruhatTitsGroupScheme O F Fs HF HΔ' P) :
    ∃ e : HΔ ≃ₐ[O] HΔ', ∀ x, B'.toAlgHom (e x) = B.toAlgHom x := by
  have := B.smooth
  have := B'.smooth
  have : IsSepClosed Fs := IsSepClosure.sep_closed F
  have h : B.toAlgHom.range = B'.toAlgHom.range :=
    ComplementaryLemmas.range_eq_of_isIntegral_iff B.toAlgHom B'.toAlgHom B.bijective B'.bijective
      fun g => (B.mem_iff (Points.ofAlgHom F HF g)).symm.trans (B'.mem_iff _)
  let e := AlgEquiv.ofInjective B.toAlgHom (toAlgHom_injective B)
  let e' := AlgEquiv.ofInjective B'.toAlgHom (toAlgHom_injective B')
  refine ⟨(e.trans (Subalgebra.equivOfEq _ _ h)).trans e'.symm, fun x => ?_⟩
  exact congrArg Subtype.val (e'.apply_symm_apply (Subalgebra.equivOfEq _ _ h (e x)))

/-- The third property in the source: for every unramified extension `E` of `F` the integral points
of the group scheme over `E` are the elements of `G(E)` that fix the facet.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem pointsMap_mem_iff (B : BruhatTitsGroupScheme O F Fs HF HΔ P) {E : IntermediateField F Fs}
    (hE : E ≤ maxUnramified O F Fs) (g : Points F HF E) :
    pointsMap F HF (inclusion hE) g ∈ P ↔ ∀ x, IsIntegral O (g.val.ofConv (B.toAlgHom x)) := by
  rw [B.mem_iff]
  exact forall_congr' fun x => isIntegral_algHom_iff ((inclusion hE).restrictScalars O)
    (inclusion hE).injective

/-- The elements of `G(F)` that fix the facet are the `𝒪`-points.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem pointsMap_ofId_mem_iff (B : BruhatTitsGroupScheme O F Fs HF HΔ P) (g : Points F HF F) :
    pointsMap F HF (Algebra.ofId F (maxUnramified O F Fs)) g ∈ P ↔
      ∀ x, g.val.ofConv (B.toAlgHom x) ∈ (algebraMap O F).range := by
  rw [B.mem_iff]
  refine forall_congr' fun x => ?_
  exact (isIntegral_algHom_iff ((Algebra.ofId F (maxUnramified O F Fs)).restrictScalars O)
    (algebraMap F _).injective).trans IsIntegrallyClosed.isIntegral_iff

/-- `G^0_Δ(𝒪) ⊆ G_Δ(𝒪) = P ∩ G(F)`.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem parahoric_le (B : BruhatTitsGroupScheme O F Fs HF HΔ P) :
    B.parahoric ≤ P.comap (pointsMap F HF (Algebra.ofId F _)) :=
  (Subgroup.closure_le _).mpr fun _ hg => hg.1

/-- An `𝒪`-point `g ∈ P` sends `𝔭H_Δ` into `𝔭`. -/
theorem ofConv_toAlgHom_mem_of_mem_map (B : BruhatTitsGroupScheme O F Fs HF HΔ P)
    (𝔭 : Ideal O) {g : Points F HF F} (hg : pointsMap F HF (Algebra.ofId F _) g ∈ P) {x : HΔ}
    (hx : x ∈ 𝔭.map (algebraMap O HΔ)) :
    g.val.ofConv (B.toAlgHom x) ∈ algebraMap O F '' 𝔭 := by
  have hx' : x ∈ Submodule.span HΔ (algebraMap O HΔ '' 𝔭) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, ha, by rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O F HF, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]⟩
  | zero => exact ⟨0, 𝔭.zero_mem, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, ea⟩ := hy
    obtain ⟨b, hb, eb⟩ := hz
    exact ⟨a + b, 𝔭.add_mem ha hb, by rw [map_add, map_add, map_add, ea, eb]⟩
  | smul r y _ hy =>
    obtain ⟨a, ha, ea⟩ := hy
    obtain ⟨o, eo⟩ := (pointsMap_ofId_mem_iff B g).mp hg r
    exact ⟨o * a, 𝔭.mul_mem_left o ha, by rw [smul_eq_mul, map_mul, map_mul, map_mul, ea, eo]⟩

/-- Connected special fibre (only trivial idempotents mod the maximal ideal `𝔭`):
`G^0_Δ(𝒪) = G_Δ(𝒪)`.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem parahoric_eq_of_connected (B : BruhatTitsGroupScheme O F Fs HF HΔ P)
    (hconn : ∀ e : HΔ ⧸ (maximalIdeal O).map (algebraMap O HΔ), IsIdempotentElem e →
      e = 0 ∨ e = 1) :
    B.parahoric = P.comap (pointsMap F HF (Algebra.ofId F _)) := by
  set 𝔭 := maximalIdeal O
  have h𝔭 : 𝔭 ≠ ⊤ := (maximalIdeal.isMaximal O).ne_top
  refine le_antisymm (parahoric_le B) fun g hg => Subgroup.subset_closure ⟨hg, fun e he hε => ?_⟩
  rcases hconn _ he with h0 | h1
  · exfalso
    apply h𝔭
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have hmap : 𝔭.map (algebraMap O HΔ) ≤ 𝔭.comap (Bialgebra.counitAlgHom O HΔ) :=
      Ideal.map_le_iff_le_comap.mpr fun a ha => by
        rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact ha
    have hc : Bialgebra.counitAlgHom O HΔ e ∈ 𝔭 := hmap h0
    rw [Ideal.eq_top_iff_one]
    have := 𝔭.sub_mem hc hε
    simpa using this
  · have hm : e - 1 ∈ 𝔭.map (algebraMap O HΔ) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
    simpa [-IsLocalRing.mem_maximalIdeal, -mem_nonunits_iff] using
      ofConv_toAlgHom_mem_of_mem_map B 𝔭 hg hm

end BruhatTits

section Gm

open IsLocalRing IntermediateField

variable (p : ℕ) [Fact p.Prime]

/-- `𝔾_m` over `ℤ_p`: `ℤ_p[T, T⁻¹]`. -/
abbrev GmO : Type := LaurentPolynomial ℤ_[p]

/-- `𝔾_m` over `ℚ_p`: `ℚ_p[T, T⁻¹]`. -/
abbrev GmF : Type := LaurentPolynomial ℚ_[p]

/-- The maximal unramified extension of `ℚ_p`. -/
abbrev Qun : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) :=
  maxUnramified ℤ_[p] ℚ_[p] (SeparableClosure ℚ_[p])

/-- The generic fibre `φ : ℤ_p[T, T⁻¹] → ℚ_p[T, T⁻¹]` (coefficientwise inclusion). -/
def gmGenericFibre : GmO p →ₐ[ℤ_[p]] GmF p :=
  AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℤ_[p] ℚ_[p])

theorem gmGenericFibre_single (n : ℤ) (a : ℤ_[p]) :
    gmGenericFibre p (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (a : ℚ_[p]) := by
  rw [gmGenericFibre, AddMonoidAlgebra.mapAlgHom_single]
  rfl

theorem gmGenericFibre_T (n : ℤ) :
    gmGenericFibre p (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  simpa using gmGenericFibre_single p n 1

variable {p} {R : Type*} [Field R] [Algebra ℚ_[p] R]

/-- The value `g(T) ∈ Rˣ` of a point `g ∈ 𝔾_m(R)`. -/
def evT (g : Points ℚ_[p] (GmF p) R) : R := g.val.ofConv (LaurentPolynomial.T 1)

theorem ofConv_mul_T (f g : Points ℚ_[p] (GmF p) R) (n : ℤ) :
    (f * g).val.ofConv (LaurentPolynomial.T n) =
      f.val.ofConv (LaurentPolynomial.T n) * g.val.ofConv (LaurentPolynomial.T n) := by
  simp only [Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

theorem evT_mul (f g : Points ℚ_[p] (GmF p) R) : evT (f * g) = evT f * evT g :=
  ofConv_mul_T f g 1

theorem evT_one : evT (1 : Points ℚ_[p] (GmF p) R) = 1 := by
  simp only [evT, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

theorem evT_inv (g : Points ℚ_[p] (GmF p) R) : evT g⁻¹ = (evT g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← evT_mul, mul_inv_cancel, evT_one])

theorem evT_ne_zero (g : Points ℚ_[p] (GmF p) R) : evT g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := evT g⁻¹) (by rw [← evT_mul, mul_inv_cancel, evT_one])

theorem ofConv_T (g : Points ℚ_[p] (GmF p) R) (n : ℤ) :
    g.val.ofConv (LaurentPolynomial.T n) = evT g ^ n := by
  have hT : ∀ m : ℤ, g.val.ofConv (LaurentPolynomial.T (m + 1)) =
      g.val.ofConv (LaurentPolynomial.T m) * evT g := fun m => by
    rw [LaurentPolynomial.T_add, map_mul, evT]
  have h0 : evT g ≠ 0 := evT_ne_zero g
  induction n using Int.induction_on with
  | zero => rw [LaurentPolynomial.T_zero, map_one, zpow_zero]
  | succ k ih => rw [hT, ih, zpow_add_one₀ h0]
  | pred k ih =>
    have := hT (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    rw [zpow_sub_one₀ h0, this, mul_inv_cancel_right₀ h0]

variable (p)

/-- The fixer `P` in `𝔾_m(ℚ_p^un)` of the (unique) facet of the building of the torus `𝔾_m` over
`ℚ_p`: the largest bounded subgroup, the units of the ring of integers of `ℚ_p^un`. -/
def gmIntegralPoints : Subgroup (Points ℚ_[p] (GmF p) (Qun p)) where
  carrier := {g | IsIntegral ℤ_[p] (evT g) ∧ IsIntegral ℤ_[p] (evT g)⁻¹}
  mul_mem' {a b} ha hb := by
    change IsIntegral ℤ_[p] (evT (a * b)) ∧ IsIntegral ℤ_[p] (evT (a * b))⁻¹
    rw [evT_mul, mul_inv]
    exact ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
  one_mem' := by
    change IsIntegral ℤ_[p] (evT 1) ∧ IsIntegral ℤ_[p] (evT 1)⁻¹
    rw [evT_one, inv_one]
    exact ⟨isIntegral_one, isIntegral_one⟩
  inv_mem' {a} ha := by
    change IsIntegral ℤ_[p] (evT a⁻¹) ∧ IsIntegral ℤ_[p] (evT a⁻¹)⁻¹
    rw [evT_inv, inv_inv]
    exact ha.symm

theorem gmGenericFibre_bijective :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] (GmF p)) (gmGenericFibre p)
      fun _ _ => .all _ _) := by
  have h : ⇑(Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] (GmF p)) (gmGenericFibre p)
      fun _ _ => .all _ _) = ⇑(AddMonoidAlgebra.scalarTensorEquiv ℤ_[p] ℚ_[p] (M := ℤ)) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a q =>
      rw [Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.scalarTensorEquiv_tmul,
        Algebra.ofId_apply, Algebra.smul_def]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [h]
  exact (AddMonoidAlgebra.scalarTensorEquiv ℤ_[p] ℚ_[p] (M := ℤ)).bijective

theorem gmO_smooth : Algebra.Smooth ℤ_[p] (GmO p) := by
  have : IsScalarTower ℤ_[p] (Polynomial ℤ_[p]) (GmO p) := .of_algebraMap_eq fun x => by
    simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  have : Algebra.Smooth ℤ_[p] (Polynomial ℤ_[p]) := {}
  have : Algebra.Smooth (Polynomial ℤ_[p]) (GmO p) := .of_isLocalization_Away Polynomial.X
  exact Algebra.Smooth.comp ℤ_[p] (Polynomial ℤ_[p]) (GmO p)

theorem gmGenericFibre_map_comul (x : GmO p) : Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := ℚ_[p]) (A := GmF p) (B := GmF p)).restrictScalars
      ℤ_[p])
    ((Algebra.TensorProduct.includeRight (R := ℚ_[p]) (A := GmF p)).restrictScalars ℤ_[p])
    (fun _ _ => .all _ _)
    (Algebra.TensorProduct.map (gmGenericFibre p) (gmGenericFibre p) (Coalgebra.comul x)) =
      Coalgebra.comul (R := ℚ_[p]) (gmGenericFibre p x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n a =>
    simp [-LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.comul_single,
      gmGenericFibre_single]

theorem gmGenericFibre_counit (x : GmO p) : Coalgebra.counit (R := ℚ_[p]) (gmGenericFibre p x) =
    algebraMap ℤ_[p] ℚ_[p] (Coalgebra.counit (R := ℤ_[p]) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n a =>
    rw [AddMonoidAlgebra.counit_single, gmGenericFibre_single, AddMonoidAlgebra.counit_single,
      CommSemiring.counit_apply, CommSemiring.counit_apply]
    rfl

/-- The Bruhat–Tits group scheme of the split torus `𝔾_m` over `ℚ_p`: `G_Δ = Spec ℤ_p[T, T⁻¹]`,
smooth over `ℤ_p`, with generic fibre `Spec ℚ_p[T, T⁻¹] = 𝔾_m` (a Hopf map); for every unramified
extension its integral points are the units of the ring of integers, the fixer of the unique facet
of the building. Witness. -/
def gmBruhatTitsGroupScheme : BruhatTitsGroupScheme ℤ_[p] ℚ_[p] (SeparableClosure ℚ_[p]) (GmF p)
    (GmO p) (gmIntegralPoints p) where
  toAlgHom := gmGenericFibre p
  smooth := gmO_smooth p
  bijective := gmGenericFibre_bijective p
  map_comul := gmGenericFibre_map_comul p
  counit_apply := gmGenericFibre_counit p
  mem_iff g := by
    constructor
    · intro hg x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero]; exact isIntegral_zero
      | add x y hx hy => rw [map_add, map_add]; exact hx.add hy
      | single n a =>
        rw [gmGenericFibre_single, LaurentPolynomial.single_eq_C_mul_T, map_mul,
          show (LaurentPolynomial.C (a : ℚ_[p]) : GmF p) = algebraMap ℚ_[p] (GmF p) a from rfl,
          AlgHom.commutes, ofConv_T]
        refine IsIntegral.mul (isIntegral_algebraMap (R := ℤ_[p]) (x := a)) ?_
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · rw [zpow_natCast]; exact hg.1.pow m
        · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; exact hg.2.pow m
    · intro h
      have h1 := h (LaurentPolynomial.T 1)
      have h2 := h (LaurentPolynomial.T (-1))
      rw [gmGenericFibre_T, ofConv_T, zpow_one] at h1
      rw [gmGenericFibre_T, ofConv_T, _root_.zpow_neg_one] at h2
      exact ⟨h1, h2⟩

/-- Reduction `ℤ_p[T, T⁻¹] → k[T, T⁻¹]`, `k` the residue field of `ℤ_p`. -/
abbrev gmReduction : GmO p →+* AddMonoidAlgebra (ResidueField ℤ_[p]) ℤ :=
  AddMonoidAlgebra.mapRingHom ℤ (residue ℤ_[p])

variable {p}

theorem gm_mem_map_of_reduction_eq_zero {y : GmO p} (hy : gmReduction p y = 0) :
    y ∈ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (GmO p)) := by
  have hc : ∀ n, y.coeff n ∈ maximalIdeal ℤ_[p] := fun n => by
    have := congrArg (fun z => z.coeff n) hy
    simpa [AddMonoidAlgebra.coeff_mapRingHom, residue_eq_zero_iff] using this
  rw [← AddMonoidAlgebra.sum_coeff_single y, Finsupp.sum]
  refine Ideal.sum_mem _ fun n _ => ?_
  rw [show AddMonoidAlgebra.single n (y.coeff n) =
      algebraMap ℤ_[p] (GmO p) (y.coeff n) * AddMonoidAlgebra.single n 1 by
    rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single', mul_one]]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

variable (p) in
theorem gm_map_le_ker :
    (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (GmO p)) ≤ RingHom.ker (gmReduction p) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker]
  ext n
  simp [AddMonoidAlgebra.coeff_mapRingHom]
  split_ifs
  exacts [ha, not_isUnit_zero]

/-- The special fibre `Spec 𝔽_p[T, T⁻¹]` is connected: only trivial idempotents mod `𝔭`. -/
theorem gm_connected (e : GmO p ⧸ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (GmO p)))
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hρ : IsIdempotentElem (gmReduction p e) := by
    have h0 : Ideal.Quotient.mk ((maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (GmO p))) (e * e) =
        Ideal.Quotient.mk _ e := by rw [map_mul]; exact he
    have h := gm_map_le_ker p (Ideal.Quotient.eq.mp h0)
    rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at h
    exact h
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hρ with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (gm_mem_map_of_reduction_eq_zero h))
  · refine Or.inr ?_
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact gm_mem_map_of_reduction_eq_zero (by rw [map_sub, h, map_one, sub_self])

/-- `ℤ_p ⊆ ℚ_p` is the closed unit ball. -/
theorem mem_range_algebraMap_iff (x : ℚ_[p]) : x ∈ (algebraMap ℤ_[p] ℚ_[p]).range ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.norm_le_one
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩

/-- The fixer of the facet in `𝔾_m(ℚ_p)` is `ℤ_pˣ`. -/
theorem pointsMap_mem_gmIntegralPoints_iff (g : Points ℚ_[p] (GmF p) ℚ_[p]) :
    pointsMap ℚ_[p] (GmF p) (Algebra.ofId ℚ_[p] (Qun p)) g ∈ gmIntegralPoints p ↔
      ‖evT g‖ = 1 := by
  have key (a : ℚ_[p]) : IsIntegral ℤ_[p] (algebraMap ℚ_[p] (Qun p) a) ↔ ‖a‖ ≤ 1 :=
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ_[p] (Qun p)).restrictScalars ℤ_[p])
      (algebraMap ℚ_[p] _).injective).trans IsIntegrallyClosed.isIntegral_iff).trans
        (mem_range_algebraMap_iff a)
  change IsIntegral ℤ_[p] (algebraMap ℚ_[p] (Qun p) (evT g)) ∧
    IsIntegral ℤ_[p] (algebraMap ℚ_[p] (Qun p) (evT g))⁻¹ ↔ _
  rw [← map_inv₀, key, key, norm_inv, inv_le_one₀ (norm_pos_iff.mpr (evT_ne_zero g))]
  exact le_antisymm_iff.symm

/-- Test (connected special fibre): for `𝔾_m` over `ℤ_p`, `G^0_Δ(𝒪) = G_Δ(𝒪) = ℤ_pˣ`.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem gm_parahoric (g : Points ℚ_[p] (GmF p) ℚ_[p]) :
    g ∈ (gmBruhatTitsGroupScheme p).parahoric ↔ ‖evT g‖ = 1 := by
  rw [parahoric_eq_of_connected _ gm_connected]
  exact pointsMap_mem_gmIntegralPoints_iff g

section Congruence

open ComplementaryLemmas

theorem algebraMap_two_ne_zero : algebraMap ℤ_[2] ℚ_[2] 2 ≠ 0 := by
  rw [map_ofNat]; exact two_ne_zero

/-- The group scheme of the units congruent to `1` modulo `2` has the same `ℤ_2`-points as `𝔾_m`,
because every unit of `ℤ_2` is odd. -/
theorem congruenceGm_points (g : Points ℚ_[2] (GmF 2) ℚ_[2]) :
    (∀ x, g.val.ofConv (CongruenceGm.toLaurent ℚ_[2] algebraMap_two_ne_zero x) ∈
      (algebraMap ℤ_[2] ℚ_[2]).range) ↔ ‖evT g‖ = 1 := by
  rw [CongruenceGm.forall_mem_range_iff _ _ (IsFractionRing.injective ℤ_[2] ℚ_[2])]
  constructor
  · rintro ⟨a, ha, h⟩
    exact (congrArg _ h).trans (PadicInt.isUnit_iff.mp ha)
  · intro h
    let u : ℤ_[2] := ⟨evT g, h.le⟩
    have hu : IsUnit u := PadicInt.isUnit_iff.mpr h
    obtain ⟨n, hn, hm⟩ := PadicInt.exists_mem_range u
    obtain rfl : n = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hn) with rfl | rfl
      · rw [Nat.cast_zero, sub_zero] at hm
        exact absurd hu hm
      · rfl
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    obtain ⟨a, ha⟩ := hm
    have e : u = 1 + 2 * a := by
      rw [Nat.cast_one, Nat.cast_ofNat] at ha
      linear_combination ha
    exact ⟨a, e ▸ hu, congrArg (algebraMap ℤ_[2] ℚ_[2]) e⟩

/-- Still it is not the Bruhat–Tits group scheme of `𝔾_m`: the points over the unramified extensions
tell the two apart.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem congruenceGm_ne (B : BruhatTitsGroupScheme ℤ_[2] ℚ_[2] (SeparableClosure ℚ_[2]) (GmF 2)
    (CongruenceGm (2 : ℤ_[2])) (gmIntegralPoints 2)) :
    B.toAlgHom ≠ CongruenceGm.toLaurent ℚ_[2] algebraMap_two_ne_zero := by
  intro h
  have : Finite (ResidueField ℤ_[2]) := .of_equiv _ PadicInt.residueField.symm.toEquiv
  obtain ⟨e, he⟩ := exists_equiv B (gmBruhatTitsGroupScheme 2)
  have h1 : (2 : ℤ_[2]) • e (CongruenceGm.gen 2) = LaurentPolynomial.T 1 - 1 := by
    refine toAlgHom_injective (gmBruhatTitsGroupScheme 2) ?_
    rw [map_smul, he, h, CongruenceGm.smul_toLaurent_gen]
    change _ = gmGenericFibre 2 _
    rw [map_sub, map_one, gmGenericFibre_T]
  have h2 : 2 * (e (CongruenceGm.gen 2)).coeff 1 = 1 := by
    have h2 := congrArg (fun x : GmO 2 => x.coeff 1) h1
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.sub_apply, Finsupp.single_apply] at h2
    simpa using h2
  have h3 := PadicInt.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h2)
  have h4 := PadicInt.norm_p (p := 2)
  rw [Nat.cast_ofNat, h3] at h4
  norm_num at h4

end Congruence

end Gm

section Mu2

open IsLocalRing MonoidAlgebra

/-- `2` is invertible in `ℤ₃`. -/
theorem exists_two_mul_eq_one : ∃ c : ℤ_[3], 2 * c = 1 := by
  have h2 : IsUnit (2 : ℤ_[3]) := PadicInt.isUnit_iff.mpr (by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num))
  exact ⟨_, h2.mul_val_inv⟩

/-- `μ₂` over `ℤ₃`: the group algebra `ℤ₃[{±1}] = ℤ₃[x]/(x² - 1)`. -/
abbrev Mu2O : Type := MonoidAlgebra ℤ_[3] ℤˣ

/-- `μ₂` over `ℚ₃`. -/
abbrev Mu2F : Type := MonoidAlgebra ℚ_[3] ℤˣ

/-- The generic fibre `ℤ₃[{±1}] → ℚ₃[{±1}]`. -/
def mu2GenericFibre : Mu2O →ₐ[ℤ_[3]] Mu2F :=
  MonoidAlgebra.mapAlgHom ℤˣ (Algebra.ofId ℤ_[3] ℚ_[3])

theorem mu2GenericFibre_single (u : ℤˣ) (a : ℤ_[3]) :
    mu2GenericFibre (single u a) = single u (a : ℚ_[3]) := by
  rw [mu2GenericFibre, MonoidAlgebra.mapAlgHom_single]; rfl

/-- The characters `1` and `u ↦ u` of `{±1}`, with values in `ℤ₃`. -/
def mu2Char (i : Fin 2) : Mu2O →ₐ[ℤ_[3]] ℤ_[3] :=
  MonoidAlgebra.lift ℤ_[3] ℤ_[3] ℤˣ
    (if i = 0 then 1 else (Int.castRingHom ℤ_[3]).toMonoidHom.comp (Units.coeHom ℤ))

theorem mu2Char_zero_single (u : ℤˣ) (a : ℤ_[3]) : mu2Char 0 (single u a) = a := by
  simp [mu2Char, MonoidAlgebra.lift_single]

theorem mu2Char_one_single (u : ℤˣ) (a : ℤ_[3]) :
    mu2Char 1 (single u a) = a * ((u : ℤ) : ℤ_[3]) := by
  simp [mu2Char, MonoidAlgebra.lift_single]

theorem mu2_eq_single_add_single (x : Mu2O) :
    x = single 1 (x.coeff 1) + single (-1) (x.coeff (-1)) := by
  ext u
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `ℤ₃[{±1}] ≅ ℤ₃ × ℤ₃` by the two characters (`2` is invertible in `ℤ₃`). -/
def mu2CharEquiv : Mu2O ≃ₐ[ℤ_[3]] (Fin 2 → ℤ_[3]) :=
  AlgEquiv.ofBijective (AlgHom.pi mu2Char) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    rw [mu2_eq_single_add_single x] at h0 h1 ⊢
    simp only [AlgHom.pi_apply, map_add, mu2Char_zero_single, mu2Char_one_single,
      Pi.zero_apply] at h0 h1
    have ha : x.coeff (-1) = 0 := by
      have h2 : 2 * x.coeff (-1) = 0 := by push_cast at h1; linear_combination h0 - h1
      simpa using h2
    have hb : x.coeff 1 = 0 := by rw [ha] at h0; simpa using h0
    rw [ha, hb]; simp, by
    intro f
    obtain ⟨c, hc⟩ := exists_two_mul_eq_one
    refine ⟨single 1 (c * (f 0 + f 1)) + single (-1) (c * (f 0 - f 1)), funext fun i => ?_⟩
    fin_cases i
    · simp [mu2Char, MonoidAlgebra.lift_single]
      linear_combination (f 0) * hc
    · simp [mu2Char, MonoidAlgebra.lift_single]
      linear_combination (f 1) * hc⟩

section Values

variable {R : Type*} [Field R] [Algebra ℚ_[3] R]

theorem mu2_ofConv_single (g : Points ℚ_[3] Mu2F R) (u : ℤˣ) (a : ℚ_[3]) :
    g.val.ofConv (single u a) = algebraMap ℚ_[3] R a * g.val.ofConv (single u 1) := by
  rw [← Algebra.smul_def, ← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- Every point of `μ₂` over an extension of `ℚ₃` is `±1` on each `u ∈ {±1}`. -/
theorem mu2_ofConv_single_one (g : Points ℚ_[3] Mu2F R) (u : ℤˣ) :
    g.val.ofConv (single u 1) = 1 ∨ g.val.ofConv (single u 1) = -1 := by
  refine mul_self_eq_one_iff.mp ?_
  rw [← map_mul, MonoidAlgebra.single_mul_single, Int.units_mul_self, one_mul,
    ← MonoidAlgebra.one_def, map_one]

end Values

theorem mu2GenericFibre_map_comul (x : Mu2O) : Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := ℚ_[3]) (A := Mu2F) (B := Mu2F)).restrictScalars
      ℤ_[3])
    ((Algebra.TensorProduct.includeRight (R := ℚ_[3]) (A := Mu2F)).restrictScalars ℤ_[3])
    (fun _ _ => .all _ _)
    (Algebra.TensorProduct.map mu2GenericFibre mu2GenericFibre (Coalgebra.comul x)) =
      Coalgebra.comul (R := ℚ_[3]) (mu2GenericFibre x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single u a => simp [MonoidAlgebra.comul_single, mu2GenericFibre_single]

theorem mu2GenericFibre_counit (x : Mu2O) : Coalgebra.counit (R := ℚ_[3]) (mu2GenericFibre x) =
    algebraMap ℤ_[3] ℚ_[3] (Coalgebra.counit (R := ℤ_[3]) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single u a => simp [MonoidAlgebra.counit_single, mu2GenericFibre_single]

/-- The Bruhat–Tits-type model `G_Δ = Spec ℤ₃[{±1}]` of the constant group `μ₂ = {±1}` over
`ℚ₃`: étale (so smooth) over `ℤ₃`, a Hopf model, with all points over the unramified extensions
integral; its special fibre `{±1}` over `𝔽₃` has two components. Witness. -/
def mu2BruhatTitsGroupScheme :
    BruhatTitsGroupScheme ℤ_[3] ℚ_[3] (SeparableClosure ℚ_[3]) Mu2F Mu2O ⊤ where
  toAlgHom := mu2GenericFibre
  smooth := Algebra.Smooth.of_equiv mu2CharEquiv.symm
  bijective := by
    have h : ⇑(Algebra.TensorProduct.lift (Algebra.ofId ℚ_[3] Mu2F) mu2GenericFibre
        fun _ _ => .all _ _) = ⇑(MonoidAlgebra.scalarTensorEquiv ℤ_[3] ℚ_[3] (M := ℤˣ)) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul a p =>
        rw [Algebra.TensorProduct.lift_tmul, MonoidAlgebra.scalarTensorEquiv_tmul,
          Algebra.ofId_apply, Algebra.smul_def]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [h]
    exact (MonoidAlgebra.scalarTensorEquiv ℤ_[3] ℚ_[3] (M := ℤˣ)).bijective
  map_comul := mu2GenericFibre_map_comul
  counit_apply := mu2GenericFibre_counit
  mem_iff g := by
    simp only [Subgroup.mem_top, true_iff]
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; exact isIntegral_zero
    | add x y hx hy => rw [map_add, map_add]; exact hx.add hy
    | single u a =>
      rw [mu2GenericFibre_single, mu2_ofConv_single]
      refine IsIntegral.mul (isIntegral_algebraMap (R := ℤ_[3]) (x := a)) ?_
      rcases mu2_ofConv_single_one g u with h | h <;> rw [h]
      exacts [isIntegral_one, isIntegral_one.neg]

/-- The sign character `{±1} → ℚ₃ˣ`, the point `-1 ∈ μ₂(ℚ₃)`. -/
def mu2SignHom : Mu2F →ₐ[ℚ_[3]] ℚ_[3] :=
  MonoidAlgebra.lift ℚ_[3] ℚ_[3] ℤˣ ((Int.castRingHom ℚ_[3]).toMonoidHom.comp (Units.coeHom ℤ))

theorem mu2SignHom_single (u : ℤˣ) : mu2SignHom (single u 1) = ((u : ℤ) : ℚ_[3]) := by
  simp [mu2SignHom, MonoidAlgebra.lift_single]

theorem mu2_ofConv_mul_single (f g : WithConv (Mu2F →ₐ[ℚ_[3]] ℚ_[3])) (u : ℤˣ) :
    (f * g).ofConv (single u 1) = f.ofConv (single u 1) * g.ofConv (single u 1) := by
  simp [AlgHom.convMul_def]

theorem mu2_one_single (u : ℤˣ) :
    (1 : WithConv (Mu2F →ₐ[ℚ_[3]] ℚ_[3])).ofConv (single u 1) = 1 := by
  simp [AlgHom.convOne_apply]

theorem mu2SignHom_mul_self : toConv mu2SignHom * toConv mu2SignHom = 1 := by
  apply WithConv.ofConv_injective
  refine MonoidAlgebra.algHom_ext (fun u => ?_) (Subsingleton.elim _ _)
  rw [mu2_ofConv_mul_single, mu2_one_single]
  simp only [mu2SignHom_single]
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The point `-1 ∈ μ₂(ℚ₃)`. -/
def mu2MinusOne : Points ℚ_[3] Mu2F ℚ_[3] :=
  ⟨toConv mu2SignHom, toConv mu2SignHom, mu2SignHom_mul_self, mu2SignHom_mul_self⟩

theorem mu2_parahoric_eq_bot : mu2BruhatTitsGroupScheme.parahoric = ⊥ := by
  obtain ⟨c, hc⟩ := exists_two_mul_eq_one
  rw [eq_bot_iff, HopfAlgebra.BruhatTitsGroupScheme.parahoric, Subgroup.closure_le]
  rintro g ⟨-, hg⟩
  have he : IsIdempotentElem (single 1 c + single (-1) c : Mu2O) := by
    have hcc : c * c + c * c = c := by linear_combination c * hc
    unfold IsIdempotentElem
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, mul_neg,
      neg_neg]
    conv_rhs => rw [← hcc]
    simp only [MonoidAlgebra.single_add]
    abel
  have hε : Coalgebra.counit (R := ℤ_[3]) (single 1 c + single (-1) c : Mu2O) - 1 ∈
      maximalIdeal ℤ_[3] := by
    simp only [map_add, MonoidAlgebra.counit_single, CommSemiring.counit_apply]
    rw [show c + c - 1 = 0 by linear_combination hc]
    exact zero_mem _
  obtain ⟨m, hm, hm'⟩ := hg _ (he.map (Ideal.Quotient.mk _)) hε
  have h1 : g.val.ofConv (single (1 : ℤˣ) 1) = 1 := by
    rw [← MonoidAlgebra.one_def, map_one]
  have hφ : mu2BruhatTitsGroupScheme.toAlgHom = mu2GenericFibre := rfl
  rw [hφ, map_add, mu2GenericFibre_single, mu2GenericFibre_single, map_add, mu2_ofConv_single,
    mu2_ofConv_single (u := -1), h1] at hm'
  rcases mu2_ofConv_single_one g (-1) with h | h
  · rw [SetLike.mem_coe, Subgroup.mem_bot]
    refine Units.ext (WithConv.ofConv_injective
      (MonoidAlgebra.algHom_ext (fun u => ?_) (Subsingleton.elim _ _)))
    rw [Units.val_one, mu2_one_single]
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [h1, h]
  · exfalso
    rw [h] at hm'
    have hm1 : m = -1 := IsFractionRing.injective ℤ_[3] ℚ_[3] (by
      rw [hm', map_neg, map_one]; ring)
    rw [hm1] at hm
    exact (maximalIdeal.isMaximal ℤ_[3]).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using neg_mem hm))

/-- Test (disconnected special fibre): for the constant group `μ₂ = {±1}` over `ℤ₃`,
`G_Δ(𝒪) = P = μ₂(ℚ₃) = {±1}` but `G^0_Δ(𝒪) = 1`, since `-1` reduces into the other component
of `{±1}` over `𝔽₃`: `G^0_Δ(𝒪) ⊊ G_Δ(𝒪)`.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
theorem mu2_parahoric_eq_bot_lt :
    mu2BruhatTitsGroupScheme.parahoric = ⊥ ∧ mu2BruhatTitsGroupScheme.parahoric < ⊤ := by
  refine ⟨mu2_parahoric_eq_bot, ?_⟩
  rw [mu2_parahoric_eq_bot, bot_lt_iff_ne_bot]
  intro h
  have hmem : mu2MinusOne ∈ (⊥ : Subgroup (Points ℚ_[3] Mu2F ℚ_[3])) := h ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  have h' := congrArg (fun g : Points ℚ_[3] Mu2F ℚ_[3] => g.val.ofConv (single (-1 : ℤˣ) 1)) hmem
  simp only [mu2MinusOne, WithConv.ofConv_toConv, mu2SignHom_single, Units.val_one,
    mu2_one_single] at h'
  norm_num at h'

end Mu2

/-- For `G = A = 𝔾_m`-like `Γ = ℤ` (`K = I = 1`, `π^μ = μ`), the
retraction is the identity: `r(μ) = μ` (a sign flip `π^{-μ}` would give `-μ`).
Catalogue: nt-con-retraction-of-the-bruhat-tits-building-onto-an-apartment. -/
theorem apartmentRetraction_int (n : ℤ) :
    BruhatTits.apartmentRetraction (⊥ : Subgroup (Multiplicative ℤ)) ⊥ (MonoidHom.id _)
      (Multiplicative.ofAdd n : Multiplicative ℤ) = n := by
  have hex : ∃ μ : ℤ, ∃ i ∈ (⊥ : Subgroup (Multiplicative ℤ)),
      ((Multiplicative.ofAdd n : Multiplicative ℤ) : Multiplicative ℤ ⧸ (⊥ : Subgroup _)) =
        ((i * MonoidHom.id _ (Multiplicative.ofAdd μ) : Multiplicative ℤ) : _ ⧸ _) :=
    ⟨n, 1, one_mem _, by simp⟩
  unfold BruhatTits.apartmentRetraction
  obtain ⟨i, hi, h⟩ := Classical.epsilon_spec hex
  rw [Subgroup.mem_bot] at hi
  subst hi
  rw [one_mul, MonoidHom.id_apply, QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h
  exact (Multiplicative.ofAdd.injective h).symm

/-- Characterisation: if `g = i π^μ k` and the double coset `I π^μ K` is the only one containing
`g` (the Bruhat decomposition), then `r_𝔞(gK) = μ`.
Catalogue: nt-con-retraction-of-the-bruhat-tits-building-onto-an-apartment. -/
theorem apartmentRetraction_eq {Γ Λ : Type*} [Group Γ] [AddCommGroup Λ] (K I : Subgroup Γ)
    (t : Multiplicative Λ →* Γ) (μ : Λ) (i k : Γ) (hi : i ∈ I) (hk : k ∈ K)
    (huniq : ∀ ν : Λ, (∃ j ∈ I, ((i * t (Multiplicative.ofAdd μ) * k : Γ) : Γ ⧸ K) =
      ((j * t (Multiplicative.ofAdd ν) : Γ) : Γ ⧸ K)) → ν = μ) :
    BruhatTits.apartmentRetraction K I t ((i * t (Multiplicative.ofAdd μ) * k : Γ) : Γ ⧸ K) = μ :=
  huniq _ (Classical.epsilon_spec (p := fun ν : Λ => ∃ j ∈ I,
    ((i * t (Multiplicative.ofAdd μ) * k : Γ) : Γ ⧸ K) =
      ((j * t (Multiplicative.ofAdd ν) : Γ) : Γ ⧸ K))
    ⟨μ, i, hi, (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hk)).symm⟩)

/-- `r(1) = n`: the identity of `W(GSp_{2n})` fixes all `2n` points.
Catalogue: nt-def-the-integer-r-w-for-w-in-the-extended-affine-weyl-group-of-g. -/
theorem fixedPointRank_one (n : ℕ) :
    BruhatTits.fixedPointRank (MonoidHom.id (Equiv.Perm (Fin (2 * n)))) 1 = n := by
  have h : (Finset.univ.filter fun i : Fin (2 * n) =>
      (MonoidHom.id (Equiv.Perm (Fin (2 * n))) 1) i = i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => rfl
  rw [BruhatTits.fixedPointRank, h, Finset.card_univ, Fintype.card_fin]
  omega

/-- For `GSp₄`: `w̄ = (1 4)` (commuting with `i ↦ 5 - i`) fixes `{2, 3}`, so `r = 1`; the involution
`i ↦ 5 - i` itself fixes nothing, so `r = 0`.
Catalogue: nt-def-the-integer-r-w-for-w-in-the-extended-affine-weyl-group-of-g. -/
theorem fixedPointRank_gsp4 :
    BruhatTits.fixedPointRank (MonoidHom.id (Equiv.Perm (Fin (2 * 2))))
      (Equiv.swap ⟨0, by decide⟩ ⟨3, by decide⟩) = 1 ∧
    BruhatTits.fixedPointRank (MonoidHom.id (Equiv.Perm (Fin (2 * 2)))) Fin.revPerm = 0 := by
  constructor <;> decide

end BruhatTitsParahoricSanity

end
