import Mathlib
import Canon.Subfactor.TensorPowerToTower
import Canon.Subfactor.RenormalizedProduct.Sanity
import Canon.Subfactor.Witnesses.RelativeCommutantFinite
import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Lemmas.Subfactor.TensorPowerFrobenius
import Canon.Lemmas.Subfactor.TowerExpectation

/-!
# Tests for Jones's map `θ` from the tensor powers to the Jones tower

The map `θ = tensorPowerToTower h k` sends `x_0 ⊗ ⋯ ⊗ x_k` to `x_0 * v_1 * x_1 * ⋯ * v_k * x_k`.
With one factor it is the identity of `M`; with two and three factors it is
`x ⊗ y ↦ x * E 1 * y` and `x ⊗ y ⊗ z ↦ x * E 1 * y * (E 2 * E 1) * z`; and adding a factor `x`
to a tensor multiplies its image by `v_(k + 1) * x` on the right.

The properties that Jones states with the definition are proved: `θ` is a map of `M`-`M`
bimodules, it is a bijection of the tensor power with `k + 1` factors onto the level `T (k + 1)`
of the tower, Jones's `M_k`, and a vector is central for `N` exactly when its image lies in the
relative commutant `N' ∩ M_k`, so that `θ` maps the space of central vectors,
`Subfactor.TensorPowerSucc.central`, onto that relative commutant.

Unless `N = M`, the map on two factors is not the multiplication map: `θ (1 ⊗ 1) = E 1` is not
`1`. At index `4`, `θ (1 ⊗ 1) = θ (1 ⊗ 1 ⊗ 1) = 2 • e 1`.
-/

namespace Subfactor

namespace TensorPowerToTowerSanity

open VonNeumannAlgebra RenormalizedProjectionSanity RenormalizedProductSanity MulOpposite

open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The smaller factor inside the larger one -/

/-- **`baseLevel T` is `N` in `M`.** Under an isomorphism of `M` onto the level `T 1`, the
subalgebra `baseLevel T` over which the tensor powers are taken is the image of `N`. -/
theorem exists_equiv_mem_baseLevel_iff (h : IsJonesTower N M T e tr) :
    ∃ ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1,
      ∀ x : M.toStarSubalgebra, ι x ∈ baseLevel T ↔ (x : H →L[ℂ] H) ∈ N := by
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  exact ⟨ι, hι⟩

/-! ### Values on pure tensors -/

/-- The word of a family, in the ambient algebra. -/
private theorem coe_towerWord (h : IsJonesTower N M T e tr) (k : ℕ) (m : Fin (k + 1) → T 1) :
    (towerWord h k m : B) =
      (List.ofFn fun j : Fin (k + 1) => (renormalizedProduct h j : B) * (m j : B)).prod := by
  have h1 : towerWord h k m = (List.ofFn fun j : Fin (k + 1) =>
      StarSubalgebra.inclusion
          (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.2)))
          (renormalizedProduct h j) *
        StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (m j)).prod :=
    rfl
  rw [h1]
  have h2 := map_list_prod (T (k + 1)).subtype (List.ofFn fun j : Fin (k + 1) =>
      StarSubalgebra.inclusion
          (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.2)))
          (renormalizedProduct h j) *
        StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (m j))
  rw [List.map_ofFn] at h2
  exact h2

/-- The value of `θ` on a pure tensor, in the ambient algebra. -/
private theorem coe_apply_mk_tprod (h : IsJonesTower N M T e tr) (k : ℕ) (m : Fin (k + 1) → T 1) :
    (tensorPowerToTower h k (TensorPowerSucc.mk (baseLevel T) k (FreePower.tprod k m)) : B) =
      (List.ofFn fun j : Fin (k + 1) => (renormalizedProduct h j : B) * (m j : B)).prod := by
  rw [← coe_towerWord]
  exact congrArg Subtype.val (TensorPowerSucc.lift_mk_tprod (baseLevel T) k _ _ m)

/-- **The recursion.** `θ (ξ ⊗ x) = θ ξ * v_(k + 1) * x`: adding a factor `x` to a tensor
multiplies its image by `v_(k + 1) * x` on the right. -/
theorem tensorPowerToTower_snoc (h : IsJonesTower N M T e tr) (k : ℕ)
    (ξ : TensorPowerSucc (baseLevel T) k) (x : T 1) :
    (tensorPowerToTower h (k + 1) (TensorPowerSucc.snoc (baseLevel T) k ξ x) : B) =
      (tensorPowerToTower h k ξ : B) * (renormalizedProduct h (k + 1) : B) * (x : B) := by
  induction ξ using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [TensorPowerSucc.snoc_mk_tprod, coe_apply_mk_tprod, coe_apply_mk_tprod, List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.snoc_last, mul_assoc]
    congr 3
    funext j
    rw [Fin.snoc_castSucc]
    rfl
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, map_add, map_add]
    push_cast
    rw [hs, ht, add_mul, add_mul]

/-- **One factor.** For one factor `θ` is the identity of `M`: it is the identification
`TensorPowerSucc.zeroEquiv` of the tensor power with one factor with the algebra. -/
theorem tensorPowerToTower_zero (h : IsJonesTower N M T e tr)
    (ξ : TensorPowerSucc (baseLevel T) 0) :
    (tensorPowerToTower h 0 ξ : B) = (TensorPowerSucc.zeroEquiv (baseLevel T) ξ : T 1) := by
  induction ξ using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [coe_apply_mk_tprod, TensorPowerSucc.zeroEquiv_mk_tprod, List.ofFn_succ, List.ofFn_zero,
      List.prod_singleton]
    exact one_mul _
  | add s t hs ht =>
    rw [map_add, map_add]
    push_cast
    rw [hs, ht]

/-- **Two and three factors.** `θ (x ⊗ y) = x * E 1 * y` and
`θ (x ⊗ y ⊗ z) = x * E 1 * y * (E 2 * E 1) * z`. -/
theorem tensorPowerToTower_pair_and_triple (h : IsJonesTower N M T e tr) (x y z : T 1) :
    (tensorPowerToTower h 1 (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![x, y])) : B) =
        x * renormalizedProjection h 1 * y ∧
      (tensorPowerToTower h 2
          (TensorPowerSucc.mk (baseLevel T) 2 (FreePower.tprod 2 ![x, y, z])) : B) =
        x * renormalizedProjection h 1 * y *
          (renormalizedProjection h 2 * renormalizedProjection h 1) * z := by
  have h0 : (renormalizedProduct h 0 : B) = 1 := rfl
  obtain ⟨h1, h2⟩ := renormalizedProduct_one_and_two h
  constructor
  · rw [coe_apply_mk_tprod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change (renormalizedProduct h 0 : B) * x * ((renormalizedProduct h 1 : B) * y) = _
    rw [h0, h1, one_mul, mul_assoc]
  · rw [coe_apply_mk_tprod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change (renormalizedProduct h 0 : B) * x * ((renormalizedProduct h 1 : B) * y *
      ((renormalizedProduct h 2 : B) * z)) = _
    rw [h0, h1, h2, one_mul]
    simp only [mul_assoc]

/-- **`θ` is a map of `M`-`M` bimodules.** `θ (a ξ b) = a * θ ξ * b` for `a`, `b` in `M`, where
`a` multiplies the first factor on the left and `b` the last factor on the right. -/
theorem tensorPowerToTower_tmul_smul (h : IsJonesTower N M T e tr) (k : ℕ) (a b : T 1)
    (ξ : TensorPowerSucc (baseLevel T) k) :
    (tensorPowerToTower h k ((a ⊗ₜ[ℂ] op b) • ξ) : B) = a * tensorPowerToTower h k ξ * b := by
  induction k generalizing a b with
  | zero =>
    rw [tensorPowerToTower_zero, tensorPowerToTower_zero, TensorPowerSucc.zeroEquiv_tmul_smul]
    rfl
  | succ k ih =>
    induction ξ using TensorPowerSucc.snoc_induction with
    | snoc y x =>
      rw [TensorPowerSucc.tmul_smul_snoc, tensorPowerToTower_snoc, tensorPowerToTower_snoc, ih]
      push_cast
      simp only [mul_assoc, mul_one]
    | add s t hs ht =>
      rw [smul_add, map_add, map_add]
      push_cast
      rw [hs, ht, mul_add, add_mul]

/-! ### `θ` is an isomorphism onto the level of the tower -/

/-- `δ` is not zero. -/
private theorem jonesDelta_ne_zero (h : IsJonesTower N M T e tr) : (jonesDelta N M : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (jonesDelta_pos_and_sq_mul_tr_e h).1.ne'

/-- `θ` is onto: every element of the level `T (k + 1)` is the image of an element of the tensor
power with `k + 1` factors, because `T (k + 2)` is spanned by the products `a * v_(k + 1) * m`
with `a` in `T (k + 1)` and `m` in `T 1`. -/
private theorem surjective (h : IsJonesTower N M T e tr) (k : ℕ) :
    Function.Surjective (tensorPowerToTower h k) := by
  induction k with
  | zero =>
    intro y
    refine ⟨(TensorPowerSucc.zeroEquiv (baseLevel T)).symm y, Subtype.ext ?_⟩
    rw [tensorPowerToTower_zero, LinearEquiv.apply_symm_apply]
  | succ k ih =>
    have hA := h.isAlgebraic
    have key : ∀ x ∈ T (k + 1), ∀ z ∈ Submodule.span ℂ
        {z : B | ∃ a ∈ T (k + 1), ∃ m ∈ T 1, z = a * Tower.down e 1 (k + 1) * m},
        ∃ ξ, (tensorPowerToTower h (k + 1) ξ : B) = x * z := by
      intro x hx z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, ha, m, hm, rfl⟩ := hz
        obtain ⟨w, hw⟩ := ih ⟨x * a, mul_mem hx ha⟩
        refine ⟨((jonesDelta N M : ℂ) ^ (k + 1))⁻¹ •
          TensorPowerSucc.snoc (baseLevel T) k w ⟨m, hm⟩, ?_⟩
        rw [map_smul]
        change ((jonesDelta N M : ℂ) ^ (k + 1))⁻¹ •
          (tensorPowerToTower h (k + 1) (TensorPowerSucc.snoc (baseLevel T) k w ⟨m, hm⟩) : B) = _
        rw [tensorPowerToTower_snoc, hw, RenormalizedProductSanity.renormalizedProduct_eq_smul_down,
          mul_smul_comm, smul_mul_assoc, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero _ (jonesDelta_ne_zero h)), one_smul]
        simp only [mul_assoc]
      | zero => exact ⟨0, by rw [map_zero, mul_zero]; rfl⟩
      | add z₁ z₂ _ _ h₁ h₂ =>
        obtain ⟨ξ₁, hξ₁⟩ := h₁
        obtain ⟨ξ₂, hξ₂⟩ := h₂
        refine ⟨ξ₁ + ξ₂, ?_⟩
        rw [map_add, mul_add, ← hξ₁, ← hξ₂]
        rfl
      | smul c z _ hz =>
        obtain ⟨ξ, hξ⟩ := hz
        refine ⟨c • ξ, ?_⟩
        rw [map_smul, mul_smul_comm, ← hξ]
        rfl
    have hall : ∀ z ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y},
        ∃ ξ, (tensorPowerToTower h (k + 1) ξ : B) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, y', hy', rfl⟩ := hz
        rw [mul_assoc]
        exact key x hx _ (hA.e_mul_mem_span_down k hy')
      | zero => exact ⟨0, by rw [map_zero]; rfl⟩
      | add z₁ z₂ _ _ h₁ h₂ =>
        obtain ⟨ξ₁, hξ₁⟩ := h₁
        obtain ⟨ξ₂, hξ₂⟩ := h₂
        refine ⟨ξ₁ + ξ₂, ?_⟩
        rw [map_add, ← hξ₁, ← hξ₂]
        rfl
      | smul c z _ hz =>
        obtain ⟨ξ, hξ⟩ := hz
        refine ⟨c • ξ, ?_⟩
        rw [map_smul, ← hξ]
        rfl
    intro y
    obtain ⟨ξ, hξ⟩ := hall y (by rw [hA.span_eq k]; exact y.2)
    exact ⟨ξ, Subtype.ext hξ⟩

/-- The conditional expectation of `T 1` onto `T 0`, as a linear map of `T 1`. -/
private theorem exists_expectation (h : IsJonesTower N M T e tr) :
    ∃ E : T 1 →ₗ[ℂ] T 1, ∀ x, (E x : B) = Tower.cexp T tr 0 x := by
  have hA := h.isAlgebraic
  have hadd : ∀ x y : T 1, Tower.cexp T tr 0 ((x : B) + y) =
      Tower.cexp T tr 0 x + Tower.cexp T tr 0 y := fun x y =>
    Tower.cexp_eq hA (add_mem x.2 y.2)
      (add_mem (Tower.cexp_mem T tr 0 x) (Tower.cexp_mem T tr 0 y)) fun z hz => by
        rw [add_mul, add_mul, map_add, map_add, Tower.tr_cexp_mul hA x.2 hz,
          Tower.tr_cexp_mul hA y.2 hz]
  exact ⟨{ toFun := fun x => ⟨Tower.cexp T tr 0 x, hA.mono 0 (Tower.cexp_mem T tr 0 x)⟩
           map_add' := fun x y => Subtype.ext (hadd x y)
           map_smul' := fun c x => Subtype.ext (Tower.cexp_smul hA c x.2) }, fun x => rfl⟩

/-- `θ` is one-to-one: a tensor `t` with `k + 2` factors is recovered from the tensors
`(id ⊗ E) (t a_j)` with `k + 1` factors, for dual bases `a`, `b` of `T 1` over `T 0`, and
`θ ((id ⊗ E) s) * E (k + 1)` is a multiple of `θ s * v_(k + 1)^*`. -/
private theorem injective (h : IsJonesTower N M T e tr) (k : ℕ) :
    Function.Injective (tensorPowerToTower h k) := by
  induction k with
  | zero =>
    intro ξ ξ' hξ
    refine (TensorPowerSucc.zeroEquiv (baseLevel T)).injective (Subtype.ext ?_)
    rw [← tensorPowerToTower_zero h, ← tensorPowerToTower_zero h, hξ]
  | succ k ih =>
    have hA := h.isAlgebraic
    obtain ⟨E, hE⟩ := exists_expectation h
    have hEN : ∀ x, E x ∈ baseLevel T := fun x => by
      change (E x : B) ∈ T 0
      rw [hE]
      exact Tower.cexp_mem T tr 0 x
    have hEl : ∀ n ∈ baseLevel T, ∀ x, E (n * x) = n * E x := fun n hn x => Subtype.ext (by
      change (E (n * x) : B) = n * (E x : B)
      rw [hE, hE]
      exact Tower.cexp_mul_left hA hn x.2)
    obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPair hA
    have hbs : ∀ x : T 1, ∑ j, E (x * ⟨a j, hab.1 j⟩) * ⟨b j, hab.2.1 j⟩ = x := fun x =>
      Subtype.ext (by
        have h1 := hab.sum_cexp_mul hA x.2
        rw [← h1]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [hE]; rfl)
    have key : ∀ s : TensorPowerSucc (baseLevel T) (k + 1),
        (tensorPowerToTower h (k + 1) s : B) * star (renormalizedProduct h (k + 1) : B) =
          (jonesDelta N M : ℂ) • ((tensorPowerToTower h k
            (TensorPowerSucc.expect (baseLevel T) E hEl k s) : B) *
              renormalizedProjection h (k + 1)) := by
      intro s
      induction s using TensorPowerSucc.snoc_induction with
      | snoc y x =>
        rw [tensorPowerToTower_snoc, TensorPowerSucc.expect_snoc, TensorPowerSucc.rmul_apply,
          tensorPowerToTower_tmul_smul, mul_assoc, mul_assoc,
          ← mul_assoc (renormalizedProduct h (k + 1) : B),
          renormalizedProduct_mul_mul_star h k (Tower.cexp_mem T tr 0 x)
            (Tower.e_mul_mul_e_eq_cexp hA x.2), hE, mul_smul_comm]
        push_cast
        simp only [mul_assoc, one_mul]
      | add s t hs ht =>
        rw [map_add, map_add, map_add]
        push_cast
        rw [add_mul, add_mul, hs, ht, smul_add]
    refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    have hzero : ∀ j, TensorPowerSucc.expect (baseLevel T) E hEl k
        (TensorPowerSucc.rmul (baseLevel T) (k + 1) ⟨a j, hab.1 j⟩ t) = 0 := by
      intro j
      refine ih ?_
      rw [map_zero]
      refine Subtype.ext (hA.eq_zero_of_mul_e k (Subtype.coe_prop _) ?_)
      have h1 := key (TensorPowerSucc.rmul (baseLevel T) (k + 1) ⟨a j, hab.1 j⟩ t)
      rw [TensorPowerSucc.rmul_apply, tensorPowerToTower_tmul_smul, ht] at h1
      have h0 : ((1 : T 1) : B) * ((0 : T (k + 1 + 1)) : B) * ((⟨a j, hab.1 j⟩ : T 1) : B) *
          star (renormalizedProduct h (k + 1) : B) = 0 := by
        rw [ZeroMemClass.coe_zero, mul_zero, zero_mul, zero_mul]
      rw [h0] at h1
      have h2 := (smul_eq_zero.1 h1.symm).resolve_left (jonesDelta_ne_zero h)
      change _ * ((jonesDelta N M : ℂ) • e (k + 1)) = 0 at h2
      rw [mul_smul_comm] at h2
      rw [TensorPowerSucc.rmul_apply]
      exact (smul_eq_zero.1 h2).resolve_left (jonesDelta_ne_zero h)
    rw [← TensorPowerSucc.sum_snoc_expect (baseLevel T) E hEl (fun j => (⟨a j, hab.1 j⟩ : T 1))
      (fun j => (⟨b j, hab.2.1 j⟩ : T 1)) hEN hbs k t]
    exact Finset.sum_eq_zero fun j _ => by rw [hzero j, map_zero, LinearMap.zero_apply]

/-- **`θ` is an isomorphism.** The map `θ` is a bijection of the tensor power with `k + 1`
factors onto the level `T (k + 1)`, Jones's `M_k`; by `tensorPowerToTower_tmul_smul` it is an
isomorphism of `M`-`M` bimodules. -/
theorem tensorPowerToTower_bijective (h : IsJonesTower N M T e tr) (k : ℕ) :
    Function.Bijective (tensorPowerToTower h k) :=
  ⟨injective h k, surjective h k⟩

/-! ### Central vectors and relative commutants -/

/-- **`V_k = θ⁻¹(N' ∩ M_(k - 1))`.** A vector of the tensor power with `k + 1` factors is
central for `N`, that is, lies in `TensorPowerSucc.central`, exactly when its image lies in the
relative commutant of `T 0` in the level `T (k + 1)`. -/
theorem tensorPowerToTower_mem_relativeCommutant_iff (h : IsJonesTower N M T e tr) (k : ℕ)
    (ξ : TensorPowerSucc (baseLevel T) k) :
    (tensorPowerToTower h k ξ : B) ∈ relativeCommutant (T 0) (T (k + 1)) ↔
      ξ ∈ TensorPowerSucc.central (baseLevel T) k := by
  have hmem : ξ ∈ TensorPowerSucc.central (baseLevel T) k ↔ ∀ n : baseLevel T,
      ((n : T 1) ⊗ₜ[ℂ] op (1 : T 1)) • ξ = ((1 : T 1) ⊗ₜ[ℂ] op (n : T 1)) • ξ := Iff.rfl
  rw [Tower.mem_relativeCommutant_iff, hmem]
  constructor
  · rintro ⟨-, hc⟩ n
    refine injective h k (Subtype.ext ?_)
    rw [tensorPowerToTower_tmul_smul, tensorPowerToTower_tmul_smul, OneMemClass.coe_one, mul_one,
      one_mul]
    exact hc ((n : T 1) : B) n.2
  · intro hξ
    refine ⟨Subtype.coe_prop _, fun s hs => ?_⟩
    have h1 := congrArg (fun t => (tensorPowerToTower h k t : B))
      (hξ ⟨⟨s, h.isAlgebraic.mono 0 hs⟩, hs⟩)
    simp only [tensorPowerToTower_tmul_smul] at h1
    rw [OneMemClass.coe_one, mul_one, one_mul] at h1
    exact h1

/-- **`θ` maps `V_k` onto `N' ∩ M_(k - 1)`.** The map `θ` restricts to a bijection of the space
of central vectors of the tensor power with `k + 1` factors onto the relative commutant of `T 0`
in the level `T (k + 1)`. -/
theorem bijOn_tensorPowerToTower_central (h : IsJonesTower N M T e tr) (k : ℕ) :
    Set.BijOn (fun ξ : TensorPowerSucc (baseLevel T) k => (tensorPowerToTower h k ξ : B))
      (TensorPowerSucc.central (baseLevel T) k : Set (TensorPowerSucc (baseLevel T) k))
      (relativeCommutant (T 0) (T (k + 1)) : Set B) := by
  refine ⟨fun ξ hξ => (tensorPowerToTower_mem_relativeCommutant_iff h k ξ).2 hξ,
    fun ξ _ ξ' _ hξξ' => injective h k (Subtype.ext hξξ'), fun z hz => ?_⟩
  obtain ⟨ξ, hξ⟩ := surjective h k
    ⟨z, (Tower.mem_relativeCommutant_iff.1 hz).1⟩
  have hξz : (tensorPowerToTower h k ξ : B) = z := congrArg Subtype.val hξ
  exact ⟨ξ, (tensorPowerToTower_mem_relativeCommutant_iff h k ξ).1 (hξz ▸ hz), hξz⟩

/-! ### What `θ` is not -/

/-- **`θ` is not the multiplication map.** Unless `N = M`, the image of `1 ⊗ 1` is `E 1` and not
the product `1` of the factors. -/
theorem tensorPowerToTower_one_tmul_one_ne_one (h : IsJonesTower N M T e tr) (hNM : N ≠ M) :
    (tensorPowerToTower h 1
        (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![1, 1])) : B) =
        renormalizedProjection h 1 ∧
      (tensorPowerToTower h 1
        (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![1, 1])) : B) ≠ 1 := by
  have h1 : (tensorPowerToTower h 1
      (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![1, 1])) : B) =
      renormalizedProjection h 1 := by
    rw [(tensorPowerToTower_pair_and_triple h 1 1 1).1, OneMemClass.coe_one, one_mul, mul_one]
  refine ⟨h1, fun h2 => hNM ((renormalizedProjection_isIdempotentElem_iff h 0).1 ?_)⟩
  rw [h1] at h2
  rw [IsIdempotentElem, h2, mul_one]

/-! ### Instances -/

/-- **At index `4`.** There is a Jones tower of index `4` in which `θ (1 ⊗ 1) = 2 • e 1`,
`θ (1 ⊗ 1 ⊗ 1) = 2 • e 1`, and `θ (x ⊗ y) = 2 • (x * e 1 * y)` for all `x`, `y`. -/
theorem exists_tensorPowerToTower_index_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      jonesIndex N M = 4 ∧
        (tensorPowerToTower h 1
          (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![1, 1])) : B) = (2 : ℂ) • e 1 ∧
        (tensorPowerToTower h 2
          (TensorPowerSucc.mk (baseLevel T) 2 (FreePower.tprod 2 ![1, 1, 1])) : B) =
            (2 : ℂ) • e 1 ∧
        ∀ x y : T 1, (tensorPowerToTower h 1
          (TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![x, y])) : B) =
            (2 : ℂ) • ((x : B) * e 1 * y) := by
  obtain ⟨N, M, B, i1, i2, i3, i4, T, e, tr, h, hidx⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq 2 two_ne_zero
  have hd : jonesDelta N M = 2 := by
    rw [jonesDelta_of_jonesIndex_eq_sq hidx]; norm_num
  have hE : ∀ i, (renormalizedProjection h i : B) = (2 : ℂ) • e i := fun i => by
    change (jonesDelta N M : ℂ) • e i = _
    rw [hd]
    norm_num
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, i1, i2, i3, i4, T, e, tr, h,
    by rw [hidx]; norm_num, ?_, ?_, fun x y => ?_⟩
  · rw [(tensorPowerToTower_pair_and_triple h 1 1 1).1, OneMemClass.coe_one, one_mul, mul_one, hE]
  · rw [(tensorPowerToTower_pair_and_triple h 1 1 1).2, OneMemClass.coe_one, one_mul, mul_one,
      mul_one, ← mul_assoc, (renormalizedProjection_mul_mul h 0).1, hE]
  · rw [(tensorPowerToTower_pair_and_triple h x y 1).1, hE, mul_smul_comm, smul_mul_assoc]

end TensorPowerToTowerSanity

end Subfactor
