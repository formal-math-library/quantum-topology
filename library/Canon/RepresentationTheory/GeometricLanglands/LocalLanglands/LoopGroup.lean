import Canon.NumberTheory.Automorphic.LGroup.Unramified
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

noncomputable section

universe u

namespace PowerSeries

variable (k : Type*) [Field k]

/-- The linear coefficient `a₁` of a coordinate change `φ(t) = a₁t + a₂t² + ⋯` in
`Aut O = Aut k⟦t⟧`, as a homomorphism `Aut O → k^×` (the derivative at `0` is multiplicative).
See more: frenkel-langlands-loop-groups, §3.5.4, pp. 91-92, prose.
Catalogue: rt-def-subgroup-aut-o-semidirect-product-decomposition-aut-o. -/
def autLinearCoeff : (PowerSeries k ≃ₐ[k] PowerSeries k) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun φ => coeff 1 (φ X)
      map_one' := by simp only [AlgEquiv.one_apply, coeff_one_X]
      map_mul' := fun φ ψ => by
        have hX : ∀ σ : PowerSeries k ≃ₐ[k] PowerSeries k, ∃ q, σ X = X * q := fun σ =>
          X_dvd_iff.2 <| by
            have h := (isUnit_map_iff σ X).not.2 (by
              rw [isUnit_iff_constantCoeff, constantCoeff_X]; exact not_isUnit_zero)
            rwa [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h
        have hC : ∀ c, φ (C c) = C c := fun c => by rw [← algebraMap_eq]; exact φ.commutes c
        obtain ⟨p, hp⟩ := hX φ
        obtain ⟨q, hq⟩ := hX ψ
        rw [AlgEquiv.mul_apply, hq, eq_X_mul_shift_add_const q]
        simp only [map_mul φ, map_add φ, hp, hC, mul_assoc]
        rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]
        simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_add, constantCoeff_X,
          constantCoeff_C, zero_mul, zero_add] }

/-- The rescalings `t ↦ at`, `a ∈ k^×`, as a homomorphism `k^× → Aut O`.
See more: frenkel-langlands-loop-groups, §3.5.4, pp. 91-92, prose.
Catalogue: rt-def-subgroup-aut-o-semidirect-product-decomposition-aut-o. -/
def rescaleAut : kˣ →* (PowerSeries k ≃ₐ[k] PowerSeries k) where
  toFun a := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (rescale (a : k))
      (rescale ((a⁻¹ : kˣ) : k))
      (RingHom.ext fun f => by
        simp only [Units.val_inv_eq_inv_val, RingHom.coe_comp, Function.comp_apply,
          rescale_rescale, ne_eq, Units.ne_zero, not_false_eq_true, inv_mul_cancel₀,
          rescale_one, RingHom.id_apply])
      (RingHom.ext fun f => by
        simp only [Units.val_inv_eq_inv_val, RingHom.coe_comp, Function.comp_apply,
          rescale_rescale, ne_eq, Units.ne_zero, not_false_eq_true, mul_inv_cancel₀,
          rescale_one, RingHom.id_apply])) fun c => by
      ext n; simp only [RingEquiv.ofRingHom_apply, algebraMap_eq, coeff_rescale, coeff_C]
      split_ifs with h <;> simp only [h, pow_zero, one_mul, mul_zero]
  map_one' := AlgEquiv.ext fun f => by
    simp only [Units.val_one, rescale_one, inv_one, AlgEquiv.ofRingEquiv_apply,
      RingEquiv.ofRingHom_apply, RingHom.id_apply, AlgEquiv.one_apply]
  map_mul' a b := AlgEquiv.ext fun f => by
    simp only [Units.val_mul, mul_inv_rev, mul_comm, Units.val_inv_eq_inv_val,
      AlgEquiv.ofRingEquiv_apply, RingEquiv.ofRingHom_apply, AlgEquiv.mul_apply, rescale_rescale]

/-- `Aut⁺ O ⊆ Aut O`: the coordinate changes `φ(t) = t + a₂t² + ⋯`, the kernel of `φ ↦ a₁`.
See more: frenkel-langlands-loop-groups, §3.5.4, pp. 91-92, prose.
Catalogue: rt-def-subgroup-aut-o-semidirect-product-decomposition-aut-o. -/
abbrev autPlus : Subgroup (PowerSeries k ≃ₐ[k] PowerSeries k) := (autLinearCoeff k).ker

/-- The decomposition `Aut O = k^× ⋉ Aut⁺ O` as the comparison homomorphism
`Aut⁺ O ⋊ k^× → Aut O`, `(φ, a) ↦ φ ∘ (t ↦ at)`, `k^×` acting on `Aut⁺ O` by conjugation.
See more: frenkel-langlands-loop-groups, §3.5.4, pp. 91-92, prose.
Catalogue: rt-def-subgroup-aut-o-semidirect-product-decomposition-aut-o. -/
def autSemidirect : autPlus k ⋊[MulAut.conjNormal.comp (rescaleAut k)] kˣ →*
    (PowerSeries k ≃ₐ[k] PowerSeries k) :=
  SemidirectProduct.lift (autPlus k).subtype (rescaleAut k) fun a => MonoidHom.ext fun φ => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      Subgroup.coe_subtype, MonoidHom.coe_coe, MulAut.conjNormal_apply, MulAut.conj_apply]

end PowerSeries

namespace AlgebraicGeometry.LoopGroup

/-- `Ẑ`, the profinite completion of `ℤ`. -/
local notation "Ẑ" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))

variable (L : Type*) [Group L] [TopologicalSpace L]

/-- Conjugacy of continuous homomorphisms `σ, τ : Ẑ → L`: `τ = g σ g⁻¹` for some `g ∈ L`.
See more: frenkel-langlands-loop-groups, §1.2.1, unnumbered, p. 24.
Catalogue: rt-def-naive-langlands-parameter-loop-group. -/
def naiveLanglandsParameterSetoid : Setoid (ContinuousMonoidHom Ẑ L) where
  r σ τ := ∃ g : L, ∀ x, τ x = g * σ x * g⁻¹
  iseqv := ⟨fun σ => ⟨1, fun x => by simp only [one_mul, inv_one, mul_one]⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, fun x => by simp only [h, inv_inv, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one]⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun x => by simp only [h', h, mul_inv_rev, mul_assoc]⟩⟩

/-- A naive Langlands parameter for the loop group with dual group `L = ᴸG`: an equivalence
(conjugacy) class of continuous homomorphisms `Ẑ ≅ Gal(F̄/F) → ᴸG`, `F = ℂ((t))`.
See more: frenkel-langlands-loop-groups, §1.2.1, unnumbered, p. 24.
Catalogue: rt-def-naive-langlands-parameter-loop-group. -/
def NaiveLanglandsParameter : Type _ := Quotient (naiveLanglandsParameterSetoid L)

end AlgebraicGeometry.LoopGroup

namespace Matrix

/-- The monoid of upper unitriangular `n × n` matrices.
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
def unitriangular (n : ℕ) (R : Type*) [CommRing R] : Submonoid (Matrix (Fin n) (Fin n) R) where
  carrier := {M | M.BlockTriangular id ∧ ∀ i, M i i = 1}
  one_mem' := ⟨blockTriangular_one, fun i => one_apply_eq i⟩
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun i => by
    rw [mul_apply, Finset.sum_eq_single i, ha.2 i, hb.2 i, one_mul]
    · exact fun j _ hj => (lt_or_gt_of_ne hj).elim (fun h => by rw [ha.1 h, zero_mul])
        fun h => by rw [hb.1 h, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]⟩

namespace GeneralLinearGroup

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The maximal unipotent subgroup `N ⊆ GL_n(R)` of upper unitriangular matrices (those whose
inverse is upper unitriangular too).
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
abbrev unitriangularGroup : Subgroup (GL (Fin n) R) := (unitriangular n R).units

/-- `u ↦ Σ_{i<n} u_{i,i+1}`, a homomorphism `N → R` on `N ⊆ GL_{n+1}(R)`.
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
def superdiagHom : unitriangularGroup (n + 1) R →* Multiplicative R where
  toFun u := Multiplicative.ofAdd (∑ i : Fin n,
    ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc i.succ)
  map_one' := by
    have h1 (i : Fin n) : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc i.succ = 0 :=
      one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne
    simp only [OneMemClass.coe_one, Units.val_one, h1, Finset.sum_const_zero, ofAdd_zero]
  map_mul' u v := by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have hu : u.1.1 ∈ unitriangular (n + 1) R := u.2.1
    have hv : v.1.1 ∈ unitriangular (n + 1) R := v.2.1
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [mul_apply, Finset.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne,
      hu.2 i.castSucc, hv.2 i.succ, one_mul, mul_one, add_comm]
    · exact fun j _ hj => (lt_or_gt_of_ne hj.1).elim (fun h => mul_eq_zero_of_left (hu.1 h) _)
        fun h => mul_eq_zero_of_right _ (hv.1 (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h)
          hj.2.symm))
    all_goals simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

variable {n R} {k : Type*} [AddCommGroup k] {M : Type*} [CommMonoid M]

/-- The local Whittaker character `Ψ_x(u) = ψ(res_x(Σ_i u_{i,i+1}))` of `N(K_x) ⊆ GL_{n+1}(K_x)`,
for an additive character `ψ` of `k` and the residue-trace `res_x = Tr_{k_x/k} ∘ Res_x : K_x → k`.
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
def localWhittakerChar (ψ : AddChar k M) (res : R →+ k) : unitriangularGroup (n + 1) R →* M :=
  ψ.toMonoidHom.comp ((AddMonoidHom.toMultiplicative res).comp (superdiagHom n R))

variable {P : Type u} {Kₓ : P → Type u} [∀ x, Field (Kₓ x)] (Oₓ : ∀ x, ValuationSubring (Kₓ x))

/-- `N(𝔸) ⊆ GL_{n+1}(𝔸)`, the adelic points whose every component lies in `N(K_x)`.
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
def adelicUnitriangular (n : ℕ) : Subgroup (adelic (n + 1) Oₓ) :=
  (Subgroup.pi Set.univ fun x => unitriangularGroup (n + 1) (Kₓ x)).comap
    RestrictedProduct.coeMonoidHom

/-- The Whittaker character `Ψ((u_x)) = ∏_x Ψ_x(u_x)` of `N(𝔸)`: a finite product, `res_x`
killing `O_x` and `u_x ∈ GL_{n+1}(O_x)` for almost all `x`.
See more: fgkv-geometric-whittaker, §2.2, prose.
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-con-whittaker-character. -/
def adelicWhittakerChar (ψ : AddChar k M) (res : ∀ x, Kₓ x →+ k)
    (hres : ∀ x, ∀ a ∈ Oₓ x, res x a = 0) : adelicUnitriangular Oₓ n →* M where
  toFun u := ∏ᶠ x, localWhittakerChar ψ (res x) ⟨u.1.1 x, u.2 x trivial⟩
  map_one' := (finprod_congr fun x => map_one (localWhittakerChar ψ (res x))).trans finprod_one
  map_mul' u v := by
    have hfin : ∀ w : adelicUnitriangular Oₓ n, (Function.mulSupport fun x =>
        localWhittakerChar ψ (res x) ⟨w.1.1 x, w.2 x trivial⟩).Finite := fun w =>
      (Filter.eventually_cofinite.1 w.1.2).subset fun x hx hw => hx <| by
        obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hw
        simp only [localWhittakerChar, superdiagHom, MonoidHom.coe_comp, Function.comp_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.toMultiplicative_apply_apply,
          toAdd_ofAdd, AddChar.toMonoidHom_apply]
        rw [hres x _ (sum_mem fun i _ => by
          rw [← hg, GeneralLinearGroup.map_apply]; exact (g i.castSucc i.succ).2),
          AddChar.map_zero_eq_one]
    rw [← finprod_mul_distrib (hfin u) (hfin v)]
    exact finprod_congr fun x => by rw [← map_mul]; rfl

end GeneralLinearGroup

end Matrix
