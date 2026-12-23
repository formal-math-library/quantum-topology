import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

open WithConv Multiplicative HopfAlgebra

namespace FrobeniusSanity

section Torus

variable (k : Type*) [Field k] (M : Type*) [CommGroup M]

/-- The comorphism `t ↦ t^q` of the `q`-power map of the split torus `Spec k[M]`. -/
abbrev torusFrob (q : ℕ) : MonoidAlgebra k M →ₐc[k] MonoidAlgebra k M :=
  MonoidAlgebra.mapDomainBialgHom k (powMonoidHom q)

/-- Test (split torus, e.g. `GL_1`): `t ↦ t^q` is the Frobenius of the split `F_q`-structure.
Catalogue: rt-def-frobenius-endomorphism. -/
theorem isFrobenius_torusFrob (hp : (ringChar k).Prime) (f : ℕ) (hf : 1 ≤ f) :
    IsFrobeniusEndomorphism (ringChar k ^ f) (torusFrob k M (ringChar k ^ f)) := by
  refine ⟨hp, ⟨f, hf, rfl⟩, eq_top_iff.2 ?_⟩
  rw [← (MonoidAlgebra.basis M k).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [MonoidAlgebra.basis_apply, Set.mem_ofPred_eq, MonoidAlgebra.mapDomainBialgHom_single,
    powMonoidHom_apply, MonoidAlgebra.single_pow, one_pow]

/-- Degenerate: on the trivial group `Spec k`, the identity is the Frobenius for every `q = p^f`.
Catalogue: rt-def-frobenius-endomorphism. -/
theorem isFrobenius_one_trivial (hp : (ringChar k).Prime) (f : ℕ) (hf : 1 ≤ f) :
    IsFrobeniusEndomorphism (ringChar k ^ f) (1 : k →ₐc[k] k) := by
  refine ⟨hp, ⟨f, hf, rfl⟩, eq_top_iff.2 fun x _ => ?_⟩
  have h1 : (1 : k) ∈ Submodule.span k {h : k | (1 : k →ₐc[k] k) h = h ^ (ringChar k ^ f)} :=
    Submodule.subset_span (by simp only [BialgHom.one_apply, Set.mem_ofPred_eq, one_pow])
  simpa using Submodule.smul_mem _ x h1

/-- Non-instance: `q = 1` is never the `q` of a Frobenius endomorphism.
Catalogue: rt-def-frobenius-endomorphism. -/
theorem not_isFrobenius_one {H : Type*} [CommRing H] [HopfAlgebra k H] (φ : H →ₐc[k] H) :
    ¬ IsFrobeniusEndomorphism 1 φ := by
  rintro ⟨hp, ⟨f, hf, h1⟩, -⟩
  have := Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt
  omega

/-- Characterisation: a Frobenius endomorphism is a Steinberg endomorphism (`m = 1`).
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem isSteinberg_of_isFrobenius {H : Type*} [CommRing H] [HopfAlgebra k H] {q : ℕ}
    {φ : H →ₐc[k] H} (h : IsFrobeniusEndomorphism q φ) : IsSteinbergEndomorphism φ :=
  ⟨1, q, le_rfl, by simpa using h⟩

/-- `(a, b) ↦ (b, a^p)` on `𝔾_m²`, whose square is the `p`-power map. -/
abbrev swapFrob (p : ℕ) :
    Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ :=
  (MonoidHom.snd _ _).prod ((powMonoidHom p).comp (MonoidHom.fst _ _))

/-- A Steinberg endomorphism only whose square is a Frobenius (`F² = F_p` on `𝔾_m²`).
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem isSteinberg_swapFrob (hp : (ringChar k).Prime) :
    IsSteinbergEndomorphism (MonoidAlgebra.mapDomainBialgHom k (swapFrob (ringChar k))) := by
  refine ⟨2, ringChar k ^ 1, by norm_num, ?_⟩
  have h2 : (MonoidAlgebra.mapDomainBialgHom k (swapFrob (ringChar k))) ^ 2 =
      torusFrob k _ (ringChar k ^ 1) := by
    rw [pow_two]
    change (MonoidAlgebra.mapDomainBialgHom k _).comp (MonoidAlgebra.mapDomainBialgHom k _) = _
    rw [← MonoidAlgebra.mapDomainBialgHom_comp]
    congr 1
    exact MonoidHom.ext fun x => Prod.ext
      (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.prod_apply,
        MonoidHom.coe_snd, MonoidHom.coe_fst, powMonoidHom_apply, pow_one, Prod.pow_fst])
      (by simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.prod_apply,
        MonoidHom.coe_snd, MonoidHom.coe_fst, powMonoidHom_apply, pow_one, Prod.pow_snd])
  rw [h2]
  exact isFrobenius_torusFrob k _ hp 1 le_rfl

/-- Non-instance: in characteristic zero no endomorphism is Steinberg.
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem not_isSteinberg_charZero [CharZero k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    (φ : H →ₐc[k] H) : ¬ IsSteinbergEndomorphism φ := by
  rintro ⟨m, q, -, hp, -⟩
  exact Nat.not_prime_zero (ringChar.eq_zero (R := k) ▸ hp)

/-- The tangent vector `t ↦ 1 + ε` of `𝔾_m = Spec k[ℤ]` at `1`, a `k[ε]`-point. -/
def gmTangent : MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] DualNumber k :=
  MonoidAlgebra.lift k (DualNumber k) (Multiplicative ℤ)
    ((Units.coeHom _).comp (zpowersHom _ ⟨1 + (DualNumber.eps : DualNumber k),
      1 - (DualNumber.eps : DualNumber k),
      by rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps, sub_zero,
        sub_add_cancel],
      by rw [sub_mul, one_mul, mul_add, mul_one, DualNumber.eps_mul_eps, add_zero,
        add_sub_cancel_right]⟩))

/-- Non-instance (characteristic `p`): the identity of `𝔾_m` is not Steinberg. Every power is
`1`, and `h = h^q` forces `dh = q h^{q-1} dh = 0` at the tangent vector `t ↦ 1 + ε`; `dt = 1`.
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem not_isSteinberg_one_gm :
    ¬ IsSteinbergEndomorphism (1 : MonoidAlgebra k (Multiplicative ℤ) →ₐc[k] _) := by
  rintro ⟨m, q, -, hp, ⟨f, hf, rfl⟩, hspan⟩
  rw [one_pow] at hspan
  let L := TrivSqZeroExt.sndHom k k ∘ₗ (gmTangent k).toLinearMap
  have hle : Submodule.span k {h : MonoidAlgebra k (Multiplicative ℤ) |
      (1 : MonoidAlgebra k (Multiplicative ℤ) →ₐc[k] _) h = h ^ (ringChar k ^ f)} ≤
      LinearMap.ker L := by
    refine Submodule.span_le.2 fun h hh => ?_
    change TrivSqZeroExt.snd (gmTangent k h) = 0
    rw [show h = h ^ (ringChar k ^ f) from hh, map_pow, TrivSqZeroExt.snd_pow, nsmul_eq_mul,
      Nat.cast_pow, ringChar.Nat.cast_ringChar, zero_pow (by omega), zero_mul]
  have ht := hle (hspan ▸ Submodule.mem_top (x := MonoidAlgebra.single (ofAdd 1) (1 : k)))
  change TrivSqZeroExt.snd (gmTangent k (MonoidAlgebra.single (ofAdd 1) 1)) = 0 at ht
  simp [gmTangent] at ht

/-- Degenerate: `G^{id} = G(k)` (fixed points, not the kernel).
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem fixedPointSubgroup_one {H : Type*} [CommRing H] [HopfAlgebra k H] :
    fixedPointSubgroup (1 : H →ₐc[k] H) = ⊤ :=
  eq_top_iff.2 fun _ _ => Units.ext <| ofConv_injective <| AlgHom.ext fun _ => rfl

/-- Agreement: `pointsEnd φ` is `Points.comap φ` of `GeometricLanglands.AffineFlag` (`g ↦ g ∘ φ`).
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
theorem pointsEnd_eq_comap {H : Type*} [CommRing H] [HopfAlgebra k H] (φ : H →ₐc[k] H)
    (R : Type*) [CommRing R] [Algebra k R] : pointsEnd φ R = Points.comap k φ R :=
  rfl

/-- Degenerate: the trivial group has order polynomial `1`.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem isOrderPolynomial_trivial (q : ℕ) : IsOrderPolynomial (1 : k →ₐc[k] k) q 1 :=
  ⟨Polynomial.monic_one, 1, le_rfl, fun m _ _ => by
    simp only [one_pow, Nat.card_unique, Nat.cast_one, Polynomial.eval_one]⟩

/-- Non-instance: for `q ≥ 2`, `X` is not the order polynomial of the trivial group.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem not_isOrderPolynomial_X_trivial (q : ℕ) (hq : 2 ≤ q) :
    ¬ IsOrderPolynomial (1 : k →ₐc[k] k) q Polynomial.X := by
  rintro ⟨-, δ, -, h⟩
  have := h 1 le_rfl (Nat.coprime_one_left δ)
  simp only [Nat.card_unique, Nat.cast_one, pow_one, Polynomial.eval_X] at this
  omega

/-- `G(k) ≅ kˣ` for `G = 𝔾_m = Spec k[ℤ]`, `g ↦ g(t)`. -/
def gmPoints : Points k (MonoidAlgebra k (Multiplicative ℤ)) k ≃* kˣ :=
  (Units.mapEquiv ((MonoidAlgebra.liftMulEquiv k k (Multiplicative ℤ)).symm.trans
    (MonoidHom.toHomUnitsMulEquiv.trans (zpowersMulHom kˣ).symm))).trans toUnits.symm

/-- `gmPoints` is evaluation at `t`. -/
lemma gmPoints_val (g : Points k (MonoidAlgebra k (Multiplicative ℤ)) k) :
    (gmPoints k g : k) = g.val.ofConv (MonoidAlgebra.single (ofAdd 1) 1) := by
  rfl

/-- `F(g)(t) = g(t)^Q` for `F = (t ↦ t^Q)`. -/
lemma gmPoints_pointsEnd (Q : ℕ) (g : Points k (MonoidAlgebra k (Multiplicative ℤ)) k) :
    gmPoints k (pointsEnd (torusFrob k _ Q) k g) = gmPoints k g ^ Q := by
  ext
  rw [Units.val_pow_eq_pow_val, gmPoints_val, gmPoints_val, ← map_pow, MonoidAlgebra.single_pow,
    one_pow]
  change g.val.ofConv (torusFrob k _ Q (MonoidAlgebra.single (ofAdd 1) 1)) = _
  simp only [MonoidAlgebra.mapDomainBialgHom_single, powMonoidHom_apply]

/-- `(t ↦ t^q)^m = (t ↦ t^{q^m})`. -/
lemma torusFrob_pow (q m : ℕ) : torusFrob k M q ^ m = torusFrob k M (q ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    change 1 = MonoidAlgebra.mapDomainBialgHom k (powMonoidHom 1 : M →* M)
    rw [show (powMonoidHom 1 : M →* M) = MonoidHom.id M from
      MonoidHom.ext fun x => pow_one x, MonoidAlgebra.mapDomainBialgHom_id]
    rfl
  | succ m ih =>
    rw [pow_succ, ih]
    change (MonoidAlgebra.mapDomainBialgHom k _).comp (MonoidAlgebra.mapDomainBialgHom k _) = _
    rw [← MonoidAlgebra.mapDomainBialgHom_comp]
    congr 1
    exact MonoidHom.ext fun x => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, powMonoidHom_apply, ← pow_mul,
        pow_succ, mul_comm]

/-- `|𝔾_m^F| = Q - 1` for `F = (t ↦ t^Q)`, `Q ≥ 2` divisible by `char k`. -/
lemma card_fixed_gm [IsAlgClosed k] (Q : ℕ) (hQ1 : 2 ≤ Q) (hQ0 : (Q : k) = 0) :
    Nat.card (fixedPointSubgroup (torusFrob k (Multiplicative ℤ) Q)) = Q - 1 := by
  have hcast : ((Q - 1 : ℕ) : k) = -1 := by
    rw [Nat.cast_sub (by omega), hQ0]; simp only [Nat.cast_one, zero_sub]
  have : NeZero ((Q - 1 : ℕ) : k) := ⟨by rw [hcast]; exact neg_ne_zero.2 one_ne_zero⟩
  have : NeZero (Q - 1) := ⟨by omega⟩
  have hmap : (fixedPointSubgroup (torusFrob k (Multiplicative ℤ) Q)).map
      (gmPoints k).toMonoidHom = rootsOfUnity (Q - 1) k := by
    ext c
    rw [Subgroup.mem_map_equiv, mem_rootsOfUnity]
    change pointsEnd _ k _ = (gmPoints k).symm c ↔ _
    rw [← (gmPoints k).injective.eq_iff, gmPoints_pointsEnd, MulEquiv.apply_symm_apply]
    obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
    simp only [pow_succ, mul_eq_right, add_tsub_cancel_right]
  rw [Nat.card_congr (((gmPoints k).subgroupMap _).trans (MulEquiv.subgroupCongr hmap)).toEquiv,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- Test (`GL_1`): the order polynomial of `(𝔾_m, t ↦ t^q)` is `X - 1`, `|GL_1(q^m)| = q^m - 1`.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem isOrderPolynomial_gm [IsAlgClosed k] (hp : (ringChar k).Prime) (f : ℕ) (hf : 1 ≤ f) :
    IsOrderPolynomial (torusFrob k (Multiplicative ℤ) (ringChar k ^ f)) (ringChar k ^ f)
      (Polynomial.X - 1) := by
  refine ⟨by simpa using Polynomial.monic_X_sub_C (1 : ℤ), 1, le_rfl, fun m hm _ => ?_⟩
  have hQ1 : 2 ≤ (ringChar k ^ f) ^ m := by
    have := Nat.one_lt_pow (by omega : m ≠ 0) (Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt)
    omega
  have hQ0 : (((ringChar k ^ f) ^ m : ℕ) : k) = 0 := by
    rw [← pow_mul, Nat.cast_pow, ringChar.Nat.cast_ringChar, zero_pow (by positivity)]
  rw [torusFrob_pow, card_fixed_gm k _ hQ1 hQ0, Nat.cast_sub (by omega)]
  simp only [Nat.cast_pow, Nat.cast_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]

/-- Characterisation: for `q ≥ 2` an order polynomial is unique (two agree at every `q^m`,
`m ≡ 1 mod δδ'`).
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem isOrderPolynomial_unique {H : Type*} [CommRing H] [HopfAlgebra k H] {φ : H →ₐc[k] H}
    {q : ℕ} (hq : 2 ≤ q) {P P' : Polynomial ℤ} (hP : IsOrderPolynomial φ q P)
    (hP' : IsOrderPolynomial φ q P') : P = P' := by
  obtain ⟨-, δ, hδ, h⟩ := hP
  obtain ⟨-, δ', hδ', h'⟩ := hP'
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective fun j : ℕ => (q : ℤ) ^ (δ * δ' * j + 1) := by
    intro a b hab
    simp only at hab
    have h1 : q ^ (δ * δ' * a + 1) = q ^ (δ * δ' * b + 1) := by exact_mod_cast hab
    have h2 := Nat.pow_right_injective hq h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hδ hδ') (Nat.add_right_cancel h2)
  refine Set.infinite_of_injective_forall_mem hinj fun j => ?_
  have hc : (δ * δ' * j + 1).Coprime δ := by
    rw [show δ * δ' * j + 1 = δ * (δ' * j) + 1 by ring]
    exact (Nat.coprime_mul_left_add_left 1 δ _).2 (Nat.coprime_one_left δ)
  have hc' : (δ * δ' * j + 1).Coprime δ' := by
    rw [show δ * δ' * j + 1 = δ' * (δ * j) + 1 by ring]
    exact (Nat.coprime_mul_left_add_left 1 δ' _).2 (Nat.coprime_one_left δ')
  change Polynomial.eval _ P = Polynomial.eval _ P'
  rw [← h _ (Nat.le_add_left 1 _) hc, ← h' _ (Nat.le_add_left 1 _) hc']

/-- Characterisation: for `q ≥ 2`, `orderPolynomial` is the order polynomial whenever one exists.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem orderPolynomial_eq {H : Type*} [CommRing H] [HopfAlgebra k H] {φ : H →ₐc[k] H} {q : ℕ}
    (hq : 2 ≤ q) {P : Polynomial ℤ} (hP : IsOrderPolynomial φ q P) : orderPolynomial φ q = P := by
  have hex : ∃ P, IsOrderPolynomial φ q P := ⟨P, hP⟩
  rw [orderPolynomial, dif_pos hex]
  exact isOrderPolynomial_unique k hq hex.choose_spec hP

/-- Degenerate: for `q ≥ 2` the order polynomial of the trivial group is `1`.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem orderPolynomial_trivial {q : ℕ} (hq : 2 ≤ q) : orderPolynomial (1 : k →ₐc[k] k) q = 1 :=
  orderPolynomial_eq k hq (isOrderPolynomial_trivial k q)

/-- Test (`GL_1`): the order polynomial of `(𝔾_m, t ↦ t^{p^f})` is `X - 1`.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
theorem orderPolynomial_gm [IsAlgClosed k] (hp : (ringChar k).Prime) (f : ℕ) (hf : 1 ≤ f) :
    orderPolynomial (torusFrob k (Multiplicative ℤ) (ringChar k ^ f)) (ringChar k ^ f) =
      Polynomial.X - 1 :=
  orderPolynomial_eq k (le_trans hp.two_le (Nat.le_self_pow (by omega) _))
    (isOrderPolynomial_gm k hp f hf)

end Torus

section Setup

variable {k : Type*} [Field k] [IsAlgClosed k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y]

/-- Characterisation: the `F` of the standing setup is a Steinberg endomorphism.
Catalogue: rt-con-standing-setup-8-connected-reductive-g-steinberg-f-no-suzuki. -/
theorem setup_isSteinberg (S : ReductiveGroupWithFrobenius k H ι X Y) :
    IsSteinbergEndomorphism S.frobenius :=
  isSteinberg_of_isFrobenius k S.isFrobenius

/-- Characterisation: in the standing setup `q = p^f > 1` is an integral power of `p = char k`
(no Suzuki or Ree `q`).
Catalogue: rt-con-standing-setup-8-connected-reductive-g-steinberg-f-no-suzuki. -/
theorem setup_q (S : ReductiveGroupWithFrobenius k H ι X Y) :
    (ringChar k).Prime ∧ 1 < S.q ∧ ∃ f, 1 ≤ f ∧ S.q = ringChar k ^ f := by
  obtain ⟨hp, ⟨f, hf, hq⟩, -⟩ := S.isFrobenius
  exact ⟨hp, hq ▸ Nat.one_lt_pow (by omega) hp.one_lt, f, hf, hq⟩

/-- Degenerate: in characteristic zero there is no standing setup (no Frobenius endomorphism).
Catalogue: rt-con-standing-setup-8-connected-reductive-g-steinberg-f-no-suzuki. -/
theorem setup_isEmpty_charZero [CharZero k] : IsEmpty (ReductiveGroupWithFrobenius k H ι X Y) :=
  ⟨fun S => Nat.not_prime_zero (ringChar.eq_zero (R := k) ▸ S.isFrobenius.1)⟩

end Setup

section Lang

/-- Characterisation: `L(g) = 1` iff `g ∈ G^F`.
Catalogue: rt-def-lang-map. -/
theorem langMap_eq_one_iff {G : Type*} [Group G] (F : G →* G) (g : G) :
    F.langMap g = 1 ↔ g ∈ MonoidHom.eqLocus F (MonoidHom.id G) := by
  change g⁻¹ * F g = 1 ↔ F g = g
  rw [inv_mul_eq_one, eq_comm]

/-- Characterisation: `L` is constant on right `G^F`-cosets' left translates: `L(hg) = L(g)`.
Catalogue: rt-def-lang-map. -/
theorem langMap_mul_fixed {G : Type*} [Group G] (F : G →* G) (h g : G) (hh : F h = h) :
    F.langMap (h * g) = F.langMap g := by
  simp only [MonoidHom.langMap, mul_inv_rev, map_mul, hh, mul_assoc, inv_mul_cancel_left]

/-- Test (non-abelian): for `F = conj (0 1)` on `S_3`, `L((0 2)) = (0 2)(1 2)`, not `(1 2)(0 2)`.
Catalogue: rt-def-lang-map. -/
theorem langMap_perm :
    (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.langMap (Equiv.swap 0 2) =
      Equiv.swap 0 2 * Equiv.swap 1 2 := by
  decide

end Lang

section Chevalley

open ChevalleyGroup

variable {F : Type*} [Field F] {l : ℕ} {G : Type*} [Group G]

/-- Characterisation: `F_p` is unique (the root elements generate).
Catalogue: rt-def-standard-frobenius-endomorphism. -/
theorem isStandardFrobenius_unique {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
    (S : System F Φ Δ G) {φ ψ : G →* G} (hφ : S.IsStandardFrobenius φ)
    (hψ : S.IsStandardFrobenius ψ) : φ = ψ := by
  refine MonoidHom.eq_of_eqOn_dense S.closure_eq_top ?_
  intro y hy
  simp only [Set.mem_iUnion, Set.mem_range] at hy
  obtain ⟨α, -, t, rfl⟩ := hy
  rw [show t = ofAdd (toAdd t) from rfl, hφ.2, hψ.2]

/-- Non-instance: there is no `F_p` in characteristic zero.
Catalogue: rt-def-standard-frobenius-endomorphism. -/
theorem not_isStandardFrobenius_charZero [CharZero F] {Φ : Set (Fin l → ℤ)}
    {Δ : Fin l → Fin l → ℤ} (S : System F Φ Δ G) (φ : G →* G) : ¬ S.IsStandardFrobenius φ :=
  fun h => Nat.not_prime_zero (by simpa [ringChar.eq_zero] using h.1)

/-- Over `𝔽_p` the identity is the standard Frobenius `F_p` (`t^p = t`).
Catalogue: rt-def-standard-frobenius-endomorphism. -/
theorem isStandardFrobenius_id_zmod {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ} (p : ℕ)
    [Fact p.Prime] (S : System (ZMod p) Φ Δ G) : S.IsStandardFrobenius (MonoidHom.id G) := by
  unfold System.IsStandardFrobenius
  rw [ZMod.ringChar_zmod_n]
  exact ⟨Fact.out, fun α t => by rw [ZMod.pow_card]; rfl⟩

variable (S : System F (rootsB l) (simpleRootB l) G)

/-- Agreement: `F_p^f` is a standard Frobenius `F_{p^f}` in the sense of `TypeD.Basic`.
Catalogue: rt-def-standard-frobenius-endomorphism. -/
theorem isStandardFrobenius_pow {φ : G →* G} (hφ : S.IsStandardFrobenius φ) (f : ℕ)
    (hf : 1 ≤ f) : ∃ ψ : S.StandardFrobenius (ringChar F ^ f),
      ψ.toHom = (show Monoid.End G from φ) ^ f := by
  have key : ∀ n α (t : F), ((show Monoid.End G from φ) ^ n) (S.x α (ofAdd t)) =
      S.x α (ofAdd (t ^ ringChar F ^ n)) := by
    intro n
    induction n with
    | zero => intro α t; simp only [pow_zero, pow_one]; rfl
    | succ n ih =>
      intro α t
      rw [pow_succ']
      change φ (((show Monoid.End G from φ) ^ n) (S.x α (ofAdd t))) = _
      rw [ih, hφ.2, ← pow_mul, ← pow_succ]
  exact ⟨⟨(show Monoid.End G from φ) ^ f, key f, Nat.one_lt_pow (by omega) hφ.1.one_lt⟩, rfl⟩

/-- Agreement: `Ḡ^F ∩ G_k = D_{k,sc}(q)` (`smallRankFinite`) for the untwisted `F = F_q`.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem typeDFrobenius_one_fixed {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (k' : ℕ) :
    MonoidHom.eqLocus (S.typeDFrobenius φ ϖ 1) (MonoidHom.id G) ⊓ S.levelSubgroup {i | i < k'} =
      S.smallRankFinite k' φ ϖ 1 := by
  ext g
  simp only [Subgroup.mem_inf, System.smallRankFinite, System.typeDFrobenius, ↓reduceIte]
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

/-- Characterisation: the twisted `F_q ∘ γ̄` agrees with `F_q` on the centraliser of `n°_1`.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem typeDFrobenius_neg_of_commute {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (x : G) (h : Commute x (S.graphWeylElt ϖ)) :
    S.typeDFrobenius φ ϖ (-1) x = φ.toHom x := by
  rw [System.typeDFrobenius, if_neg (by decide), MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv, mul_assoc, h.eq, inv_mul_cancel_left]

/-- Test (twisted branch): for `ε = -1`, `F(x_{e_1}(u)) = x_{-e_1}(u^q)` (`γ̄` swaps `±e_1`).
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem typeDFrobenius_neg_x {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (hl : 0 < l) (u : F) :
    S.typeDFrobenius φ ϖ (-1) (S.x (unitVec l 0) (ofAdd u)) =
      S.x (-unitVec l 0) (ofAdd (u ^ q)) := by
  have hα : unitVec l 0 ∈ rootsB l := Or.inr ⟨0, hl, Or.inl rfl⟩
  have hinv : (S.graphWeylElt ϖ)⁻¹ = weylElt S.x (unitVec l 0) (-(ϖ : Fˣ)) := by
    simp only [System.graphWeylElt, weylElt, mul_inv_rev, ← map_inv, ← ofAdd_neg, Units.val_neg,
      Units.val_inv_eq_inv_val, inv_neg, neg_neg, mul_assoc]
  have hu : -(((-(ϖ : Fˣ))⁻¹ : Fˣ) : F) ^ 2 * u = u := by
    rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_pow, neg_sq, ϖ.2, inv_neg, inv_one, neg_neg,
      one_mul]
  rw [System.typeDFrobenius, if_neg (by decide), MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, hinv, S.weyl_conj _ hα, hu, φ.map_x]

/-- Characterisation: `F_q = F_p^f ∈ E(G)`.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem pow_mem_typeDFieldGraphEnd (φ : G →* G) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (f : ℕ) :
    (show Monoid.End G from φ) ^ f ∈ S.typeDFieldGraphEnd φ ϖ :=
  Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert _ _)) f

/-- Characterisation: the graph automorphism `γ̄ = (x ↦ n°_1⁻¹ x n°_1)` lies in `E(G)`.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem graphEnd_mem_typeDFieldGraphEnd (φ : G →* G) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) :
    (show Monoid.End G from (MulAut.conj (S.graphWeylElt ϖ)⁻¹).toMonoidHom) ∈
      S.typeDFieldGraphEnd φ ϖ :=
  Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- Characterisation: for `F_q = F_p^f`, both `F_q` and `F_q ∘ γ̄` (either sign `ε`) lie in `E(G)`.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
theorem typeDFrobenius_mem_typeDFieldGraphEnd {q : ℕ} (φq : S.StandardFrobenius q)
    (φ : G →* G) (f : ℕ) (hφ : φq.toHom = (show Monoid.End G from φ) ^ f)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ε : ℤˣ) :
    (show Monoid.End G from S.typeDFrobenius φq ϖ ε) ∈ S.typeDFieldGraphEnd φ ϖ := by
  have hq : (show Monoid.End G from φq.toHom) ∈ S.typeDFieldGraphEnd φ ϖ :=
    hφ ▸ pow_mem_typeDFieldGraphEnd S φ ϖ f
  rw [System.typeDFrobenius]
  split_ifs
  · exact hq
  · exact Submonoid.mul_mem _ hq (graphEnd_mem_typeDFieldGraphEnd S φ ϖ)

end Chevalley

section Twist

variable {k : Type*} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p] {V : Type*}
  [AddCommGroup V] [Module k V]

/-- Characterisation: in `V^{(1)}`, `b^p · v = b v` (the twist is by `a^{1/p}`, not `a^p`).
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
theorem pow_smul_of (b : k) (v : V) :
    (b ^ p) • FrobeniusTwist.of k p V v = FrobeniusTwist.of k p V (b • v) := by
  rw [FrobeniusTwist.smul_of, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

/-- Characterisation: `α^p(v) = α(v)^p`.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
theorem dualPow_apply (α : Module.Dual k V) (v : V) :
    FrobeniusTwist.dualPow (FrobeniusTwist.of k p _ α) (FrobeniusTwist.of k p V v) = α v ^ p :=
  frobenius_def p (α v)

/-- Characterisation: `α ↦ α^p` is `k`-linear `(V^*)^{(1)} → (V^{(1)})^*`.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
theorem dualPow_smul (a : k) (α : FrobeniusTwist k p (Module.Dual k V)) :
    FrobeniusTwist.dualPow (a • α) = a • FrobeniusTwist.dualPow α := by
  refine LinearMap.ext fun v => ?_
  change frobenius k p (((frobeniusEquiv k p).symm a • (show Module.Dual k V from α))
    ((FrobeniusTwist.of k p V).symm v)) = a • frobenius k p ((show Module.Dual k V from α)
    ((FrobeniusTwist.of k p V).symm v))
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, frobenius_apply_frobeniusEquiv_symm, smul_eq_mul]

/-- Characterisation: `α ↦ α^p` is bijective `(V^*)^{(1)} ≅ (V^{(1)})^*`.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
theorem dualPow_bijective :
    Function.Bijective (FrobeniusTwist.dualPow (k := k) (p := p) (V := V)) := by
  refine ⟨fun α β h => (FrobeniusTwist.of k p _).symm.injective (LinearMap.ext fun v =>
    frobenius_inj k p (LinearMap.congr_fun h (FrobeniusTwist.of k p V v))), fun γ => ?_⟩
  have hs : ∀ (a : k) (v : V), FrobeniusTwist.of k p V (a • v) =
      (a ^ p) • FrobeniusTwist.of k p V v := fun a v => (pow_smul_of a v).symm
  let δ : Module.Dual k V :=
    { toFun := fun v => (frobeniusEquiv k p).symm (γ (FrobeniusTwist.of k p V v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun a v => by
        rw [hs, map_smul, smul_eq_mul, map_mul, ← frobenius_def,
          frobeniusEquiv_symm_apply_frobenius, RingHom.id_apply, smul_eq_mul] }
  refine ⟨FrobeniusTwist.of k p _ δ, LinearMap.ext fun v => ?_⟩
  change frobenius k p ((frobeniusEquiv k p).symm (γ v)) = γ v
  exact frobenius_apply_frobeniusEquiv_symm k p _

end Twist

end FrobeniusSanity
