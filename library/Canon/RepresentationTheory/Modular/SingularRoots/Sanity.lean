import Canon.RepresentationTheory.Modular.SingularRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open RootPairing

namespace SingularRootsSanity

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp [sl2]

lemma sl2_coroot (u : ℤˣ) : sl2.coroot u = u := by simp [sl2]

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp [sl2]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp [sl2, mul_assoc]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rcases units_int_cases u with rfl | rfl <;>
    simp [Finset.mem_filter, sl2Base_isPos_one, sl2Base_not_isPos_neg_one]

/-- The least `m > 0` with `m = x` in `𝔽₅`. -/
lemma sInf_pos_cast_eq {x : ZMod 5} (n : ℕ) (hn : 0 < n) (hx : (n : ZMod 5) = x)
    (hmin : ∀ m < n, 0 < m → (m : ZMod 5) ≠ x) :
    sInf {m : ℕ | 0 < m ∧ (m : ZMod 5) = x} = n :=
  le_antisymm (Nat.sInf_le ⟨hn, hx⟩)
    (le_csInf ⟨n, hn, hx⟩ fun m hm => not_lt.1 fun h => hmin m h hm.1 hm.2)

/-- The Case 1 structural map `Y = ℤ → 𝔽₅`, `y ↦ y mod 5`. -/
def π₅ : ℤ →+ ZMod 5 := Int.castAddHom (ZMod 5)

/-- The Case 1 structural map `Y = ℤ → 𝔽₅(X)`, `y ↦ y X`. -/
noncomputable def πX : ℤ →+ RatFunc (ZMod 5) :=
  (AddMonoidHom.mulRight RatFunc.X).comp (Int.castAddHom _)

lemma ratFunc_X_pow_sub_ne_zero : (RatFunc.X ^ 5 - RatFunc.X : RatFunc (ZMod 5)) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_sub, ne_eq,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := ZMod 5))]
  exact FiniteField.X_pow_card_sub_X_ne_zero (ZMod 5) (by norm_num)

/-- The Case 2 character `ℤR → A`, `β ↦ a^β`, of the `SL₂` root lattice `2ℤ`. -/
def chi {A : Type*} [CommRing A] (a : Aˣ) : Multiplicative (sl2.rootSpan ℤ) →* A :=
  (Units.coeHom A).comp ((zpowersHom Aˣ a).comp
    (AddMonoidHom.toMultiplicative (sl2.rootSpan ℤ).subtype.toAddMonoidHom))

lemma chi_apply_one {A : Type*} [CommRing A] (a : Aˣ) :
    chi a (Multiplicative.ofAdd (sl2.rootSpanMem ℤ 1)) = (a : A) ^ 2 := by
  have h : ((sl2.rootSpanMem ℤ 1 : sl2.rootSpan ℤ) : ℤ) = 2 := by simp [sl2]
  simp [chi, h]

/-- Over the prime field `𝔽_p` every root is `π`-singular (`π(H_β) ∈ 𝔽_p` always).
Catalogue: rt-def-singular-roots-r. -/
theorem mem_singularRoots_zmod {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {p : ℕ} [Fact p.Prime] (π : N →+ ZMod p) (i : ι) :
    i ∈ P.singularRoots p π := by
  simp [RootPairing.singularRoots, ZMod.pow_card]

/-- Characterisation (AJS 5.2, non-field `A`): for `A = ℤ`, `π(H_α) = 2`, `p = 2`, the root `α`
is singular: `2² - 2 = 2` is nonzero but not a unit.
Catalogue: rt-def-singular-roots-r. -/
theorem one_mem_singularRoots_int : (1 : ℤˣ) ∈ sl2.singularRoots 2 (AddMonoidHom.mulLeft 2) := by
  simp only [RootPairing.singularRoots, Set.mem_ofPred_eq, AddMonoidHom.coe_mulLeft, sl2_coroot,
    Units.val_one]
  norm_num [Int.isUnit_iff]

/-- Non-instance: over `𝔽₅(X)` with `π(H_β) = ±X ∉ 𝔽₅`, no root is singular.
Catalogue: rt-def-singular-roots-r. -/
theorem not_mem_singularRoots_ratFunc (u : ℤˣ) : u ∉ sl2.singularRoots 5 πX := by
  have hX := ratFunc_X_pow_sub_ne_zero
  simp only [RootPairing.singularRoots, Set.mem_ofPred_eq, not_not, isUnit_iff_ne_zero, πX,
    AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulRight,
    sl2_coroot]
  rcases units_int_cases u with rfl | rfl
  · simpa using hX
  · intro h
    apply hX
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
    linear_combination -h

/-- Test (Case 2): the augmentation `K_β ↦ 1` makes every root singular.
Catalogue: rt-def-singular-roots-r. -/
theorem mem_singularRootsQuantum_one {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (A : Type*) [CommRing A] [Nontrivial A] (p : ℕ) (i : ι) :
    i ∈ P.singularRootsQuantum p (1 : Multiplicative (P.rootSpan ℤ) →* A) := by
  simp [RootPairing.singularRootsQuantum]

/-- Characterisation (Case 2, `A = 𝔽₇`, `p = 3`): `π(K_α) = 3² = 2` has `2⁶ = 1` but `2² ≠ 1`;
`α` is singular (the exponent is `2p`).
Catalogue: rt-def-singular-roots-r. -/
theorem one_mem_singularRootsQuantum_zmod7 :
    (1 : ℤˣ) ∈ sl2.singularRootsQuantum 3 (chi (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) := by
  simp only [RootPairing.singularRootsQuantum, Set.mem_ofPred_eq, chi_apply_one]
  rw [show ((3 : ZMod 7) ^ 2) ^ (2 * 3) - 1 = 0 by decide]
  exact not_isUnit_zero

/-- Non-instance (Case 2, `A = ℚ`, `p = 3`): `π(K_α) = 4`, `4⁶ - 1` is a unit; `α` is not singular.
Catalogue: rt-def-singular-roots-r. -/
theorem one_not_mem_singularRootsQuantum_rat :
    (1 : ℤˣ) ∉ sl2.singularRootsQuantum 3 (chi (⟨2, 1 / 2, by norm_num, by norm_num⟩ : ℚˣ)) := by
  simp only [RootPairing.singularRootsQuantum, Set.mem_ofPred_eq, chi_apply_one, not_not]
  exact isUnit_iff_ne_zero.2 (by norm_num)

/-- Characterisation: `⟨ρ, β^∨⟩ = ±1` for the two roots of `SL₂` (`ρ` is the fundamental weight).
Catalogue: rt-not-n-residue-attached-root-r. -/
theorem sl2Base_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing, Units.val_one]
  omega

/-- Agreement: for `S` all roots, `W_{S,p}` is the level-`p` affine Weyl group `W_p`.
Catalogue: rt-not-w-p-affine-weyl-group-r-level-p. -/
theorem affineWeylGroupLevelOn_univ {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (p : ℤ) :
    P.affineWeylGroupLevelOn Set.univ p = P.affineWeylGroupLevel p := by
  simp only [affineWeylGroupLevelOn, affineWeylGroupLevel]
  congr 1
  ext w
  constructor
  · rintro ⟨i, -, m, rfl⟩
    exact ⟨(i, m), rfl⟩
  · rintro ⟨⟨i, m⟩, rfl⟩
    exact ⟨i, Set.mem_univ _, m, rfl⟩

/-- Degenerate: with no singular roots, `W_{π,p}` is trivial.
Catalogue: rt-not-w-p-affine-weyl-group-r-level-p. -/
theorem affineWeylGroupLevelOn_empty {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (p : ℤ) :
    P.affineWeylGroupLevelOn ∅ p = ⊥ := by
  simp [affineWeylGroupLevelOn]

/-- Characterisation (AJS 5.2, non-field `A`): over `A = ℤ`, `π(H_β) = 2` and `p = 2` make `β`
singular, since `2² - 2 = 2` is nonzero but not a unit. Catches the field-only condition
`π(H_β)^p = π(H_β)`.
Catalogue: rt-def-singular-roots-r. -/
theorem mem_singularRoots_two_of_eq_two {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (π : N →+ ℤ) (i : ι) (h : π (P.coroot i) = 2) :
    i ∈ P.singularRoots 2 π := by
  show ¬ IsUnit (π (P.coroot i) ^ 2 - π (P.coroot i))
  rw [h]
  norm_num [Int.isUnit_iff]

/-- Characterisation (Case 2, `A = 𝔽₇`, `p = 3`): `π(K_β) = 2` has `2⁶ = 1`, so `β` is singular
although `2² ≠ 1`. Catches the exponent `2` in place of `2p`.
Catalogue: rt-def-singular-roots-r. -/
theorem mem_singularRootsQuantum_three_of_eq_two {ι M N : Type} [AddCommGroup M]
    [AddCommGroup N] (P : RootPairing ι ℤ M N) (χ : Multiplicative (P.rootSpan ℤ) →* ZMod 7)
    (i : ι) (h : χ (Multiplicative.ofAdd (P.rootSpanMem ℤ i)) = 2) :
    i ∈ P.singularRootsQuantum 3 χ := by
  show ¬ IsUnit (χ (Multiplicative.ofAdd (P.rootSpanMem ℤ i)) ^ (2 * 3) - 1)
  rw [h, show (2 : ZMod 7) ^ (2 * 3) - 1 = 0 by decide]
  rintro ⟨u, hu⟩
  have h1 := u.mul_inv
  rw [hu, zero_mul] at h1
  exact absurd h1 (by decide)

/-- Characterisation (rank one): when `β` is the only positive root, `⟨ρ, β^∨⟩ = ½⟨β, β^∨⟩ = 1`.
Catches the pairing of `2ρ` (no halving).
Catalogue: rt-not-n-residue-attached-root-r. -/
theorem rhoPairing_eq_one_of_isPos_iff {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base) (i : ι)
    (hpos : ∀ j, b.IsPos j ↔ j = i) : b.rhoPairing i = 1 := by
  have hf : ∀ d : DecidablePred b.IsPos, @Finset.filter ι b.IsPos d Finset.univ = {i} := by
    intro d; ext j; simp [hpos]
  rw [Base.rhoPairing, hf, Finset.sum_singleton, P.pairing_same]
  rfl

/-- Degenerate level: `W_{S,0}` is generated by the `s_{β,0}`, so it fixes `0`. Catches the
reflections `s_{β,m}` at level `1` in place of `s_{β,mp}`.
Catalogue: rt-not-w-p-affine-weyl-group-r-level-p. -/
theorem affineWeylGroupLevelOn_zero_apply_zero {ι R M N : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Set ι)
    (w : M ≃ᵃ[R] M) (hw : w ∈ P.affineWeylGroupLevelOn S 0) : w 0 = 0 := by
  induction hw using Subgroup.closure_induction with
  | mem w hw => obtain ⟨i, -, m, rfl⟩ := hw; simp
  | one => rfl
  | mul v w _ _ hv hw => rw [AffineEquiv.coe_mul, Function.comp_apply, hw, hv]
  | inv w _ hw => rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hw]

/-- For a reduced root pairing and a simple root `αᵢ`, the integers `⟨α, αᵢ^∨⟩` over the
positive roots `α` sum to `2`: the reflection in `αᵢ` permutes the positive roots other than
`αᵢ` and changes the sign of their pairing with `αᵢ^∨`. -/
lemma sum_pairing_of_mem_support {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) {i : ι} (hi : i ∈ b.support)
    (d : DecidablePred b.IsPos) :
    ∑ j ∈ @Finset.filter ι b.IsPos d Finset.univ, P.pairing j i = 2 := by
  classical
  have hi' : i ∈ @Finset.filter ι b.IsPos d Finset.univ := by
    simp [b.isPos_of_mem_support hi]
  rw [← Finset.add_sum_erase _ _ hi', P.pairing_same]
  have hmem : ∀ j ∈ (@Finset.filter ι b.IsPos d Finset.univ).erase i,
      P.reflectionPerm i j ∈ (@Finset.filter ι b.IsPos d Finset.univ).erase i := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_filter] at hj ⊢
    refine ⟨fun h => ?_, Finset.mem_univ _, hj.2.2.reflectionPerm hi hj.1⟩
    have h2 : j = P.reflectionPerm i i := by
      have h3 := congrArg (P.reflectionPerm i) h
      rwa [P.reflectionPerm_self] at h3
    have h4 : b.height j = -b.height i := by rw [h2]; exact b.height_reflectionPerm_self i
    have h5 := hj.2.2
    rw [Base.isPos_iff, h4, Base.height_one_of_mem_support hi] at h5
    omega
  have h0 : ∑ j ∈ (@Finset.filter ι b.IsPos d Finset.univ).erase i,
      P.pairing (P.reflectionPerm i j) i =
        ∑ j ∈ (@Finset.filter ι b.IsPos d Finset.univ).erase i, P.pairing j i :=
    Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i) hmem hmem
      (fun j _ => P.reflectionPerm_self i j) (fun j _ => P.reflectionPerm_self i j)
      (fun j _ => rfl)
  have key : ∀ j, P.pairing (P.reflectionPerm i j) i = -P.pairing j i := fun j => by
    rw [← P.pairing_reflectionPerm, P.pairing_reflectionPerm_self_right]
  simp only [key, Finset.sum_neg_distrib] at h0
  omega

/-- For a reduced root pairing, the integers `⟨α, β^∨⟩` over the positive roots `α` sum
to twice the height of the coroot `β^∨` over the simple coroots. -/
lemma sum_pairing_eq_two_mul_height {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) (i : ι) (d : DecidablePred b.IsPos) :
    ∑ j ∈ @Finset.filter ι b.IsPos d Finset.univ, P.pairing j i = 2 * b.flip.height i := by
  obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
  rw [Base.height_eq_sum hf]
  have hf' : P.coroot i = ∑ k ∈ b.support, f k • P.coroot k := hf
  have h1 : ∀ j, P.pairing j i = ∑ k ∈ b.support, f k * P.pairing j k := by
    intro j
    rw [← P.root_coroot_eq_pairing, hf', map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, P.root_coroot_eq_pairing, smul_eq_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_pairing_of_mem_support b hk d, mul_comm]

/-- For a reduced root pairing and a simple root `α`, `⟨ρ, α^∨⟩ = 1`. -/
theorem rhoPairing_eq_one_of_mem_support {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) {i : ι}
    (hi : i ∈ b.support) : b.rhoPairing i = 1 := by
  rw [Base.rhoPairing, sum_pairing_of_mem_support b hi]
  rfl

/-- For a reduced root pairing the halving in `⟨ρ, β^∨⟩` is exact: twice `⟨ρ, β^∨⟩` is the sum
of the integers `⟨α, β^∨⟩` over the positive roots `α`, for every root `β`. -/
theorem two_mul_rhoPairing {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) (i : ι) [DecidablePred b.IsPos] :
    2 * b.rhoPairing i = ∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j i := by
  rw [Base.rhoPairing, sum_pairing_eq_two_mul_height b i, sum_pairing_eq_two_mul_height b i]
  omega

/-- For a reduced root pairing, `⟨ρ, β^∨⟩` is the height of the coroot `β^∨`, the sum of its
coefficients over the simple coroots. -/
theorem rhoPairing_eq_height_flip {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) (i : ι) :
    b.rhoPairing i = b.flip.height i := by
  rw [Base.rhoPairing, sum_pairing_eq_two_mul_height b i]
  omega

/-- For a reduced root pairing, `⟨ρ, (-β)^∨⟩ = -⟨ρ, β^∨⟩`. -/
theorem rhoPairing_reflectionPerm_self {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] {P : RootPairing ι ℤ M N} [P.IsReduced] (b : P.Base) (i : ι) :
    b.rhoPairing (P.reflectionPerm i i) = -b.rhoPairing i := by
  rw [rhoPairing_eq_height_flip, rhoPairing_eq_height_flip]
  exact b.flip.height_reflectionPerm_self i


end SingularRootsSanity
