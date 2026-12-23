import Canon.RepresentationTheory.Modular.Weyl.Basic

open RootPairing

namespace WeylBasicSanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

lemma neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

section Sl2

variable (R : Type*) [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
/-- Multiplication `R × R → R` is a perfect pairing. -/
lemma isPerfPair_mul : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply', mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ R`, for `c ≠ 0`. -/
def unitsScale (c : R) (hc : c ≠ 0) : ℤˣ ↪ R :=
  ⟨fun u => c * ((u : ℤ) : R), fun _ _ h => Units.ext (Int.cast_injective (mul_left_cancel₀ hc h))⟩

@[simp] lemma unitsScale_apply (c : R) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScale R c hc u = c * ((u : ℤ) : R) := rfl

/-- The root pairing of `SL₂` over `R`: roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ R R R where
  toLinearMap := LinearMap.mul R R
  isPerfPair_toLinearMap := isPerfPair_mul R
  root := unitsScale R 2 two_ne_zero
  coroot := unitsScale R 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num

lemma sl2_root (u : ℤˣ) : (sl2 R).root u = 2 * ((u : ℤ) : R) := rfl

lemma sl2_coroot (u : ℤˣ) : (sl2 R).coroot u = 1 * ((u : ℤ) : R) := rfl

lemma sl2_coroot' (u : ℤˣ) (x : R) : (sl2 R).coroot' u x = x * ((u : ℤ) : R) := by
  show x * (1 * ((u : ℤ) : R)) = _
  ring

lemma sl2_pairing (u v : ℤˣ) : (sl2 R).pairing u v = 2 * ((u : ℤ) : R) * ((v : ℤ) : R) := by
  rw [← root_coroot_eq_pairing]
  show (2 * ((u : ℤ) : R)) * (1 * ((v : ℤ) : R)) = _
  ring

/-- The base `{α}`, `α = 2`, of `sl2 R`. -/
def sl2Base : (sl2 R).Base where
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

lemma sl2Base_support : (sl2Base R).support = {1} := rfl

lemma sl2Base_isPos_one : (sl2Base R).IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base R) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ (sl2Base R).IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base R) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

lemma sl2Base_isPos_iff (u : ℤˣ) : (sl2Base R).IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true (sl2Base_isPos_one R) rfl
  · exact iff_of_false (sl2Base_not_isPos_neg_one R) neg_one_ne_one_units

lemma sl2Base_filter_isPos {d : DecidablePred (sl2Base R).IsPos} :
    @Finset.filter ℤˣ (sl2Base R).IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The reflection `s = s_α` as an element of the Weyl group. -/
noncomputable def s : (sl2 R).weylGroup := weylGroup.ofIdx (sl2 R) 1

lemma s_smul (x : R) : ((s R : (sl2 R).weylGroup) : (sl2 R).Aut) • x = -x := by
  show (sl2 R).reflection 1 x = -x
  rw [reflection_apply, sl2_coroot', sl2_root]
  simp only [Units.val_one, Int.cast_one, mul_one, smul_eq_mul]
  ring

lemma s_smul_units (u : ℤˣ) : ((s R : (sl2 R).weylGroup) : (sl2 R).Aut) • u = -u := rfl

end Sl2

lemma sl2_rhoPairing (u : ℤˣ) : (sl2Base ℤ).rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (ν : ℤ) (u : ℤˣ) : (sl2Base ℤ).shiftedPairing ν u = (ν + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing, Int.cast_id]; ring

/-- For `SL₂` over `ℚ`, the simple coroot `x ↦ x` is a Dynkin vertex.
Catalogue: rt-def-abstract-cartan-h-weight-lattice-root-lattice-weyl-group-pos. -/
theorem sl2_coroot_mem_dynkinVertices :
    ((sl2 ℚ).coroot' 1).toAffineMap ∈ (sl2Base ℚ).dynkinVertices :=
  ⟨1, by simp [sl2Base_support], rfl⟩

/-- For `SL₂` over `ℚ`, the affine vertex `1 - x` is not a (finite) Dynkin vertex.
Catalogue: rt-def-abstract-cartan-h-weight-lattice-root-lattice-weyl-group-pos. -/
theorem sl2_affine_notMem_dynkinVertices :
    AffineMap.const ℚ ℚ 1 - ((sl2 ℚ).coroot' 1).toAffineMap ∉ (sl2Base ℚ).dynkinVertices := by
  rintro ⟨i, -, h⟩
  have h0 := congrArg (fun f : ℚ →ᵃ[ℚ] ℚ => f 0) h
  simp at h0

/-- For `SL₂` over `ℚ`, `1 - θ̌ = 1 - x` is an affine Dynkin vertex (`θ̌ = α̌ = 1`).
Catalogue: rt-def-abstract-cartan-h-weight-lattice-root-lattice-weyl-group-pos. -/
theorem sl2_affine_mem_affineDynkinVertices :
    AffineMap.const ℚ ℚ 1 - ((sl2 ℚ).coroot' 1).toAffineMap ∈
      (sl2Base ℚ).affineDynkinVertices := by
  refine Or.inr ⟨1, sl2Base_isPos_one ℚ, fun i hi => ?_, rfl⟩
  rw [sl2Base_support, Finset.mem_singleton] at hi
  subst hi
  rintro ⟨u, hu⟩
  rcases units_int_cases u with rfl | rfl <;> norm_num [sl2_coroot] at hu

/-- For `SL₂` over `ℚ`, the sign-flipped functional `x - 1` is not an affine Dynkin vertex.
Catalogue: rt-def-abstract-cartan-h-weight-lattice-root-lattice-weyl-group-pos. -/
theorem sl2_flipped_notMem_affineDynkinVertices :
    ((sl2 ℚ).coroot' 1).toAffineMap - AffineMap.const ℚ ℚ 1 ∉
      (sl2Base ℚ).affineDynkinVertices := by
  rintro (⟨i, -, h⟩ | ⟨j, -, -, h⟩)
  · have h0 := congrArg (fun f : ℚ →ᵃ[ℚ] ℚ => f 0) h
    simp at h0
  · have h0 := congrArg (fun f : ℚ →ᵃ[ℚ] ℚ => f 0) h
    norm_num at h0

/-- The empty root pairing (a torus, `M = N = ℤ`, no roots). -/
def torus : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul ℤ
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The (empty) base of `torus`. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by simp [linearIndepOn_empty]
  linearIndepOn_coroot := by simp [linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- Degenerate case: for a torus (the empty root pairing) `I = I_aff = ∅`.
Catalogue: rt-def-abstract-cartan-h-weight-lattice-root-lattice-weyl-group-pos. -/
theorem torus_dynkinVertices_eq_empty :
    torusBase.dynkinVertices = ∅ ∧ torusBase.affineDynkinVertices = ∅ := by
  unfold Base.affineDynkinVertices Base.dynkinVertices
  constructor <;> ext f <;> simp [torusBase]

/-- In `W ⋉ X` for `SL₂`, `s t_x s⁻¹ = t_{-x}`: the semidirect product uses the Weyl action.
Catalogue: rt-def-affine-weyl-group-3. -/
theorem sl2_conj_translation (x : ℤ) :
    (SemidirectProduct.inr (s ℤ) * SemidirectProduct.inl (Multiplicative.ofAdd x) *
      SemidirectProduct.inr (s ℤ)⁻¹ : (sl2 ℤ).ExtendedAffineWeylGroup) =
        SemidirectProduct.inl (Multiplicative.ofAdd (-x)) := by
  rw [← SemidirectProduct.inl_aut]
  congr 1
  show Multiplicative.ofAdd (((s ℤ : (sl2 ℤ).weylGroup) : (sl2 ℤ).Aut) • x) = _
  rw [s_smul]

/-- The root lattice of `SL₂` over `ℤ` is `2ℤ`. -/
lemma sl2_rootSpan_even {v : ℤ} (hv : v ∈ (sl2 ℤ).rootSpan ℤ) : (2 : ℤ) ∣ v := by
  induction hv using Submodule.span_induction with
  | mem y hy => obtain ⟨u, rfl⟩ := hy; exact ⟨_, sl2_root ℤ u⟩
  | zero => exact dvd_zero 2
  | add y z _ _ hy hz => exact dvd_add hy hz
  | smul n y _ hy => rw [smul_eq_mul]; exact Dvd.dvd.mul_left hy n

/-- The translation `t_α`, `α = 2`, lies in `W ⋉ ℤR` for `SL₂`.
Catalogue: rt-def-affine-weyl-group-3. -/
theorem sl2_inl_two_mem : (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ℤ)) :
    (sl2 ℤ).ExtendedAffineWeylGroup) ∈ (sl2 ℤ).affineWeylSubgroup := by
  rw [RootPairing.affineWeylSubgroup]
  exact Subgroup.subset_closure (Or.inl ⟨⟨2, Submodule.subset_span ⟨1, rfl⟩⟩, rfl⟩)

/-- The translation `t_ϖ` by the fundamental weight `ϖ = 1 ∉ ℤR = 2ℤ` is not in `W ⋉ ℤR` for
`SL₂` (it is in the extended group `W ⋉ X`).
Catalogue: rt-def-affine-weyl-group-3. -/
theorem sl2_inl_one_notMem : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) :
    (sl2 ℤ).ExtendedAffineWeylGroup) ∉ (sl2 ℤ).affineWeylSubgroup := by
  have key : ∀ x ∈ (sl2 ℤ).affineWeylSubgroup, (2 : ℤ) ∣ Multiplicative.toAdd x.left := by
    intro x hx
    rw [RootPairing.affineWeylSubgroup] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨q, rfl⟩ | ⟨w, rfl⟩
      · exact sl2_rootSpan_even q.2
      · exact dvd_zero 2
    | one => exact dvd_zero 2
    | mul y z _ _ hy hz =>
      obtain ⟨k, hk⟩ := hz
      show (2 : ℤ) ∣ Multiplicative.toAdd y.left +
        ((y.right : (sl2 ℤ).weylGroup) : (sl2 ℤ).Aut) • Multiplicative.toAdd z.left
      rw [hk, two_mul, smul_add]
      exact dvd_add hy ⟨_, (two_mul _).symm⟩
    | inv y _ hy =>
      obtain ⟨k, hk⟩ := hy
      show (2 : ℤ) ∣ ((y.right⁻¹ : (sl2 ℤ).weylGroup) : (sl2 ℤ).Aut) •
        (-Multiplicative.toAdd y.left)
      rw [hk, two_mul, neg_add, smul_add]
      exact ⟨_, (two_mul _).symm⟩
  intro h
  have h2 := key _ h
  norm_num at h2

section General

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype ι] {P : RootPairing ι R M N} (b : P.Base)

/-- The identity acts trivially: `1·λ = λ`.
Catalogue: rt-def-dot-action. -/
theorem weylDot_one (l : M) : b.weylDot 1 l = l := by
  simp [Base.weylDot]

/-- `t_λ` acts by translation by `pλ`: `t_λ ·_p μ = μ + pλ`.
Catalogue: rt-def-p-dilated-dot-action. -/
theorem affineDot_inl (p : ℕ) (a μ : M) :
    b.affineDot p (SemidirectProduct.inl (Multiplicative.ofAdd a)) μ = μ + p • a := by
  show b.weylDot 1 μ + p • a = μ + p • a
  rw [weylDot_one]

/-- On `W ⊆ W ⋉ Λ` the `p`-dilated dot action is the dot action.
Catalogue: rt-def-p-dilated-dot-action. -/
theorem affineDot_inr (p : ℕ) (w : P.weylGroup) (μ : M) :
    b.affineDot p (SemidirectProduct.inr w) μ = b.weylDot w μ := by
  show b.weylDot w μ + p • (0 : M) = _
  rw [smul_zero, add_zero]

omit [CharZero R] [Fintype ι] in
/-- The double coset `W t_λ W` depends only on the `W`-orbit of `λ`.
Catalogue: rt-not-inclusion-x-w-affine-weyl-group. -/
theorem translationDoubleCoset_smul (w : P.weylGroup) (l : M) :
    P.translationDoubleCoset ((w : P.Aut) • l) = P.translationDoubleCoset l := by
  have h : (SemidirectProduct.inl (Multiplicative.ofAdd ((w : P.Aut) • l)) :
      P.ExtendedAffineWeylGroup) = SemidirectProduct.inr w *
        SemidirectProduct.inl (Multiplicative.ofAdd l) * SemidirectProduct.inr w⁻¹ :=
    SemidirectProduct.inl_aut w _
  ext x
  simp only [translationDoubleCoset, DoubleCoset.mem_doubleCoset, Set.exists_range_iff]
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u * w, w⁻¹ * v, by simp only [h, map_mul, mul_assoc]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u * w⁻¹, w * v, by simp only [h, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩

end General

lemma sl2_filter_s {d : DecidablePred fun α => (sl2Base ℤ).IsPos α ∧
    ¬ (sl2Base ℤ).IsPos (((s ℤ : (sl2 ℤ).weylGroup) : (sl2 ℤ).Aut) • α)} :
    @Finset.filter ℤˣ _ d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton, s_smul_units, sl2Base_isPos_iff,
    sl2Base_isPos_iff]
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true ⟨Finset.mem_univ _, rfl, neg_one_ne_one_units⟩ rfl
  · exact iff_of_false (fun h => neg_one_ne_one_units h.2.1) neg_one_ne_one_units

/-- For `SL₂`, `s·x = -x - 2` (`ρ = 1`): the fixed point is `-ρ = -1`.
Catalogue: rt-def-dot-action. -/
theorem sl2_weylDot_s (x : ℤ) : (sl2Base ℤ).weylDot (s ℤ) x = -x - 2 := by
  rw [Base.weylDot, sl2_filter_s, Finset.sum_singleton, sl2_root, s_smul]
  simp only [Units.val_one, Int.cast_one, mul_one]
  ring

/-- For `SL₂` at `p = 3`, `t_α s` acts by `x ↦ 4 - x`, the dot reflection `s_{α,3}` in the wall
`⟨x + ρ, α^∨⟩ = 3`.
Catalogue: rt-def-p-dilated-dot-action. -/
theorem sl2_affineDot_reflection (x : ℤ) :
    (sl2Base ℤ).affineDot 3 (SemidirectProduct.inl (Multiplicative.ofAdd 2) *
      SemidirectProduct.inr (s ℤ)) x = -x - 2 + 6 := by
  rw [Base.affineDot, SemidirectProduct.mul_right, SemidirectProduct.mul_left,
    SemidirectProduct.right_inl, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
    SemidirectProduct.left_inr, map_one, mul_one, one_mul, sl2_weylDot_s]
  simp only [toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- For `SL₂` at `p = 3`, `X_3 = {0, 1, 2}`.
Catalogue: rt-def-restricted-region-boxes-p-affine-weyl-group. -/
theorem sl2_restrictedRegion : (sl2Base ℤ).restrictedRegion 3 = {0, 1, 2} := by
  ext μ
  simp only [Base.restrictedRegion, sl2Base_support, Finset.mem_singleton, forall_eq,
    sl2_coroot', Units.val_one, Int.cast_one, mul_one, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Nat.cast_ofNat]
  omega

/-- With a simple root, the restricted region for `p = 0` is empty.
Catalogue: rt-def-restricted-region-boxes-p-affine-weyl-group. -/
theorem restrictedRegion_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (h : b.support.Nonempty) :
    b.restrictedRegion 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ hμ => ?_
  obtain ⟨i, hi⟩ := h
  have := hμ i hi
  push_cast at this
  omega

/-- For `SL₂` at `p = 3`, the box `3·1 + X_3` is `{3, 4, 5}`.
Catalogue: rt-def-restricted-region-boxes-p-affine-weyl-group. -/
theorem sl2_restrictedBox_one : (sl2Base ℤ).restrictedBox 3 1 = {3, 4, 5} := by
  ext μ
  rw [Base.restrictedBox, Set.mem_ofPred_eq, sl2_restrictedRegion]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  omega

/-- For `SL₂` at `p = 3`, every weight lies in exactly one box.
Catalogue: rt-def-restricted-region-boxes-p-affine-weyl-group. -/
theorem sl2_restrictedBox_unique (μ : ℤ) : ∃! v : ℤ, μ ∈ (sl2Base ℤ).restrictedBox 3 v := by
  simp only [Base.restrictedBox, Set.mem_ofPred_eq, sl2_restrictedRegion, Set.mem_insert_iff,
    Set.mem_singleton_iff, nsmul_eq_mul, Nat.cast_ofNat]
  exact ⟨μ / 3, by omega, fun v hv => by omega⟩

section Integral

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- `β↑ω = ω` if and only if `ω` is on a wall: `⟨ω + ρ, β^∨⟩ ≡ 0 (mod p)`.
Catalogue: rt-not-notation-upward-translate-weight-onto-next-wall. -/
theorem upTranslate_eq_self_iff (p : ℕ) (β : ι) (ω : M) :
    b.upTranslate p β ω = ω ↔ (p : ℤ) ∣ b.shiftedPairing ω β := by
  rw [Base.upTranslate, add_eq_left, ← dvd_neg, Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    have h2 := congrArg (P.coroot' β) h
    rw [map_zsmul, root_coroot'_eq_pairing, pairing_same, map_zero, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right two_ne_zero
  · intro h
    rw [h, zero_smul]

/-- `β↑ω` lies in the dot orbit `W_p·ω`: it is a dot reflection `s_{β,l}·ω`.
Catalogue: rt-not-notation-upward-translate-weight-onto-next-wall. -/
theorem upTranslate_mem_dotOrbit (p : ℕ) (β : ι) (ω : M) :
    b.upTranslate p β ω ∈ b.dotOrbit p ω := by
  refine ⟨P.affineReflection β (-((-b.shiftedPairing ω β) / p) * p - b.rhoPairing β),
    Subgroup.subset_closure ⟨(β, _), rfl⟩, ?_⟩
  have key : -((-b.shiftedPairing ω β) / p) * p - b.rhoPairing β - P.coroot' β ω =
      (-b.shiftedPairing ω β) % p := by
    have h := Int.emod_add_mul_ediv (-b.shiftedPairing ω β) p
    rw [Base.shiftedPairing] at h ⊢
    linear_combination -h
  rw [affineReflection_apply, reflection_apply, Base.upTranslate, ← key]
  simp only [sub_smul]
  abel

end Integral

/-- For `SL₂` at `p = 3`: `α↑0 = 4` (off the walls) and `α↑2 = 2` (`2` is on the wall).
Catalogue: rt-not-notation-upward-translate-weight-onto-next-wall. -/
theorem sl2_upTranslate : (sl2Base ℤ).upTranslate 3 1 0 = 4 ∧
    (sl2Base ℤ).upTranslate 3 1 2 = 2 := by
  simp only [Base.upTranslate, sl2_shiftedPairing, sl2_root]
  constructor <;> decide

/-- For `SL₂`, `t_1 ∉ W t_0 W = W`.
Catalogue: rt-not-inclusion-x-w-affine-weyl-group. -/
theorem sl2_inl_one_notMem_doubleCoset_zero :
    (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) : (sl2 ℤ).ExtendedAffineWeylGroup) ∉
      (sl2 ℤ).translationDoubleCoset 0 := by
  rw [translationDoubleCoset, DoubleCoset.mem_doubleCoset]
  rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, h⟩
  have h2 := congrArg (fun x => Multiplicative.toAdd x.left) h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, ofAdd_zero, map_one, mul_one, toAdd_ofAdd, toAdd_one] at h2
  exact one_ne_zero h2

section Longest

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The finite Weyl group `W ⊆ W̃`, generated by the coreflections of `N`. -/
def coreflectionGroup (P : RootPairing ι ℤ M N) : Subgroup (N ≃ᵃ[ℤ] N) :=
  Subgroup.closure (Set.range fun i ↦ (P.coreflection i).toAffineEquiv)

/-- Maximality: when `W` is finite, `w(λ)` lies in `W t_λ W` and every element of `W t_λ W` has
length at most `ℓ(w(λ))`.
Catalogue: rt-not-inclusion-x-w-affine-weyl-group. -/
theorem longestInDoubleCoset_spec (hW : (coreflectionGroup P : Set (N ≃ᵃ[ℤ] N)).Finite)
    (l : N) :
    b.longestInDoubleCoset l ∈ DoubleCoset.doubleCoset (AffineEquiv.constVAdd ℤ N l)
      (coreflectionGroup P) (coreflectionGroup P) ∧
    ∀ y ∈ DoubleCoset.doubleCoset (AffineEquiv.constVAdd ℤ N l) (coreflectionGroup P)
      (coreflectionGroup P),
        P.iwahoriLength b y ≤ P.iwahoriLength b (b.longestInDoubleCoset l) := by
  classical
  unfold coreflectionGroup at hW ⊢
  rw [Base.longestInDoubleCoset, dif_pos hW]
  generalize_proofs hne
  obtain ⟨hmem, hmax⟩ := Classical.choose_spec hne
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨⟨u, v⟩, huv, he⟩ := Finset.mem_image.1 hmem
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at huv
    exact DoubleCoset.mem_doubleCoset.2 ⟨u, huv.1, v, huv.2, he.symm⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
    exact hmax _ (Finset.mem_image_of_mem _ (a := (u, v)) (Finset.mem_product.2
      ⟨hW.mem_toFinset.2 hu, hW.mem_toFinset.2 hv⟩))

end Longest

lemma sl2_root' (u : ℤˣ) (x : ℤ) : (sl2 ℤ).root' u x = 2 * (u : ℤ) * x := by
  show (2 * ((u : ℤ) : ℤ)) * x = _
  simp

lemma sl2_coreflection (u : ℤˣ) (x : ℤ) : (sl2 ℤ).coreflection u x = -x := by
  rw [coreflection_apply, sl2_root', sl2_coroot, smul_eq_mul]
  rcases units_int_cases u with rfl | rfl <;> simp <;> ring

/-- `s = s_α` as an affine automorphism of `N = ℤ`, `x ↦ -x`. -/
noncomputable def sAff : ℤ ≃ᵃ[ℤ] ℤ := ((sl2 ℤ).coreflection 1).toAffineEquiv

lemma sAff_apply (x : ℤ) : sAff x = -x := sl2_coreflection 1 x

lemma sAff_mul_self : sAff * sAff = 1 := by
  ext x; simp [AffineEquiv.mul_def, sAff_apply]

/-- For `SL₂`, `W = {1, s}` inside `ℤ ≃ᵃ[ℤ] ℤ`. -/
lemma coreflectionGroup_sl2 :
    (coreflectionGroup (sl2 ℤ) : Set (ℤ ≃ᵃ[ℤ] ℤ)) ⊆ {1, sAff} := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    refine Or.inr (AffineEquiv.ext fun x => ?_)
    show (sl2 ℤ).coreflection u x = sAff x
    rw [sl2_coreflection, sAff_apply]
  | one => exact Or.inl rfl
  | mul y z _ _ hy hz =>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [sAff_mul_self]
  | inv y _ hy =>
    rcases hy with rfl | rfl
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left sAff_mul_self)

lemma sAff_mem : sAff ∈ coreflectionGroup (sl2 ℤ) :=
  Subgroup.subset_closure ⟨1, rfl⟩

lemma sl2_iwahoriLength_one : (sl2 ℤ).iwahoriLength (sl2Base ℤ) 1 = 0 := by
  rw [iwahoriLength, sl2Base_filter_isPos, Finset.sum_singleton, if_pos ⟨1, sl2Base_isPos_one ℤ,
    fun v => rfl⟩]
  simp [sl2_root']

lemma sl2_iwahoriLength_sAff : (sl2 ℤ).iwahoriLength (sl2Base ℤ) sAff = 1 := by
  rw [iwahoriLength, sl2Base_filter_isPos, Finset.sum_singleton, if_neg]
  · simp [sl2_root', sAff_apply]
  · rintro ⟨j, hj, h⟩
    have h1 := h 1
    have hlin : sAff.linear 1 = -1 := sl2_coreflection 1 1
    rw [hlin, sl2_root', sl2_root'] at h1
    rw [sl2Base_isPos_iff] at hj
    subst hj
    norm_num at h1

/-- For `SL₂`, `w(0)` is the longest element `s` of `W = W t_0 W`, of length `1` (not `1 ∈ W`,
of length `0`).
Catalogue: rt-not-inclusion-x-w-affine-weyl-group. -/
theorem sl2_longestInDoubleCoset_zero :
    (sl2Base ℤ).longestInDoubleCoset 0 = sAff ∧
      (sl2 ℤ).iwahoriLength (sl2Base ℤ) ((sl2Base ℤ).longestInDoubleCoset 0) = 1 := by
  have hW : (coreflectionGroup (sl2 ℤ) : Set (ℤ ≃ᵃ[ℤ] ℤ)).Finite :=
    (Set.toFinite {1, sAff}).subset coreflectionGroup_sl2
  obtain ⟨hmem, hmax⟩ := longestInDoubleCoset_spec (sl2Base ℤ) hW 0
  have hs : (sl2Base ℤ).longestInDoubleCoset 0 = sAff := by
    obtain ⟨u, hu, v, hv, he⟩ := DoubleCoset.mem_doubleCoset.1 hmem
    have hle := hmax sAff (DoubleCoset.mem_doubleCoset.2 ⟨sAff, sAff_mem, 1, one_mem _, by
      ext x; simp⟩)
    rw [sl2_iwahoriLength_sAff] at hle
    rcases coreflectionGroup_sl2 hu with rfl | rfl <;>
      rcases coreflectionGroup_sl2 hv with rfl | rfl
    · have h1 : (1 : ℤ ≃ᵃ[ℤ] ℤ) * AffineEquiv.constVAdd ℤ ℤ (0 : ℤ) * 1 = 1 := by
        ext x; simp
      rw [he, h1, sl2_iwahoriLength_one] at hle
      omega
    · rw [he]; ext x; simp
    · rw [he]; ext x; simp
    · rw [he] at hle
      have : sAff * AffineEquiv.constVAdd ℤ ℤ (0 : ℤ) * sAff = 1 := by
        ext x; simp [AffineEquiv.mul_def, sAff_apply]
      rw [this, sl2_iwahoriLength_one] at hle
      omega
  exact ⟨hs, by rw [hs, sl2_iwahoriLength_sAff]⟩

/-- `s ∈ W ⋉ ℤR`. -/
noncomputable def sElt : (sl2 ℤ).affineWeylSubgroup :=
  ⟨SemidirectProduct.inr (s ℤ), by
    rw [RootPairing.affineWeylSubgroup]; exact Subgroup.subset_closure (Or.inr ⟨s ℤ, rfl⟩)⟩

/-- `t_α ∈ W ⋉ ℤR`. -/
noncomputable def tElt : (sl2 ℤ).affineWeylSubgroup :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd 2), sl2_inl_two_mem⟩

/-- For `SL₂`, `p = 3`, `λ₀ = 0`: `1·0 = 0` is dominant.
Catalogue: rt-con-weyl-modules-simple-modules-dominance-subsets-affine-weyl-gr. -/
theorem sl2_one_mem_dominantAffineDotSet : 1 ∈ (sl2Base ℤ).dominantAffineDotSet 3 0 := by
  rw [Base.dominantAffineDotSet, Set.mem_ofPred_eq]
  simp [Base.affineDot, weylDot_one]

/-- For `SL₂`, `p = 3`, `λ₀ = 0`: `s·0 = -2` is not dominant.
Catalogue: rt-con-weyl-modules-simple-modules-dominance-subsets-affine-weyl-gr. -/
theorem sl2_sElt_notMem_dominantAffineDotSet : sElt ∉ (sl2Base ℤ).dominantAffineDotSet 3 0 := by
  intro h
  obtain ⟨n, hn⟩ := h 1 (by rw [sl2Base_support]; exact Finset.mem_singleton_self 1)
  have h1 : (sl2 ℤ).coroot' 1 ((sl2Base ℤ).affineDot 3 sElt 0) = n := hn
  rw [show ((sElt : (sl2 ℤ).affineWeylSubgroup) : (sl2 ℤ).ExtendedAffineWeylGroup) =
    SemidirectProduct.inr (s ℤ) from rfl, affineDot_inr, sl2_weylDot_s, sl2_coroot'] at h1
  norm_num at h1
  omega

/-- For `SL₂`, `p = 3`, `λ₀ = 0`: `1·0 = 0 ∈ X_3`.
Catalogue: rt-con-weyl-modules-simple-modules-dominance-subsets-affine-weyl-gr. -/
theorem sl2_one_mem_restrictedAffineDotSet : 1 ∈ (sl2Base ℤ).restrictedAffineDotSet 3 0 := by
  rw [Base.restrictedAffineDotSet, Set.mem_ofPred_eq, sl2_restrictedRegion]
  simp [Base.affineDot, weylDot_one]

/-- For `SL₂`, `p = 3`, `λ₀ = 0`: `t_α ·_3 0 = 6 ∉ X_3`.
Catalogue: rt-con-weyl-modules-simple-modules-dominance-subsets-affine-weyl-gr. -/
theorem sl2_tElt_notMem_restrictedAffineDotSet :
    tElt ∉ (sl2Base ℤ).restrictedAffineDotSet 3 0 := by
  intro h
  rw [Base.restrictedAffineDotSet, Set.mem_ofPred_eq,
    show ((tElt : (sl2 ℤ).affineWeylSubgroup) : (sl2 ℤ).ExtendedAffineWeylGroup) =
      SemidirectProduct.inl (Multiplicative.ofAdd 2) from rfl, affineDot_inl,
    sl2_restrictedRegion] at h
  norm_num at h

end WeylBasicSanity
