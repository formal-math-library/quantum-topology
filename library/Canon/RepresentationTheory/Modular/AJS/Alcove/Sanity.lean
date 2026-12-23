import Canon.RepresentationTheory.Modular.AJS.Alcove

open RootPairing CategoryTheory

namespace AJSAlcoveSanity

section Sl2

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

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
  · exact iff_of_false (sl2Base_not_isPos_neg_one R) (by decide)

lemma sl2Base_filter_isPos {d : DecidablePred (sl2Base R).IsPos} :
    @Finset.filter ℤˣ (sl2Base R).IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

end Sl2

lemma sl2_rhoPairing (u : ℤˣ) : (sl2Base ℤ).rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (ν : ℤ) (u : ℤˣ) : (sl2Base ℤ).shiftedPairing ν u = (ν + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing, Int.cast_id]; ring

/-- A condition on the positive roots of `sl2 ℤ` is a condition on `α = 2`. -/
lemma sl2_forall_univ (q : ℤˣ → Prop) :
    (∀ u, (u ∈ (Set.univ : Set ℤˣ) ∨ (sl2 ℤ).reflectionPerm u u ∈ (Set.univ : Set ℤˣ)) →
      (sl2Base ℤ).IsPos u → q u) ↔ q 1 :=
  ⟨fun h => h 1 (Or.inl (Set.mem_univ _)) (sl2Base_isPos_one ℤ),
    fun h u _ hu => (sl2Base_isPos_iff ℤ u).1 hu ▸ h⟩

/-- On `sl2 ℤ`, `s_{u,c}(ν) = 2cu - ν`. -/
lemma sl2_affineReflection_apply (u : ℤˣ) (c ν : ℤ) :
    (sl2 ℤ).affineReflection u c ν = 2 * c * u - ν := by
  have hr : (sl2 ℤ).root u = 2 * u := by simp [sl2]
  have hu : (u : ℤ) * u = 1 := by rcases units_int_cases u with rfl | rfl <;> rfl
  rw [affineReflection_apply, reflection_apply, sl2_coroot', hr, smul_eq_mul, smul_eq_mul,
    Int.cast_id]
  linear_combination (-2 * ν) * hu

/-- Every element of `W_3` for `sl2 ℤ` (dot action) is `ν ↦ ν + 6k` or
`ν ↦ -ν - 2 + 6k`. -/
lemma sl2_dotAffineWeylGroup_three {w : ℤ ≃ᵃ[ℤ] ℤ} (hw : w ∈ (sl2Base ℤ).dotAffineWeylGroup 3) :
    ∃ k : ℤ, (∀ ν, w ν = ν + 6 * k) ∨ ∀ ν, w ν = -ν - 2 + 6 * k := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hx
    have hu : (u : ℤ) * u = 1 := by rcases units_int_cases u with rfl | rfl <;> rfl
    refine ⟨m * u, Or.inr fun ν => ?_⟩
    rw [sl2_affineReflection_apply, sl2_rhoPairing, Nat.cast_ofNat]
    linear_combination (-2) * hu
  | one => exact ⟨0, Or.inl fun ν => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk | hk⟩ := hx <;> obtain ⟨l, hl | hl⟩ := hy
    · exact ⟨k + l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k + l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
  | inv x _ hx =>
    obtain ⟨k, hk | hk⟩ := hx
    · refine ⟨-k, Or.inl fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linarith
    · refine ⟨k, Or.inr fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linarith

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- For `S` all roots, `W'` is `W_p`.
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem dotAffineWeylGroupOn_univ (p : ℕ) :
    b.dotAffineWeylGroupOn p Set.univ = b.dotAffineWeylGroup p := by
  rw [Base.dotAffineWeylGroupOn, Base.dotAffineWeylGroup]
  congr 1
  ext w
  constructor
  · rintro ⟨α, -, m, rfl⟩; exact ⟨(α, m), rfl⟩
  · rintro ⟨⟨α, m⟩, rfl⟩; exact ⟨α, Set.mem_univ _, m, rfl⟩

/-- For the empty subsystem, `W'` is trivial.
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem dotAffineWeylGroupOn_empty (p : ℕ) : b.dotAffineWeylGroupOn p ∅ = ⊥ := by
  rw [Base.dotAffineWeylGroupOn, ← Subgroup.closure_empty]
  congr 1
  ext w
  simp

omit [Fintype ι] in
/-- `s_α α = γ` iff `α = s_γ γ` (both say `α = -γ`). -/
lemma reflectionPerm_self_eq_iff {α γ : ι} :
    P.reflectionPerm α α = γ ↔ α = P.reflectionPerm γ γ := by
  rw [← P.root.injective.eq_iff, ← P.root.injective.eq_iff, root_reflectionPerm,
    root_reflectionPerm, reflection_apply_self, reflection_apply_self, neg_eq_iff_eq_neg]

/-- The facets of `{-β}` and of `{β}` agree (for every `β`, in particular `β > 0`), as their
groups `W'` do (`s_{-β,c} = s_{β,-c}`).
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem dotFacet_reflectionPerm_self (p : ℕ) (β : ι) (μ : M) :
    b.dotFacet p {P.reflectionPerm β β} μ = b.dotFacet p {β} μ := by
  have key : ∀ α : ι, (α ∈ ({P.reflectionPerm β β} : Set ι) ∨
      P.reflectionPerm α α ∈ ({P.reflectionPerm β β} : Set ι)) ↔
      (α ∈ ({β} : Set ι) ∨ P.reflectionPerm α α ∈ ({β} : Set ι)) := fun α => by
    simp only [Set.mem_singleton_iff, reflectionPerm_self_eq_iff (γ := β),
      reflectionPerm_self_eq_iff (γ := P.reflectionPerm β β),
      (reflectionPerm_self_eq_iff (α := P.reflectionPerm β β) (γ := β)).2 rfl]
    exact or_comm
  ext ν
  simp only [Base.dotFacet, Set.mem_ofPred_eq, key]

/-- `SL₂`, `p = 3`: the facet of `0` contains `1` but neither `-1` nor the wall point `2`.
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem sl2_dotFacet_zero :
    (1 : ℤ) ∈ (sl2Base ℤ).dotFacet 3 Set.univ 0 ∧ (-1 : ℤ) ∉ (sl2Base ℤ).dotFacet 3 Set.univ 0 ∧
      (2 : ℤ) ∉ (sl2Base ℤ).dotFacet 3 Set.univ 0 := by
  simp only [Base.dotFacet, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing, Units.val_one,
    mul_one, Nat.cast_ofNat]
  refine ⟨fun n => by omega, fun h => ?_, fun h => ?_⟩
  · have := h 0; omega
  · have := h 1; omega

/-- `SL₂`, `p = 3`: the closure of the facet of `0` is `{-1, …, 2}` (contains `-1`, `2`, not `3`),
and the wall point `2` is its own closure (`1` is not in it).
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem sl2_dotFacetClosure :
    (-1 : ℤ) ∈ (sl2Base ℤ).dotFacetClosure 3 Set.univ 0 ∧
      (2 : ℤ) ∈ (sl2Base ℤ).dotFacetClosure 3 Set.univ 0 ∧
      (3 : ℤ) ∉ (sl2Base ℤ).dotFacetClosure 3 Set.univ 0 ∧
      (1 : ℤ) ∉ (sl2Base ℤ).dotFacetClosure 3 Set.univ 2 := by
  simp only [Base.dotFacetClosure, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
    Units.val_one, mul_one, Nat.cast_ofNat]
  refine ⟨fun n => by omega, fun n => by omega, fun h => ?_, fun h => ?_⟩
  · have := h 1; omega
  · have := h 1; omega

/-- Equivalence of orbits is symmetric.
Catalogue: rt-def-equivalent-w-orbits. -/
theorem dotOrbitsEquivalent_symm {p : ℕ} {S : Set ι} {Ω Γ : Set M}
    (h : b.DotOrbitsEquivalent p S Ω Γ) : b.DotOrbitsEquivalent p S Γ Ω := by
  obtain ⟨μ, hμ, ν, hν, h⟩ := h
  exact ⟨ν, hν, μ, hμ, fun α hα hpos n => ⟨(h α hα hpos n).1.symm, (h α hα hpos n).2.symm⟩⟩

/-- `SL₂`, `p = 3`: `{0}` and `{1}` (one alcove) are equivalent; `{0}` and the wall point `{2}` in
the closure of its alcove are not.
Catalogue: rt-def-equivalent-w-orbits. -/
theorem sl2_dotOrbitsEquivalent :
    (sl2Base ℤ).DotOrbitsEquivalent 3 Set.univ {0} {1} ∧
      ¬ (sl2Base ℤ).DotOrbitsEquivalent 3 Set.univ {0} {2} := by
  refine ⟨⟨0, rfl, 1, rfl, ?_⟩, ?_⟩
  · simp only [Base.dotFacet, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
      Units.val_one, mul_one, Nat.cast_ofNat]
    intro n; omega
  · rintro ⟨μ, hμ, ν, hν, h⟩
    rw [Set.mem_singleton_iff] at hμ hν
    subst hμ hν
    simp only [Base.dotFacet, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
      Units.val_one, mul_one, Nat.cast_ofNat] at h
    have := h 1; omega

/-- Degenerate case: the empty set is equivalent to nothing (it meets no facet).
Catalogue: rt-def-equivalent-w-orbits. -/
theorem not_dotOrbitsEquivalent_empty (p : ℕ) (S : Set ι) (Γ : Set M) :
    ¬ b.DotOrbitsEquivalent p S ∅ Γ := by
  rintro ⟨_, ⟨⟩, _⟩

/-- `SL₂`, `p = 3`, on genuine `W_3`-orbits: `W_3·0 ~ W_3·1` (both meet the alcove `{0, 1}`), and
`W_3·0 ≁ W_3·2` (the orbit of `2` lies on the walls, that of `0` off them).
Catalogue: rt-def-equivalent-w-orbits. -/
theorem sl2_dotOrbitsEquivalent_dotOrbit :
    (sl2Base ℤ).DotOrbitsEquivalent 3 Set.univ ((sl2Base ℤ).dotOrbit 3 0)
        ((sl2Base ℤ).dotOrbit 3 1) ∧
      ¬ (sl2Base ℤ).DotOrbitsEquivalent 3 Set.univ ((sl2Base ℤ).dotOrbit 3 0)
        ((sl2Base ℤ).dotOrbit 3 2) := by
  refine ⟨⟨0, ⟨1, one_mem _, rfl⟩, 1, ⟨1, one_mem _, rfl⟩, ?_⟩, ?_⟩
  · simp only [Base.dotFacet, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
      Units.val_one, mul_one, Nat.cast_ofNat]
    intro n; omega
  · rintro ⟨μ, ⟨w, hw, rfl⟩, ν, ⟨w', hw', rfl⟩, h⟩
    simp only [Base.dotFacet, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
      Units.val_one, mul_one, Nat.cast_ofNat] at h
    obtain ⟨k, hk | hk⟩ := sl2_dotAffineWeylGroup_three hw <;>
      obtain ⟨l, hl | hl⟩ := sl2_dotAffineWeylGroup_three hw' <;>
      rw [hk, hl] at h
    · have := h (1 + 2 * l); omega
    · have := h (-1 + 2 * l); omega
    · have := h (1 + 2 * l); omega
    · have := h (-1 + 2 * l); omega

/-- A semiregular weight is fixed by `s = s_{β,mp}` (dot action).
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem affineReflection_apply_of_mem_semiregularWeights {p : ℕ} {ν₀ μ : M} {β : ι} {m : ℤ}
    (h : μ ∈ b.semiregularWeights p ν₀ β m) :
    P.affineReflection β (m * p - b.rhoPairing β) μ = μ :=
  (h.2 _ (Subgroup.subset_closure ⟨(β, m), rfl⟩)).2 (Or.inr rfl)

/-- A semiregular weight for `s = s_{β,mp}` lies on its hyperplane: `⟨μ + ρ, β^∨⟩ = mp`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem shiftedPairing_of_mem_semiregularWeights {p : ℕ} {ν₀ μ : M} {β : ι} {m : ℤ}
    (h : μ ∈ b.semiregularWeights p ν₀ β m) : b.shiftedPairing μ β = m * p := by
  have e := (h.2 _ (Subgroup.subset_closure ⟨(β, m), rfl⟩)).2 (Or.inr rfl)
  rw [affineReflection_apply, reflection_apply] at e
  have e2 := congrArg (P.coroot' β) e
  rw [map_add, map_sub, map_smul, map_smul, root_coroot'_eq_pairing, pairing_same,
    smul_eq_mul, smul_eq_mul] at e2
  rw [Base.shiftedPairing]
  linarith

/-- Each chosen `μ(s)_k` lies in its orbit `Γ(s)_k`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem mem_semiregularOrbit {K : Type*} (p : K → ℕ) (ν₀ : K → M) (β : ι) (m : ℤ)
    (μ : ∀ k, b.semiregularWeights (p k) (ν₀ k) β m) (k : K) :
    (μ k : M) ∈ b.semiregularOrbit p ν₀ β m μ k :=
  ⟨1, one_mem _, rfl⟩

/-- `Γ(s)_k` is a single orbit of `W_{p(k)}`: it is the orbit of each of its weights.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem dotOrbit_eq_semiregularOrbit {K : Type*} (p : K → ℕ) (ν₀ : K → M) (β : ι) (m : ℤ)
    (μ : ∀ k, b.semiregularWeights (p k) (ν₀ k) β m) (k : K) {ν : M}
    (hν : ν ∈ b.semiregularOrbit p ν₀ β m μ k) :
    b.dotOrbit (p k) ν = b.semiregularOrbit p ν₀ β m μ k := by
  obtain ⟨w, hw, rfl⟩ := hν
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v * w, mul_mem hv hw, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * w⁻¹, mul_mem hv (inv_mem hw), ?_⟩
    rw [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.inv_def,
      AffineEquiv.symm_apply_apply]

omit [Fintype ι] in
/-- An affine reflection is not the identity. -/
lemma affineReflection_ne_one (β : ι) (c : ℤ) : P.affineReflection β c ≠ 1 := by
  intro h
  have h0 := congrArg (fun f : M ≃ᵃ[ℤ] M => P.coroot' β (f 0)) h
  have h1 := congrArg (fun f : M ≃ᵃ[ℤ] M => P.coroot' β (f (P.root β))) h
  simp only [affineReflection_apply, map_add, map_zero, reflection_apply_self, map_neg, map_smul,
    AffineEquiv.coe_one, id, root_coroot'_eq_pairing, pairing_same, smul_eq_mul] at h0 h1
  omega

/-- The orbit `Γ(s)_k` is semiregular: the stabilizer in `W_{p(k)}` of each of its weights has
exactly one element other than `1`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem existsUnique_ne_one_of_mem_semiregularOrbit {K : Type*} (p : K → ℕ) (ν₀ : K → M) (β : ι)
    (m : ℤ) (μ : ∀ k, b.semiregularWeights (p k) (ν₀ k) β m) (k : K) {ν : M}
    (hν : ν ∈ b.semiregularOrbit p ν₀ β m μ k) :
    ∃! w, w ∈ b.dotAffineWeylGroup (p k) ∧ w ≠ 1 ∧ w ν = ν := by
  obtain ⟨v, hv, rfl⟩ := hν
  set s := P.affineReflection β (m * (p k : ℤ) - b.rhoPairing β) with hs
  have hsW : s ∈ b.dotAffineWeylGroup (p k) := Subgroup.subset_closure ⟨(β, m), rfl⟩
  have hstab := (μ k).2.2
  have hconj : ∀ w : M ≃ᵃ[ℤ] M, w (v (μ k)) = v (μ k) ↔ (v⁻¹ * w * v) (μ k : M) = μ k := by
    intro w
    rw [mul_assoc, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_mul,
      Function.comp_apply, AffineEquiv.inv_def, AffineEquiv.symm_apply_eq]
  refine ⟨v * s * v⁻¹, ⟨mul_mem (mul_mem hv hsW) (inv_mem hv), ?_, ?_⟩, ?_⟩
  · intro h
    exact affineReflection_ne_one β _ (by simpa only [conj_eq_one_iff] using h)
  · rw [hconj]
    have : v⁻¹ * (v * s * v⁻¹) * v = s := by group
    rw [this]
    exact (hstab s hsW).2 (Or.inr rfl)
  · rintro w ⟨hw, hw1, hwν⟩
    rw [hconj] at hwν
    have key : ∀ x, v⁻¹ * w * v = x → w = v * x * v⁻¹ := fun x hx => by rw [← hx]; group
    rcases (hstab _ (mul_mem (mul_mem (inv_mem hv) hw) hv)).1 hwν with h | h
    · exact absurd ((key _ h).trans (by group)) hw1
    · exact key _ h

/-- `SL₂`, `p = 3`, `ν₀ = 0`, `s = s_{α,3}` (the upper wall of the alcove `{0, 1}`): the wall point
`2` is semiregular for `s` (stabilizer `{1, s}`), while `0` is not (`s·0 = 4 ≠ 0`).
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem sl2_semiregularWeights :
    (2 : ℤ) ∈ (sl2Base ℤ).semiregularWeights 3 0 1 1 ∧
      (0 : ℤ) ∉ (sl2Base ℤ).semiregularWeights 3 0 1 1 := by
  have hs : (sl2 ℤ).affineReflection 1 (1 * ((3 : ℕ) : ℤ) - (sl2Base ℤ).rhoPairing 1) ∈
      (sl2Base ℤ).dotAffineWeylGroup 3 := Subgroup.subset_closure ⟨(1, 1), rfl⟩
  refine ⟨⟨sl2_dotFacetClosure.2.1, fun w hw => ⟨fun h => ?_, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨k, hk | hk⟩ := sl2_dotAffineWeylGroup_three hw
    · refine Or.inl (AffineEquiv.ext fun ν => ?_)
      have := hk 2
      rw [hk, AffineEquiv.coe_one, id]
      omega
    · refine Or.inr (AffineEquiv.ext fun ν => ?_)
      have := hk 2
      rw [hk, sl2_affineReflection_apply, sl2_rhoPairing, Units.val_one, Nat.cast_ofNat]
      omega
  · rintro (rfl | rfl)
    · rfl
    · rw [sl2_affineReflection_apply, sl2_rhoPairing, Units.val_one, Nat.cast_ofNat]; norm_num
  · have := (h.2 _ hs).2 (Or.inr rfl)
    rw [sl2_affineReflection_apply, sl2_rhoPairing, Units.val_one, Nat.cast_ofNat] at this
    norm_num at this

/-- Degenerate case, `SL₂`, `p = 3`: no weight is semiregular for `s_{α,15}`, whose hyperplane
`⟨· + ρ, α^∨⟩ = 15` misses the closure `{-1, …, 2}` of the alcove of `0`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem sl2_semiregularWeights_eq_empty : (sl2Base ℤ).semiregularWeights 3 0 1 5 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ h => ?_
  have h1 := shiftedPairing_of_mem_semiregularWeights (sl2Base ℤ) h
  have h2 := h.1
  simp only [Base.dotFacetClosure, Set.mem_ofPred_eq, sl2_forall_univ, sl2_shiftedPairing,
    Units.val_one, mul_one, Nat.cast_ofNat] at h1 h2
  have := (h2 1).1 (by omega)
  omega

/-- `SL₂`, `p = 3`, `K = Unit`, `μ(s) = 2` for `s = s_{α,3}`: `Γ(s) = W_3·2`, the `ν` with
`ν + 1 ∈ 3(2ℤ + 1)`, contains `-4 = s_{α,0}·2` and not `5`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem sl2_semiregularOrbit :
    (-4 : ℤ) ∈ (sl2Base ℤ).semiregularOrbit (fun _ : Unit => 3) (fun _ => 0) 1 1
        (fun _ => ⟨2, sl2_semiregularWeights.1⟩) () ∧
      (5 : ℤ) ∉ (sl2Base ℤ).semiregularOrbit (fun _ : Unit => 3) (fun _ => 0) 1 1
        (fun _ => ⟨2, sl2_semiregularWeights.1⟩) () := by
  refine ⟨⟨_, Subgroup.subset_closure ⟨(1, 0), rfl⟩, ?_⟩, fun ⟨w, hw, hw2⟩ => ?_⟩
  · rw [sl2_affineReflection_apply, sl2_rhoPairing, Units.val_one]; norm_num
  · change w 2 = 5 at hw2
    obtain ⟨k, hk | hk⟩ := sl2_dotAffineWeylGroup_three hw <;> rw [hk] at hw2 <;> omega

omit [Fintype ι] in
/-- `R'' = {±β}` depends only on `±β`: the subsystem of `-β = s_β β` is that of `β`.
Catalogue: rt-con-explicit-facet-closure-upper-lower-closure-rank-one-reflecti. -/
theorem rankOneRoots_reflectionPerm_self (β : ι) :
    P.rankOneRoots (P.reflectionPerm β β) = P.rankOneRoots β := by
  rw [RootPairing.rankOneRoots, RootPairing.rankOneRoots,
    (reflectionPerm_self_eq_iff (α := P.reflectionPerm β β) (γ := β)).2 rfl, Set.pair_comm]

omit [Fintype ι] in
/-- For `β > 0`, a condition on the positive roots of `{±β}` is a condition on `β`.
Catalogue: rt-con-explicit-facet-closure-upper-lower-closure-rank-one-reflecti. -/
theorem forall_rankOneRoots_isPos {β : ι} (hβ : b.IsPos β) (q : ι → Prop) :
    (∀ α, (α ∈ P.rankOneRoots β ∨ P.reflectionPerm α α ∈ P.rankOneRoots β) → b.IsPos α → q α) ↔
      q β := by
  let := P.indexNeg
  refine ⟨fun h => h β (Or.inl (Set.mem_insert _ _)) hβ, fun h α hα hα' => ?_⟩
  replace hα : α = β ∨ α = P.reflectionPerm β β := by
    simp only [RootPairing.rankOneRoots, Set.mem_insert_iff, Set.mem_singleton_iff,
      reflectionPerm_self_eq_iff (γ := β), reflectionPerm_self_eq_iff (γ := P.reflectionPerm β β),
      (reflectionPerm_self_eq_iff (α := P.reflectionPerm β β) (γ := β)).2 rfl] at hα
    tauto
  rcases hα with rfl | rfl
  · exact h
  · exact ((Base.IsPos.neg_iff_not b β).1 hα' hβ).elim

/-- AJS §6.8(1): for `np < ⟨μ + ρ, β^∨⟩ < (n + 1)p`, the `{±β}`-facet of `μ` is the open strip.
Catalogue: rt-con-explicit-facet-closure-upper-lower-closure-rank-one-reflecti. -/
theorem mem_dotFacet_rankOneRoots_of_strip {p : ℕ} {β : ι} (hβ : b.IsPos β) {μ ν : M} {n : ℤ}
    (h : n * p < b.shiftedPairing μ β ∧ b.shiftedPairing μ β < (n + 1) * p) :
    ν ∈ b.dotFacet p (P.rankOneRoots β) μ ↔
      n * p < b.shiftedPairing ν β ∧ b.shiftedPairing ν β < (n + 1) * p := by
  simp only [Base.dotFacet, Set.mem_ofPred_eq, forall_rankOneRoots_isPos b hβ]
  refine ⟨fun h' => ⟨(h' n).2.2 h.1, (h' (n + 1)).1.2 h.2⟩, fun ⟨h1, h2⟩ n' => ?_⟩
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  rcases le_or_gt n' n with hn | hn
  · have : n' * p ≤ n * p := mul_le_mul_of_nonneg_right hn hp
    constructor <;> constructor <;> intro <;> linarith
  · have : (n + 1) * p ≤ n' * p := mul_le_mul_of_nonneg_right (by omega) hp
    constructor <;> constructor <;> intro <;> linarith

/-- AJS §6.8(2): for `np < ⟨μ + ρ, β^∨⟩ < (n + 1)p`, the closure is the closed strip.
Catalogue: rt-con-explicit-facet-closure-upper-lower-closure-rank-one-reflecti. -/
theorem mem_dotFacetClosure_rankOneRoots_of_strip {p : ℕ} {β : ι} (hβ : b.IsPos β) {μ ν : M}
    {n : ℤ} (h : n * p < b.shiftedPairing μ β ∧ b.shiftedPairing μ β < (n + 1) * p) :
    ν ∈ b.dotFacetClosure p (P.rankOneRoots β) μ ↔
      n * p ≤ b.shiftedPairing ν β ∧ b.shiftedPairing ν β ≤ (n + 1) * p := by
  simp only [Base.dotFacetClosure, Set.mem_ofPred_eq, forall_rankOneRoots_isPos b hβ]
  refine ⟨fun h' => ⟨(h' n).2 h.1.le, (h' (n + 1)).1 h.2.le⟩, fun ⟨h1, h2⟩ n' => ?_⟩
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  rcases le_or_gt n' n with hn | hn
  · have : n' * p ≤ n * p := mul_le_mul_of_nonneg_right hn hp
    constructor <;> intro <;> linarith
  · have : (n + 1) * p ≤ n' * p := mul_le_mul_of_nonneg_right (by omega) hp
    constructor <;> intro <;> linarith

/-- `SL₂`, `p = 3`, special point `3·1 - ρ = 2`: no hyperplane separates `1` (the top alcove of its
box, count `0`) from it.
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem sl2_separatingDotHyperplanes_top : (sl2Base ℤ).separatingDotHyperplanes 3 1 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨u, hu, n⟩ hH => ?_
  obtain rfl := (sl2Base_isPos_iff ℤ u).1 hu
  simp only [Base.separatingDotHyperplanes, Set.mem_ofPred_eq, Base.DotHyperplane.Below,
    Base.DotHyperplane.Above, sl2_shiftedPairing, sl2_coroot', Int.cast_id, Units.val_one,
    mul_one, Nat.cast_ofNat] at hH
  omega

/-- `SL₂`, `p = 3`, special point `2`: the hyperplane `⟨· + ρ, α^∨⟩ = 0` separates `-2` from it.
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem sl2_separatingDotHyperplanes_neg_two :
    (⟨1, sl2Base_isPos_one ℤ, 0⟩ : (sl2Base ℤ).DotHyperplane) ∈
      (sl2Base ℤ).separatingDotHyperplanes 3 1 (-2) := by
  simp only [Base.separatingDotHyperplanes, Set.mem_ofPred_eq, Base.DotHyperplane.Below,
    Base.DotHyperplane.Above, sl2_shiftedPairing, sl2_coroot', Int.cast_id, Units.val_one,
    mul_one, Nat.cast_ofNat]
  omega

/-- The recursion `Q_{(s, I)} = θ_s Q_I`: prepending `s` post-composes with `θ_s`.
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem wallCrossingComposite_cons {C : Type*} [Category C] {S : Type*} (θ : S → C ⥤ C) (s : S)
    (I : List S) : wallCrossingComposite θ (s :: I) = wallCrossingComposite θ I ⋙ θ s :=
  rfl

/-- Order of application: `Q_{(s, t)} = θ_s(θ_t Q_∅)`.
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem wallCrossingComposite_pair_obj {C : Type*} [Category C] {S : Type*} (θ : S → C ⥤ C)
    (s t : S) (X : C) : (wallCrossingComposite θ [s, t]).obj X = (θ s).obj ((θ t).obj X) :=
  rfl

/-- Equivalence of orbits for `S` closed under its reflections is symmetric.
Catalogue: rt-def-equivalent-w-orbits. -/
theorem dotOrbitsEquivalentOfClosed_symm {p : ℕ} {S : Set ι}
    {hS : ∀ α ∈ S, ∀ β ∈ S, P.reflectionPerm α β ∈ S} {Ω Γ : Set M}
    (h : b.DotOrbitsEquivalentOfClosed p S hS Ω Γ) : b.DotOrbitsEquivalentOfClosed p S hS Γ Ω := by
  obtain ⟨μ, hμ, ν, hν, h⟩ := h
  exact ⟨ν, hν, μ, hμ, fun α hα hpos n => ⟨(h α hα hpos n).1.symm, (h α hα hpos n).2.symm⟩⟩

/-- `SL₂`, `p = 3`, `S` all roots (closed under its reflections): `W_3·0 ~ W_3·1` and
`W_3·0 ≁ W_3·2`.
Catalogue: rt-def-equivalent-w-orbits. -/
theorem sl2_dotOrbitsEquivalentOfClosed :
    (sl2Base ℤ).DotOrbitsEquivalentOfClosed 3 Set.univ (fun _ _ _ _ => Set.mem_univ _)
        ((sl2Base ℤ).dotOrbit 3 0) ((sl2Base ℤ).dotOrbit 3 1) ∧
      ¬ (sl2Base ℤ).DotOrbitsEquivalentOfClosed 3 Set.univ (fun _ _ _ _ => Set.mem_univ _)
        ((sl2Base ℤ).dotOrbit 3 0) ((sl2Base ℤ).dotOrbit 3 2) :=
  sl2_dotOrbitsEquivalent_dotOrbit

/-- `SL₂`, `p = 5`, `μ = 0`: the box `p(v - ρ) + X_p` of `0` is that of `v = 1`, and no hyperplane
separates `0` from the special point `4` (the top alcove of the box).
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem sl2_separatingDotHyperplanesInBox :
    ∃ h, (sl2Base ℤ).separatingDotHyperplanesInBox 5 1 0 h = ∅ := by
  have h : ∀ α ∈ (sl2Base ℤ).support, ((5 : ℕ) : ℤ) * ((sl2 ℤ).coroot' α 1 - 1) ≤
      (sl2 ℤ).coroot' α 0 ∧ (sl2 ℤ).coroot' α 0 < ((5 : ℕ) : ℤ) * (sl2 ℤ).coroot' α 1 := by
    intro α hα
    obtain rfl : α = 1 := Finset.mem_singleton.1 hα
    rw [sl2_coroot', sl2_coroot']; norm_num
  refine ⟨h, Set.eq_empty_iff_forall_notMem.2 fun ⟨u, hu, n⟩ hH => ?_⟩
  · obtain rfl := (sl2Base_isPos_iff ℤ u).1 hu
    simp only [Base.separatingDotHyperplanesInBox, Base.separatingDotHyperplanes,
      Set.mem_ofPred_eq, Base.DotHyperplane.Below, Base.DotHyperplane.Above, sl2_shiftedPairing,
      sl2_coroot', Int.cast_id, Units.val_one, mul_one, Nat.cast_ofNat] at hH
    omega

end General

/-- On a rank-one datum over `ℤ` with `⟨ρ, u^∨⟩ = u` and `s_{u,c}(ν) = 2cu - ν`, every
element of `W_3` (dot action) is `ν ↦ ν + 6k` or `ν ↦ -ν - 2 + 6k`. -/
theorem dotAffineWeylGroup_three_of (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base)
    (hrho : ∀ u, b.rhoPairing u = u)
    (haff : ∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) {w : ℤ ≃ᵃ[ℤ] ℤ}
    (hw : w ∈ b.dotAffineWeylGroup 3) :
    ∃ k : ℤ, (∀ ν, w ν = ν + 6 * k) ∨ ∀ ν, w ν = -ν - 2 + 6 * k := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hx
    have hu : (u : ℤ) * u = 1 := by rcases units_int_cases u with rfl | rfl <;> rfl
    refine ⟨m * u, Or.inr fun ν => ?_⟩
    rw [haff, hrho, Nat.cast_ofNat]
    linear_combination (-2) * hu
  | one => exact ⟨0, Or.inl fun ν => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk | hk⟩ := hx <;> obtain ⟨l, hl | hl⟩ := hy
    · exact ⟨k + l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k + l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
  | inv x _ hx =>
    obtain ⟨k, hk | hk⟩ := hx
    · refine ⟨-k, Or.inl fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linarith
    · refine ⟨k, Or.inr fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linarith

/-- On a rank-one datum over `ℤ` with `⟨ρ, u^∨⟩ = u` and `s_{u,c}(ν) = 2cu - ν`, every
element of `W_p` (dot action) is `ν ↦ ν + 2pk` or `ν ↦ -ν - 2 + 2pk`. -/
theorem dotAffineWeylGroup_of (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base) (p : ℕ)
    (hrho : ∀ u, b.rhoPairing u = u)
    (haff : ∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) {w : ℤ ≃ᵃ[ℤ] ℤ}
    (hw : w ∈ b.dotAffineWeylGroup p) :
    ∃ k : ℤ, (∀ ν, w ν = ν + 2 * p * k) ∨ ∀ ν, w ν = -ν - 2 + 2 * p * k := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hx
    have hu : (u : ℤ) * u = 1 := by rcases units_int_cases u with rfl | rfl <;> rfl
    refine ⟨m * u, Or.inr fun ν => ?_⟩
    rw [haff, hrho]
    linear_combination (-2) * hu
  | one => exact ⟨0, Or.inl fun ν => by rw [AffineEquiv.coe_one, id, mul_zero, add_zero]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk | hk⟩ := hx <;> obtain ⟨l, hl | hl⟩ := hy
    · exact ⟨k + l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k + l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inr fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
    · exact ⟨k - l, Or.inl fun ν => by rw [AffineEquiv.coe_mul, Function.comp_apply, hk, hl]; ring⟩
  | inv x _ hx =>
    obtain ⟨k, hk | hk⟩ := hx
    · refine ⟨-k, Or.inl fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linear_combination -this
    · refine ⟨k, Or.inr fun ν => ?_⟩
      have := hk (x⁻¹ ν)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
      rw [AffineEquiv.inv_def]
      linear_combination this

/-- Rank-one datum, `p = 3`: `-1` (below the lower wall `⟨· + ρ, α^∨⟩ = 0`) is not in the facet
of `0`. Fails if the facet keeps only the `<` comparisons.
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem neg_one_notMem_dotFacet_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.IsPos u ↔ u = 1) → (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (-1 : ℤ) ∉ b.dotFacet 3 Set.univ 0 := by
  intro P b hpos hsp h
  have := (h 1 (Or.inl (Set.mem_univ _)) ((hpos 1).2 rfl) 0).2
  simp only [hsp, Units.val_one, mul_one, Nat.cast_ofNat] at this
  omega

/-- Rank-one datum, `p = 3`: the closure of the wall facet of `2` does not contain `1`. Fails if
the closure keeps no equality where `μ` lies on a hyperplane.
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem one_notMem_dotFacetClosure_two_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.IsPos u ↔ u = 1) → (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (1 : ℤ) ∉ b.dotFacetClosure 3 Set.univ 2 := by
  intro P b hpos hsp h
  have := (h 1 (Or.inl (Set.mem_univ _)) ((hpos 1).2 rfl) 1).2
  simp only [hsp, Units.val_one, mul_one, Nat.cast_ofNat] at this
  omega

/-- Rank-one datum, `p = 3`: `{0}` and the wall point `{2}` are not equivalent. Fails if
equivalence reads the facet closure instead of the facet.
Catalogue: rt-def-equivalent-w-orbits. -/
theorem not_dotOrbitsEquivalent_zero_two_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ)
    (b : P.Base), (∀ u, b.IsPos u ↔ u = 1) →
    (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    ¬ b.DotOrbitsEquivalent 3 Set.univ {0} {2} := by
  rintro P b hpos hsp ⟨μ, hμ, ν, hν, h⟩
  rw [Set.mem_singleton_iff] at hμ hν
  subst hμ hν
  have := (h 1 (Or.inl (Set.mem_univ _)) ((hpos 1).2 rfl) 1).1
  simp only [hsp, Units.val_one, mul_one, Nat.cast_ofNat] at this
  omega

/-- Rank-one datum, `p = 3`: no element of `W'` (`S` all roots) moves `-1` to `1` (the dot
orbit of `-1` is `-1 + 6ℤ`). Fails if `W'` is generated by the linear-shift reflections
`s_{α,mp}` without the `ρ` shift (`s_{α,0}` maps `-1` to `1`).
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem apply_neg_one_ne_one_of_mem_dotAffineWeylGroupOn : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ)
    (b : P.Base), (∀ u, b.rhoPairing u = u) →
    (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    ∀ w ∈ b.dotAffineWeylGroupOn 3 Set.univ, w (-1) ≠ 1 := by
  intro P b hrho haff w hw
  rw [dotAffineWeylGroupOn_univ] at hw
  obtain ⟨k, hk | hk⟩ := dotAffineWeylGroup_three_of P b hrho haff hw <;> rw [hk] <;> omega

/-- Rank-one datum, `p = 3`, `ν₀ = 0`, `s = s_{α,3}`: the wall point `2` is semiregular (its
stabilizer in `W_3` is `{1, s}`). Fails if `s` is the linear-shift reflection.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem two_mem_semiregularWeights_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.IsPos u ↔ u = 1) → (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (∀ u, b.rhoPairing u = u) → (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    (2 : ℤ) ∈ b.semiregularWeights 3 0 1 1 := by
  intro P b hpos hsp hrho haff
  refine ⟨fun u _ hu n => ?_, fun w hw => ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl := (hpos u).1 hu
    simp only [hsp, Units.val_one, mul_one, Nat.cast_ofNat]
    omega
  · obtain ⟨k, hk | hk⟩ := dotAffineWeylGroup_three_of P b hrho haff hw
    · refine Or.inl (AffineEquiv.ext fun ν => ?_)
      have := hk 2
      rw [hk, AffineEquiv.coe_one, id]
      omega
    · refine Or.inr (AffineEquiv.ext fun ν => ?_)
      have := hk 2
      rw [hk, haff, hrho, Units.val_one, Nat.cast_ofNat]
      omega
  · rintro (rfl | rfl)
    · rfl
    · rw [haff, hrho, Units.val_one, Nat.cast_ofNat]; norm_num

/-- Rank-one datum, `p = 3`, `ν₀ = 0`, `s = s_{α,3}`: `0` is not semiregular (`s·0 = 4`). Fails
if the stabilizer condition is only `⊆ {1, s}` (`0` has trivial stabilizer).
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem zero_notMem_semiregularWeights_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.rhoPairing u = u) → (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    (0 : ℤ) ∉ b.semiregularWeights 3 0 1 1 := by
  intro P b hrho haff h
  have hs : P.affineReflection 1 (1 * ((3 : ℕ) : ℤ) - b.rhoPairing 1) ∈
      b.dotAffineWeylGroup 3 := Subgroup.subset_closure ⟨(1, 1), rfl⟩
  have := (h.2 _ hs).2 (Or.inr rfl)
  rw [haff, hrho, Units.val_one, Nat.cast_ofNat] at this
  norm_num at this

/-- Rank-one datum, `p = 3`, `K = Unit`: the chosen `μ(s)` lies in `Γ(s)`. Fails if `Γ(s)` is
built from the orbits of the `ν₀ k` (then `μ(s) = 2 ∉ W_3·0`).
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem mem_semiregularOrbit_unit : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base)
    (μ : Unit → b.semiregularWeights 3 0 1 1),
    ((μ ()) : ℤ) ∈ b.semiregularOrbit (fun _ : Unit => 3) (fun _ => 0) 1 1 μ () :=
  fun _ b μ => mem_semiregularOrbit b _ _ _ _ μ ()

/-- Rank-one datum: `β ∈ {±β}`. Fails if `rankOneRoots β` loses the root `β` itself.
Catalogue: rt-con-explicit-facet-closure-upper-lower-closure-rank-one-reflecti. -/
theorem one_mem_rankOneRoots_one : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ), (1 : ℤˣ) ∈ P.rankOneRoots 1 :=
  fun _ => Set.mem_insert _ _

/-- Rank-one datum, `p = 3`, special point `3·1 - ρ = 2`: no hyperplane separates `1` from it
(the wall `⟨· + ρ, α^∨⟩ = 3` through the special point does not count). Fails under non-strict
inequalities on the special point's side.
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem separatingDotHyperplanes_eq_empty_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ)
    (b : P.Base), (∀ u, b.IsPos u ↔ u = 1) →
    (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (∀ u (x : ℤ), P.coroot' u x = x * u) → b.separatingDotHyperplanes 3 1 1 = ∅ := by
  intro P b hpos hsp hcor
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨u, hu, n⟩ hH => ?_
  obtain rfl := (hpos u).1 hu
  simp only [Base.separatingDotHyperplanes, Set.mem_ofPred_eq, Base.DotHyperplane.Below,
    Base.DotHyperplane.Above, hsp, hcor, Units.val_one, mul_one, Nat.cast_ofNat] at hH
  omega

/-- Order of application on a concrete category (`Discrete ℕ`, `θ_true = 2·`, `θ_false = · + 1`):
`Q_{(true, false)} = θ_true(θ_false 1) = 4`. Fails in the opposite order (giving `3`).
Catalogue: rt-con-inductive-construction-q-via-reflection-hyperplanes-crossed-. -/
theorem wallCrossingComposite_discrete_obj :
    (wallCrossingComposite (fun s : Bool => Discrete.functor fun n : ℕ =>
      (⟨if s then 2 * n else n + 1⟩ : Discrete ℕ)) [true, false]).obj ⟨1⟩ = ⟨4⟩ :=
  rfl

/-- Rank-one datum, `p = 3`: no element of `W'` (`S` all roots) moves `-1` to `1`; here `W'` is
`b.dotAffineWeylGroupOn 3 Set.univ`, as in `apply_neg_one_ne_one_of_mem_dotAffineWeylGroupOn`.
Fails if `W'` is generated by the linear-shift reflections (`s_{α,0}` maps `-1` to `1`).
Catalogue: rt-con-alcove-geometry-affine-weyl-group. -/
theorem apply_neg_one_ne_one_of_mem_dotAffineWeylGroupOn_univ : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ)
    (b : P.Base), (∀ u, b.rhoPairing u = u) →
    (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    ∀ w ∈ (by first
      | exact b.dotAffineWeylGroupOn 3 Set.univ
      | exact RootPairing.Base.dotAffineWeylGroupOn (P := P) 3 Set.univ :
        Subgroup (ℤ ≃ᵃ[ℤ] ℤ)), w (-1) ≠ 1 :=
  apply_neg_one_ne_one_of_mem_dotAffineWeylGroupOn

/-- Rank-one datum, `p ≥ 2`: `-1` (on the lower wall of the alcove of `0`) is semiregular for
`s = s_{α,0}`: it lies in the closure of the alcove of `0` with stabilizer `{1, s}` in `W_p`.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem neg_one_mem_semiregularWeights_of_rankOne : ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.IsPos u ↔ u = 1) → (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (∀ u, b.rhoPairing u = u) → (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    ∀ p : ℕ, 2 ≤ p → (-1 : ℤ) ∈ b.semiregularWeights p 0 1 0 := by
  intro P b hpos hsp hrho haff p hp
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  refine ⟨fun u _ hu n => ?_, fun w hw => ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl := (hpos u).1 hu
    rw [hsp, hsp, Units.val_one]
    refine ⟨fun h => by linarith, fun h => ?_⟩
    rcases le_or_gt n 0 with hn | hn
    · nlinarith
    · nlinarith
  · obtain ⟨k, hk | hk⟩ := dotAffineWeylGroup_of P b p hrho haff hw
    · have hk0 : (p : ℤ) * k = 0 := by rw [hk] at h; linarith
      have hk' : k = 0 := (mul_eq_zero.1 hk0).resolve_left (by omega)
      refine Or.inl (AffineEquiv.ext fun ν => ?_)
      rw [hk, hk', AffineEquiv.coe_one, id, mul_zero, add_zero]
    · have hk0 : (p : ℤ) * k = 0 := by rw [hk] at h; linarith
      have hk' : k = 0 := (mul_eq_zero.1 hk0).resolve_left (by omega)
      refine Or.inr (AffineEquiv.ext fun ν => ?_)
      rw [hk, hk', haff, hrho, Units.val_one]
      ring
  · rintro (rfl | rfl)
    · rfl
    · change P.affineReflection 1 (0 * p - b.rhoPairing 1) (-1) = -1
      rw [haff, hrho, Units.val_one]
      ring

/-- Rank-one datum, `μ(s) = -1` for `s = s_{α,0}` at the levels `3` and `5`: the orbit `Γ(s)` at
level `3` contains `5 = s_{α,3}·(-1)`, the one at level `5` does not. Fails if the orbits at the two
levels are merged into one set.
Catalogue: rt-con-weight-k-semiregular-orbit. -/
theorem five_mem_semiregularOrbit_three_notMem_five_of_rankOne :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base),
    (∀ u, b.IsPos u ↔ u = 1) → (∀ (ν : ℤ) u, b.shiftedPairing ν u = (ν + 1) * u) →
    (∀ u, b.rhoPairing u = u) → (∀ u (c ν : ℤ), P.affineReflection u c ν = 2 * c * u - ν) →
    ∃ μ : ∀ k : Bool, b.semiregularWeights (cond k 3 5) 0 1 0,
      (5 : ℤ) ∈ b.semiregularOrbit (fun k : Bool => cond k 3 5) (fun _ => 0) 1 0 μ true ∧
        (5 : ℤ) ∉ b.semiregularOrbit (fun k : Bool => cond k 3 5) (fun _ => 0) 1 0 μ false := by
  intro P b hpos hsp hrho haff
  have h : ∀ k : Bool, (-1 : ℤ) ∈ b.semiregularWeights (cond k 3 5) 0 1 0 := fun k => by
    cases k
    · exact neg_one_mem_semiregularWeights_of_rankOne P b hpos hsp hrho haff 5 (by norm_num)
    · exact neg_one_mem_semiregularWeights_of_rankOne P b hpos hsp hrho haff 3 (by norm_num)
  refine ⟨fun k => ⟨-1, h k⟩, ⟨_, Subgroup.subset_closure ⟨(1, 1), rfl⟩, ?_⟩,
    fun ⟨w, hw, hw5⟩ => ?_⟩
  · change P.affineReflection 1 (1 * ((3 : ℕ) : ℤ) - b.rhoPairing 1) (-1) = 5
    rw [haff, hrho, Units.val_one, Nat.cast_ofNat]
    norm_num
  · change w (-1) = 5 at hw5
    obtain ⟨k, hk | hk⟩ := dotAffineWeylGroup_of P b 5 hrho haff hw <;>
      rw [hk, Nat.cast_ofNat] at hw5 <;> omega

end AJSAlcoveSanity
