import Canon.RepresentationTheory.Modular.Alcove
import Canon.RepresentationTheory.Modular.PAlcove
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace AlcoveSanity

open RootPairing

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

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
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num

lemma sl2_root (u : ℤˣ) : (sl2 R).root u = 2 * ((u : ℤ) : R) := rfl

lemma sl2_coroot (u : ℤˣ) : (sl2 R).coroot u = 1 * ((u : ℤ) : R) := rfl

lemma sl2_toLinearMap (x y : R) : (sl2 R).toLinearMap x y = x * y := rfl

lemma sl2_coroot' (u : ℤˣ) (x : R) : (sl2 R).coroot' u x = x * ((u : ℤ) : R) := by
  show x * (1 * ((u : ℤ) : R)) = _
  ring

lemma sl2_pairing (u v : ℤˣ) : (sl2 R).pairing u v = 2 * ((u : ℤ) : R) * ((v : ℤ) : R) := by
  rw [← root_coroot_eq_pairing]
  show (2 * ((u : ℤ) : R)) * (1 * ((v : ℤ) : R)) = _
  ring

lemma sl2_reflectionPerm (u v : ℤˣ) : (sl2 R).reflectionPerm u v = -v := rfl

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

/-- A condition on the positive roots of `sl2 R` is a condition on `α = 2`. -/
lemma sl2_forall_isPos (q : ℤˣ → Prop) : (∀ u, (sl2Base R).IsPos u → q u) ↔ q 1 :=
  ⟨fun h => h 1 (sl2Base_isPos_one R), fun h u hu => (sl2Base_isPos_iff R u).1 hu ▸ h⟩

end Sl2

lemma sl2_rhoPairing (u : ℤˣ) : (sl2Base ℤ).rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (ν : ℤ) (u : ℤˣ) : (sl2Base ℤ).shiftedPairing ν u = (ν + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing, Int.cast_id]; ring

/-- A dot reflection of `sl2 ℤ` at level `3` is `x ↦ -x - 2 + 6 m u`. -/
lemma sl2_dotGen (u : ℤˣ) (m x : ℤ) :
    (sl2 ℤ).affineReflection u (m * ((3 : ℕ) : ℤ) - (sl2Base ℤ).rhoPairing u) x =
      -x - 2 + 6 * (m * u) := by
  rw [affineReflection_apply, reflection_apply, sl2_rhoPairing, sl2_root, sl2_coroot']
  rcases units_int_cases u with rfl | rfl <;> simp <;> ring

lemma sl2_rho : (sl2Base ℚ).rho = 1 := by
  simp only [Base.rho, Base.weylVector, sl2Base_filter_isPos, Finset.sum_singleton, sl2_root]
  norm_num

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- `β↑ν` lies in the dot orbit `W_p·ν` (AJS §9.3), for every level `p`.
Catalogue: rt-def-wall-crossing-operation. -/
theorem wallCross_mem_dotOrbit (p : ℕ) (β : ι) (ν : M) : b.wallCross p β ν ∈ b.dotOrbit p ν := by
  refine ⟨P.affineReflection β ((b.shiftedPairing ν β / p + 1) * p - b.rhoPairing β),
    Subgroup.subset_closure ⟨(β, _), rfl⟩, ?_⟩
  have key : (b.shiftedPairing ν β / p + 1) * p - b.rhoPairing β - P.coroot' β ν =
      p - b.shiftedPairing ν β % p := by
    have h := Int.emod_add_mul_ediv (b.shiftedPairing ν β) p
    rw [Base.shiftedPairing] at h ⊢
    linear_combination h
  rw [affineReflection_apply, reflection_apply, Base.wallCross, ← key]
  simp only [sub_smul]
  abel

omit [Fintype ι] in
/-- Every hyperplane `H` lies in `W(α(H))`: `s_α α = -α < 0`.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
theorem mem_flippedHyperplanes_self (H : b.DotHyperplane) : H ∈ b.flippedHyperplanes H.root := by
  let := P.indexNeg
  exact fun h => (Base.IsPos.neg_iff_not b H.root).1 h H.isPos

/-- An element of the first dominant alcove lies on no wall `H` of `W_p`.
Catalogue: rt-def-base-weight-0-first-dominant-alcove-w-p. -/
theorem firstDotAlcove_notMem_points {p : ℕ} {ν : M} (h : ν ∈ b.firstDotAlcove p)
    (H : b.DotHyperplane) : ν ∉ H.points p := by
  intro hν
  obtain ⟨h1, h2⟩ := h H.root H.isPos
  rw [Base.DotHyperplane.points, Set.mem_ofPred_eq] at hν
  rw [hν] at h1 h2
  rcases le_or_gt H.level 0 with hl | hl
  · nlinarith [(Int.natCast_nonneg p : (0 : ℤ) ≤ p)]
  · nlinarith

/-- The identity lies in the index set at every level: `1·0 = 0` is dominant.
Catalogue: rt-def-index-set-w-wa-w-0-dominant. -/
theorem one_mem_dominantDotIndex (p : ℕ) : 1 ∈ b.dominantDotIndex p := fun α _ => by
  rw [OneMemClass.coe_one, AffineEquiv.coe_one, id_eq, map_zero]

/-- `μ ▷ ν` implies `μ ≤ ν` in the dominance order.
Catalogue: rt-def-modified-order-relation-x. -/
theorem modifiedLinkage_sub_mem {p : ℕ} {S : Set ι} {μ ν : M} (h : b.ModifiedLinkage p S μ ν) :
    ν - μ ∈ AddSubmonoid.closure (P.root '' b.support) := by
  induction h with
  | refl => rw [sub_self]; exact zero_mem _
  | tail _ hstep ih =>
    have := add_mem hstep.2 ih
    rwa [sub_add_sub_cancel] at this

/-- Normalisation: `δ = 0` on the first dominant alcove.
Catalogue: rt-def-length-function-regular-weights. -/
theorem alcoveLength_eq_zero {p : ℕ} {ν : M} (h : ν ∈ b.firstDotAlcove p) :
    b.alcoveLength p ν = 0 := by
  classical
  rw [Base.alcoveLength]
  refine Finset.sum_eq_zero fun α hα => ?_
  obtain ⟨h1, h2⟩ := h α (Finset.mem_filter.1 hα).2
  exact Int.ediv_eq_zero_of_lt h1.le h2

/-- Degenerate level: at `p = 0`, `Int.ediv` by `0` makes `δ` identically `0`.
Catalogue: rt-def-length-function-regular-weights. -/
theorem alcoveLength_zero_level (ν : M) : b.alcoveLength 0 ν = 0 := by
  classical
  simp only [Base.alcoveLength, Nat.cast_zero, Int.ediv_zero, Finset.sum_const_zero]

end General

lemma mem_alcove_sl2 (n : ℤˣ → ℤ) (x : ℚ) :
    x ∈ (sl2Base ℚ).alcove n ↔ (n 1 : ℚ) < x ∧ x < n 1 + 1 := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_coroot']
  simp

lemma mem_fundamentalAlcove_sl2 (x : ℚ) :
    x ∈ (sl2Base ℚ).fundamentalAlcove ↔ 0 < x ∧ x < 1 := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_coroot']
  simp

/-- `ρ/h ∈ A₀` (`ρ = 1`, `h = 2` for `SL₂`).
Catalogue: rt-def-fundamental-alcove. -/
theorem rho_div_coxeter_mem_fundamentalAlcove :
    (2 : ℚ)⁻¹ • (sl2Base ℚ).rho ∈ (sl2Base ℚ).fundamentalAlcove := by
  rw [mem_fundamentalAlcove_sl2, sl2_rho]
  norm_num

/-- `A₀` is open: neither wall point `0` nor `ρ` (where `⟨ρ, α̌⟩ = 1`) lies in it.
Catalogue: rt-def-fundamental-alcove. -/
theorem fundamentalAlcove_sl2_walls :
    (0 : ℚ) ∉ (sl2Base ℚ).fundamentalAlcove ∧ (sl2Base ℚ).rho ∉ (sl2Base ℚ).fundamentalAlcove := by
  rw [mem_fundamentalAlcove_sl2, mem_fundamentalAlcove_sl2, sl2_rho]
  norm_num

/-- The alcove with all `n_α = 0` is the fundamental alcove.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem alcove_zero_sl2 : (sl2Base ℚ).alcove 0 = (sl2Base ℚ).fundamentalAlcove := by
  ext x
  rw [mem_alcove_sl2, mem_fundamentalAlcove_sl2]
  simp

/-- The weight lattice `ℤ ⊆ ℚ` of `SL₂`. -/
def latticeZ : AddSubgroup ℚ := (Int.castAddHom ℚ).range

/-- `P = G` (`L = {α}`): `Λ_G = {0}`, and `Alc_G = {A₀}` at `p = 3`.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcoves_sl2_top :
    (sl2Base ℚ).parabolicAlcoves 3 latticeZ {1} = {(sl2Base ℚ).fundamentalAlcove} := by
  ext A
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl, l, -, hL, hA⟩
    have hl : l = 0 := by
      have := hL 1 rfl
      rw [sl2_coroot'] at this
      simpa using this
    rw [hl, mem_alcove_sl2, sl2_rho] at hA
    norm_num at hA
    have h1 : n 1 < 1 := by exact_mod_cast (by linarith [hA.1] : (n 1 : ℚ) < 1)
    have h2 : -1 < n 1 := by exact_mod_cast (by linarith [hA.2] : (-1 : ℚ) < n 1)
    have h0 : n 1 = 0 := by omega
    ext x
    rw [mem_alcove_sl2, mem_fundamentalAlcove_sl2, h0]
    simp
  · rintro rfl
    refine ⟨0, alcove_zero_sl2.symm, 0, zero_mem _, fun _ _ => map_zero _, ?_⟩
    rw [mem_fundamentalAlcove_sl2, sl2_rho]
    norm_num

/-- `P = B` (`L = ∅`): every alcove `(m, m + 1)` lies in `Alc_B` at `p = 3` (take `λ = 3m`).
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcoves_sl2_bot (m : ℤ) :
    (sl2Base ℚ).alcove (fun _ => m) ∈ (sl2Base ℚ).parabolicAlcoves 3 latticeZ ∅ := by
  refine ⟨_, rfl, ((3 * m : ℤ) : ℚ), ⟨3 * m, rfl⟩, fun _ h => h.elim, ?_⟩
  rw [mem_alcove_sl2, sl2_rho, smul_eq_mul]
  push_cast
  constructor <;> linarith

/-- `latticeZ` contains the roots `±2` and pairs integrally with every coroot.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem latticeZ_tied :
    latticeZ ≤ (sl2 ℚ).integralWeights Set.univ ∧ ∀ u, (sl2 ℚ).root u ∈ latticeZ := by
  refine ⟨?_, fun u => ⟨2 * (u : ℤ), by
    rw [sl2_root]
    change ((2 * (u : ℤ) : ℤ) : ℚ) = _
    rw [Int.cast_mul, Int.cast_ofNat]⟩⟩
  rintro _ ⟨k, rfl⟩ u -
  refine ⟨k * u, ?_⟩
  rw [sl2_toLinearMap, sl2_coroot]
  push_cast
  simp only [Int.coe_castAddHom, one_mul]

/-- Near misses for the hypothesis of `parabolicAlcovesTied`: `⊥` pairs integrally but misses the
roots; `⊤` contains the roots but `⟨1/2, α̌⟩ = 1/2 ∉ ℤ`.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem bot_top_not_tied_sl2 :
    ((⊥ : AddSubgroup ℚ) ≤ (sl2 ℚ).integralWeights Set.univ ∧
      ¬ ∀ u, (sl2 ℚ).root u ∈ (⊥ : AddSubgroup ℚ)) ∧
    ((∀ u, (sl2 ℚ).root u ∈ (⊤ : AddSubgroup ℚ)) ∧
      ¬ (⊤ : AddSubgroup ℚ) ≤ (sl2 ℚ).integralWeights Set.univ) := by
  refine ⟨⟨fun x hx => ?_, fun h => ?_⟩, fun _ => trivial, fun h => ?_⟩
  · rw [AddSubgroup.mem_bot] at hx
    subst hx
    exact zero_mem _
  · have := h 1
    rw [AddSubgroup.mem_bot, sl2_root] at this
    norm_num at this
  · obtain ⟨k, hk⟩ := h (AddSubgroup.mem_top (1 / 2 : ℚ)) 1 (Set.mem_univ _)
    rw [sl2_toLinearMap, sl2_coroot] at hk
    norm_num at hk
    have h2 : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

/-- `P = G` (`L = {α}`) at the weight lattice `ℤ` (admissible by `latticeZ_tied`):
`Alc_G = {A₀}` at `p = 3`.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcovesTied_sl2_top :
    ∀ hΛ, (sl2Base ℚ).parabolicAlcovesTied 3 latticeZ hΛ {1} = {(sl2Base ℚ).fundamentalAlcove} :=
  fun _ => parabolicAlcoves_sl2_top

/-- There are a rank-one root pairing over `ℚ` with a base and a nonempty alcove `A` with
`ρ/3 ∉ A` such that `A ∈ Alc_B` at `p = 3` for every admissible weight lattice `Λ` (for `SL₂`:
`A = (5, 6)`, `λ = 16 = 8α ∈ Λ`, `(16 + 1)/3 ∈ A`).
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcovesTied_exists_alcove :
    ∃ (P : RootPairing ℤˣ ℚ ℚ ℚ) (b : P.Base) (n : ℤˣ → ℤ), (b.alcove n).Nonempty ∧
      (3 : ℚ)⁻¹ • b.rho ∉ b.alcove n ∧ ∀ Λ hΛ, b.alcove n ∈ b.parabolicAlcovesTied 3 Λ hΛ ∅ := by
  refine ⟨sl2 ℚ, sl2Base ℚ, fun _ => 5, ⟨11 / 2, ?_⟩, ?_, fun Λ hΛ => ?_⟩
  · rw [mem_alcove_sl2]
    norm_num
  · rw [mem_alcove_sl2, sl2_rho]
    norm_num
  · have h16 : (16 : ℚ) ∈ Λ := by
      have := Λ.zsmul_mem (hΛ.2 1) 8
      rw [sl2_root] at this
      convert this using 1
      push_cast
      norm_num
    refine ⟨_, rfl, 16, h16, fun _ h => h.elim, ?_⟩
    rw [mem_alcove_sl2, sl2_rho, smul_eq_mul]
    norm_num

section Agreement

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base)

omit [Fintype ι] in
/-- The wall complement of `P = B` is the set of points with no integral coroot value. -/
lemma mem_pAlcoveComplement_empty {x : M} :
    x ∈ P.pAlcoveComplement ∅ ↔ ∀ i (m : ℤ), P.coroot' i x ≠ m := by
  refine ⟨fun h i m => h.2 i m fun hs => ?_, fun h => ⟨by simp, fun i m _ => h i m⟩⟩
  have h1 : P.coroot' i (P.root i) = m := hs (by simp)
  have h0 : P.coroot' i 0 = m := hs (by simp)
  rw [root_coroot'_eq_pairing, pairing_same] at h1
  rw [map_zero] at h0
  rw [← h0] at h1
  norm_num at h1

omit [Fintype ι] in
/-- The value on the opposite coroot is the negative. -/
lemma coroot'_neg_index (i : ι) (x : M) :
    letI := P.indexNeg
    P.coroot' (-i) x = -P.coroot' i x := by
  let := P.indexNeg
  show P.toLinearMap x (P.coroot (P.reflectionPerm i i)) = -P.toLinearMap x (P.coroot i)
  rw [coroot_reflectionPerm, coreflection_apply_self, map_neg]

omit [Fintype ι] in
/-- A point of a box lies on no wall `⟨x, α̌⟩ = m`. -/
lemma alcove_subset_pAlcoveComplement_empty (n : ι → ℤ) :
    b.alcove n ⊆ P.pAlcoveComplement ∅ := by
  let := P.indexNeg
  intro x hx
  rw [mem_pAlcoveComplement_empty]
  intro i m hm
  have key : ∀ j, b.IsPos j → ∀ m : ℤ, P.coroot' j x ≠ m := fun j hj m hm => by
    obtain ⟨h1, h2⟩ := hx j hj
    rw [hm] at h1 h2
    have : n j < m := by exact_mod_cast h1
    have : m < n j + 1 := by exact_mod_cast h2
    omega
  rcases Base.IsPos.or_neg b i with hi | hi
  · exact key i hi m hm
  · exact key (-i) hi (-m) (by rw [coroot'_neg_index, hm]; push_cast; ring)

omit [Fintype ι] in
/-- A box is convex. -/
lemma convex_alcove (n : ι → ℤ) : Convex ℝ (b.alcove n) := by
  intro x hx y hy s t hs ht hst α hα
  obtain ⟨hx1, hx2⟩ := hx α hα
  obtain ⟨hy1, hy2⟩ := hy α hα
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    subst hst
    rw [zero_mul, one_mul, zero_add]
    exact ⟨hy1, hy2⟩
  · have hn : s * (n α : ℝ) + t * n α = n α := by rw [← add_mul, hst, one_mul]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hx1 hs, mul_lt_mul_of_pos_left hx2 hs,
      mul_le_mul_of_nonneg_left hy1.le ht, mul_le_mul_of_nonneg_left hy2.le ht]

variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  [FiniteDimensional ℝ M]

/-- A box is the component of the wall complement through each of its points. -/
lemma connectedComponentIn_eq_alcove {n : ι → ℤ} {x : M} (hx : x ∈ b.alcove n) :
    connectedComponentIn (P.pAlcoveComplement ∅) x = b.alcove n := by
  have hc : ∀ i, Continuous (P.coroot' i) := fun i => LinearMap.continuous_of_finiteDimensional _
  refine le_antisymm ?_ ((convex_alcove b n).isPreconnected.subset_connectedComponentIn hx
    (alcove_subset_pAlcoveComplement_empty b n))
  have hxC := alcove_subset_pAlcoveComplement_empty b n hx
  let v : Set M := ⋃ α, {y | b.IsPos α ∧ (P.coroot' α y < n α ∨ (n α : ℝ) + 1 < P.coroot' α y)}
  have hu : IsOpen (b.alcove n) := by
    have : b.alcove n = ⋂ α, {y | b.IsPos α →
        (n α : ℝ) < P.coroot' α y ∧ P.coroot' α y < n α + 1} := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl
    rw [this]
    refine isOpen_iInter_of_finite fun α => ?_
    by_cases h : b.IsPos α
    · simp only [h, forall_const]
      exact (isOpen_lt continuous_const (hc α)).inter (isOpen_lt (hc α) continuous_const)
    · simp only [h, false_implies, Set.ofPred_true, isOpen_univ]
  have hv : IsOpen v := by
    refine isOpen_iUnion fun α => ?_
    by_cases h : b.IsPos α
    · simp only [h, true_and]
      exact (isOpen_lt (hc α) continuous_const).union (isOpen_lt continuous_const (hc α))
    · simp only [h, false_and, Set.ofPred_false, isOpen_empty]
  refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union hu hv ?_ ?_
    ⟨x, mem_connectedComponentIn hxC, hx⟩
  · refine Set.disjoint_left.2 fun y hyu hyv => ?_
    obtain ⟨α, hα, h⟩ := Set.mem_iUnion.1 hyv
    obtain ⟨h1, h2⟩ := hyu α hα
    rcases h with h | h <;> linarith
  · intro y hy
    have hyC := mem_pAlcoveComplement_empty.1 (connectedComponentIn_subset _ _ hy)
    by_contra hyuv
    rw [Set.mem_union, not_or] at hyuv
    refine hyuv.1 fun α hα => ?_
    have hnv : ¬ (P.coroot' α y < n α ∨ (n α : ℝ) + 1 < P.coroot' α y) :=
      fun h => hyuv.2 (Set.mem_iUnion.2 ⟨α, hα, h⟩)
    push Not at hnv
    have h0 := hyC α (n α)
    have h1 := hyC α (n α + 1)
    push_cast at h1
    exact ⟨lt_of_le_of_ne hnv.1 (Ne.symm h0), lt_of_le_of_ne hnv.2 h1⟩

/-- Agreement with BM's alcoves (`P.pAlcoves ∅`, the components of the complement of the walls
`⟨x, α̌⟩ ∈ ℤ`): over `ℝ`, for finite-dimensional `M` with its vector-space topology, the
nonempty boxes `b.alcove n` are exactly the alcoves.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem setOf_alcove_nonempty_eq_pAlcoves_empty :
    {A | ∃ n, A = b.alcove n ∧ A.Nonempty} = P.pAlcoves ∅ := by
  ext A
  constructor
  · rintro ⟨n, rfl, x, hx⟩
    exact ⟨x, alcove_subset_pAlcoveComplement_empty b n hx,
      (connectedComponentIn_eq_alcove b hx).symm⟩
  · rintro ⟨x, hxC, rfl⟩
    have h := mem_pAlcoveComplement_empty.1 hxC
    have hx : x ∈ b.alcove fun α => ⌊P.coroot' α x⌋ := fun α _ =>
      ⟨lt_of_le_of_ne (Int.floor_le _) (h α _).symm, Int.lt_floor_add_one _⟩
    exact ⟨_, connectedComponentIn_eq_alcove b hx, x, mem_connectedComponentIn hxC⟩

end Agreement

/-- The hyperplane `⟨ν + ρ, α^∨⟩ = 1 · 3` of `W_3` for the root datum of `SL₂` (positive root
`α(H) = α`, `r = 1`): a wall of the dot action, AJS §13.4, p. 158. -/
def wallOne : (sl2Base ℤ).DotHyperplane := ⟨1, sl2Base_isPos_one ℤ, 1⟩

/-- The hyperplane `⟨ν + ρ, α^∨⟩ = 3` of `W_3` passes through the weight `2` only.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
theorem wallOne_points : wallOne.points 3 = {2} := by
  ext ν
  simp only [Base.DotHyperplane.points, wallOne, sl2_shiftedPairing, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Units.val_one, mul_one, Nat.cast_ofNat, one_mul]
  omega

/-- `0 < H` and `4 > H` for `H = wallOne`; the point `2 ∈ H` is on neither side.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
theorem wallOne_sides : wallOne.Below 3 0 ∧ wallOne.Above 3 4 ∧ ¬ wallOne.Below 3 2 ∧
    ¬ wallOne.Above 3 2 := by
  simp only [Base.DotHyperplane.Below, Base.DotHyperplane.Above, wallOne, sl2_shiftedPairing]
  norm_num

/-- For `SL₂`, `s_α` makes every positive root negative: `W(α)` is all of `ℌ`.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
theorem flippedHyperplanes_sl2 : (sl2Base ℤ).flippedHyperplanes 1 = Set.univ := by
  ext H
  simp only [Set.mem_univ, iff_true]
  show ¬ (sl2Base ℤ).IsPos _
  rw [sl2_reflectionPerm, (sl2Base_isPos_iff ℤ _).1 H.isPos]
  exact sl2Base_not_isPos_neg_one ℤ

/-- `α↑0 = 4`, `α↑(-3) = 1`, and on the wall `α↑2 = 8 = 2 + 3α` (`n = p`, not `n = 0`).
Catalogue: rt-def-wall-crossing-operation. -/
theorem wallCross_sl2 : (sl2Base ℤ).wallCross 3 1 0 = 4 ∧ (sl2Base ℤ).wallCross 3 1 (-3) = 1 ∧
    (sl2Base ℤ).wallCross 3 1 2 = 8 := by
  simp only [Base.wallCross, sl2_shiftedPairing, sl2_root]
  norm_num

/-- Membership in the first dominant alcove of `SL₂` unfolded. -/
lemma mem_firstDotAlcove_sl2 (p : ℕ) (ν : ℤ) :
    ν ∈ (sl2Base ℤ).firstDotAlcove p ↔ 0 < ν + 1 ∧ ν + 1 < p := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_shiftedPairing]
  simp

/-- The first dominant alcove of `W_3` is `{0, 1}` (`0 < ν + 1 < 3`); for `p = 1` it is empty.
Catalogue: rt-def-base-weight-0-first-dominant-alcove-w-p. -/
theorem firstDotAlcove_sl2 :
    (sl2Base ℤ).firstDotAlcove 3 = {0, 1} ∧ (sl2Base ℤ).firstDotAlcove 1 = ∅ := by
  refine ⟨Set.ext fun ν => ?_, Set.eq_empty_of_forall_notMem fun ν h => ?_⟩
  · rw [mem_firstDotAlcove_sl2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    omega
  · rw [mem_firstDotAlcove_sl2] at h
    push_cast at h
    omega

/-- `0` lies in the first dominant alcove of `W_p` iff `p ≥ h = 2`: `λ_0 = 0` exists once `p ≥ h`.
Catalogue: rt-def-base-weight-0-first-dominant-alcove-w-p. -/
theorem zero_mem_firstDotAlcove_sl2_iff (p : ℕ) :
    (0 : ℤ) ∈ (sl2Base ℤ).firstDotAlcove p ↔ 2 ≤ p := by
  rw [mem_firstDotAlcove_sl2]
  omega

/-- The dot reflection `s_{α,3m}` as an element of `W_3`. -/
noncomputable def dotGen (m : ℤ) : (sl2Base ℤ).dotAffineWeylGroup 3 :=
  ⟨(sl2 ℤ).affineReflection 1 (m * ((3 : ℕ) : ℤ) - (sl2Base ℤ).rhoPairing 1),
    Subgroup.subset_closure ⟨(1, m), rfl⟩⟩

/-- Membership in the index set of `SL₂` unfolded. -/
lemma mem_dominantDotIndex_sl2 {p : ℕ} (w : (sl2Base ℤ).dotAffineWeylGroup p) :
    w ∈ (sl2Base ℤ).dominantDotIndex p ↔ 0 ≤ (w : ℤ ≃ᵃ[ℤ] ℤ) 0 := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_coroot']
  simp

/-- `1·0 = 0` and `s_{α,3}·0 = 4` are dominant, `s_{α,0}·0 = -2` is not.
Catalogue: rt-def-index-set-w-wa-w-0-dominant. -/
theorem dominantDotIndex_sl2 : 1 ∈ (sl2Base ℤ).dominantDotIndex 3 ∧
    dotGen 1 ∈ (sl2Base ℤ).dominantDotIndex 3 ∧ dotGen 0 ∉ (sl2Base ℤ).dominantDotIndex 3 := by
  simp only [mem_dominantDotIndex_sl2, dotGen, sl2_dotGen, OneMemClass.coe_one,
    AffineEquiv.coe_one, id_eq]
  norm_num

/-- At level `0` the dot reflections of `sl2 ℤ` are all `x ↦ -x - 2`. -/
lemma sl2_dotGen_zero (u : ℤˣ) (m x : ℤ) :
    (sl2 ℤ).affineReflection u (m * ((0 : ℕ) : ℤ) - (sl2Base ℤ).rhoPairing u) x = -x - 2 := by
  rw [affineReflection_apply, reflection_apply, sl2_rhoPairing, sl2_root, sl2_coroot']
  rcases units_int_cases u with rfl | rfl <;> simp <;> ring

/-- Every element of `W_0` for `SL₂` is `1` or `x ↦ -x - 2` (`s_α` in the dot action). -/
lemma dotAffineWeylGroup_sl2_zero_form {w : ℤ ≃ᵃ[ℤ] ℤ}
    (hw : w ∈ (sl2Base ℤ).dotAffineWeylGroup 0) : (∀ x, w x = x) ∨ ∀ x, w x = -x - 2 := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hg
    exact Or.inr fun x => sl2_dotGen_zero u m x
  | one => exact Or.inl fun x => rfl
  | mul g₁ g₂ _ _ h₁ h₂ =>
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl fun x => by rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, h₂, h₁]
    · exact Or.inr fun x => by rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, h₂, h₁]
    · exact Or.inr fun x => by rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, h₂, h₁]
    · exact Or.inl fun x => by rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, h₂, h₁]; ring
  | inv g _ h =>
    rcases h with h | h
    · exact Or.inl fun x => by
        have := h (g⁻¹ x)
        rwa [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, eq_comm] at this
    · exact Or.inr fun x => by
        have := h (g⁻¹ x)
        rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at this
        rw [AffineEquiv.inv_def]
        omega

/-- Degenerate level `p = 0`: `W_0` is the finite Weyl group in the dot action, `s_α·0 = -2` is
not dominant, and the index set is `{1}`.
Catalogue: rt-def-index-set-w-wa-w-0-dominant. -/
theorem dominantDotIndex_sl2_zero : (sl2Base ℤ).dominantDotIndex 0 = {1} := by
  ext w
  rw [mem_dominantDotIndex_sl2, Set.mem_singleton_iff]
  rcases dotAffineWeylGroup_sl2_zero_form w.2 with h | h
  · have hw : w = 1 := Subtype.ext (AffineEquiv.ext h)
    simp only [hw, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq, le_refl]
  · refine iff_of_false (by rw [h]; omega) fun hw => ?_
    have := h 0
    rw [hw, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq] at this
    omega

lemma closure_root_nonneg {x : ℤ}
    (hx : x ∈ AddSubmonoid.closure ((sl2 ℤ).root '' ((sl2Base ℤ).support : Set ℤˣ))) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    have : u = 1 := by simpa [sl2Base] using hu
    subst this
    simp [sl2_root]
  | zero => exact le_rfl
  | add y z _ _ hy hz => exact add_nonneg hy hz

/-- `-2 = s_{α,0}·0 ▷ 0`; but `4 = s_{α,3}·0` is not `▷ 0` (it is higher), and with no
reflections allowed (`S = ∅`) `▷` is equality.
Catalogue: rt-def-modified-order-relation-x. -/
theorem modifiedLinkage_sl2 : (sl2Base ℤ).ModifiedLinkage 3 Set.univ (-2) 0 ∧
    ¬ (sl2Base ℤ).ModifiedLinkage 3 Set.univ 4 0 ∧ ¬ (sl2Base ℤ).ModifiedLinkage 3 ∅ (-2) 0 := by
  refine ⟨Relation.ReflTransGen.single ⟨⟨1, trivial, 0, ?_⟩, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [sl2_dotGen]; norm_num
  · exact AddSubmonoid.subset_closure ⟨1, by simp [sl2Base], by simp [sl2_root]⟩
  · have := closure_root_nonneg (modifiedLinkage_sub_mem _ h)
    omega
  · rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, ⟨β, hβ, _⟩, _⟩
    · omega
    · exact hβ

/-- `▷` for the reflection-stable sets `S = Set.univ` and `S = ∅`: `-2 ▷ 0`, and with no
reflections allowed `▷` is equality.
Catalogue: rt-def-modified-order-relation-x. -/
theorem modifiedLinkageClosed_sl2 :
    (sl2Base ℤ).ModifiedLinkageClosed 3 Set.univ (fun _ _ _ _ => trivial) (-2) 0 ∧
      ¬ (sl2Base ℤ).ModifiedLinkageClosed 3 ∅ (fun _ h => h.elim) (-2) 0 :=
  ⟨modifiedLinkage_sl2.1, modifiedLinkage_sl2.2.2⟩

/-- Near miss for the hypothesis of `ModifiedLinkageClosed`: `S = {α}` is not stable under its own
reflections (`s_α α = -α`).
Catalogue: rt-def-modified-order-relation-x. -/
theorem singleton_not_reflection_stable_sl2 :
    ¬ ∀ α ∈ ({1} : Set ℤˣ), ∀ β ∈ ({1} : Set ℤˣ), (sl2 ℤ).reflectionPerm α β ∈ ({1} : Set ℤˣ) := by
  intro h
  have h1 := h 1 rfl 1 rfl
  rw [sl2_reflectionPerm, Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

/-- `δ(0) = 0` (first alcove), `δ(4) = 1` (one wall up), `δ(-2) = -1` (one wall down: so `δ` is
not bounded below on the orbit `W_3·0`).
Catalogue: rt-def-length-function-regular-weights. -/
theorem alcoveLength_sl2 : (sl2Base ℤ).alcoveLength 3 0 = 0 ∧ (sl2Base ℤ).alcoveLength 3 4 = 1 ∧
    (sl2Base ℤ).alcoveLength 3 (-2) = -1 := by
  simp only [Base.alcoveLength, sl2Base_filter_isPos, Finset.sum_singleton, sl2_shiftedPairing]
  norm_num

/-- Test, clause 1: `δ(λ₀)` is minimal on the dominant weights of `Ω`; for `SL₂` at `p = 3`,
`λ₀ = 0`, every dominant `ν` has `δ(0) ≤ δ(ν)`.
Catalogue: rt-def-length-function-regular-weights. -/
theorem alcoveLength_sl2_le_of_dominant (ν : ℤ) (hν : 0 ≤ ν) :
    (sl2Base ℤ).alcoveLength 3 0 ≤ (sl2Base ℤ).alcoveLength 3 ν := by
  simp only [Base.alcoveLength, sl2Base_filter_isPos, Finset.sum_singleton, sl2_shiftedPairing]
  norm_num
  omega

/-- `-ρ` is unramified in characteristic `3` (`⟨α^∨, -ρ + ρ⟩ = 0`), `0` is not.
Catalogue: rt-def-unramified-weight. -/
theorem isUnramified_sl2 : (sl2Base ℤ).IsUnramified (k := ZMod 3) (-(Int.castAddHom (ZMod 3))) ∧
    ¬ (sl2Base ℤ).IsUnramified (k := ZMod 3) 0 := by
  refine ⟨fun u => Or.inl ?_, fun h => ?_⟩
  · rcases units_int_cases u with rfl | rfl <;> simp [sl2_rhoPairing, sl2_coroot]
  · rcases h 1 with h | h
    · simp [sl2_rhoPairing] at h
    · exact h ⟨0, by simp⟩

/-- A weight whose value on `α^∨` is outside `𝔽_p` is unramified.
Catalogue: rt-def-unramified-weight. -/
theorem isUnramified_sl2_of_notMem {k : Type*} [Field k] (χ : ℤ →+ k)
    (h : χ 1 ∉ Set.range (Int.cast : ℤ → k)) : (sl2Base ℤ).IsUnramified χ := by
  refine fun u => Or.inr fun ⟨n, hn⟩ => h ?_
  rcases units_int_cases u with rfl | rfl
  · exact ⟨n, by simpa [sl2] using hn⟩
  · exact ⟨-n, by simp [sl2] at hn; simp [hn]⟩

/-- The Killing-form map `P.CoPolarization` of `sl2 ℚ` is `y ↦ 8 y`. -/
lemma sl2_coPolarization (y : ℚ) : (sl2 ℚ).CoPolarization y = 8 * y := by
  rw [CoPolarization_apply]
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, Finset.sum_pair (by decide)]
  simp only [root', sl2_root, sl2_toLinearMap, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, smul_eq_mul]
  ring

/-- The generator `(x, c) ↦ (s_u x + n c ν(u^∨), c)` of `W_aff`. -/
def gen (im : ℤˣ × ℤ) : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  (LinearEquiv.prodComm ℚ ℚ ℚ).trans (((LinearEquiv.refl ℚ ℚ).skewProd ((sl2 ℚ).reflection im.1)
    (LinearMap.toSpanSingleton ℚ ℚ
      ((im.2 : ℚ) • (sl2 ℚ).CoPolarization ((sl2 ℚ).coroot im.1)))).trans
        (LinearEquiv.prodComm ℚ ℚ ℚ))

lemma gen_apply (u : ℤˣ) (n : ℤ) (x c : ℚ) :
    gen (u, n) (x, c) = (-x + 8 * ((n * u : ℤ) : ℚ) * c, c) := by
  rcases units_int_cases u with rfl | rfl <;>
    simp [gen, reflection_apply, sl2_coroot, sl2_root, sl2_toLinearMap] <;> ring

/-- Every element of `W_aff` is `(x, c) ↦ (ε x + 8 t c, c)`, `ε = ±1`, `t ∈ ℤ`. -/
lemma levelAffineWeylGroup_sl2_form {g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)}
    (hg : g ∈ (sl2 ℚ).levelAffineWeylGroup) :
    ∃ ε t : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x c : ℚ, g (x, c) = (ε * x + 8 * t * c, c) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨u, n⟩, rfl⟩ := hg
    refine ⟨-1, n * u, Or.inr rfl, fun x c => ?_⟩
    change gen (u, n) (x, c) = _
    rw [gen_apply]
    push_cast
    ring_nf
  | one => exact ⟨1, 0, Or.inl rfl, fun x c => by simp⟩
  | mul g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨ε₁, t₁, hε₁, h₁⟩ := h₁
    obtain ⟨ε₂, t₂, hε₂, h₂⟩ := h₂
    refine ⟨ε₁ * ε₂, ε₁ * t₂ + t₁, ?_, fun x c => ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
    · rw [LinearEquiv.mul_apply, h₂, h₁]
      push_cast
      exact Prod.ext (by dsimp only; ring) rfl
  | inv g _ h =>
    obtain ⟨ε, t, hε, h⟩ := h
    refine ⟨ε, -(ε * t), hε, fun x c => ?_⟩
    have hg : g (g⁻¹ (x, c)) = (x, c) := by rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [h] at hg
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    simp only at h1 h2
    have hε2 : (ε : ℚ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    ext
    · simp only
      push_cast
      linear_combination (ε : ℚ) * h1 - (g⁻¹ (x, c)).1 * hε2 - 8 * ε * t * h2
    · exact h2

/-- An element of `W_aff` fixing `(a, d)` with `ε a + 8 t d = a` forces `ε = 1, t = 0`
is the identity. -/
lemma eq_one_of_form {g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)} {ε t : ℤ} (hε : ε = 1) (ht : t = 0)
    (hg : ∀ x c : ℚ, g (x, c) = (ε * x + 8 * t * c, c)) : g = 1 := by
  refine LinearEquiv.ext fun ⟨x, c⟩ => ?_
  rw [hg, hε, ht]
  simp

/-- `χ = (0, 1)` is regular: `χ + ρ = (1, 3/2)` has trivial stabiliser (`±1 + 12 t ≠ ∓1`).
Catalogue: rt-def-regular-character-weight. -/
theorem isRegularCharacter_sl2 : (sl2Base ℚ).IsRegularCharacter (0, 1) := by
  intro g hg hfix
  obtain ⟨ε, t, hε, hg'⟩ := levelAffineWeylGroup_sl2_form hg
  rw [sl2_rho, show ((0 : ℚ), (1 : ℚ)) + (1, 1 / 2) = (1, 3 / 2) by norm_num, hg'] at hfix
  have h1 := congrArg Prod.fst hfix
  simp only at h1
  have hint : ε + 12 * t = 1 := by
    have : ((ε + 12 * t : ℤ) : ℚ) = 1 := by push_cast; linarith
    exact_mod_cast this
  exact eq_one_of_form (by omega) (by omega) hg'

/-- `χ = (0, 0)` (BD's `D_X`) is regular: `χ + ρ = (1, 1/2)`, and `ε + 4 t = 1` forces `ε = 1`,
`t = 0`. This separates BD's Killing-form normalisation from `ν(α̌) = α`, under which
`(x, c) ↦ (-x + 4c, c)` would fix `(1, 1/2)`.
Catalogue: rt-def-regular-character-weight. -/
theorem isRegularCharacter_sl2_zero : (sl2Base ℚ).IsRegularCharacter (0, 0) := by
  intro g hg hfix
  obtain ⟨ε, t, hε, hg'⟩ := levelAffineWeylGroup_sl2_form hg
  rw [sl2_rho, show ((0 : ℚ), (0 : ℚ)) + (1, 1 / 2) = (1, 1 / 2) by norm_num, hg'] at hfix
  have h1 := congrArg Prod.fst hfix
  simp only at h1
  have hint : ε + 4 * t = 1 := by
    have : ((ε + 4 * t : ℤ) : ℚ) = 1 := by push_cast; linarith
    exact_mod_cast this
  exact eq_one_of_form (by omega) (by omega) hg'

/-- At the critical level `χ = (0, -1/2)` is not regular: the translation `s_{α,1} s_{α,0}`,
`(x, c) ↦ (x + 8c, c)`, fixes `χ + ρ = (1, 0)`.
Catalogue: rt-def-regular-character-weight. -/
theorem not_isRegularCharacter_sl2_critical :
    ¬ (sl2Base ℚ).IsRegularCharacter (0, -1 / 2) := by
  intro h
  have hfix : (gen (1, 1) * gen (1, 0)) ((0, -1 / 2) + ((sl2Base ℚ).rho, 1 / 2)) =
      (0, -1 / 2) + ((sl2Base ℚ).rho, 1 / 2) := by
    rw [sl2_rho, LinearEquiv.mul_apply, show ((0 : ℚ), (-1 / 2 : ℚ)) + (1, 1 / 2) = (1, 0) by
      norm_num, gen_apply, gen_apply]
    norm_num
  have h1 := congrArg (fun g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) => (g (0, 1)).1)
    (h (gen (1, 1) * gen (1, 0)) (mul_mem (Subgroup.subset_closure ⟨(1, 1), rfl⟩)
      (Subgroup.subset_closure ⟨(1, 0), rfl⟩)) hfix)
  norm_num [gen_apply] at h1

end AlcoveSanity
