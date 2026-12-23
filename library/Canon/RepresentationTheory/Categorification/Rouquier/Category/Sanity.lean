import Canon.RepresentationTheory.Categorification.Rouquier.Category

noncomputable section

open CategoryTheory FreeAlgebra QuiverHecke

namespace RouquierCategorySanity

/-- `ℤ²` is a free `ℤ`-module of finite rank. Catalogue: qt-not-module-category-notation. -/
theorem isFreeFG_int_two : ModuleCat.isFreeFG ℤ (ModuleCat.of ℤ (Fin 2 → ℤ)) :=
  ⟨inferInstanceAs (Module.Free ℤ (Fin 2 → ℤ)), inferInstanceAs (Module.Finite ℤ (Fin 2 → ℤ))⟩

/-- `ℤ/2` is finitely generated but not free over `ℤ`, so not in `ℤ-free`.
Catalogue: qt-not-module-category-notation. -/
theorem not_isFreeFG_zmod_two : ¬ ModuleCat.isFreeFG ℤ (ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨hfree, -⟩
  have hf : Module.Free ℤ (ZMod 2) := hfree
  let b := Module.Free.chooseBasis ℤ (ZMod 2)
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by
    decide
  have h1 : b.repr 1 = 0 := by
    ext i
    have h := congrArg (fun f => f i) (congrArg b.repr h2)
    simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul] at h
    simpa using h
  exact absurd (b.repr.injective (by rw [h1, map_zero])) (by decide : (1 : ZMod 2) ≠ 0)

/-- `ℤ^{(ℕ)}` is free but not of finite rank, so not in `ℤ-free`.
Catalogue: qt-not-module-category-notation. -/
theorem not_isFreeFG_finsupp : ¬ ModuleCat.isFreeFG ℤ (ModuleCat.of ℤ (ℕ →₀ ℤ)) := by
  rintro ⟨-, hfin⟩
  have hf : Module.Finite ℤ (ℕ →₀ ℤ) := hfin
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℤ (ℕ →₀ ℤ)))

/-- The character `H_1 → k`, `X_1 ↦ c`. -/
def evalOne {k : Type*} [CommRing k] (q : k) (c : kˣ) : AffineHecke k q 1 →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .x _ => (c : k) | .xInv _ => ((c⁻¹ : kˣ) : k) | .t _ => 0, fun a b h => by
      rcases h with ⟨a⟩ | ⟨a⟩ | ⟨a, b⟩ | ⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, a, h₁, h₂⟩ | ⟨i⟩
      · simp
      · simp
      · simp
      all_goals exact absurd i.2 (by omega)⟩

/-- The one-dimensional `H_1`-module `k` with `X_1` acting by `c`. -/
abbrev modOne {k : Type*} [CommRing k] (q : k) (c : kˣ) : ModuleCat (AffineHecke k q 1) :=
  (ModuleCat.restrictScalars (evalOne q c).toRingHom).obj (ModuleCat.of k k)

/-- `evalOne q c (X_1) = c`. -/
theorem evalOne_X {k : Type*} [CommRing k] (q : k) (c : kˣ) (a : Fin 1) :
    evalOne q c (AffineHecke.X k q a : AffineHecke k q 1) = c := by
  simp [evalOne, AffineHecke.X]

/-- On the line `k` with `X_1 = c`: `m ∈ M_a` iff `(c - a_1)^N m = 0` for some `N` (a generalised,
not an ordinary, eigenvector at `a`). Catalogue: qt-def-support-at-a-point-submodule-ma. -/
theorem mem_weightSpace_modOne {k : Type*} [CommRing k] {q : k} {c : kˣ} (a : Fin 1 → kˣ)
    (m : modOne q c) : m ∈ AffineHecke.weightSpace q (modOne q c) a ↔
      ∃ N : ℕ, ((c : k) - a 0) ^ N * (show k from m) = 0 := by
  have e (N : ℕ) : (evalOne q c).toRingHom (((AffineHecke.X k q (0 : Fin 1) : AffineHecke k q 1) -
      algebraMap k _ (a 0)) ^ N) = ((c : k) - a 0) ^ N := by
    simp [evalOne_X]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 0
    refine ⟨N, ?_⟩
    rw [ModuleCat.restrictScalars.smul_def, e] at hN
    exact hN
  · rintro ⟨N, hN⟩ j
    refine ⟨N, ?_⟩
    rw [Subsingleton.elim j 0, ModuleCat.restrictScalars.smul_def, e]
    exact hN

/-- `2 ∈ ℚˣ`. -/
abbrev two : ℚˣ := Units.mk0 2 (by norm_num)

/-- `3 ∈ ℚˣ`. -/
abbrev three : ℚˣ := Units.mk0 3 (by norm_num)

/-- `ℚ` with `X_1 = 2` lies in `C_Γ` for `Γ = {2}` (`M_{(2)} = M`), for every `q`.
Catalogue: qt-def-the-category-c. -/
theorem isSupportedOn_two (q : ℚ) : AffineHecke.IsSupportedOn q 1 (modOne q two) {two} := by
  refine ⟨iSupIndep_subsingleton _, eq_top_iff.2 fun m _ =>
    Submodule.mem_iSup_of_mem (fun _ => ⟨two, rfl⟩) ?_⟩
  rw [mem_weightSpace_modOne]
  exact ⟨1, by convert zero_mul (show ℚ from m) using 2; simp⟩

/-- `ℚ` with `X_1 = 2` is not in `C_Γ` for `Γ = {3}`: `M_{(3)} = 0`.
Catalogue: qt-def-the-category-c. -/
theorem not_isSupportedOn_three (q : ℚ) :
    ¬ AffineHecke.IsSupportedOn q 1 (modOne q two) {three} := by
  rintro ⟨-, htop⟩
  have hbot : (⨆ a : Fin 1 → ↥({three} : Set ℚˣ),
      AffineHecke.weightSpace q (modOne q two) fun j => (a j : ℚˣ)) = ⊥ := by
    refine iSup_eq_bot.2 fun a => (Submodule.eq_bot_iff _).2 fun m hm => ?_
    obtain ⟨N, hN⟩ := (mem_weightSpace_modOne _ m).1 hm
    have ha : ((a 0 : ℚˣ) : ℚ) = 3 := by rw [show (a 0 : ℚˣ) = three from (a 0).2]; rfl
    rw [ha] at hN
    have hne : (((two : ℚˣ) : ℚ) - 3) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.1 hN).resolve_left hne
  have : Nontrivial (modOne q two) := inferInstanceAs (Nontrivial ℚ)
  exact bot_ne_top (hbot.symm.trans htop)

/-- `ℤ/4` with `X_1 = 1` lies in `C_Γ` for `Γ = {-1}`: `X_1 + 1 = 2` is nilpotent, not zero
(generalised, not ordinary, eigenvectors). Catalogue: qt-def-support-at-a-point-submodule-ma. -/
theorem isSupportedOn_zmod_four (q : ZMod 4) :
    AffineHecke.IsSupportedOn q 1 (modOne q 1) {-1} := by
  refine ⟨iSupIndep_subsingleton _, eq_top_iff.2 fun m _ =>
    Submodule.mem_iSup_of_mem (fun _ => ⟨-1, rfl⟩) ?_⟩
  rw [mem_weightSpace_modOne]
  exact ⟨2, by convert zero_mul (show ZMod 4 from m) using 2; decide⟩

/-- The point `(1) ∈ {1, -1}^1`. -/
def ptOne : Fin 1 → ↥({1, -1} : Set (ZMod 4)ˣ) := fun _ => ⟨1, by simp⟩

/-- The point `(-1) ∈ {1, -1}^1`. -/
def ptNegOne : Fin 1 → ↥({1, -1} : Set (ZMod 4)ˣ) := fun _ => ⟨-1, by simp⟩

/-- `ℤ/4` with `X_1 = 1` is not in `C_Γ` for `Γ = {1, -1}`: `M_{(1)} = M_{(-1)} = M` are not
independent. Catalogue: qt-def-the-category-c. -/
theorem not_isSupportedOn_zmod_four_pair (q : ZMod 4) :
    ¬ AffineHecke.IsSupportedOn q 1 (modOne q 1) {1, -1} := by
  rintro ⟨hind, -⟩
  have hne : ptOne ≠ ptNegOne := fun h => absurd (congrArg
    (fun f : Fin 1 → ↥({1, -1} : Set (ZMod 4)ˣ) => ((f 0 : (ZMod 4)ˣ) : ZMod 4)) h) (by decide)
  have hd : Disjoint (AffineHecke.weightSpace q (modOne q 1) fun j => (ptOne j : (ZMod 4)ˣ))
      (AffineHecke.weightSpace q (modOne q 1) fun j => (ptNegOne j : (ZMod 4)ˣ)) :=
    hind.pairwiseDisjoint hne
  have h₁ : (AffineHecke.weightSpace q (modOne q 1) fun j => (ptOne j : (ZMod 4)ˣ)) = ⊤ :=
    eq_top_iff.2 fun m _ => (mem_weightSpace_modOne _ m).2
      ⟨1, by convert zero_mul (show ZMod 4 from m) using 2; decide⟩
  have h₂ : (AffineHecke.weightSpace q (modOne q 1) fun j => (ptNegOne j : (ZMod 4)ˣ)) = ⊤ :=
    eq_top_iff.2 fun m _ => (mem_weightSpace_modOne _ m).2
      ⟨2, by convert zero_mul (show ZMod 4 from m) using 2; decide⟩
  rw [h₁, h₂, disjoint_self] at hd
  have : Nontrivial (modOne q 1) := ⟨⟨(0 : ZMod 4), (1 : ZMod 4), (by decide : (0 : ZMod 4) ≠ 1)⟩⟩
  exact top_ne_bot hd

/-- `H_2` (`q = 2`) has the character `T_1 ↦ q`, `X_1 ↦ 1`, `X_2 ↦ q` (the trivial module on the
segment `(1, q)`), as `T_1 X_2 - X_1 T_1 = (q - 1) X_2` requires.
Catalogue: qt-def-support-at-a-point-submodule-ma. -/
theorem exists_trivialCharacter_two :
    ∃ φ : AffineHecke ℚ 2 2 →ₐ[ℚ] ℚ, φ (AffineHecke.T ℚ 2 ⟨0, by norm_num⟩) = 2 ∧
      φ (AffineHecke.X ℚ 2 (0 : Fin 2)).1 = 1 ∧ φ (AffineHecke.X ℚ 2 (1 : Fin 2)).1 = 2 := by
  refine ⟨RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .x a => if a = 0 then 1 else 2 | .xInv a => if a = 0 then 1 else 1 / 2 | .t _ => 2,
    fun a b h => ?_⟩, ?_⟩
  · rcases h with ⟨a⟩ | ⟨a⟩ | ⟨a, b⟩ | ⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, a, h₁, h₂⟩ | ⟨i⟩
    · by_cases ha : a = 0 <;> simp [ha]
    · by_cases ha : a = 0 <;> simp [ha]
    · simp [mul_comm]
    · simp
    · exact absurd h (by have := j.2; omega)
    · exact absurd h (by have := j.2; omega)
    · exfalso
      have hi := i.2
      have ha := a.2
      simp only [ne_eq, Fin.ext_iff, lft, rgt] at h₁ h₂
      omega
    · have hl : lft i = 0 := Fin.ext (by have := i.2; simp only [lft]; omega)
      have hr : rgt i ≠ 0 := fun h => by
        have := congrArg Fin.val h; simp only [rgt, Fin.val_zero] at this; omega
      simp [hl, hr]
      norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> simp [AffineHecke.T, AffineHecke.X]

/-- Agreement with Mathlib: when `M` is also a `k`-module through `H_n`, the carrier of `M_a` is
the simultaneous maximal generalised eigenspace `⨅ j, Module.End.maxGenEigenspace (X_j •) (a_j)`.
Catalogue: qt-def-support-at-a-point-submodule-ma. -/
theorem weightSpace_eq_iInf_maxGenEigenspace {k : Type*} [CommRing k] (q : k) {n : ℕ}
    (M : Type*) [AddCommGroup M] [Module (AffineHecke k q n) M] [Module k M]
    [IsScalarTower k (AffineHecke k q n) M] (a : Fin n → kˣ) :
    (AffineHecke.weightSpace q M a : Set M) =
      ((⨅ j, Module.End.maxGenEigenspace (DistribSMul.toLinearMap k M (AffineHecke.X k q j).1)
        (a j : k) : Submodule k M) : Set M) := by
  have e (j : Fin n) (N : ℕ) (m : M) :
      ((DistribSMul.toLinearMap k M (AffineHecke.X k q j).1 - (a j : k) • 1) ^ N) m =
        (((AffineHecke.X k q j : AffineHecke k q n) - algebraMap k _ (a j)) ^ N) • m := by
    have h : DistribSMul.toLinearMap k M (AffineHecke.X k q j).1 - (a j : k) • 1 =
        Algebra.lsmul k k M ((AffineHecke.X k q j : AffineHecke k q n) - algebraMap k _ (a j)) := by
      ext m
      simp only [Algebra.smul_def, mul_one, LinearMap.sub_apply, DistribSMul.toLinearMap_apply,
        Module.algebraMap_end_apply, map_sub, AlgHom.commutes, Algebra.lsmul_coe]
    rw [h, ← map_pow]
    rfl
  ext m
  simp only [SetLike.mem_coe, Module.End.mem_iInf_maxGenEigenspace_iff, e]
  rfl

/-- The Cartan matrix of type `A₁`. -/
def cartanAOne : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mulInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply_apply, one_mul]
        using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply,
        mul_one])⟩⟩

/-- The root datum of `SL₂`: `X = Y = ℤ`, `α = 2`, `α^∨ = 1`. -/
def rootDatumSLTwo : cartanAOne.RootDatum ℤ ℤ where
  isGeneralizedCartan := ⟨fun i => by rw [Subsingleton.elim i 0]; rfl,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun i j => by rw [Subsingleton.elim i j]⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := isPerfPair_mulInt
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp only [LinearMap.mul_apply_apply,
        one_mul, cartanAOne, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]

/-- The symmetrized form `⟨x, y⟩ = x y / 2` of `SL₂`. -/
def formSLTwo : rootDatumSLTwo.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y : ℤ => (x * y : ℚ) / 2)
    (fun _ _ _ => by push_cast; ring) (fun c _ _ => by
      simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring)
    (fun _ _ _ => by push_cast; ring) (fun c _ _ => by
      simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring)
  symm _ _ := by simp only [LinearMap.mk₂_apply, mul_comm]
  form_simpleRoot _ _ := by simp only [rootDatumSLTwo, LinearMap.mk₂_apply, Int.cast_ofNat, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀,
      div_self, LinearMap.mul_apply_apply, one_mul]
  exists_form_simpleRoot_self _ := ⟨1, one_pos, by simp only [rootDatumSLTwo, Fin.isValue,
      LinearMap.mk₂_apply, Int.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_div_cancel_right₀, Nat.cast_one, mul_one]⟩

/-- Simply laced (`sl₂`, `λ` the fundamental weight, `⟨i,λ⟩ = 1`): `c⁺ = 1 + 1 = 2`,
`c⁻ = 1 - 1 = 0`. Catalogue: qt-not-c-i. -/
theorem cPlus_cMinus_slTwo : formSLTwo.cPlus 0 1 = 2 ∧ formSLTwo.cMinus 0 1 = 0 := by
  constructor <;>
    norm_num [Matrix.RootDatum.SymmetrizedForm.cPlus, Matrix.RootDatum.SymmetrizedForm.cMinus,
      formSLTwo, rootDatumSLTwo]

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y}

/-- `c⁺_{i,λ} - c⁻_{i,λ} = 2 (α_i, λ)` (`q^{c⁺ - c⁻} = q^{2(α_i, λ)}`). Catalogue: qt-not-c-i. -/
theorem cPlus_sub_cMinus (S : D.SymmetrizedForm) (i : I) (μ : X) :
    S.cPlus i μ - S.cMinus i μ = 2 * S.form (D.simpleRoot i) μ := by
  simp only [Matrix.RootDatum.SymmetrizedForm.cPlus, Matrix.RootDatum.SymmetrizedForm.cMinus]
  rw [S.form_simpleRoot i μ]
  ring

/-- `c⁺_{i,λ} + c⁻_{i,λ} = i·i`. Catalogue: qt-not-c-i. -/
theorem cPlus_add_cMinus (S : D.SymmetrizedForm) (i : I) (μ : X) :
    S.cPlus i μ + S.cMinus i μ = S.form (D.simpleRoot i) (D.simpleRoot i) := by
  simp only [Matrix.RootDatum.SymmetrizedForm.cPlus, Matrix.RootDatum.SymmetrizedForm.cMinus]
  ring

variable {S : D.SymmetrizedForm} {k : Type*} [CommRing k]

/-- With `E = F = 𝟭` and identity adjunctions (no cups), `ψ = t_ij⁻¹ τ`.
Catalogue: qt-con-the-natural-transformation-psi-e-j-e-i-to-e-i-e-j-for-the-up. -/
theorem upwardCrossing_id_app {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (P : KLR.QParameters S k) (i j : I) (τ : 𝟭 𝒞 ⋙ 𝟭 𝒞 ⟶ 𝟭 𝒞 ⋙ 𝟭 𝒞) (M : 𝒞) :
    (KLR.upwardCrossing P i j Adjunction.id Adjunction.id τ).app M =
      Ring.inverse (P.t i j) • τ.app M := by
  simp [KLR.upwardCrossing, Adjunction.id]

/-- For `i = j` (`t_ii = 1`) `ψ` is the conjugate of `τ`, unscaled.
Catalogue: qt-con-the-natural-transformation-psi-e-j-e-i-to-e-i-e-j-for-the-up. -/
theorem upwardCrossing_self {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (P : KLR.QParameters S k) (i : I) {E F : 𝒞 ⥤ 𝒞} (h : E ⊣ F) (τ : F ⋙ F ⟶ F ⋙ F) :
    KLR.upwardCrossing P i i h h τ = (conjugateEquiv (h.comp h) (h.comp h)).symm τ := by
  simp [KLR.upwardCrossing, KLR.QParameters.t]

/-- `i = (1, 2, 3)`, `j = 1`: `i^(1) = (-1, +7, -2, -3)`.
Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
theorem insertUpward_example :
    Stendhal.insertUpward [1, 2, 3] 1 7 = [((1 : ℕ), -1), (7, 1), (2, -1), (3, -1)] := by
  rfl

/-- `i = (1, 2, 3)`, `j = 1`: `i_(1) = (-1, -3)` (the second strand deleted).
Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
theorem deleteStrand_example :
    Stendhal.deleteStrand [(1 : ℕ), 2, 3] 1 = [(1, -1), (3, -1)] := by
  rfl

/-- `κ = (0, 1, 3)`, `j = 1`: `κ^(1) = (0, 2, 4)` and `κ_(1) = (0, 1, 2)`; a red strand left of
all black strands stays there. Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
theorem kappa_example :
    Stendhal.kappaInsert ![0, 1, 3] 1 = ![0, 2, 4] ∧
      Stendhal.kappaDelete ![0, 1, 3] 1 = ![0, 1, 2] := by
  decide

/-- `sl₂`, `λ = (ϖ)`, `κ = (0)`, `i = (i, i)`: `μ^(1) = ϖ - α = -1` and `μ^(0) = 0` (the region
left of everything). Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
theorem shiftedWeight_example :
    Stendhal.shiftedWeight rootDatumSLTwo [1] ![0] [0, 0] 1 = -1 ∧
      Stendhal.shiftedWeight rootDatumSLTwo [1] ![0] [0, 0] 0 = 0 := by
  decide

/-- `ℤ-free` has two non-isomorphic objects, `ℤ²` and `ℤ¹` (ranks 2 ≠ 1), so it is neither the
empty nor the one-point category. Catalogue: qt-not-module-category-notation. -/
theorem freeFGModuleCat_test :
    IsEmpty ((⟨ModuleCat.of ℤ (Fin 2 → ℤ), isFreeFG_int_two⟩ : FreeFGModuleCat ℤ) ≅
      ⟨ModuleCat.of ℤ (Fin 1 → ℤ), ⟨inferInstanceAs (Module.Free ℤ (Fin 1 → ℤ)),
        inferInstanceAs (Module.Finite ℤ (Fin 1 → ℤ))⟩⟩) := by
  refine ⟨fun e => ?_⟩
  let f : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ) := ((ObjectProperty.ι _).mapIso e).toLinearEquiv
  have h := f.finrank_eq
  simp at h

/-- A 2-dimensional representation of `H_2` over `ℚ`, `q = 2`: `X_1 = diag(1, 2)`,
`X_2 = diag(2, 1)`, `T_1 = [[2, 1], [0, -1]]`; `T_1` does not commute with `X_1`.
Catalogue: qt-def-affine-hecke-algebra. -/
def repTwo : AffineHecke ℚ 2 2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .x a => if a = 0 then !![1, 0; 0, 2] else !![2, 0; 0, 1]
    | .xInv a => if a = 0 then !![1, 0; 0, 1 / 2] else !![1 / 2, 0; 0, 1]
    | .t _ => !![2, 1; 0, -1], fun a b h => by
      rcases h with ⟨a⟩ | ⟨a⟩ | ⟨a, b⟩ | ⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, a, h₁, h₂⟩ | ⟨i⟩
      · by_cases ha : a = 0 <;> simp [ha, Matrix.one_fin_two]
      · by_cases ha : a = 0 <;> simp [ha, Matrix.one_fin_two]
      · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      · ext i' j'
        fin_cases i' <;> fin_cases j' <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two]
      · exact absurd h (by have := j.2; omega)
      · exact absurd h (by have := j.2; omega)
      · exfalso
        have hi := i.2
        have ha := a.2
        simp only [ne_eq, Fin.ext_iff, lft, rgt] at h₁ h₂
        omega
      · have hl : lft i = 0 := Fin.ext (by have := i.2; simp only [lft]; omega)
        have hr : rgt i ≠ 0 := fun h => by
          have := congrArg Fin.val h; simp only [rgt, Fin.val_zero] at this; omega
        ext i' j'
        fin_cases i' <;> fin_cases j' <;>
          simp [hl, hr, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num⟩

/-- `repTwo X_1 = diag(1, 2)`. Catalogue: qt-def-affine-hecke-algebra. -/
theorem repTwo_X_zero : repTwo (AffineHecke.X ℚ 2 (0 : Fin 2)).1 = !![1, 0; 0, 2] := by
  simp [repTwo, AffineHecke.X]

/-- `repTwo T_1 = [[2, 1], [0, -1]]`. Catalogue: qt-def-affine-hecke-algebra. -/
theorem repTwo_T : repTwo (AffineHecke.T ℚ 2 ⟨0, by norm_num⟩) = !![2, 1; 0, -1] := by
  simp [repTwo, AffineHecke.T]

/-- In `H_2` (`k = ℚ`, `q = 2`): `X_1 ∈ k[X^{±1}]` but `X_1` is not a scalar (so
`k[X^{±1}] ≠ ⊥`), and `T_1 ∉ k[X^{±1}]` (so `k[X^{±1}] ≠ ⊤`): every element of `k[X^{±1}]`
commutes with `X_1`, and `T_1` does not (seen in `repTwo`).
Catalogue: qt-def-support-at-a-point-submodule-ma. -/
theorem laurent_test :
    (AffineHecke.X ℚ 2 (0 : Fin 2)).1 ∈ AffineHecke.laurent ℚ 2 2 ∧
      (AffineHecke.X ℚ 2 (0 : Fin 2)).1 ∉ (⊥ : Subalgebra ℚ (AffineHecke ℚ 2 2)) ∧
      AffineHecke.T ℚ 2 ⟨0, by norm_num⟩ ∉ AffineHecke.laurent ℚ 2 2 := by
  refine ⟨Algebra.subset_adjoin (Or.inl ⟨0, rfl⟩), fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h
    have h' := congrArg repTwo hr
    rw [AlgHom.commutes, repTwo_X_zero, Algebra.algebraMap_eq_smul_one] at h'
    have h00 := congrFun (congrFun h' 0) 0
    have h11 := congrFun (congrFun h' 1) 1
    simp at h00 h11
    rw [h00] at h11
    norm_num at h11
  · have hX (b : Fin 2) : Commute (AffineHecke.X ℚ 2 (0 : Fin 2) : AffineHecke ℚ 2 2)
        (AffineHecke.X ℚ 2 b) := by
      have h := RingQuot.mkAlgHom_rel ℚ (AffineHecke.Rel.comm (q := (2 : ℚ)) 0 b)
      rw [map_mul, map_mul] at h
      exact h
    have hc : Commute (AffineHecke.X ℚ 2 (0 : Fin 2) : AffineHecke ℚ 2 2)
        (AffineHecke.T ℚ 2 ⟨0, by norm_num⟩) :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute h fun y hy => by
        rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · exact hX b
        · exact (hX b).units_inv_right
    have h' := congrArg repTwo hc.eq
    rw [map_mul, map_mul, repTwo_X_zero, repTwo_T] at h'
    have h01 := congrFun (congrFun h' 0) 1
    simp at h01

/-- The zero `H_1`-module lies in `C_Γ` for `Γ = {2}`. Catalogue: qt-def-the-category-c. -/
theorem isSupportedOn_punit (q : ℚ) :
    AffineHecke.IsSupportedOn q 1 (ModuleCat.of (AffineHecke ℚ q 1) PUnit) {two} :=
  ⟨iSupIndep_subsingleton _, eq_top_iff.2 fun m _ => by
    rw [Subsingleton.elim m 0]; exact zero_mem _⟩

/-- `C_Γ` (`n = 1`, `q = 2`, `Γ = {2}`) has two non-isomorphic objects, the line `ℚ` with
`X_1 = 2` and the zero module, so it is neither the empty nor the one-point category.
Catalogue: qt-def-the-category-c. -/
theorem supportedMod_test :
    IsEmpty ((⟨modOne 2 two, isSupportedOn_two 2⟩ : AffineHecke.SupportedMod ℚ 2 1 {two}) ≅
      ⟨ModuleCat.of (AffineHecke ℚ 2 1) PUnit, isSupportedOn_punit 2⟩) := by
  refine ⟨fun e => ?_⟩
  let f : modOne 2 two ≃ₗ[AffineHecke ℚ 2 1] (ModuleCat.of (AffineHecke ℚ 2 1) PUnit) :=
    ((ObjectProperty.ι _).mapIso e).toLinearEquiv
  have : Nontrivial (modOne 2 two) := inferInstanceAs (Nontrivial ℚ)
  have : Subsingleton (ModuleCat.of (AffineHecke ℚ 2 1) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (modOne 2 two)
  exact hxy (f.injective (Subsingleton.elim _ _))

end RouquierCategorySanity
