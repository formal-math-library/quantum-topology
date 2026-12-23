import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoScalars
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Torus
import Canon.RepresentationTheory.Hecke.UnipotentCuspidal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.FlagRange
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

open LaurentSeries PowerSeries Pointwise

namespace UnipotentCuspidalSanity

/-- `(L^#)^# = L` for `L` spanned by a basis, `⟨,⟩` alternating and nondegenerate.
Catalogue: rt-def-dual-lattice. -/
theorem dualSubmodule_dualSubmodule_of_isAlt {R S M ι : Type*} [CommRing R] [Field S]
    [AddCommGroup M] [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M] [Finite ι]
    (B : LinearMap.BilinForm S M) (hB : B.Nondegenerate) (hA : B.IsAlt) (b : Module.Basis ι S M) :
    B.dualSubmodule (B.dualSubmodule (Submodule.span R (Set.range b))) =
      Submodule.span R (Set.range b) := by
  have key : ∀ N : Submodule R M, B.flip.dualSubmodule N = B.dualSubmodule N := by
    intro N; ext x
    simp only [LinearMap.BilinForm.mem_dualSubmodule]
    refine forall₂_congr fun y _ ↦ ?_
    rw [LinearMap.BilinForm.flip_apply, ← hA.neg_eq x y, neg_mem_iff]
  rw [← key (B.dualSubmodule (Submodule.span R (Set.range b)))]
  exact B.dualSubmodule_flip_dualSubmodule_of_basis hB b

/-- `vol(O^n) = 0` for `ω = det`, any `ϖ`.
Catalogue: rt-def-lattice-volume. -/
theorem hasVolume_pi_one {O Kf : Type*} [CommRing O] [Field Kf] [Algebra O Kf] (ϖ : Kf) (n : ℕ) :
    (Submodule.pi Set.univ fun _ : Fin n ↦ (1 : Submodule O Kf)).HasVolume
      (Matrix.detRowAlternating) ϖ 0 := by
  unfold Submodule.HasVolume
  rw [neg_zero, zpow_zero]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    choose a ha using fun i j ↦
      Submodule.mem_one.1 ((Submodule.mem_pi.1 (x i).2) j (Set.mem_univ _))
    have e : Matrix.of (fun i ↦ ((x i : Fin n → Kf))) =
        (algebraMap O Kf).mapMatrix (Matrix.of a) := by
      ext i j; simp [ha]
    change Matrix.det (Matrix.of fun i ↦ ((x i : Fin n → Kf))) ∈ _
    rw [e, ← RingHom.map_det, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨fun i ↦ ⟨Pi.single i 1, Submodule.mem_pi.2 fun j _ ↦ ?_⟩, ?_⟩
    · by_cases h : j = i
      · subst h; simpa using Submodule.mem_one.2 ⟨1, map_one _⟩
      · simp [h]
    · change Matrix.det (Matrix.of fun i ↦ (Pi.single i (1 : Kf) : Fin n → Kf)) = 1
      have : Matrix.of (fun i ↦ (Pi.single i (1 : Kf) : Fin n → Kf)) = 1 := by
        ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this, Matrix.det_one]

/-- The identity `1`-form on `ℚ`. -/
abbrev lineForm : ℚ [⋀^Fin 1]→ₗ[ℚ] ℚ := AlternatingMap.ofSubsingleton ℚ ℚ ℚ 0 LinearMap.id

/-- In `ℚ` with `ω = id`, `ϖ = 2`: `vol(L) = r` when `L = 2^{-r} ℤ`.
Catalogue: rt-def-lattice-volume. -/
theorem hasVolume_line (L : Submodule ℤ ℚ) (r : ℤ) (h : L = Submodule.span ℤ {(2 : ℚ) ^ (-r)}) :
    L.HasVolume lineForm 2 r := by
  have : (Set.range fun x : Fin 1 → L ↦ lineForm fun i ↦ (x i : ℚ)) = (L : Set ℚ) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; simp
    · intro hy; exact ⟨fun _ ↦ ⟨y, hy⟩, by simp⟩
  unfold Submodule.HasVolume; rw [this, Submodule.span_eq, h]

/-- `vol(½ ℤ) = 1` (the larger lattice has the larger volume).
Catalogue: rt-def-lattice-volume. -/
theorem hasVolume_half : (Submodule.span ℤ {(2 : ℚ)⁻¹}).HasVolume lineForm 2 1 :=
  hasVolume_line _ 1 (by rw [zpow_neg, zpow_one])

section Flag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem length_quot [FiniteDimensional K V] (S T : Submodule K V) (h : T ≤ S) :
    Module.length K (S ⧸ T.comap S.subtype) = (Module.finrank K S - Module.finrank K T : ℕ) := by
  rw [Module.length_eq_finrank]
  have h1 := Submodule.finrank_quotient_add_finrank (T.comap S.subtype)
  have h2 := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe h)
  norm_cast; omega

/-- `a_i = i` for `i ≤ 0`, whatever the flags.
Catalogue: rt-con-relative-position-two-flags. -/
theorem relativePosition_of_nonpos (F F' : NatCompleteFlag K V) {i : ℤ} (hi : i ≤ 0) :
    F.relativePosition F' i = i := by
  unfold NatCompleteFlag.relativePosition Submodule.latticeChainRelPos
  rw [dif_neg]
  rintro ⟨j, h₁, h₂⟩
  have e : (i - 1).toNat = i.toNat := by omega
  apply h₂
  unfold Submodule.latticeChainIncidence at h₁ ⊢
  beta_reduce
  rw [e]
  exact h₁

/-- The relative position of a flag and itself is the identity.
Catalogue: rt-con-relative-position-two-flags. -/
theorem relativePosition_self [FiniteDimensional K V] (F : NatCompleteFlag K V) {i : ℤ} (h1 : 1 ≤ i)
    (hn : i ≤ Module.finrank K V) : F.relativePosition F i = i := by
  unfold NatCompleteFlag.relativePosition Submodule.latticeChainRelPos
  set W : ℤ → Submodule K V := fun j ↦ F.subspace j.toNat with hW
  have mono : ∀ a b : ℤ, a ≤ b → W a ≤ W b := fun a b h ↦ F.monotone (by omega)
  have zero : ∀ a j : ℤ, W a ⊓ W j ≤ W (j - 1) → Submodule.latticeChainIncidence W W a j = 0 := by
    intro a j h
    unfold Submodule.latticeChainIncidence
    rw [length_quot _ _ (inf_le_inf_left _ (mono _ _ (by omega)))]
    have : W a ⊓ W j = W a ⊓ W (j - 1) :=
      le_antisymm (le_inf inf_le_left h) (inf_le_inf_left _ (mono _ _ (by omega)))
    rw [this]; simp
  have one : ∀ a j : ℤ, 1 ≤ j → j ≤ a → j ≤ Module.finrank K V →
      Submodule.latticeChainIncidence W W a j = 1 := by
    intro a j h₁ h₂ h₃
    unfold Submodule.latticeChainIncidence
    rw [length_quot _ _ (inf_le_inf_left _ (mono _ _ (by omega))), inf_eq_right.2 (mono _ _ h₂),
      inf_eq_right.2 (mono _ _ (by omega)), hW, F.finrank_subspace _ (by omega),
      F.finrank_subspace _ (by omega), show j.toNat - (j - 1).toNat = 1 by omega]
    simp
  split_ifs with h
  · obtain ⟨hj1, hj2⟩ := h.choose_spec
    have hj : 1 ≤ h.choose ∧ h.choose ≤ i := by
      by_contra hc
      have hz : W i ⊓ W h.choose ≤ W (h.choose - 1) := by
        rcases not_and_or.1 hc with hc | hc
        · exact inf_le_right.trans (le_of_eq (congrArg F.subspace (by omega)))
        · exact inf_le_left.trans (mono _ _ (by omega))
      rw [zero i _ hz] at hj1
      exact zero_ne_one hj1
    by_contra hne
    exact hj2 (one (i - 1) _ hj.1 (by omega) (by omega))
  · rfl

/-- For finite-dimensional `V`, the `V_i`, `i ≤ dim V`, of a `NatCompleteFlag` form a Mathlib
complete flag (a maximal chain of subspaces).
Catalogue: rt-con-relative-position-two-flags. -/
theorem exists_flag_eq_image [FiniteDimensional K V] (F : NatCompleteFlag K V) :
    ∃ Φ : Flag (Submodule K V),
      (Φ : Set (Submodule K V)) = F.subspace '' Set.Iic (Module.finrank K V) := by
  set n := Module.finrank K V with hn
  have hf : ∀ i : ℕ, i ≤ n → Module.finrank K (F.subspace i) = i := F.finrank_subspace
  refine ⟨Flag.rangeFin (fun i : Fin (n + 1) ↦ F.subspace i) ?_ ?_ ?_, ?_⟩
  · exact Submodule.finrank_eq_zero.1 (hf 0 (Nat.zero_le _))
  · exact Submodule.eq_top_of_finrank_eq (hf n le_rfl)
  · intro k
    have hk := k.2
    refine wcovBy_iff_le_and_eq_or_eq.2 ⟨F.monotone (by simp), fun c h1 h2 ↦ ?_⟩
    have a := Submodule.finrank_mono h1
    have b := Submodule.finrank_mono h2
    simp only [Fin.coe_castSucc, Fin.val_succ] at a b h1 h2 ⊢
    rw [hf _ (by omega)] at a
    rw [hf _ (by omega)] at b
    rcases (show Module.finrank K c = k ∨ Module.finrank K c = k + 1 by omega) with h | h
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h1 (by rw [hf _ (by omega), h])).symm
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq h2 (by rw [hf _ (by omega), h]))
  · show Set.range _ = _
    ext W
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, Set.mem_Iic.2 (by omega), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by rw [Set.mem_Iic] at hi; omega⟩, rfl⟩

end Flag

/-- The periodic chain `L_j = 2^{-j} ℤ` in `ℚ` (`n = 1`, `ϖ = 2`). -/
def halfChain : PeriodicLatticeChain (O := ℤ) lineForm (2 : ℚ) where
  lattice j := Submodule.span ℤ {(2 : ℚ) ^ (-j)}
  isLattice j := ⟨Submodule.fg_span_singleton _, by
    rw [Submodule.span_span_of_tower]
    exact Ideal.span_singleton_eq_top.2 (isUnit_iff_ne_zero.2 (zpow_ne_zero _ two_ne_zero))⟩
  mono j := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨2, by rw [zsmul_eq_mul, show -(j - 1) = -j + 1 by ring, zpow_add_one₀ two_ne_zero]
                 push_cast; ring⟩
  hasVolume j := hasVolume_line _ j rfl
  periodic j := by
    rw [Submodule.smul_span, Set.smul_set_singleton, smul_eq_mul, Nat.cast_one,
      show -(j - 1) = -j + 1 by ring, zpow_add_one₀ two_ne_zero, mul_comm]

/-- `ϖ L_j = L_{j-n} ⊆ L_j` in every periodic lattice chain: the uniformiser shrinks the chain.
Catalogue: rt-con-periodic-lattice-chain-affine-flag-sl-n. -/
theorem smul_lattice_le {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V]
    [Module Kf V] [Module O V] [IsScalarTower O Kf V] {n : ℕ} {ω : V [⋀^Fin n]→ₗ[Kf] Kf}
    {ϖ : Kf} (Λ : PeriodicLatticeChain (O := O) ω ϖ) (j : ℤ) : ϖ • Λ.lattice j ≤ Λ.lattice j := by
  rw [Λ.periodic]
  have : ∀ k : ℕ, Λ.lattice (j - k) ≤ Λ.lattice j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show j - ((k + 1 : ℕ) : ℤ) = j - k - 1 by push_cast; ring]
      exact (Λ.mono (j - k)).trans ih
  exact this n

/-- A constant sequence of lattices is not a periodic lattice chain (volumes must grow).
Catalogue: rt-con-periodic-lattice-chain-affine-flag-sl-n. -/
theorem not_constant_chain (Λ : PeriodicLatticeChain (O := ℤ) lineForm (2 : ℚ)) :
    ¬ ∀ j, Λ.lattice j = Submodule.span ℤ {1} := by
  intro hΛ
  have h0 := Λ.hasVolume 0
  have h1 := Λ.hasVolume 1
  rw [(hΛ 1).trans (hΛ 0).symm] at h1
  unfold Submodule.HasVolume at h0 h1
  have hmem : (2 : ℚ) ^ (-(1 : ℤ)) ∈ Submodule.span ℤ {(2 : ℚ) ^ (-(0 : ℤ))} := by
    rw [← h0, h1]; exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  simp only [zsmul_eq_mul, neg_zero, zpow_zero, mul_one, zpow_neg, zpow_one] at ha
  have h2 : (a : ℚ) * 2 = 1 := by rw [ha]; norm_num
  have : a * 2 = 1 := by exact_mod_cast h2
  omega

/-- For `(m, k, r) = (1, 0, 1)` (`Sp_2`, Iwahori level) the index set is all of `ℤ`.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem symplecticChainIndex_one_zero_one : symplecticChainIndex 1 0 1 = Set.univ :=
  Set.eq_univ_of_forall fun j ↦ ⟨j % 2, j / 2, by omega, by omega⟩

/-- For `(m, k, r) = (3, 1, 1)`, `N = {±2, ±3} + 6ℤ`: `2 ∈ N`, `1 ∉ N`.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem two_mem_one_notMem_symplecticChainIndex :
    (2 : ℤ) ∈ symplecticChainIndex 3 1 1 ∧ (1 : ℤ) ∉ symplecticChainIndex 3 1 1 := by
  refine ⟨⟨2, 0, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨a, t, h, e⟩
  norm_num at h e
  omega

section Chain

variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
  [Module O V] [IsScalarTower O Kf V] {B : LinearMap.BilinForm Kf V} {m k r : ℕ}
  {ω : V [⋀^Fin (2 * m)]→ₗ[Kf] Kf} {hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det}
  {ϖ : Kf} (Λ : PeriodicSelfDualLatticeChain (O := O) B m k r ω hω ϖ)

/-- `(L^#)^# = L` on the lattices of a periodic self-dual chain (the `dual` field twice).
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem dual_dual (j : symplecticChainIndex m k r) :
    B.dualSubmodule (B.dualSubmodule (Λ.lattice j)) = Λ.lattice j := by
  rw [Λ.dual, Λ.dual]
  exact congrArg Λ.lattice (Subtype.ext (neg_neg _))

/-- `L_{-c} ⊆ L_c`, `c = k² + k`: the chain increases.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem lattice_neg_le :
    Λ.lattice ⟨-(k ^ 2 + k), -(k ^ 2 + k), 0, by omega, by ring⟩ ≤
      Λ.lattice ⟨k ^ 2 + k, k ^ 2 + k, 0, by omega, by ring⟩ :=
  Λ.mono _ _ (by dsimp only; have h0 : (0 : ℤ) ≤ (k : ℤ) ^ 2 + k := (by positivity); linarith)

end Chain

/-- A functor `D` sends an isometry that is the identity to the identity. -/
theorem map_eq_refl {K : Type} [Field K] {n : ℕ} (D : SymplecticSpaceOfRank.ModuleFunctor K n)
    {U : SymplecticSpaceOfRank K n} (e : U.form.IsometryEquiv U.form) (he : ∀ a, e a = a) :
    D.map e = LinearEquiv.refl ℂ _ := by
  rw [show e = LinearMap.BilinForm.IsometryEquiv.refl U.form from DFunLike.ext _ _ he]
  exact D.map_refl U

/-- A functor `D` sends composable isometries to the composite of their images. -/
theorem map_trans_eq {K : Type} [Field K] {n : ℕ} (D : SymplecticSpaceOfRank.ModuleFunctor K n)
    {U U' U'' : SymplecticSpaceOfRank K n} (e : U.form.IsometryEquiv U'.form)
    (e' : U'.form.IsometryEquiv U''.form) (e'' : U.form.IsometryEquiv U''.form)
    (he : ∀ a, e'' a = e' (e a)) : (D.map e).trans (D.map e') = D.map e'' := by
  rw [← D.map_trans, show e'' = e.trans e' from DFunLike.ext _ _ he]

section Residue

variable {K V : Type} [Field K] [AddCommGroup V] [Module K⸨X⸩ V] [Module K⟦X⟧ V]
  [IsScalarTower K⟦X⟧ K⸨X⸩ V] [Module K V] [IsScalarTower K K⟦X⟧ V] [IsScalarTower K K⸨X⸩ V]
  {B : LinearMap.BilinForm K⸨X⸩ V} {m k r : ℕ} {ω : V [⋀^Fin (2 * m)]→ₗ[K⸨X⸩] K⸨X⸩}
  {hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det}

/-- For `⟨,⟩` alternating, the inner form `Res ⟨x, y⟩` is alternating.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
theorem innerForm_isAlt (hB : B.IsAlt) {ϖ : K⸨X⸩}
    (Λ : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ) : Λ.innerForm.IsAlt := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change (B (x : V) ((1 : K⸨X⸩) • (x : V))).coeff (-1) = 0
  rw [one_smul, hB.self_eq_zero]
  rfl

/-- For `⟨,⟩` alternating, the outer form `Res ⟨x, ϖ y⟩` is alternating.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
theorem outerForm_isAlt (hB : B.IsAlt) {ϖ : K⸨X⸩}
    (Λ : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ) : Λ.outerForm.IsAlt := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change (B (x : V) (ϖ • (x : V))).coeff (-1) = 0
  rw [map_smul, hB.self_eq_zero, smul_zero]
  rfl

/-- For `ϖ = ε`, the outer form is `Res ⟨x, ε y⟩ = coeff_{-2} ⟨x, y⟩` on classes.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
theorem outerForm_mk
    (Λ : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω (HahnSeries.single 1 1)) (x y) :
    Λ.outerForm (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (B (x : V) (y : V)).coeff (-2) := by
  change (B (x : V) (HahnSeries.single (1 : ℤ) (1 : K) • (y : V))).coeff (-1) = _
  rw [LinearMap.map_smul, smul_eq_mul, show (-1 : ℤ) = -2 + 1 by norm_num,
    HahnSeries.coeff_single_mul_add, one_mul]

/-- The `§0.8` transport along `g = 1` from `Λ` to itself is the identity.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
theorem chain_cuspidalFibreMap_one [Finite K] {ϖ : K⸨X⸩}
    (Λ : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ) {l : ℕ}
    (Dk : FunctorialUnipotentCuspidalModule K k) (Dl : FunctorialUnipotentCuspidalModule K l)
    (h h' hΛ) :
    Λ.cuspidalFibreMap Dk Dl 1 hΛ h h' h h' = LinearEquiv.refl ℂ _ := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  simp only [PeriodicSelfDualLatticeChain.cuspidalFibreMap, LinearEquiv.coe_coe,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  congr 1
  · exact LinearEquiv.congr_fun (map_eq_refl _ _ fun a ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl) x
  · exact LinearEquiv.congr_fun (map_eq_refl _ _ fun a ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl) y

/-- The `§0.8` transports compose: `Λ → Λ'` along `g`, then `Λ' → Λ''` along `g'`, is
`Λ → Λ''` along `g' g`.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
theorem chain_cuspidalFibreMap_trans [Finite K] {ϖ : K⸨X⸩}
    {Λ Λ' Λ'' : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ} {l : ℕ}
    (Dk : FunctorialUnipotentCuspidalModule K k) (Dl : FunctorialUnipotentCuspidalModule K l)
    (g g' : PeriodicSelfDualLatticeChain.symplecticGroup B ω) (h h' h₂ h₂' h₃ h₃' hg hg' hgg) :
    (Λ.cuspidalFibreMap Dk Dl g (Λ' := Λ') hg h h' h₂ h₂').trans
      (Λ'.cuspidalFibreMap Dk Dl g' (Λ' := Λ'') hg' h₂ h₂' h₃ h₃') =
      Λ.cuspidalFibreMap Dk Dl (g' * g) (Λ' := Λ'') hgg h h' h₃ h₃' := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  simp only [PeriodicSelfDualLatticeChain.cuspidalFibreMap, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  congr 1
  · exact LinearEquiv.congr_fun (map_trans_eq _ _ _ _ fun a ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl) x
  · exact LinearEquiv.congr_fun (map_trans_eq _ _ _ _ fun a ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl) y

end Residue

section Isotropic

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {r : ℕ} (hB : B.IsAlt)

/-- The form on `V_r^⊥/V_r` is alternating.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem perpQuotientForm_isAlt (F : IsotropicFlag B r) : (F.perpQuotientForm hB).IsAlt := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact hB.self_eq_zero (x : V)

/-- The `§0.5` transport along `g = 1` from `F` to itself is the identity.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem cuspidalFibreMap_one [Finite K] {k : ℕ} (D : FunctorialUnipotentCuspidalModule K k)
    (F : IsotropicFlag B r) (h hg) :
    IsotropicFlag.cuspidalFibreMap hB D 1 hg h h = LinearEquiv.refl ℂ (F.cuspidalFibre hB D h) :=
  map_eq_refl _ _ fun a ↦ by obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl

/-- The `§0.5` transports compose: `F → F'` along `g`, then `F' → F''` along `g'`, is `F → F''`
along `g' g`.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem cuspidalFibreMap_trans [Finite K] {k : ℕ} (D : FunctorialUnipotentCuspidalModule K k)
    {F F' F'' : IsotropicFlag B r} (g g' : B.isometryGroup) (h h' h'' hg hg' hgg) :
    (IsotropicFlag.cuspidalFibreMap hB D g (F := F) (F' := F') hg h h').trans
      (IsotropicFlag.cuspidalFibreMap hB D g' (F' := F'') hg' h' h'') =
      IsotropicFlag.cuspidalFibreMap hB D (g' * g) hgg h h'' :=
  map_trans_eq _ _ _ _ fun a ↦ by obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a; rfl

end Isotropic

/-- Agreement: the group `Sp(U)` of a symplectic space (`SymplecticSpaceOfRank.symplecticGroup`)
is the isometry group of its form, so the two `Sp(V)`'s of the bundle definitions are the same group.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem symplecticGroup_eq_isometryGroup {K : Type} [Field K] {n : ℕ}
    (U : SymplecticSpaceOfRank K n) : U.symplecticGroup = U.form.isometryGroup :=
  rfl

/-- The standard symplectic form on `ℚ²`. -/
def stdSymp : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- `ℚ²` with its symplectic form has no isotropic flag of length `2`.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem isEmpty_isotropicFlag_two : IsEmpty (IsotropicFlag stdSymp 2) := by
  refine ⟨fun F ↦ ?_⟩
  have htop : F.subspace (Fin.last 2) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [F.finrank_subspace]; simp)
  have h := F.isotropic (Pi.single 0 1) (by rw [htop]; trivial) (Pi.single 1 1)
    (by rw [htop]; trivial)
  simp [stdSymp] at h

/-- `stdSymp` is nondegenerate. -/
theorem stdSymp_nondegenerate : stdSymp.Nondegenerate := by
  have key : ∀ x : Fin 2 → ℚ, x 0 = 0 → x 1 = 0 → x = 0 := fun x a b ↦ by
    ext i; fin_cases i <;> simp [a, b]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    simp [stdSymp] at h0 h1
    exact key x (by linarith) (by linarith)
  · have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    simp [stdSymp] at h0 h1
    exact key x (by linarith) (by linarith)

section SelfDualChain

variable {O : Type} [CommRing O] [Algebra O ℚ]

/-- The lattice `a O ⊕ b O ⊆ ℚ²`. -/
def lat (a b : ℚ) : Submodule O (Fin 2 → ℚ) :=
  Submodule.span O {Pi.single 0 a, Pi.single 1 b}

/-- Membership in `a O ⊕ b O`, coordinatewise. -/
theorem mem_lat {a b : ℚ} {x : Fin 2 → ℚ} :
    x ∈ lat (O := O) a b ↔ x 0 ∈ Submodule.span O {a} ∧ x 1 ∈ Submodule.span O {b} := by
  rw [lat, Submodule.mem_span_pair]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨⟨c, by simp⟩, ⟨d, by simp⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨c, d, by ext i; fin_cases i <;> simp [hc, hd]⟩

/-- `(a, 0) ∈ a O ⊕ b O`. -/
theorem single_zero_mem_lat (a b : ℚ) : Pi.single 0 a ∈ lat (O := O) a b :=
  Submodule.subset_span (by simp)

/-- `(0, b) ∈ a O ⊕ b O`. -/
theorem single_one_mem_lat (a b : ℚ) : Pi.single 1 b ∈ lat (O := O) a b :=
  Submodule.subset_span (by simp)

/-- `a O ⊕ b O` is a lattice for `a, b ≠ 0`. -/
theorem isLattice_lat {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : (lat (O := O) a b).IsLattice ℚ where
  fg := Submodule.fg_span ((Set.finite_singleton _).insert _)
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    have h0 : Pi.single 0 a ∈ Submodule.span ℚ (lat (O := O) a b : Set (Fin 2 → ℚ)) :=
      Submodule.subset_span (single_zero_mem_lat a b)
    have h1 : Pi.single 1 b ∈ Submodule.span ℚ (lat (O := O) a b : Set (Fin 2 → ℚ)) :=
      Submodule.subset_span (single_one_mem_lat a b)
    have e : x = (x 0 * a⁻¹) • Pi.single 0 a + (x 1 * b⁻¹) • Pi.single 1 b := by
      ext i; fin_cases i <;> simp [ha, hb]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- `a O ⊕ b O ⊆ a' O ⊕ b' O` when `a ∈ O a'` and `b ∈ O b'`. -/
theorem lat_mono {a b a' b' : ℚ} (ha : a ∈ Submodule.span O {a'})
    (hb : b ∈ Submodule.span O {b'}) : lat (O := O) a b ≤ lat a' b' := fun x hx ↦ by
  rw [mem_lat] at hx ⊢
  exact ⟨Submodule.span_singleton_le_iff_mem _ _ |>.2 ha hx.1,
    Submodule.span_singleton_le_iff_mem _ _ |>.2 hb hx.2⟩

/-- `c (a O ⊕ b O) = ca O ⊕ cb O`. -/
theorem smul_lat (c a b : ℚ) : c • lat (O := O) a b = lat (c * a) (c * b) := by
  have e0 : c • (Pi.single 0 a : Fin 2 → ℚ) = Pi.single 0 (c * a) := by
    ext i; fin_cases i <;> simp
  have e1 : c • (Pi.single 1 b : Fin 2 → ℚ) = Pi.single 1 (c * b) := by
    ext i; fin_cases i <;> simp
  rw [lat, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, e0, e1, lat]

/-- `vol(a O ⊕ b O) = r` for `ω = det` when `ab = ϖ^{-r}`. -/
theorem hasVolume_lat (a b ϖ : ℚ) (r : ℤ) (h : a * b = ϖ ^ (-r)) :
    (lat (O := O) a b).HasVolume Matrix.detRowAlternating ϖ r := by
  unfold Submodule.HasVolume
  rw [← h]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨hx₀, hy₀⟩ := mem_lat.1 (x 0).2
    obtain ⟨hx₁, hy₁⟩ := mem_lat.1 (x 1).2
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.1 hx₀
    obtain ⟨d₀, hd₀⟩ := Submodule.mem_span_singleton.1 hy₀
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 hx₁
    obtain ⟨d₁, hd₁⟩ := Submodule.mem_span_singleton.1 hy₁
    change Matrix.det (Matrix.of fun i ↦ ((x i : Fin 2 → ℚ))) ∈ _
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [← hc₀, ← hd₀, ← hc₁, ← hd₁]
    refine Submodule.mem_span_singleton.2 ⟨c₀ * d₁ - d₀ * c₁, ?_⟩
    simp only [Algebra.smul_def, map_sub, map_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span
      ⟨![⟨_, single_zero_mem_lat (O := O) a b⟩, ⟨_, single_one_mem_lat (O := O) a b⟩], ?_⟩
    change Matrix.det (Matrix.of ![Pi.single 0 a, Pi.single 1 b]) = a * b
    simp [Matrix.det_fin_two]

/-- `x a ∈ O ↔ x ∈ O a⁻¹` for `a ≠ 0`. -/
theorem mul_mem_one_iff {a x : ℚ} (ha : a ≠ 0) :
    x * a ∈ (1 : Submodule O ℚ) ↔ x ∈ Submodule.span O {a⁻¹} := by
  rw [Submodule.mem_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o, by rw [Algebra.smul_def, ho, mul_assoc, mul_inv_cancel₀ ha, mul_one]⟩
  · rintro ⟨o, rfl⟩
    exact ⟨o, by rw [Algebra.smul_def, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩

/-- `(a O ⊕ b O)^# = b⁻¹ O ⊕ a⁻¹ O` for the standard form. -/
theorem dualSubmodule_lat {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    stdSymp.dualSubmodule (lat (O := O) a b) = lat b⁻¹ a⁻¹ := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule, mem_lat]
  constructor
  · intro h
    have h0 := h _ (single_zero_mem_lat a b)
    have h1 := h _ (single_one_mem_lat a b)
    simp only [stdSymp, LinearMap.mk₂_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_sub, sub_zero,
      neg_mem_iff] at h0 h1
    exact ⟨(mul_mem_one_iff hb).1 h1, (mul_mem_one_iff ha).1 h0⟩
  · rintro ⟨hx₀, hx₁⟩ y hy
    obtain ⟨hy₀, hy₁⟩ := mem_lat.1 hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx₀
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₁
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 hy₀
    obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.1 hy₁
    refine Submodule.mem_one.2 ⟨c * f - d * e, ?_⟩
    simp only [stdSymp, LinearMap.mk₂_apply]
    rw [← hc, ← hd, ← he, ← hf]
    simp only [Algebra.smul_def, map_sub, map_mul]
    field_simp

variable (π : O)

/-- `ϖ^{-s} ∈ O ϖ^{-t}` for `s ≤ t`, `ϖ = π` in `ℚ`. -/
theorem zpow_mem_span {s t : ℤ} (hϖ : algebraMap O ℚ π ≠ 0) (h : s ≤ t) :
    algebraMap O ℚ π ^ (-s) ∈ Submodule.span O {algebraMap O ℚ π ^ (-t)} := by
  refine Submodule.mem_span_singleton.2 ⟨π ^ (t - s).toNat, ?_⟩
  rw [Algebra.smul_def, map_pow, ← zpow_natCast, ← zpow_add₀ hϖ]
  congr 1
  omega

/-- The chain `L_j = ϖ^{-⌈j/2⌉} O ⊕ ϖ^{-⌊j/2⌋} O` in `ℚ²`. -/
def chainLat (j : ℤ) : Submodule O (Fin 2 → ℚ) :=
  lat (algebraMap O ℚ π ^ (-(j - j / 2))) (algebraMap O ℚ π ^ (-(j / 2)))

/-- `ω = det` is a volume form for `stdSymp`: `det(x₀, x₁)² = det(⟨x_i, x_j⟩)`. -/
theorem det_sq_eq_stdSymp (x : Fin (2 * 1) → Fin 2 → ℚ) :
    Matrix.detRowAlternating (R := ℚ) (n := Fin 2) x ^ 2 =
      (Matrix.of fun i j ↦ stdSymp (x i) (x j)).det := by
  change Matrix.det (Matrix.of fun i : Fin 2 ↦ x i) ^ 2 =
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ stdSymp (x i) (x j))
  simp only [Matrix.det_fin_two, Matrix.of_apply, stdSymp, LinearMap.mk₂_apply]
  ring

variable {π}

/-- `L_j^# = L_{-j}` for the chain `chainLat`. -/
theorem dualSubmodule_chainLat (hϖ : algebraMap O ℚ π ≠ 0) (j : ℤ) :
    stdSymp.dualSubmodule (chainLat π j) = chainLat π (-j) := by
  rw [chainLat, dualSubmodule_lat (zpow_ne_zero _ hϖ) (zpow_ne_zero _ hϖ), chainLat,
    ← zpow_neg, ← zpow_neg]
  congr 2 <;> omega

/-- `ϖ L_j = L_{j-2}` for the chain `chainLat`. -/
theorem smul_chainLat (hϖ : algebraMap O ℚ π ≠ 0) (j : ℤ) :
    algebraMap O ℚ π • chainLat π j = chainLat π (j - 2) := by
  rw [chainLat, smul_lat, chainLat, ← zpow_one_add₀ hϖ, ← zpow_one_add₀ hϖ]
  congr 2 <;> omega

/-- The `Sp_2` periodic self-dual chain `L_j = ϖ^{-⌈j/2⌉} O ⊕ ϖ^{-⌊j/2⌋} O` of `ℚ²`,
`ϖ = π ≠ 0` (`m = 1`, `k = 0`, `r = 1`, `N = ℤ`). -/
def sp2Chain (hϖ : algebraMap O ℚ π ≠ 0) :
    PeriodicSelfDualLatticeChain (O := O) stdSymp 1 0 1
      (Matrix.detRowAlternating (R := ℚ) (n := Fin 2)) det_sq_eq_stdSymp (algebraMap O ℚ π) where
  lattice j := chainLat π j.1
  isLattice j := isLattice_lat (zpow_ne_zero _ hϖ) (zpow_ne_zero _ hϖ)
  mono _ _ h := lat_mono (zpow_mem_span π hϖ (by omega)) (zpow_mem_span π hϖ (by omega))
  dual j := dualSubmodule_chainLat hϖ j.1
  periodic j := smul_chainLat hϖ j.1
  hasVolume j := hasVolume_lat _ _ _ _ (by rw [← zpow_add₀ hϖ]; congr 1; omega)

end SelfDualChain

/-- For `ϖ = 2` in `ℚ` and `(m, k, r) = (1, 0, 1)`, every periodic self-dual chain (any `B`,
`ω`) has `L_0 ≠ L_1`: the volume grows from `0` to `1`.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem selfDual_lattice_zero_ne_one {V : Type} [AddCommGroup V] [Module ℚ V]
    {B : LinearMap.BilinForm ℚ V} {ω : V [⋀^Fin (2 * 1)]→ₗ[ℚ] ℚ}
    {hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det}
    (Λ : PeriodicSelfDualLatticeChain (O := ℤ) B 1 0 1 ω hω (2 : ℚ)) :
    Λ.lattice ⟨0, 0, 0, by norm_num, by ring⟩ ≠ Λ.lattice ⟨1, 1, 0, by norm_num, by ring⟩ := by
  intro h
  have h0 := Λ.hasVolume ⟨0, 0, 0, by norm_num, by ring⟩
  have h1 := Λ.hasVolume ⟨1, 1, 0, by norm_num, by ring⟩
  rw [← h] at h1
  unfold Submodule.HasVolume at h0 h1
  have hmem : (2 : ℚ) ^ (-(1 : ℤ)) ∈ Submodule.span ℤ {(2 : ℚ) ^ (-(0 : ℤ))} := by
    rw [← h0, h1]; exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  simp only [zsmul_eq_mul, neg_zero, zpow_zero, mul_one, zpow_neg, zpow_one] at ha
  have h2 : (a : ℚ) * 2 = 1 := by rw [ha]; norm_num
  have : a * 2 = 1 := by exact_mod_cast h2
  omega

/-- Over `ℤ ⊆ ℚ` with the standard form, `ω = det` and `ϖ = 2`, some periodic self-dual
chain for `(m, k, r) = (1, 0, 1)` has `L_0 = ℤ²` (`vol(ℤ²) = 0`).
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
theorem exists_selfDualChain_lattice_zero :
    ∃ Λ : PeriodicSelfDualLatticeChain (O := ℤ) stdSymp 1 0 1
        (Matrix.detRowAlternating (R := ℚ) (n := Fin 2)) det_sq_eq_stdSymp (2 : ℚ),
      Λ.lattice ⟨0, 0, 0, by norm_num, by ring⟩ =
        Submodule.span ℤ {Pi.single 0 1, Pi.single 1 1} := by
  have e : (2 : ℚ) = algebraMap ℤ ℚ 2 := by simp
  rw [e]
  refine ⟨sp2Chain (by simp), ?_⟩
  simp [sp2Chain, chainLat, lat]

/-- For every Lagrangian line `V_1` of `ℚ²`, `V_1^⊥ / V_1 = 0` (`V_1^⊥ = V_1`).
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
theorem subsingleton_perpQuotient_lagrangian (F : IsotropicFlag stdSymp 1) :
    Subsingleton (stdSymp.orthogonal (F.subspace (Fin.last 1)) ⧸
      (F.subspace (Fin.last 1)).comap (stdSymp.orthogonal (F.subspace (Fin.last 1))).subtype) := by
  set W := F.subspace (Fin.last 1)
  have hW : Module.finrank ℚ W = 1 := F.finrank_subspace _
  have hle : W ≤ stdSymp.orthogonal W := fun x hx ↦
    (LinearMap.BilinForm.mem_orthogonal_iff).2 fun n hn ↦ F.isotropic n hn x hx
  have hdim : Module.finrank ℚ (stdSymp.orthogonal W) = 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal stdSymp_nondegenerate, hW]; simp
  have heq : W = stdSymp.orthogonal W :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hW, hdim])
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact heq.symm.le

section FiniteReductive

open CategoryTheory HopfAlgebra HopfAlgebra.IsOppositeBorelPair ComplementaryLemmas HopfPoint
open scoped LaurentPolynomial

theorem trivial_isIrreducible {Γ : Type} [Group Γ] :
    (Representation.trivial ℂ Γ ℂ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (Representation.trivial ℂ Γ ℂ)) :=
    ⟨⊥, ⊤, fun h ↦ bot_ne_top
      (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule ℂ ℂ) = ⊤)⟩
  refine ⟨fun W ↦ ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top W.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

section Torus

variable {k ι X Y : Type} [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : FiniteReductiveData k k[T;T⁻¹] ι X Y)

/-- The multiplicative group is its one maximal torus.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem maximalTori_gm : D.maximalTori = {⊥} :=
  Set.ext fun T => ⟨fun h => GmFrobenius.minimal_isTorus_iff.1 h.1, fun h => by
    obtain rfl := Set.mem_singleton_iff.1 h
    exact ⟨GmFrobenius.minimal_isTorus_iff.2 rfl, bot_le⟩⟩

/-- The multiplicative group has no proper parabolic subgroup.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem properParabolics_gm : D.properParabolics = ∅ :=
  Set.eq_empty_of_forall_notMem fun P hP => by
    obtain ⟨B, hB, hle⟩ := hP.1.2.1
    exact hP.2 (le_bot_iff.1 (hle.trans (GmFrobenius.isBorel_iff.1 hB).le))

/-- In the multiplicative group every element is regular.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem isRegular_gm (t : fixedPointSubgroup D.frobenius) : D.IsRegular ⊥ t :=
  ⟨fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero],
    fun _ h _ => GmFrobenius.minimal_isTorus_iff.1 h⟩

instance : IsMulCommutative (fixedPointSubgroup D.frobenius) :=
  ⟨⟨fun a b => Subtype.ext (mul_comm a.1 b.1)⟩⟩

/-- **The unipotent cuspidal representations of `F_q^×` are the trivial ones of dimension one.**
(This is the example of §0.2, a torus times a symplectic group of rank `n`, for `n = 0`.)
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem isUnipotentCuspidal_gm_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ (fixedPointSubgroup D.frobenius) E) :
    D.IsUnipotentCuspidal ρ ↔ ρ.IsIrreducible ∧ ∀ t, ρ t = 1 := by
  constructor
  · rintro ⟨hirr, hc, -⟩
    refine ⟨hirr, fun t => ?_⟩
    have hE := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
    obtain ⟨c, hc⟩ := hc ⊥ ((maximalTori_gm D).symm ▸ rfl)
    have h1 := hc 1 (isRegular_gm D 1)
    have ht := hc t (isRegular_gm D t)
    rw [map_one, LinearMap.trace_one, hE, Nat.cast_one] at h1
    obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hE (ρ t)
    rw [← h1, ha, map_smul, LinearMap.trace_id, hE, Nat.cast_one, smul_eq_mul, mul_one] at ht
    rw [ha, ht, one_smul]
    rfl
  · rintro ⟨hirr, h1⟩
    refine ⟨hirr, fun T _ => ⟨Module.finrank ℂ E, fun t _ => ?_⟩, fun T _ h => ?_⟩
    · rw [h1, LinearMap.trace_one, Int.cast_natCast]
    · obtain ⟨P, hP, -⟩ := h
      exact ((properParabolics_gm D).le hP).elim

/-- `U(J)` has one element for a torus, the class of the trivial representation.
Catalogue: rt-def-u-set-unipotent-cuspidal-representations-attached-j. -/
theorem unipotentCuspidalClasses_gm :
    D.unipotentCuspidalClasses = {Quotient.mk _ (FDRep.of (Representation.trivial ℂ _ ℂ))} := by
  ext C
  constructor
  · rintro ⟨E, rfl, hE⟩
    obtain ⟨hirr, h1⟩ := (isUnipotentCuspidal_gm_iff D _).1 hE
    have h := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative E.ρ
    let e : E ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq E ℂ (h.trans (Module.finrank_self ℂ).symm)
    refine Quotient.sound ⟨Action.mkIso e.toFGModuleCatIso fun g => ?_⟩
    exact ConcreteCategory.hom_ext _ _ fun x => congrArg e (LinearMap.congr_fun (h1 g) x)
  · rintro rfl
    exact ⟨_, rfl, (isUnipotentCuspidal_gm_iff D _).2 ⟨trivial_isIrreducible, fun _ => rfl⟩⟩

end Torus

section Fixed

variable {G : Type} [Group G] (F : G →* G) (L : Subgroup G)

/-- The centre of a commutative subgroup `L` is `L`, so that `M = N_L/L`.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem centerInNormalizer_of_comm (hL : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a) :
    L.centerInNormalizer = L.subgroupOf (Subgroup.normalizer (L : Set G)) :=
  inf_eq_left.2 fun a ha => MonoidHom.mem_ker.2 (MulEquiv.ext fun b => Subtype.ext (by
    change (a : G) * b * (a : G)⁻¹ = b
    rw [hL a (Subgroup.mem_subgroupOf.1 ha) b b.2, mul_inv_cancel_right]))

theorem mem_centerInNormalizer (m : Subgroup.normalizer (L : Set G)) :
    m ∈ L.centerInNormalizer ↔ (m : G) ∈ L ∧ ∀ l ∈ L, (m : G) * l = l * m := by
  refine and_congr Iff.rfl (MonoidHom.mem_ker.trans ⟨fun h l hl => ?_, fun h => ?_⟩)
  · exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (DFunLike.congr_fun h (⟨l, hl⟩ : L)))
  · exact MulEquiv.ext fun l => Subtype.ext (mul_inv_eq_iff_eq_mul.2 (h l l.2))

/-- If `F(L) = L`, then the class of `n ∈ N_L` is in `M^F` exactly if `F(n) ∈ n Z_L`.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem mk_mem_fixedNormalizerModCenter_iff (hL : L.map F = L)
    (n : Subgroup.normalizer (L : Set G)) :
    (n : L.NormalizerModCenter) ∈ fixedNormalizerModCenter F L ↔
      (n : G)⁻¹ * F n ∈ L ∧ ∀ l ∈ L, (n : G)⁻¹ * F n * l = l * ((n : G)⁻¹ * F n) := by
  constructor
  · rintro ⟨m, m', hm', hm, hn⟩
    have h₁ := (mem_centerInNormalizer L _).1 (QuotientGroup.eq.1 hm)
    have h₂ := (mem_centerInNormalizer L _).1 (QuotientGroup.eq.1 hn.symm)
    rw [Subgroup.coe_mul, Subgroup.coe_inv] at h₁ h₂
    rw [hm'] at h₂
    have e : (n : G)⁻¹ * F n = (n : G)⁻¹ * F m * F ((m : G)⁻¹ * n) := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    refine ⟨e ▸ L.mul_mem h₂.1 (hL.le (Subgroup.mem_map_of_mem F h₁.1)), fun l hl => ?_⟩
    obtain ⟨l', hl', rfl⟩ := Subgroup.mem_map.1 (hL.ge hl)
    rw [e, mul_assoc, ← map_mul, h₁.2 l' hl', map_mul, ← mul_assoc, h₂.2 _ hl, mul_assoc]
  · intro h
    refine ⟨n, n * ⟨_, L.le_normalizer h.1⟩, ?_, rfl, ?_⟩
    · rw [Subgroup.coe_mul, mul_inv_cancel_left]
    · rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact (mem_centerInNormalizer L _).2 h

/-- For a commutative subgroup `L` with `F(n) ∈ n L` for all `n ∈ N_L`, the group `M^F` is `N_L/L`,
whether or not `F` fixes an element of `n L`.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem card_fixedNormalizerModCenter (hL : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a)
    (hF : ∀ n ∈ Subgroup.normalizer (L : Set G), n⁻¹ * F n ∈ L) :
    Nat.card (fixedNormalizerModCenter F L) =
      (L.subgroupOf (Subgroup.normalizer (L : Set G))).index := by
  have h : fixedNormalizerModCenter F L = ⊤ := eq_top_iff.2 fun m _ => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective m
    refine ⟨n, n * ⟨(n : G)⁻¹ * F n, L.le_normalizer (hF n n.2)⟩, ?_, rfl, ?_⟩
    · rw [Subgroup.coe_mul, mul_inv_cancel_left]
    · rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left, centerInNormalizer_of_comm L hL]
      exact hF n n.2
  rw [h, Subgroup.card_top, ← centerInNormalizer_of_comm L hL]
  rfl

end Fixed

section Extension

variable {k H ι X Y : Type} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {D : FiniteReductiveData k H ι X Y} {Q : StableLevi D} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Representation ℂ Q.fixedParabolic E} {τ : Representation ℂ Q.fixedAdjoint E}

/-- An `M^F`-module structure that extends `σ` gives `l u ∈ P₀^F` the action of the class of `l`.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem toRep_eq_of_eq_mul (e : CuspidalModuleExtension Q σ τ) (p : Q.fixedParabolic)
    (l : pointsOn k Q.levi) (u : pointsOn k Q.radical) (hp : (p : Points k H k) = l * u)
    (m : Q.fixedNormalizer) (hm : (m : (pointsOn k Q.levi).NormalizerModCenter) =
      (pointsOn k Q.levi).toNormalizerModCenter l) : e.toRep m = σ p :=
  (e.comp_eq ⟨m, m.2, l, hm.symm⟩).trans (e.adjoint_eq p l u _ hp hm).symm

end Extension

/-- A group of order two has two representations on `ℂ`, the trivial one and the sign. -/
theorem exists_two_representations {A : Type} [Group A] (hA : Nat.card A = 2) :
    ∃ ρ₁ ρ₂ : Representation ℂ A ℂ, ρ₁ ≠ ρ₂ ∧ ∀ ρ : Representation ℂ A ℂ, ρ = ρ₁ ∨ ρ = ρ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ε : A ≃* ℤˣ := mulEquivOfPrimeCardEq hA ((Nat.card_eq_fintype_card).trans rfl)
  have h (a : A) : a = 1 ∨ a = ε.symm (-1) := by
    rcases Int.units_eq_one_or (ε a) with h | h
    · exact Or.inl (ε.injective (h.trans (map_one ε).symm))
    · exact Or.inr (ε.injective (h.trans (ε.apply_symm_apply _).symm))
  have hext {ρ ρ' : Representation ℂ A ℂ} (hw : ρ (ε.symm (-1)) = ρ' (ε.symm (-1))) : ρ = ρ' :=
    MonoidHom.ext fun a => by
      rcases h a with rfl | rfl
      · rw [map_one, map_one]
      · exact hw
  let sign : Representation ℂ A ℂ :=
    { toFun a := ((ε a : ℤ) : ℂ) • 1
      map_one' := by simp
      map_mul' a b := by simp [smul_smul, mul_comm] }
  have hsign : sign (ε.symm (-1)) = (-1 : ℂ) • 1 := by simp [sign]
  refine ⟨1, sign, fun h' => ?_, fun ρ => ?_⟩
  · have h1 := LinearMap.congr_fun ((DFunLike.congr_fun h' (ε.symm (-1))).trans hsign) 1
    norm_num at h1
  · obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
      (Module.finrank_self ℂ) (ρ (ε.symm (-1)))
    have h1 : c * c = 1 := by
      have h : ρ (ε.symm (-1)) * ρ (ε.symm (-1)) = 1 := by
        rw [← map_mul, ← map_mul, neg_mul_neg, one_mul, map_one, map_one]
      rw [hc] at h
      simpa using LinearMap.congr_fun h 1
    rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
    · exact Or.inl (hext (hc.trans (one_smul ℂ _)))
    · exact Or.inr (hext (hc.trans hsign.symm))

section GLTwo

variable {k ι X Y : Type} [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : FiniteReductiveData k (GLTwo k) ι X Y)

theorem q_ne_zero : D.q ≠ 0 := by
  obtain ⟨hp, ⟨f, -, h⟩, -⟩ := D.isFrobenius
  exact h ▸ pow_ne_zero _ hp.ne_zero

variable (hF : ∀ i j, D.frobenius (GLTwo.x i j) = GLTwo.x i j ^ D.q)

include hF

/-- In `GL₂` with the standard Frobenius, the diagonal matrices are an `F`-stable maximal torus.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem diag_mem_maximalTori :
    Ideal.span {(GLTwo.x 0 1 : GLTwo k), GLTwo.x 1 0} ∈ D.maximalTori :=
  ⟨GLTwoFrobenius.minimal_isTorus_diag k, GLTwoTorus.span_le_comap_of_forall_eq_pow
    (φ := (D.frobenius : GLTwo k →+* GLTwo k)) (q_ne_zero D)
      (by rintro _ (rfl | rfl); exacts [hF 0 1, hF 1 0])⟩

/-- In `GL₂` with the standard Frobenius, the upper triangular matrices are a proper `F`-stable
parabolic subgroup.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem upper_mem_properParabolics :
    Ideal.span {(GLTwo.x 1 0 : GLTwo k)} ∈ D.properParabolics := by
  refine ⟨⟨GLTwoFrobenius.isSmoothConnected_upper k, ⟨_, GLTwoFrobenius.isBorel_upper k, le_rfl⟩,
    GLTwoTorus.span_le_comap_of_forall_eq_pow (φ := (D.frobenius : GLTwo k →+* GLTwo k))
      (q_ne_zero D) (by rintro _ rfl; exact hF 1 0)⟩, fun h => ?_⟩
  obtain ⟨w, hw⟩ := GLTwoTorus.exists_point (GLTwoFrobenius.baseChange k)
    (GLTwoFrobenius.baseChange_x k) (MatrixTwo.mk 0 1 1 0 (by simp))
  have h1 := hw 1 0
  rw [Ideal.span_singleton_eq_bot.1 h, map_zero] at h1
  simp at h1

omit hF in
/-- A diagonal matrix in `GL₂(F_q)` with distinct entries is regular in the diagonal torus.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem isRegular_diag (t : fixedPointSubgroup D.frobenius)
    (h01 : t.1.val.ofConv (GLTwo.x 0 1) = 0) (h10 : t.1.val.ofConv (GLTwo.x 1 0) = 0)
    (hne : t.1.val.ofConv (GLTwo.x 0 0) ≠ t.1.val.ofConv (GLTwo.x 1 1)) :
    D.IsRegular (Ideal.span {GLTwo.x 0 1, GLTwo.x 1 0}) t :=
  ⟨GLTwoFrobenius.forall_mem_span_iff.2 (by rintro _ (rfl | rfl); exacts [h01, h10]),
    fun _ hT hT' => GLTwoFrobenius.eq_diag_of_minimal_isTorus hT _ hT' h01 h10 hne⟩

omit hF in
/-- The unit of `GL₂(F_q)` is not regular: it lies on several maximal tori.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem not_isRegular_one (T : Ideal (GLTwo k)) : ¬ D.IsRegular T 1 := fun hT => by
  obtain ⟨T', hT', hne, h⟩ := GLTwoFrobenius.exists_minimal_isTorus_ne_diag k
  refine hne ((hT.2 T' hT' (h _ ?_ ?_ ?_)).trans
    (hT.2 _ (GLTwoFrobenius.minimal_isTorus_diag k) (GLTwoFrobenius.forall_mem_span_iff.2 ?_)).symm)
  · simp [GLTwo.counit_x]
  · simp [GLTwo.counit_x]
  · simp [GLTwo.counit_x]
  · rintro _ (rfl | rfl) <;> simp [GLTwo.counit_x]

/-- For `q > 2` the trivial representation of `GL₂(F_q)` is not unipotent cuspidal: `c_T = 1` for
the diagonal torus `T`, which lies in the subgroup of upper triangular matrices.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
theorem not_isUnipotentCuspidal_trivial (hq : 2 < D.q) :
    ¬ D.IsUnipotentCuspidal (Representation.trivial ℂ _ ℂ) := by
  rintro ⟨-, -, h⟩
  obtain ⟨hp, ⟨f, hf, hq'⟩, -⟩ := D.isFrobenius
  have : NeZero ((D.q - 1 : ℕ) : k) := ⟨fun h0 => by
    rw [Nat.cast_sub (by omega), Nat.cast_one, hq', Nat.cast_pow, ringChar.Nat.cast_ringChar,
      zero_pow (by omega), zero_sub, neg_eq_zero] at h0
    exact one_ne_zero h0⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (D.q - 1)
  have haq : a ^ D.q = a := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ D.q), pow_succ, ha.pow_eq_one, one_mul]
  obtain ⟨g, hg⟩ := GLTwoTorus.exists_point (GLTwoFrobenius.baseChange k)
    (GLTwoFrobenius.baseChange_x k)
    (MatrixTwo.mk a 0 0 1 (by simpa using ha.ne_zero (by omega)))
  have hgF : g ∈ fixedPointSubgroup D.frobenius := GLTwoFrobenius.point_ext fun i j => by
    change g.val.ofConv (D.frobenius (GLTwo.x i j)) = g.val.ofConv (GLTwo.x i j)
    rw [hF, map_pow, hg]
    fin_cases i <;> fin_cases j <;> simp [haq, q_ne_zero D]
  have := h _ (diag_mem_maximalTori D hF) ⟨_, upper_mem_properParabolics D hF,
    Ideal.span_mono (by simp)⟩ ⟨g, hgF⟩ (isRegular_diag D ⟨g, hgF⟩ (by simp [hg]) (by simp [hg])
      (by simpa [hg] using ha.ne_one (by omega)))
  simp [Representation.trivial] at this

/-- The upper triangular Borel subgroup of `GL₂` with the diagonal torus as its Levi subgroup. -/
def diagLevi : StableLevi D where
  parabolic := Ideal.span {GLTwo.x 1 0}
  radical := Ideal.span {GLTwo.x 1 0, GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}
  levi := Ideal.span {GLTwo.x 0 1, GLTwo.x 1 0}
  isStableParabolic := (upper_mem_properParabolics D hF).1
  isUnipotentRadicalOf := GLTwoFrobenius.isUnipotentRadicalOf_upper k
  isSmoothConnected := GLTwoFrobenius.isSmoothConnected_diag k
  le_comap := (diag_mem_maximalTori D hF).2
  sup_eq := GLTwoFrobenius.pointsOn_diag_sup_upperUnipotent
  inf_eq := GLTwoFrobenius.pointsOn_diag_inf_upperUnipotent

omit [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] hF in
/-- Diagonal matrices commute. -/
theorem pointsOn_diag_comm (a : Points k (GLTwo k) k)
    (ha : a ∈ pointsOn k (Ideal.span {GLTwo.x 0 1, GLTwo.x 1 0})) (b : Points k (GLTwo k) k)
    (hb : b ∈ pointsOn k (Ideal.span {GLTwo.x 0 1, GLTwo.x 1 0})) : a * b = b * a := by
  rw [GLTwoFrobenius.mem_pointsOn_diag] at ha hb
  refine GLTwoFrobenius.point_ext fun i j => ?_
  rw [GLTwoTorus.mul_apply_entry (GLTwoFrobenius.baseChange k) (GLTwoFrobenius.baseChange_x k),
    GLTwoTorus.mul_apply_entry (GLTwoFrobenius.baseChange k) (GLTwoFrobenius.baseChange_x k)]
  fin_cases i <;> fin_cases j <;> simp [ha, hb, mul_comm]

/-- For the diagonal torus `L` of `GL₂` the group `M^F` has two elements, for every `q`. (For
`q = 2` the group `L^F` is trivial, and its normaliser in `GL₂(F₂)` has six elements.)
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem card_fixedNormalizer_diagLevi : Nat.card (diagLevi D hF).fixedNormalizer = 2 :=
  (card_fixedNormalizerModCenter _ _ pointsOn_diag_comm fun _ =>
    GLTwoTorus.inv_mul_pointsEnd_mem_diag (GLTwoFrobenius.baseChange k)
      (GLTwoFrobenius.baseChange_x k) (q_ne_zero D) hF).trans
    (GLTwoFrobenius.index_normalizer_diag k)

omit [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] hF in
/-- For a torus `L` the group `L_ad` is trivial. -/
theorem toNormalizerModCenter_diagLevi
    (l : pointsOn k (Ideal.span {(GLTwo.x 0 1 : GLTwo k), GLTwo.x 1 0})) :
    Subgroup.toNormalizerModCenter _ l = 1 :=
  (QuotientGroup.eq_one_iff _).2 ((centerInNormalizer_of_comm _ pointsOn_diag_comm).ge l.2)

/-- The trivial module of the upper triangular matrices in `GL₂(F_q)` has two extensions to `M^F`,
the trivial one and the sign.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem card_cuspidalModuleExtension_diagLevi :
    Nat.card (CuspidalModuleExtension (diagLevi D hF) (Representation.trivial ℂ _ ℂ)
      (Representation.trivial ℂ _ ℂ)) = 2 := by
  have had (m : (diagLevi D hF).fixedAdjoint) : m = 1 := by
    obtain ⟨l, hl⟩ := m.2.2
    exact Subtype.ext (hl.symm.trans (toNormalizerModCenter_diagLevi l))
  have hext (ρ : Representation ℂ (diagLevi D hF).fixedNormalizer ℂ) :
      ∃ ι : CuspidalModuleExtension (diagLevi D hF) (Representation.trivial ℂ _ ℂ)
        (Representation.trivial ℂ _ ℂ), ι.toRep = ρ :=
    ⟨⟨ρ, fun m => by rw [had m]; exact map_one ρ, fun _ _ _ _ _ _ => rfl⟩, rfl⟩
  have hinj {ι ι' : CuspidalModuleExtension (diagLevi D hF) (Representation.trivial ℂ _ ℂ)
      (Representation.trivial ℂ _ ℂ)} (h : ι.toRep = ι'.toRep) : ι = ι' := by
    cases ι
    cases h
    rfl
  obtain ⟨ρ₁, ρ₂, hne, h⟩ := exists_two_representations (card_fixedNormalizer_diagLevi D hF)
  obtain ⟨ι₁, rfl⟩ := hext ρ₁
  obtain ⟨ι₂, rfl⟩ := hext ρ₂
  exact Nat.card_eq_two_iff.2 ⟨ι₁, ι₂, fun h => hne (congrArg _ h),
    Set.eq_univ_of_forall fun ι => (h ι.toRep).imp hinj hinj⟩

/-- A module of the upper triangular matrices in `GL₂(F_q)` that extends to `M^F` is trivial, as
`L_ad = 1` for a torus `L`.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
theorem eq_one_of_cuspidalModuleExtension_diagLevi {E : Type*} [AddCommGroup E] [Module ℂ E]
    {σ : Representation ℂ (diagLevi D hF).fixedParabolic E}
    {τ : Representation ℂ (diagLevi D hF).fixedAdjoint E}
    (e : CuspidalModuleExtension (diagLevi D hF) σ τ) (p : (diagLevi D hF).fixedParabolic) :
    σ p = 1 := by
  have h10 := GLTwoFrobenius.mem_pointsOn_upper.1 p.2.1
  have hdet := GLTwoTorus.det_ne_zero (GLTwoFrobenius.baseChange k)
    (GLTwoFrobenius.baseChange_x k) p.1
  rw [h10, mul_zero, sub_zero] at hdet
  obtain ⟨t, ht⟩ := GLTwoTorus.exists_point (GLTwoFrobenius.baseChange k)
    (GLTwoFrobenius.baseChange_x k) (MatrixTwo.mk (p.1.val.ofConv (GLTwo.x 0 0)) 0 0
      (p.1.val.ofConv (GLTwo.x 1 1)) (by simpa using hdet))
  obtain ⟨u, hu⟩ := GLTwoTorus.exists_point (GLTwoFrobenius.baseChange k)
    (GLTwoFrobenius.baseChange_x k) (MatrixTwo.mk 1
      (p.1.val.ofConv (GLTwo.x 0 1) / p.1.val.ofConv (GLTwo.x 0 0)) 0 1 (by simp))
  have h := e.adjoint_eq p ⟨t, GLTwoFrobenius.mem_pointsOn_diag.2 ⟨by simp [ht], by simp [ht]⟩⟩
    ⟨u, GLTwoFrobenius.mem_pointsOn_upperUnipotent.2 ⟨by simp [hu], by simp [hu], by simp [hu]⟩⟩ 1
    (GLTwoFrobenius.point_ext fun i j => ?_) ?_
  · rw [h, map_one]
  · rw [GLTwoTorus.mul_apply_entry (GLTwoFrobenius.baseChange k) (GLTwoFrobenius.baseChange_x k)]
    fin_cases i <;> fin_cases j <;>
      simp [ht, hu, h10, mul_div_cancel₀ _ (left_ne_zero_of_mul hdet)]
  · exact (toNormalizerModCenter_diagLevi _).symm

end GLTwo

section Example

variable (p : ℕ) [Fact p.Prime]

/-- An algebraic closure of `F_p` is integral over `ℤ`. -/
theorem isIntegral_algebraicClosure : Algebra.IsIntegral ℤ (AlgebraicClosure (ZMod p)) :=
  have : Algebra.IsIntegral ℤ (ZMod p) := Algebra.isIntegral_of_surjective ZMod.intCast_surjective
  Algebra.IsIntegral.trans (ZMod p)

/-- `GL₂` over an algebraic closure of `F_p`, with the Frobenius map for `q = p ^ f`. -/
def glTwoData (f : ℕ) (hf : 1 ≤ f) : FiniteReductiveData (AlgebraicClosure (ZMod p))
    (GLTwo (AlgebraicClosure (ZMod p))) Bool ReductivePinningSanity.GL2.XG (ℤ × ℤ) where
  toReductiveGroupWithFrobenius := GLTwoFrobenius.withFrobenius _ p f hf
  isIntegral := isIntegral_algebraicClosure p

end Example

end FiniteReductive

/-- For `Γ = 1`, `𝒫 = {1}`, `U_P = 1`, the triple `(1, 1, {1})` lies in `Y₀`.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
theorem mem_transporterTriples_unit :
    ((⊤ : Subgroup Unit), (⊤ : Subgroup Unit), ({()} : Set Unit)) ∈
      transporterTriples {⊤} (fun _ ↦ ⊥) :=
  ⟨rfl, rfl, (), by ext; simp, by ext; simp⟩

/-- For `Γ = 1` the empty ⸢coset⸣ is not in `Y₀`.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
theorem empty_notMem_transporterTriples_unit :
    ((⊤ : Subgroup Unit), (⊤ : Subgroup Unit), (∅ : Set Unit)) ∉
      transporterTriples {⊤} (fun _ ↦ ⊥) := by
  rintro ⟨-, -, g, h, -⟩
  have := congrArg (g ∈ ·) h
  simp at this

/-- For `Γ = 1`: `(f ∗ f')(1, 1, {1}) = D f(1, 1, {1}) f'(1, 1, {1})`.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
theorem transporterConvolution_unit (D : ℕ)
    (f f' : transporterTriples ({⊤} : Set (Subgroup Unit)) (fun _ ↦ ⊥) → ℂ) :
    transporterConvolution _ _ D f f' ⟨_, mem_transporterTriples_unit⟩ =
      D * f ⟨_, mem_transporterTriples_unit⟩ * f' ⟨_, mem_transporterTriples_unit⟩ := by
  classical
  have d : (default : Subgroup Unit) = ⊤ := Subsingleton.elim _ _
  have u : (PUnit.unit * PUnit.unit : Unit) = () := rfl
  have hext : ∀ h : transporterTriples ({⊤} : Set (Subgroup Unit)) (fun _ ↦ ⊥) → ℂ,
      Function.extend Subtype.val h 0 ((⊤ : Subgroup Unit), (⊤ : Subgroup Unit), ({()} : Set Unit))
        = h ⟨_, mem_transporterTriples_unit⟩ :=
    fun h ↦ Subtype.val_injective.extend_apply h 0 ⟨_, mem_transporterTriples_unit⟩
  simp [transporterConvolution, finsum_unique, finsum_eq_if, d, u, hext]

/-- For `Γ = ℤ/2`, `𝒫 = {Γ}`, `U_P = 1`: `(1 ∗ 1)(Γ, Γ, {g}) = (D / (♯P ♯U_P̃)) · 2 = D`, the
sum running over the two pairs `g''g' = g`.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
theorem transporterConvolution_zmodTwo (D : ℕ)
    (t : transporterTriples ({⊤} : Set (Subgroup (Multiplicative (ZMod 2)))) (fun _ ↦ ⊥)) :
    transporterConvolution _ _ D (fun _ ↦ 1) (fun _ ↦ 1) t = D := by
  classical
  obtain ⟨⟨P, P', C⟩, hP, hP', g, hC, -⟩ := t
  have e1 : P = ⊤ := hP
  have e2 : P' = ⊤ := hP'
  subst e1 e2
  have hmem : ∀ a : Multiplicative (ZMod 2),
      ((⊤ : Subgroup _), (⊤ : Subgroup _), a • ((⊥ : Subgroup (Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2)))) ∈ transporterTriples {⊤} (fun _ ↦ ⊥) :=
    fun a ↦ ⟨rfl, rfl, a, rfl, by ext; simp⟩
  have hext : ∀ a : Multiplicative (ZMod 2), Function.extend Subtype.val
      (fun _ : transporterTriples ({⊤} : Set (Subgroup (Multiplicative (ZMod 2)))) (fun _ ↦ ⊥) ↦
        (1 : ℂ)) 0
      ((⊤ : Subgroup _), (⊤ : Subgroup _), a • ((⊥ : Subgroup (Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2)))) = 1 :=
    fun a ↦ Subtype.val_injective.extend_apply _ _ ⟨_, hmem a⟩
  simp only at hC
  subst hC
  unfold transporterConvolution
  simp only [finsum_mem_singleton, mul_one, Subgroup.card_top, Subgroup.card_bot,
    Subgroup.coe_bot, Set.smul_set_singleton, smul_eq_mul]
  simp only [Set.mem_singleton_iff]
  have hext' : ∀ a : Multiplicative (ZMod 2), Function.extend Subtype.val
      (fun _ : transporterTriples ({⊤} : Set (Subgroup (Multiplicative (ZMod 2)))) (fun _ ↦ ⊥) ↦
        (1 : ℂ)) 0 ((⊤ : Subgroup _), (⊤ : Subgroup _), ({a} : Set (Multiplicative (ZMod 2)))) =
        1 := fun a ↦ by simpa using hext a
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  simp only [hext', mul_one, finsum_eq_sum_of_fintype, finsum_eq_if,
    ← _root_.eq_mul_inv_iff_mul_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hc]
  try rw [show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl]
  push_cast
  field_simp
  try ring

end UnipotentCuspidalSanity

