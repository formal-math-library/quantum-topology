import Canon.Lemmas.Checks.TensorCat.LagrangianLocalModules
import Canon.Lemmas.Checks.TensorCat.TrivialMugerCenter
import Canon.Lemmas.QuantumSl2.IsingFusion
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.QuantumSl2.VerlindeBraidingLast
import Canon.Lemmas.QuantumSl2.WeylObject
import Canon.Lemmas.TensorCat.WittGroup.IsingSquareRoot
import Canon.Published2.VerlindeLevel

/-!
# Tests for the Verlinde categories of `sl₂`

The simple objects of `C_k(q)`, their tensor products and their dimensions; the case `k = 0`, where
the category is that of vector spaces, and `k = 2`, where it is an Ising category; and the class of
the category of level `6` in the Witt group.
-/

noncomputable section

namespace Published2.VerlindeLevel.Sanity

open CategoryTheory Limits MonoidalCategory TensorCat
open QuantumSl2 (qInt_sq_ne_zero_of_lt)

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

variable {k : ℕ} {s : ℂˣ} (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (k + 2)))

/-- The object `V_n` of `C_k(q)`, for `n ≤ k`. -/
def obj (n : ℕ) (hn : n ≤ k) : (category k s hs).Obj :=
  QuantumSl2.VerlindeCat.weyl s n
    (qInt_sq_ne_zero_of_lt (by omega) (isPrimitiveRoot_pow_four k hs) (show n < k + 2 by omega))

/-- Value. The simple objects of `C_k(q)` are `V_0, …, V_k`, up to isomorphism. -/
theorem simple_iff (X : (category k s hs).Obj) :
    Simple X ↔ ∃ (n : ℕ) (hn : n ≤ k), Nonempty (X ≅ obj hs n hn) := by
  have h4 := isPrimitiveRoot_pow_four k hs
  constructor
  · intro hX
    obtain ⟨n, h, hn, e⟩ := QuantumSl2.VerlindeCat.exists_weyl_iso_of_simple (by omega) h4 X hX
    exact ⟨n, by omega, e⟩
  · rintro ⟨n, hn, ⟨e⟩⟩
    have : Simple (obj hs n hn) := QuantumSl2.VerlindeCat.simple_weyl (by omega) h4
      (show n + 1 < k + 2 by omega) (qInt_sq_ne_zero_of_lt (by omega) h4 (by omega))
    exact Simple.of_iso e

/-- Value. The objects `V_0, …, V_k` are pairwise not isomorphic. -/
theorem eq_of_nonempty_iso {m n : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    (h : Nonempty (obj hs m hm ≅ obj hs n hn)) : m = n :=
  QuantumSl2.VerlindeCat.eq_of_nonempty_weyl_iso (by omega) (isPrimitiveRoot_pow_four k hs)
    (by omega) (by omega) _ _ h

instance : HasBinaryBiproducts (category k s hs).Obj :=
  QuantumSl2.VerlindeCat.hasBinaryBiproducts s

/-- Value. The tensor product of `V_1` and `V_n` is `V_{n+1} ⊕ V_{n-1}` for `0 < n < k`. -/
theorem nonempty_tensor_iso {n : ℕ} (hn : n + 2 ≤ k) :
    Nonempty (obj hs 1 (by omega) ⊗ obj hs (n + 1) (by omega) ≅
      obj hs (n + 2) hn ⊞ obj hs n (by omega)) :=
  QuantumSl2.VerlindeCat.nonempty_weyl_one_tensor_weyl_iso (by omega)
    (isPrimitiveRoot_pow_four k hs) (by omega) _ _ _ _

/-- Value. For `q = exp(π i / (k + 2))` the braiding of `V_k` with itself is `i ^ k`. -/
theorem braiding_last (hq : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * (k + 2)))) :
    (β_ (obj hs k le_rfl) (obj hs k le_rfl)).hom = Complex.I ^ k • 𝟙 _ :=
  QuantumSl2.VerlindeCat.braiding_weyl_last_of_eq_exp hq _

/-- Value. At level `1` and `q = exp(π i / 3)` the simple object that is not the unit has the
braiding `i` with itself; for `q = exp(-π i / 3)` it would be `-i`. -/
theorem braiding_one (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (1 + 2)))
    (hq : (s : ℂ) = Complex.exp (Real.pi * Complex.I / 6)) (X : (category 1 s hs).Obj)
    (hX : Simple X) (h1 : IsEmpty (X ≅ 𝟙_ (category 1 s hs).Obj)) :
    (β_ X X).hom = Complex.I • 𝟙 (X ⊗ X) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := (simple_iff hs X).1 hX
  obtain rfl : n = 1 := by
    rcases n with _ | n
    · obtain ⟨e0⟩ := QuantumSl2.VerlindeCat.nonempty_weyl_zero_iso_unit s
        (qInt_sq_ne_zero_of_lt (by omega) (isPrimitiveRoot_pow_four 1 hs) (by omega : 0 < 1 + 2))
      exact (h1.false (e ≪≫ e0)).elim
    · omega
  have hb := braiding_last hs (by rw [hq]; congr 1; push_cast; ring)
  rw [pow_one] at hb
  have hn := BraidedCategory.braiding_naturality e.hom e.hom
  rw [hb, Linear.comp_smul, Category.comp_id] at hn
  rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← hn, Linear.smul_comp, Category.id_comp]

/-- Value. The Frobenius–Perron dimension of `C_k(q)` is `(k + 2) / (2 sin² (π / (k + 2)))`. -/
theorem FPdimCat_eq :
    FPdimCat ℂ (category k s hs).Obj =
      (k + 2 : ℕ) / (2 * Real.sin (Real.pi / (k + 2 : ℕ)) ^ 2) :=
  have h4 := isPrimitiveRoot_pow_four k hs
  have := QuantumSl2.VerlindeCat.isFusion (by omega) h4
  QuantumSl2.VerlindeCat.FPdimCat_eq (by omega) h4

/-- Value. At level `0` the category is that of finite-dimensional vector spaces. -/
theorem isBraidedEquivalent_zero (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (0 + 2))) :
    IsBraidedEquivalent ℂ (category 0 s hs).Obj (FGModuleCat ℂ) := by
  rw [Checks.isBraidedEquivalent_fgModuleCat_iff_FPdimCat_eq_one, FPdimCat_eq]
  norm_num

/-- Value. At level `2` the category is an Ising category. -/
theorem isIsingBraided_two (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (2 + 2))) :
    IsIsingBraided ℂ (category 2 s hs).Obj := by
  have h4 := isPrimitiveRoot_pow_four 2 hs
  refine ⟨?_, fun h => QuantumSl2.FundamentalQuotient.not_isPointed_of_four h4 ?_⟩
  · rw [FPdimCat_eq, Nat.cast_add, Nat.cast_ofNat, show (2 : ℝ) + 2 = 4 by norm_num,
      Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · exact (isPointed_iff_of_isTensorEquivalent
      (QuantumSl2.VerlindeCat.isBraidedEquivalent (by omega) h4).isTensorEquivalent).1 h

/-- Value. The class of the category of level `2` in the Witt group has order `16`. -/
theorem orderOf_two (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (2 + 2))) :
    orderOf (WittGroup.mk (category 2 s hs)) = 16 := by
  rw [← orderOf_injective _ (NondegenerateBraidedFusionCat.wittClassHom_bijective ℂ).1,
    NondegenerateBraidedFusionCat.wittClassHom_mk]
  exact NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided (isIsingBraided_two hs)

/-- Value. The class of the category of level `6` at `q = exp(π i / 8)` has an order that does not
divide `16`. -/
theorem pow_sixteen_ne_one (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (6 + 2)))
    (hq : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * (8 : ℕ)))) :
    WittGroup.mk (category 6 s hs) ^ 16 ≠ 1 := by
  obtain rfl : s = LevelSix.root := Units.ext hq
  intro h
  have h1 := congrArg (NondegenerateBraidedFusionCat.wittClassHom ℂ) h
  rw [map_pow, map_one, NondegenerateBraidedFusionCat.wittClassHom_mk] at h1
  exact LevelSix.wittClass_pow_sixteen_ne_one h1

/-- Non-example. If `k` is odd and `q = s ^ 2` has order `k + 2`, then `q ^ 2` has order `k + 2` as
well, but the Verlinde category at `q` is degenerate. -/
theorem not_hasTrivialMugerCenter (hk : Odd k) (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (k + 2)) :
    IsPrimitiveRoot ((s : ℂ) ^ 4) (k + 2) ∧
      ¬ HasTrivialMugerCenter (QuantumSl2.VerlindeCat s) := by
  have h4 : IsPrimitiveRoot ((s : ℂ) ^ 4) (k + 2) := by
    have := hs.pow_of_coprime 2 (Nat.coprime_two_left.2 (hk.add_even even_two))
    rwa [← pow_mul] at this
  have := QuantumSl2.VerlindeCat.isFusion (by omega) h4
  have hC : IsPremodular ℂ (QuantumSl2.VerlindeCat.twist s) :=
    ⟨inferInstance, QuantumSl2.VerlindeCat.isRibbon_twist (by omega) h4⟩
  refine ⟨h4, fun h => (QuantumSl2.VerlindeCat.isModular_twist_iff (by omega) h4).1
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ _ hC
      fun X hX => IsLocallyFinite.bijective_algebraMap_end ℂ X).2
      ⟨Checks.premodularDim_ne_zero ℂ hC, h⟩) ?_⟩
  rw [pow_mul, hs.pow_eq_one]

end Published2.VerlindeLevel.Sanity

end
