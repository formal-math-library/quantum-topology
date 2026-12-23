/-
Tests of the data of a diagonal Yetter–Drinfeld module, of its braiding and of the Cartan condition.
-/
import Canon.Published3.Hopf.DiagonalBraiding
import Canon.RingTheory.HopfAlgebra.Nichols.CartanType

/-!
# Tests of diagonal braidings

* The data `(gᵢ, χᵢ)` give a Yetter–Drinfeld module over the group algebra, and each module with a
  basis of homogeneous eigenvectors has unique data.
* The braiding of this module is diagonal with the matrix `qᵢⱼ = χⱼ(gᵢ)`.
* Every matrix of units is the matrix of such a braiding over a free abelian group; over a finite
  group all entries are roots of unity.
* The braidings `q ^ (dᵢ aᵢⱼ)` of the quantum groups satisfy the Cartan condition.  The braiding of
  a quantum superalgebra of rank two does not, for any matrix.
* The Cartan condition is the condition in the library's braidings of Cartan type and realizations.
-/

namespace Published3.DiagonalBraidingSanity

open TensorProduct Finsupp

variable {k Γ I : Type*} [Field k] [CommGroup Γ]

/-- The Yetter–Drinfeld module of the data: `xᵢ` has the degree `gᵢ`, and `Γ` acts by `χᵢ`. -/
noncomputable def module (D : DiagonalDatum k Γ I) :
    YetterDrinfeldModule k (MonoidAlgebra k Γ) (I →₀ k) where
  coact := Finsupp.lsum k fun i =>
    TensorProduct.mk k _ _ (MonoidAlgebra.single (D.g i) 1) ∘ₗ Finsupp.lsingle i
  coassoc := by
    ext i
    simp
  counit_coact := by
    ext i
    simp
  act := MonoidAlgebra.lift k (Module.End k (I →₀ k)) Γ
    { toFun := fun γ => Finsupp.lsum k fun i => (D.χ i γ : k) • Finsupp.lsingle i
      map_one' := by
        ext i
        simp
      map_mul' := fun γ δ => by
        ext i
        simp [mul_comm] }
  coact_act := by
    have hc : ∀ (γ : Γ) i, γ * D.g i * γ⁻¹ = D.g i := fun γ i => by
      rw [mul_comm γ, mul_inv_cancel_right]
    ext
    simp [hc]

theorem coact_module (D : DiagonalDatum k Γ I) (i : I) :
    (module D).coact (single i 1) = MonoidAlgebra.single (D.g i) 1 ⊗ₜ single i 1 := by
  simp [module]

theorem act_module (D : DiagonalDatum k Γ I) (γ : Γ) (i : I) :
    (module D).act (MonoidAlgebra.single γ 1) (single i 1) = (D.χ i γ : k) • single i 1 := by
  simp [module]

/-- **The braiding is diagonal** with the matrix `qᵢⱼ`. -/
theorem braiding_module (D : DiagonalDatum k Γ I) (i j : I) :
    (module D).braiding (module D) (single i 1 ⊗ₜ single j 1) =
      (D.braiding i j : k) • (single j 1 ⊗ₜ single i 1) := by
  rw [smul_tmul', smul_single, smul_eq_mul, mul_one]
  simp [YetterDrinfeldModule.braiding, coact_module, act_module, DiagonalDatum.braiding]

/-- The module has the braiding of the diagonal braided vector space with the matrix `qᵢⱼ`. -/
theorem braiding_module_eq (D : DiagonalDatum k Γ I) :
    (module D).braiding (module D) =
      (BraidedVectorSpace.diagonal (Matrix.of D.braiding)).braiding.toLinearMap := by
  refine (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply', coe_basisSingleOne, braiding_module, ← tmul_smul,
    smul_single, smul_eq_mul, mul_one]
  simp [BraidedVectorSpace.diagonal, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- **The data are those of a diagonal module**: a module with a basis of homogeneous vectors on
which the group acts by scalars has one and only one datum. -/
theorem existsUnique_datum {V : Type*} [AddCommGroup V] [Module k V]
    (Y : YetterDrinfeldModule k (MonoidAlgebra k Γ) V) (b : Module.Basis I k V)
    (hg : ∀ i, ∃ g : Γ, Y.coact (b i) = MonoidAlgebra.single g 1 ⊗ₜ b i)
    (hχ : ∀ i γ, ∃ c : k, Y.act (MonoidAlgebra.single γ 1) (b i) = c • b i) :
    ∃! D : DiagonalDatum k Γ I, ∀ i, Y.coact (b i) = MonoidAlgebra.single (D.g i) 1 ⊗ₜ b i ∧
      ∀ γ, Y.act (MonoidAlgebra.single γ 1) (b i) = (D.χ i γ : k) • b i := by
  choose g hg using hg
  choose χ hχ using hχ
  have inj : ∀ i, Function.Injective fun c : k => c • b i := fun i =>
    smul_left_injective k (b.ne_zero i)
  have h1 : ∀ i, χ i 1 = 1 := fun i => inj i <| by
    change χ i 1 • b i = (1 : k) • b i
    rw [← hχ, ← MonoidAlgebra.one_def, map_one, one_smul, Module.End.one_apply]
  have hm : ∀ i γ δ, χ i (γ * δ) = χ i γ * χ i δ := fun i γ δ => inj i <| by
    change χ i (γ * δ) • b i = (χ i γ * χ i δ) • b i
    rw [← hχ, ← mul_one (1 : k), ← MonoidAlgebra.single_mul_single, map_mul, Module.End.mul_apply,
      hχ, map_smul, hχ, smul_smul, mul_comm]
  refine ⟨⟨g, fun i => MonoidHom.toHomUnits ⟨⟨χ i, h1 i⟩, hm i⟩⟩, fun i => ⟨hg i, hχ i⟩,
    fun D hD => ?_⟩
  obtain ⟨g', χ'⟩ := D
  congr 1
  · funext i
    have h := congrArg ((b.coord i).lTensor (MonoidAlgebra k Γ)) ((hD i).1.symm.trans (hg i))
    refine MonoidAlgebra.of_injective (R := k) ?_
    simpa using congrArg (TensorProduct.rid k (MonoidAlgebra k Γ)) h
  · funext i
    ext γ
    exact inj i (((hD i).2 γ).symm.trans (hχ i γ))

/-- If `xᵢ` has the degree `1`, its braiding with the other vectors is the flip. -/
theorem braiding_eq_one_of_degree (D : DiagonalDatum k Γ I) {i : I} (h : D.g i = 1) (j : I) :
    D.braiding i j = 1 := by
  simp [DiagonalDatum.braiding, h]

/-- **Every matrix of units** is the matrix of a diagonal braiding over a free abelian group. -/
theorem surjective_braiding [Finite I] :
    Function.Surjective
      (DiagonalDatum.braiding : DiagonalDatum k (Multiplicative (I → ℤ)) I → I → I → kˣ) := by
  classical
  cases nonempty_fintype I
  refine fun q => ⟨⟨fun i => .ofAdd (Pi.single i 1), fun j =>
    { toFun := fun v => ∏ i, q i j ^ v.toAdd i
      map_one' := by simp
      map_mul' := fun v w => by simp [zpow_add, Finset.prod_mul_distrib] }⟩, ?_⟩
  funext i j
  change ∏ l, q l j ^ (Pi.single i 1 : I → ℤ) l = q i j
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same, zpow_one]

/-- Over a finite group the entries of the matrix are roots of unity. -/
theorem braiding_pow_card (D : DiagonalDatum k Γ I) (i j : I) :
    D.braiding i j ^ Nat.card Γ = 1 := by
  rw [DiagonalDatum.braiding, ← map_pow, pow_card_eq_one', map_one]

/-- **The braidings of the quantum groups** satisfy the Cartan condition: `qᵢⱼ = q ^ (dᵢ aᵢⱼ)` for a
matrix with the symmetrizers `dᵢ`. -/
theorem cartanCondition_cartanBraiding {a : Matrix I I ℤ} {d : I → ℤ} (h2 : ∀ i, a i i = 2)
    (hd : ∀ i j, d i * a i j = d j * a j i) (q : kˣ) :
    CartanCondition (fun i j => q ^ (d i * a i j)) a := by
  intro i j
  rw [← zpow_add, ← zpow_mul, h2, ← hd i j]
  congr 1
  ring

/-- The braiding of the quantum superalgebra of `sl(2|1)` with a parameter that is not `±1`
satisfies the Cartan condition for no matrix. -/
theorem not_cartanCondition (a : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ CartanCondition (k := ℚ) ![![Units.mk0 2 two_ne_zero, 1],
      ![(Units.mk0 2 two_ne_zero)⁻¹, -1]] a := by
  intro h
  have h' := congrArg (fun u : ℚˣ => (u : ℚ) ^ 2) (h 1 0)
  have h1 : ((-1 : ℚ) ^ a 1 0) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  norm_num [h1] at h'

/-- A braiding is of Cartan type in the sense of the library exactly if it satisfies the Cartan
condition and the matrix obeys the bounds that make it unique. -/
theorem isCartanTypeWith_iff {q : I → I → kˣ} {a : Matrix I I ℤ} :
    (Matrix.of fun i j => (q i j : k)).IsCartanTypeWith a ↔
      CartanCondition q a ∧ ∀ i, q i i ≠ 1 ∧ a i i = 2 ∧
        ∀ j, i ≠ j → a i j ≤ 0 ∧ (orderOf (q i i) = 0 ∨ -a i j < orderOf (q i i)) := by
  refine ⟨fun h => ⟨fun i j => Units.ext ?_, fun i => ⟨fun hi => h.diag_ne_one i ?_, h.diag i,
    fun j hj => ⟨h.nonpos i j hj, ?_⟩⟩⟩, fun h => ⟨fun i hi => (h.2 i).1 (Units.ext hi),
    fun i => (h.2 i).2.1, fun i j hj => ((h.2 i).2.2 j hj).1, fun i j hj => ?_, fun i j => ?_⟩⟩
  · simpa using h.mul_eq_zpow i j
  · simp [hi]
  · simpa [orderOf_units] using h.neg_lt_orderOf i j hj
  · simpa [orderOf_units] using ((h.2 i).2.2 j hj).2
  · simpa using congrArg (Units.val) (h.1 i j)

/-- The data that satisfy the Cartan condition are the realizations of the matrix. -/
theorem cartanCondition_iff_realization {D : DiagonalDatum k Γ I} {a : Matrix I I ℤ} :
    CartanCondition D.braiding a ↔ ∃ R : a.CartanRealization Γ k, R.g = D.g ∧ R.χ = D.χ := by
  refine ⟨fun h => ⟨⟨D.g, D.χ, fun i j => (mul_comm _ _).trans (h i j)⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨R, hg, hχ⟩ i j
  rw [DiagonalDatum.braiding, DiagonalDatum.braiding, DiagonalDatum.braiding, ← hg, ← hχ, mul_comm]
  exact R.realization i j

end Published3.DiagonalBraidingSanity
