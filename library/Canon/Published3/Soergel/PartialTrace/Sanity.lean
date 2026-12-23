import Canon.Lemmas.Soergel.Extension
import Canon.Published3.Soergel.PartialTrace
import Canon.Soergel.Rouquier

/-!
# Tests for the partial trace of complexes of graded bimodules

* For one variable the partial trace is the Hochschild cohomology.
* In Hochschild degree zero the partial trace is right adjoint to the inclusion `M ↦ M[y]` that adds
  a variable, on homomorphisms of bimodules and on chain maps.
* The partial trace of `M[y]` is a copy of `M[y]` in both Hochschild degrees.
* In the bimodule `B_0` of two strands the generator `1 ⊗ 1` does not commute with the last
  variable, while `x_0 ⊗ 1 - 1 ⊗ x_1` does.
-/

namespace Published3.Soergel

open TensorProduct _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A surjective linear map on the cocycles which kills the coboundaries only is an isomorphism on
the Hochschild cohomology. -/
theorem nonempty_equiv_of_surjective (M : BimoduleComplex k n) {a j b : ℤ} {W : Type*}
    [AddCommGroup W] [Module k W] (f : M.hochschildCocycle a j b →ₗ[k] W)
    (hf : Function.Surjective f) (h : ∀ φ, f φ = 0 ↔ φ.1 ∈ M.hochschildCoboundary a j b) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] W) :=
  ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun φ => (h φ).symm)).trans
    (f.quotKerEquivOfSurjective hf)⟩

/-- **One variable.**  For bimodules over the polynomial ring in one variable the partial trace is
the Hochschild cohomology. -/
theorem nonempty_hochschildCohomology_equiv (M : BimoduleComplex k 1) (j : Fin 2) (a b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] (partialTrace M j).piece a b) := by
  have hI : ∀ I : Finset (Fin 1), I = ∅ ∨ I = {0} := by decide
  have hD (φ : Finset (Fin 1) → M.carrier) :
      M.koszulD φ ∅ = 0 ∧ M.koszulD φ {0} = M.theta 0 (φ ∅) := by
    simp [koszulD_apply, koszulSign]
  have hc (J : Finset (Fin 1)) (m : M.carrier) {c : ℤ} (hm : m ∈ M.piece (a + 2 * c) b)
      (hJ : (J.card : ℤ) = c) :
      (Pi.single J m : Finset (Fin 1) → M.carrier) ∈ M.hochschildCochain a c b := fun I => by
    by_cases hIJ : I = J
    · subst hIJ
      rw [Pi.single_eq_same]
      exact ⟨hm, fun h => absurd hJ h⟩
    · rw [Pi.single_eq_of_ne hIJ]
      exact ⟨zero_mem _, fun _ => rfl⟩
  match j with
  | 0 =>
    refine nonempty_equiv_of_surjective M (LinearMap.codRestrict _ (LinearMap.codRestrict M.lastKer
      (LinearMap.proj ∅ ∘ₗ Submodule.subtype _) fun φ => ?_) fun φ => ?_) ?_ fun φ => ?_
    · exact (hD φ.1).2.symm.trans (congrFun (LinearMap.mem_ker.1 φ.2.2) {0})
    · have h := (φ.2.1 ∅).1
      rwa [show a + 2 * ((0 : Fin 2) : ℕ) = a by simp] at h
    · rintro ⟨⟨m, hm⟩, hm'⟩
      refine ⟨⟨Pi.single ∅ m, hc ∅ m (by simpa using (show m ∈ M.piece a b from hm')) rfl,
        funext fun I => ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
      · rcases hI I with rfl | rfl
        · exact (hD _).1
        · rw [(hD _).2, Pi.single_eq_same]
          exact hm
      · change (Pi.single ∅ m : Finset (Fin 1) → M.carrier) ∅ = m
        exact Pi.single_eq_same ..
    · constructor
      · intro h
        have h0 : φ.1 ∅ = 0 := congrArg (fun x => x.1.1) h
        rw [show φ.1 = 0 from funext fun I => (hI I).elim (fun h => h ▸ h0)
          fun h => h ▸ (φ.2.1 {0}).2 (by simp)]
        exact zero_mem _
      · rintro ⟨ψ, -, h⟩
        exact Subtype.ext (Subtype.ext ((congrFun h ∅).symm.trans (hD ψ).1))
  | 1 =>
    refine nonempty_equiv_of_surjective M (LinearMap.codRestrict _ (M.quotLastMk ∘ₗ
      LinearMap.proj {0} ∘ₗ Submodule.subtype _) fun φ => ?_) ?_ fun φ => ?_
    · have h := (φ.2.1 {0}).1
      exact ⟨φ.1 {0}, by simpa using h, rfl⟩
    · rintro ⟨_, m, hm, rfl⟩
      refine ⟨⟨Pi.single {0} m, hc {0} m (by simpa using hm) rfl, funext fun I => ?_⟩,
        Subtype.ext ?_⟩
      · rcases hI I with rfl | rfl
        · exact (hD _).1
        · rw [(hD _).2, Pi.single_eq_of_ne (by decide), map_zero]
          rfl
      · change M.quotLastMk ((Pi.single {0} m : Finset (Fin 1) → M.carrier) {0}) = _
        rw [Pi.single_eq_same]
        rfl
    · have h0 : φ.1 ∅ = 0 := (φ.2.1 ∅).2 (by simp)
      constructor
      · intro h
        obtain ⟨y, hy, h1⟩ := M.exists_mem_piece_theta_last_eq (φ.2.1 {0}).1
          (M.quotLastMk_eq_zero_iff.1 (congrArg Subtype.val h))
        refine ⟨Pi.single ∅ y, hc ∅ y (by simpa using hy) rfl, funext fun I => ?_⟩
        rcases hI I with rfl | rfl
        · exact (hD _).1.trans h0.symm
        · rw [(hD _).2, Pi.single_eq_same]
          exact h1
      · rintro ⟨ψ, -, h⟩
        refine Subtype.ext (M.quotLastMk_eq_zero_iff.2 ⟨ψ ∅, (hD ψ).2.symm.trans (congrFun h _)⟩)

/-- **A circle.**  The partial trace of `M[y]` is `M[y] ⊗ Λ[ξ]`, where `ξ` has the internal degree
`-2` and the Hochschild degree `1`: in both Hochschild degrees it is a copy of `M[y]`. -/
theorem exists_equiv_extend (M : BimoduleComplex k n) (j : Fin 2) :
    ∃ e : M.extend.carrier ≃ₗ[k] (partialTrace M.extend j).carrier,
      (∀ i m, e (M.extend.xl i.castSucc m) = (partialTrace M.extend j).xl i (e m)) ∧
      (∀ i m, e (M.extend.xr i.castSucc m) = (partialTrace M.extend j).xr i (e m)) ∧
      (∀ m, e (M.extend.d m) = (partialTrace M.extend j).d (e m)) ∧
      ∀ a b m, m ∈ M.extend.piece a b ↔ e m ∈ (partialTrace M.extend j).piece (a - 2 * j) b := by
  have h : M.extend.theta (Fin.last n) = 0 := LinearMap.ext fun m => by simp [theta_apply]
  match j with
  | 0 =>
    have h0 : M.extend.lastKer = ⊤ := LinearMap.ker_eq_top.2 h
    refine ⟨(LinearEquiv.ofTop _ h0).symm, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun a b m => ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    rfl
  | 1 =>
    have h0 : Function.Injective M.extend.quotLastMk :=
      LinearMap.ker_eq_bot.1 (M.extend.ker_quotLastMk.trans (LinearMap.range_eq_bot.2 h))
    refine ⟨.ofBijective M.extend.quotLastMk ⟨h0, M.extend.quotLastMk_surjective⟩, fun _ _ => rfl,
      fun _ _ => rfl, fun m => ?_, fun a b m => ?_⟩
    · change M.extend.quotLastMk (M.extend.d m) =
        (((0 : ℤ).negOnePow : ℤ) : k) • M.extend.quotLast.d (M.extend.quotLastMk m)
      simp [quotLastMk_d]
    · refine Iff.trans ?_
        (h0.mem_set_image (s := M.extend.piece (a - 2 * (1 : Fin 2) - -2) (b - 0))).symm
      simp

/-- **Adjunction.**  In Hochschild degree zero the partial trace is right adjoint to the inclusion
that adds a variable: a homomorphism of bimodules from `C` to the partial trace of `M` extends in a
unique way to a homomorphism of bimodules from `C[y]` to `M`. -/
theorem existsUnique_isBimodHom_extend (C : BimoduleComplex k n) (M : BimoduleComplex k (n + 1))
    {a b : ℤ} {φ : C.carrier →ₗ[k] (partialTrace M 0).carrier}
    (hφ : IsBimodHom C (partialTrace M 0) a b φ) :
    ∃! ψ : C.extend.carrier →ₗ[k] M.carrier, IsBimodHom C.extend M a b ψ ∧
      ∀ c, ψ (Finsupp.single 0 c) = (φ c).1 := by
  refine ⟨kerLastExt φ, ⟨isBimodHom_kerLastExt hφ, fun c => kerLastExt_single (N := M) φ 0 c⟩,
    fun ψ ⟨hψ, h⟩ => ?_⟩
  rw [← hψ.kerLastExt_kerLastRestr]
  exact congrArg kerLastExt (LinearMap.ext fun c => Subtype.ext (h c))

/-- The extension is a chain map exactly when the given homomorphism is one. -/
theorem isChainMap_extend_iff (C : BimoduleComplex k n) (M : BimoduleComplex k (n + 1)) {a b : ℤ}
    {φ : C.carrier →ₗ[k] (partialTrace M 0).carrier} {ψ : C.extend.carrier →ₗ[k] M.carrier}
    (hψ : IsBimodHom C.extend M a b ψ) (h : ∀ c, ψ (Finsupp.single 0 c) = (φ c).1) :
    IsChainMap C.extend M a b ψ ↔ IsChainMap C (partialTrace M 0) a b φ := by
  obtain rfl : hψ.kerLastRestr = φ := LinearMap.ext fun c => Subtype.ext (h c)
  exact ⟨fun h => h.isChainMap_kerLastRestr, fun h =>
    hψ.kerLastExt_kerLastRestr ▸ isChainMap_kerLastExt h⟩

/-- The homomorphism `f ⊗ g ↦ f s_i(g)` from `B_i` to the polynomial ring. -/
noncomputable def twistedMul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₐ[invariants k n i]
      MvPolynomial (Fin n) k :=
  Algebra.TensorProduct.productMap (AlgHom.id _ _)
    { (swapVar k n i : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k) with
      commutes' := fun r => (mem_invariants k n i r.1).mp r.2 }

theorem twistedMul_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f g : MvPolynomial (Fin n) k) :
    twistedMul k n i (f ⊗ₜ[invariants k n i] g) = f * swapVar k n i g :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ f g

/-- The left and the right multiplication by a variable that `s_i` moves differ on the generator
`1 ⊗ 1` of `B_i`. -/
theorem xl_generator_ne [Nontrivial k] (i : Fin (n - 1)) (j : Fin n)
    (hj : Equiv.swap (lo n i) (hi n i) j ≠ j) :
    (soergel k n i).xl j
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) ≠
      (soergel k n i).xr j
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) := by
  intro h
  have h1 : twistedMul k n i ((MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * (1 ⊗ₜ 1)) =
      twistedMul k n i ((1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * (1 ⊗ₜ 1)) :=
    congrArg (twistedMul k n i) h
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, twistedMul_tmul, twistedMul_tmul, map_one, mul_one, one_mul, swapVar,
    MvPolynomial.rename_X] at h1
  exact hj (MvPolynomial.X_injective h1).symm

/-- The generator `1 ⊗ 1` of `B_0` on two strands does not commute with the last variable. -/
theorem partialTrace_ne_generator [Nontrivial k] (m : (partialTrace (soergel k 2 0) 0).carrier) :
    m.1 ≠ (1 : MvPolynomial (Fin 2) k) ⊗ₜ[invariants k 2 0] (1 : MvPolynomial (Fin 2) k) := fun h =>
  xl_generator_ne 0 (Fin.last 1) (by decide) (h ▸ sub_eq_zero.1 (LinearMap.mem_ker.1 m.2))

/-- The element `x_0 ⊗ 1 - 1 ⊗ x_1` of `B_0` commutes with the last variable. -/
theorem exists_eq_unitElement :
    ∃ m : (partialTrace (soergel k 2 0) 0).carrier, m.1 = unitElement k 2 0 :=
  ⟨⟨_, LinearMap.mem_ker.2 (sub_eq_zero.2 (X_tmul_one_mul_unitElement k 2 0 1))⟩, rfl⟩

/-- The last variable of three acts alike on both sides of `B_0`, so the partial trace of `B_0`
contains its generator, on which the left and the right action of the first variable differ. -/
theorem partialTrace_xl_ne_xr [Nontrivial k] : ∃ m : (partialTrace (soergel k 3 0) 0).carrier,
    m.1 = ((1 : MvPolynomial (Fin 3) k) ⊗ₜ[invariants k 3 0] (1 : MvPolynomial (Fin 3) k) :) ∧
      (partialTrace (soergel k 3 0) 0).xl 0 m ≠ (partialTrace (soergel k 3 0) 0).xr 0 m := by
  have h : (MvPolynomial.X (Fin.last 2) : MvPolynomial (Fin 3) k) ∈ invariants k 3 0 :=
    X_mem_invariants k 3 0 _ (by decide) (by decide)
  let t := (1 : MvPolynomial (Fin 3) k) ⊗ₜ[invariants k 3 0] (1 : MvPolynomial (Fin 3) k)
  exact ⟨⟨t, LinearMap.mem_ker.2 (sub_eq_zero.2
    (congrArg (· * t) (tmul_one_eq_one_tmul k 3 0 _ h)))⟩, rfl,
    fun h' => xl_generator_ne 0 0 (by decide) (congrArg Subtype.val h')⟩

end Published3.Soergel
