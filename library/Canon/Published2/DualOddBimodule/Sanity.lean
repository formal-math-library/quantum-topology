import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Lemmas.Subfactor.BimoduleLeftFinite
import Canon.Lemmas.Subfactor.LeftInduction
import Canon.Published2.DualOddBimodule

/-!
# Tests for the odd bimodules of the dual principal graph
-/

noncomputable section

namespace Published2.DualOddBimoduleSanity

open CategoryTheory MonoidalCategory MulOpposite Subfactor

open scoped TensorProduct

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- Example: the algebra `M` itself, with `M` acting on the left and `N` on the right. -/
theorem isDualOddBimodule_self : IsDualOddBimodule N (algBimod (AlgHom.id k M) N.val) :=
  ⟨𝟙_ (BimodCatB k N), (isEvenBimodule_isMonoidal N).prop_unit,
    ⟨Retract.ofIso (bimodTensor.rightUnitorIso (A := M) (B := N) _).symm⟩⟩

/-- Property: a direct summand of such a bimodule is one again. -/
theorem isStableUnderRetracts : (IsDualOddBimodule N).IsStableUnderRetracts where
  of_retract r := fun ⟨X, hX, ⟨ρ⟩⟩ => ⟨X, hX, ⟨r.trans ρ⟩⟩

/-- Property: the even `N`-`N`-bimodules act on these bimodules on the right. -/
theorem isDualOddBimodule_tensor {Y : ModuleCat.{u} (M ⊗[k] Nᵐᵒᵖ)} (hY : IsDualOddBimodule N Y)
    {X : BimodCatB k N} (hX : IsEvenBimodule N X) :
    IsDualOddBimodule N (bimodTensor (A := M) (B := N) (C := N) Y X.toModuleCat) := by
  obtain ⟨Z, hZ, ⟨ρ⟩⟩ := hY
  refine ⟨Z ⊗ X, (isEvenBimodule_isMonoidal N).prop_tensor Z X hZ hX, ⟨Retract.trans
    (Y := bimodTensor (bimodTensor (algBimod (AlgHom.id k M) N.val) Z.toModuleCat) X.toModuleCat)
    { i := bimodTensor.map ρ.i (𝟙 X.toModuleCat)
      r := bimodTensor.map ρ.r (𝟙 X.toModuleCat)
      retract := ?_ } (Retract.ofIso (bimodTensor.assocIso _ Z.toModuleCat X.toModuleCat))⟩⟩
  rw [bimodTensor.map_comp, Category.comp_id, ρ.retract, bimodTensor.map_id]

/-- With both actions restricted to `N` the `M`-`N`-bimodule `M` is the even bimodule `M`. -/
private def restrictIso : (restrictBimod N.val (AlgHom.id k N)).obj
    (algBimod (AlgHom.id k M) N.val) ≅ (inclusionBimodule N).toModuleCat :=
  (ModuleCat.restrictScalarsComp'App
    (Algebra.TensorProduct.map N.val (AlgHom.op (AlgHom.id k N))).toRingHom
    (Algebra.TensorProduct.map (AlgHom.id k M) (AlgHom.op N.val)).toRingHom
    (Algebra.TensorProduct.map N.val (AlgHom.op N.val)).toRingHom
    (RingHom.ext fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]) (regularBimod k M)).symm

/-- Property: the product over `M` with the `N`-`M`-bimodule `M` is an even bimodule. -/
theorem isEvenBimodule_tensor {Y : ModuleCat.{u} (M ⊗[k] Nᵐᵒᵖ)} (hY : IsDualOddBimodule N Y) :
    IsEvenBimodule N (bimodTensor (A := N) (B := M) (C := N)
      (algBimod N.val (AlgHom.id k M)) Y) := by
  obtain ⟨X, hX, ⟨ρ⟩⟩ := hY
  let L := algBimod N.val (AlgHom.id k M)
  let R := algBimod (AlgHom.id k M) N.val
  let r : Retract (bimodTensor L Y) (bimodTensor L (bimodTensor R X.toModuleCat)) :=
    { i := bimodTensor.map (𝟙 L) ρ.i
      r := bimodTensor.map (𝟙 L) ρ.r
      retract := by rw [bimodTensor.map_comp, Category.comp_id, ρ.retract, bimodTensor.map_id] }
  let e : bimodTensor L R ≅ (inclusionBimodule N).toModuleCat :=
    bimodTensor.restrictLeftIso N.val R ≪≫ restrictIso N
  let t : bimodTensor (bimodTensor L R) X.toModuleCat ≅
      bimodTensor (inclusionBimodule N).toModuleCat X.toModuleCat :=
    { hom := bimodTensor.map e.hom (𝟙 _)
      inv := bimodTensor.map e.inv (𝟙 _)
      hom_inv_id := by
        rw [bimodTensor.map_comp, Category.comp_id, e.hom_inv_id, bimodTensor.map_id]
      inv_hom_id := by
        rw [bimodTensor.map_comp, Category.comp_id, e.inv_hom_id, bimodTensor.map_id] }
  exact fun P h₁ h₂ h₃ h => h₃.of_retract (r.trans (Retract.ofIso
    ((bimodTensor.assocIso L R X.toModuleCat).symm ≪≫ t))) (h₁.prop_tensor _ X h (hX P h₁ h₂ h₃ h))

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- Property: let finitely many elements generate `M` as a left module over `N`.  Then finitely
many elements generate each of these bimodules as a left module over `M`. -/
theorem isLeftFinite {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, ∑ i, (a i : M) * b i = m)
    {Y : ModuleCat.{u} (M ⊗[k] Nᵐᵒᵖ)} (hY : IsDualOddBimodule N Y) : IsLeftFinite Y := by
  have hG : IsLeftFinite (algBimod N.val N.val) := by
    refine ⟨Fin n, inferInstance, fun i => algBimod.equiv N.val N.val (b i), fun y => ?_⟩
    obtain ⟨m, rfl⟩ := (algBimod.equiv N.val N.val).surjective y
    obtain ⟨a, rfl⟩ := hb m
    exact ⟨a, by simp [algBimod.smul_equiv]⟩
  have hM : IsLeftFinite (algBimod (AlgHom.id k M) N.val) := by
    refine ⟨Unit, inferInstance, fun _ => algBimod.equiv (AlgHom.id k M) N.val 1, fun y => ?_⟩
    obtain ⟨m, rfl⟩ := (algBimod.equiv (AlgHom.id k M) N.val).surjective y
    exact ⟨fun _ => m, by simp [algBimod.smul_equiv]⟩
  obtain ⟨X, hX, ⟨ρ⟩⟩ := hY
  have := BimodCatB.monoidalPreadditiveB k N
  have hX' : IsLeftFinite X.toModuleCat := isLeftFinite_of_summandOfPowers hG
    (hX _ (summandOfPowers_isMonoidal _) (summandOfPowers_isClosedUnderFiniteProducts _)
      (summandOfPowers_isStableUnderRetracts _) (summandOfPowers_self (inclusionBimodule N)))
  exact .of_surjective ρ.r (fun y => ⟨ρ.i.hom y, congrArg (fun g : Y ⟶ Y => g.hom y) ρ.retract⟩)
    (isLeftFinite_bimodTensor hM hX')

/-- Non-example: over the complex numbers the bimodules are vector spaces, and one of infinite
dimension is not generated by `M`. -/
theorem not_isDualOddBimodule_finsupp : ¬ IsDualOddBimodule (⊤ : Subalgebra ℂ ℂ)
    (ModuleCat.of (ℂ ⊗[ℂ] (⊤ : Subalgebra ℂ ℂ)ᵐᵒᵖ)
      (ℕ →₀ algBimod (AlgHom.id ℂ ℂ) (⊤ : Subalgebra ℂ ℂ).val)) := fun h =>
  not_isLeftFinite_finsupp_of_ne_zero (y₀ := algBimod.equiv _ _ 1)
    (fun h0 => one_ne_zero ((algBimod.equiv _ _).injective (h0.trans (map_zero _).symm)))
    (isLeftFinite (⊤ : Subalgebra ℂ ℂ) (n := 1) (fun _ => 1)
      (fun m => ⟨fun _ => ⟨m, Algebra.mem_top⟩, by simp⟩) h)

end Published2.DualOddBimoduleSanity

end
