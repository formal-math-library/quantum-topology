import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.LabelExhaustion
import Canon.Subfactor.ADE.Proofs.RelativeCommutant

/-!
# The maps from the unit into the powers of the bimodule of a subfactor

The powers `((N ⊗ M) ⊗ M) ⊗ ⋯` of the bimodule `M` over `N` are the tensor powers of `M` over `N`,
and the maps of bimodules from `N` into one are its central vectors. So for a subfactor their
dimensions are the numbers of closed walks at the base of the principal graph
(`Subfactor.finrank_unit_hom_pow_eq_walkCount`).
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

universe u v

namespace Subfactor

/-- The power of an object with the factors added on the right. -/
def objPow {C : Type*} [Category C] [MonoidalCategory C] (G : C) : ℕ → C
  | 0 => 𝟙_ C
  | k + 1 => objPow G k ⊗ G

section Algebraic

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

open TensorPowerSucc

/-- The bimodule `M` is the tensor power with one factor. -/
noncomputable def inclusionBimodZeroIso :
    (inclusionBimodule N).toModuleCat ≅ bimod N N N 0 :=
  bimodTensor.isoOfPure
    (((inclusionBimodule.equiv N).symm.trans (zeroEquiv N).symm.toAddEquiv).trans
      (bimod.equiv N N N 0))
    (fun a b x => by
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
      simp only [AddEquiv.trans_apply, inclusionBimodule.equiv_symm_smul,
        bimod.tmul_smul_equiv]
      refine congrArg (bimod.equiv N N N 0) ((zeroEquiv N).injective ?_)
      erw [LinearEquiv.apply_symm_apply, zeroEquiv_tmul_smul, LinearEquiv.apply_symm_apply]
      rfl)

/-- The powers of the bimodule `M` are the tensor powers. -/
theorem nonempty_objPow_iso : ∀ k : ℕ,
    Nonempty ((objPow (inclusionBimodule N) (k + 1)).toModuleCat ≅ bimod N N N k)
  | 0 =>
    let l : objPow (inclusionBimodule N) 1 ≅ inclusionBimodule N := λ_ (inclusionBimodule N)
    ⟨l ≪≫ inclusionBimodZeroIso N⟩
  | k + 1 => by
    obtain ⟨e⟩ := nonempty_objPow_iso k
    let e' : objPow (inclusionBimodule N) (k + 1) ≅ (bimod N N N k : BimodCatB ℂ ↥N) := e
    let w : objPow (inclusionBimodule N) (k + 2) ≅
        (bimod N N N k : BimodCatB ℂ ↥N) ⊗ inclusionBimodule N :=
      whiskerRightIso e' (inclusionBimodule N)
    exact ⟨w ≪≫ snocInclusionIso N N k⟩

/-- The maps of bimodules from `N` into a tensor power are its central vectors. -/
noncomputable def unitHomCentralEquiv (k : ℕ) :
    (regularBimod ℂ ↥N ⟶ bimod N N N k) ≃ₗ[ℂ] central N k where
  toFun f := ⟨(bimod.equiv N N N k).symm (f.hom (regularBimod.equiv ℂ ↥N 1)), fun n => by
    have h : (n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥N 1 =
        ((1 : ↥N) ⊗ₜ[ℂ] op n) • regularBimod.equiv ℂ ↥N 1 := by
      rw [regularBimod.smul_equiv, regularBimod.smul_equiv]
      simp
    have h2 := congrArg f.hom h
    rw [map_smul, map_smul] at h2
    exact h2⟩
  map_add' _ _ := rfl
  map_smul' c f := Subtype.ext (bimod.equiv_symm_base_smul N N k N c
    (f.hom (regularBimod.equiv ℂ ↥N 1)))
  invFun t := Subfactor.centralHom (X := bimod N N N k) (bimod.equiv N N N k t.1) t.2
  left_inv f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    obtain ⟨c, rfl⟩ := (regularBimod.equiv ℂ ↥N).surjective c
    have hc : regularBimod.equiv ℂ ↥N c =
        (c ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥N 1 := by
      rw [regularBimod.smul_equiv]
      simp
    rw [hc, map_smul, map_smul]
    congr 1
    exact (centralHom_one (X := bimod N N N k) _ _).trans ((bimod.equiv N N N k).apply_symm_apply _)
  right_inv t := Subtype.ext (centralHom_one (X := bimod N N N k) _ t.2)

/-- The dimension of the maps from the unit into a power is that of the central vectors. -/
theorem finrank_unit_hom_objPow (k : ℕ) :
    Module.finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ objPow (inclusionBimodule N) (k + 1)) =
      Module.finrank ℂ (central N k) := by
  obtain ⟨e⟩ := nonempty_objPow_iso N k
  exact ((Linear.homCongr ℂ (Iso.refl (regularBimod ℂ ↥N)) e).trans
    (unitHomCentralEquiv N k)).finrank_eq

end Algebraic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- **The maps from the unit count closed walks.** For a subfactor of finite index with principal
graph `Γ` the maps of bimodules from `N` into the `k`-th power of `M` form a space of dimension
the number of closed walks of length `2 k` at the base, for `k ≥ 1`. -/
theorem finrank_unit_hom_pow_eq_walkCount (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) {k : ℕ}
    (hk : 1 ≤ k) :
    Module.finrank ℂ (𝟙_ (BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ⟶
      objPow (inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) k) =
      Γ.walkCount (2 * k) Γ.base := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  obtain ⟨-, X, hL, hbase⟩ := hΓ
  rw [finrank_unit_hom_objPow, show 2 * (k + 1) = 2 * k + 2 by omega]
  exact TensorPowerSucc.finrank_central_eq_walkCount hEl hEr hEN b bs hb hbs hPN hPM hL hbase k

end Subfactor
