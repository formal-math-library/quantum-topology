import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.HighestWeight

/-!
# Decomposition of modules of type one into simple modules

At a transcendental parameter and in finite type a finite-dimensional module of type one of the
specialised form is a finite sum of simple modules of type one.
-/

noncomputable section

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

omit [Fintype I] in
/-- The image of a module of type one is of type one. -/
lemma isTypeOne_of_surjective {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    (f : V →ₗ[LusztigSpecialisation D ζ] W) (hf : Function.Surjective f)
    (hV : IsTypeOne D ζ V) : IsTypeOne D ζ W := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, rfl⟩ := hf w
  refine Submodule.iSup_induction (motive := fun v => f v ∈ ⨆ μ, weightSpace D ζ W μ) _
    (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => Submodule.mem_iSup_of_mem μ ?_) (by simp)
    fun a b ha hb => by rw [map_add]; exact add_mem ha hb
  rw [mem_weightSpace] at hv ⊢
  exact ⟨fun i => by rw [← map_smul, hv.1 i, f.map_smul_of_tower],
    fun i t => by rw [← map_smul, hv.2 i t, f.map_smul_of_tower]⟩

include hζ in
/-- A finite-dimensional module of type one is semisimple. -/
theorem isSemisimpleModule [FiniteDimensional k V] (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V) :
    IsSemisimpleModule (LusztigSpecialisation D ζ) V := by
  let _ := quantumGroupModule D hζ V
  have := isScalarTower_quantumGroupModule (D := D) hζ V
  have hq : IsSemisimpleModule (QuantumGroup D.rootLattice ζ) V :=
    QuantumGroup.isSemisimpleModule_of_isTypeOne hD
      (fun _ => pow_ne_one_of_evalLaurent hζ) (isTypeOne_quantumGroupModule hζ hV)
  have : RingHomSurjective (fieldHom D hζ).toRingHom := ⟨fieldHom_surjective hζ⟩
  let f : V →ₛₗ[(fieldHom D hζ).toRingHom] V :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).1 hq

include hζ in
/-- A finite-dimensional module of type one is a sum of simple modules of type one: there are
inclusions `ι i` and projections `p i` that split it. -/
theorem exists_simple_decomposition [FiniteDimensional k V] (hD : D.IsFiniteType)
    (hV : IsTypeOne D ζ V) :
    ∃ (m : ℕ) (W : Fin m → Submodule (LusztigSpecialisation D ζ) V)
      (ι : ∀ i, W i →ₗ[LusztigSpecialisation D ζ] V)
      (p : ∀ i, V →ₗ[LusztigSpecialisation D ζ] W i),
      (∀ i, IsSimpleModule (LusztigSpecialisation D ζ) (W i) ∧ FiniteDimensional k (W i) ∧
        IsTypeOne D ζ (W i)) ∧
      (∀ i w, p i (ι i w) = w) ∧ (∀ i j w, i ≠ j → p i (ι j w) = 0) ∧
      ∀ v, ∑ i, ι i (p i v) = v := by
  classical
  have := isSemisimpleModule hζ hD hV
  have : Module.Finite (LusztigSpecialisation D ζ) V :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨m, W, e, hW⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (LusztigSpecialisation D ζ) V
  let ι : ∀ i, W i →ₗ[LusztigSpecialisation D ζ] V :=
    fun i => e.symm.toLinearMap ∘ₗ DFinsupp.lsingle (R := LusztigSpecialisation D ζ)
      (M := fun j => W j) i
  let p : ∀ i, V →ₗ[LusztigSpecialisation D ζ] W i :=
    fun i => DFinsupp.lapply (R := LusztigSpecialisation D ζ) (M := fun j => W j) i ∘ₗ e.toLinearMap
  have hpi : ∀ i w, p i (ι i w) = w := fun i w => by simp [ι, p]
  refine ⟨m, W, ι, p, fun i => ⟨hW i, ?_, ?_⟩, hpi, fun i j w hij => by simp [ι, p, hij.symm],
    fun v => ?_⟩
  · exact Module.Finite.of_surjective ((p i).restrictScalars k) fun w => ⟨ι i w, hpi i w⟩
  · exact isTypeOne_of_surjective (p i) (fun w => ⟨ι i w, hpi i w⟩) hV
  · refine e.injective ?_
    simp only [ι, p, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact DFinsupp.ext fun i => by simp [DFinsupp.single_apply]

end Canon.LusztigSpecialisation

end
