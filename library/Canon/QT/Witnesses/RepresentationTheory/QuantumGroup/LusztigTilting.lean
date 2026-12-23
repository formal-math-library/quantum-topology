import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.RingTheory.Bialgebra.Basic

noncomputable section
open TensorProduct QuantumGroup

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.LusztigTilting

variable {K : Type*} [CommRing K] (A : Matrix Unit Unit ℤ) (d : Unit → ℕ) (q : Kˣ)

local notation "gen" => UqAt.gen (k := K) A d q

theorem rel_K_Kinv (i : Unit) : gen (.K i) * gen (.Kinv i) = 1 := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_Kinv i), map_one]

theorem rel_Kinv_K (i : Unit) : gen (.Kinv i) * gen (.K i) = 1 := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.Kinv_K i), map_one]

theorem rel_K_E (i j : Unit) :
    gen (.K i) * gen (.E j) = (((q ^ d i) ^ A i j : Kˣ) : K) • (gen (.E j) * gen (.K i)) := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_E i j), map_smul,
    map_mul]

theorem rel_K_F (i j : Unit) :
    gen (.K i) * gen (.F j) = (((q ^ d i) ^ (-A i j) : Kˣ) : K) • (gen (.F j) * gen (.K i)) := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_F i j), map_smul,
    map_mul]

theorem rel_E_F (i : Unit) : (((q ^ d i : Kˣ) - ((q ^ d i)⁻¹ : Kˣ) : K)) •
    (gen (.E i) * gen (.F i) - gen (.F i) * gen (.E i)) = gen (.K i) - gen (.Kinv i) := by
  rw [UqAt.gen, UqAt.gen, UqAt.gen, UqAt.gen, ← map_mul, ← map_mul, ← map_sub, ← map_smul,
    RingQuot.mkAlgHom_rel K (UqAt.Rel.E_F i), map_sub]

/-- `E K⁻¹ = c K⁻¹ E` where `K E = c E K`. -/
theorem rel_E_Kinv (i : Unit) :
    gen (.E i) * gen (.Kinv i) = (((q ^ d i) ^ A i i : Kˣ) : K) • (gen (.Kinv i) * gen (.E i)) := by
  calc gen (.E i) * gen (.Kinv i)
      = gen (.Kinv i) * (gen (.K i) * gen (.E i)) * gen (.Kinv i) := by
        rw [← mul_assoc, rel_Kinv_K, one_mul]
    _ = _ := by
        rw [rel_K_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, rel_K_Kinv, mul_one]

/-- `F K⁻¹ = c' K⁻¹ F` where `K F = c' F K`. -/
theorem rel_F_Kinv (i : Unit) : gen (.F i) * gen (.Kinv i) =
    (((q ^ d i) ^ (-A i i) : Kˣ) : K) • (gen (.Kinv i) * gen (.F i)) := by
  calc gen (.F i) * gen (.Kinv i)
      = gen (.Kinv i) * (gen (.K i) * gen (.F i)) * gen (.Kinv i) := by
        rw [← mul_assoc, rel_Kinv_K, one_mul]
    _ = _ := by
        rw [rel_K_F, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, rel_K_Kinv, mul_one]

/-- Lusztig's coproduct on the rank-one presentation `U_q = UqAt A d q`:
`Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, `Δ K^{±1} = K^{±1} ⊗ K^{±1}`. -/
def comulRankOne : UqAt A d q →ₐ[K] UqAt A d q ⊗[K] UqAt A d q :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun
    | .E i => gen (.E i) ⊗ₜ 1 + gen (.K i) ⊗ₜ gen (.E i)
    | .F i => gen (.F i) ⊗ₜ gen (.Kinv i) + 1 ⊗ₜ gen (.F i)
    | .K i => gen (.K i) ⊗ₜ gen (.K i)
    | .Kinv i => gen (.Kinv i) ⊗ₜ gen (.Kinv i), by
    rintro _ _ ⟨⟩
    all_goals first | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _› | skip
    all_goals
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, mul_one, one_mul,
        Algebra.TensorProduct.one_def]
    all_goals
      simp only [PUnit.eq_punit, rel_K_Kinv, rel_Kinv_K, rel_K_E, rel_K_F,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
    rw [rel_E_Kinv, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    calc _ = (((q ^ d () : Kˣ) - ((q ^ d ())⁻¹ : Kˣ) : K)) •
          ((gen (.E ()) * gen (.F ()) - gen (.F ()) * gen (.E ())) ⊗ₜ[K] gen (.Kinv ()) +
            gen (.K ()) ⊗ₜ[K] (gen (.E ()) * gen (.F ()) - gen (.F ()) * gen (.E ()))) := by
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; congr 1; abel
      _ = _ := by
          rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, rel_E_F,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel⟩

/-- The counit of the rank-one presentation: `E, F ↦ 0`, `K^{±1} ↦ 1`. -/
def counitRankOne : UqAt A d q →ₐ[K] K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1, by
    rintro _ _ ⟨⟩
    all_goals first | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _› | skip
    all_goals simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply, mul_one,
      mul_zero, smul_zero, sub_self]⟩

theorem mk_eq_gen (g : Gen Unit) :
    RingQuot.mkAlgHom K (UqAt.Rel A d q) (FreeAlgebra.ι K g) = gen g := rfl

theorem comulRankOne_E (i : Unit) :
    comulRankOne A d q (gen (.E i)) = gen (.E i) ⊗ₜ 1 + gen (.K i) ⊗ₜ gen (.E i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_F (i : Unit) :
    comulRankOne A d q (gen (.F i)) = gen (.F i) ⊗ₜ gen (.Kinv i) + 1 ⊗ₜ gen (.F i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_K (i : Unit) :
    comulRankOne A d q (gen (.K i)) = gen (.K i) ⊗ₜ gen (.K i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_Kinv (i : Unit) :
    comulRankOne A d q (gen (.Kinv i)) = gen (.Kinv i) ⊗ₜ gen (.Kinv i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem counitRankOne_gen (g : Gen Unit) : counitRankOne A d q (gen g) =
    match g with | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1 := by
  rw [UqAt.gen, counitRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The rank-one presentation `UqAt A d q` is a bialgebra with Lusztig's coproduct
(coassociativity and the counit laws checked on generators). -/
@[instance_reducible] def bialgebraRankOne : Bialgebra K (UqAt A d q) :=
  Bialgebra.ofAlgHom (comulRankOne A d q) (counitRankOne A d q)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.assoc_tmul,
          map_add, TensorProduct.add_tmul, map_one, Algebra.TensorProduct.one_def,
          add_assoc, TensorProduct.tmul_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv, counitRankOne_gen,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.lid_symm_apply, map_add, TensorProduct.zero_tmul,
          map_one, zero_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv, counitRankOne_gen,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.rid_symm_apply, map_add, TensorProduct.tmul_zero,
          map_one, add_zero])

end QT.Witnesses.RepresentationTheory.QuantumGroup.LusztigTilting
