import Canon.RepresentationTheory.Categorification.KLR.Prelude
import Canon.RepresentationTheory.Categorification.KLR.PairModule


noncomputable section

open CategoryTheory QuiverHecke TensorProduct

universe v

namespace SimpleGraph.KlrParabolicInclusion

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' μ : I →₀ ℕ}
  {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

abbrev viaRing {A B : Type*} [Ring A] [Ring B] (f : B →ₙ+* A) : B →ₙ+* A := f

abbrev ringHom := viaRing (A := G.KlrHull k μ.degree) (B := G.KlrPairHull k ν ν')
  { toFun := ι.toHom
    map_mul' := map_mul ι.toHom
    map_zero' := map_zero ι.toHom
    map_add' := map_add ι.toHom }

attribute [local instance] NonUnitalRingHom.cornerSubgroupModule

variable (M : G.GradedKlrModule.{v} k μ)

theorem toHom_gen_tmul_one_smul_mem (g : Gen I ν.degree) (d : ℤ) (x : M.carrier)
    (hx : x ∈ M.grading d) :
    ι.toHom ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ 1) • x ∈
      M.grading (d + G.klrDegree g) := by
  classical
  rw [toHom_gen_tmul_one]
  split_ifs
  · rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hm := M.gen_smul_mem (g.sideLeft (by rw [← h, map_add]) j) d x hx
    rwa [klrDegree_sideLeft] at hm
  · rw [zero_smul]
    exact zero_mem _

theorem toHom_one_tmul_gen_smul_mem (g : Gen I ν'.degree) (d : ℤ) (x : M.carrier)
    (hx : x ∈ M.grading d) :
    ι.toHom ((1 : G.KlrHull k ν.degree) ⊗ₜ (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) • x ∈
      M.grading (d + G.klrDegree g) := by
  classical
  rw [toHom_one_tmul_gen]
  split_ifs
  · rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hm := M.gen_smul_mem (g.sideRight (by rw [← h, map_add]) i) d x hx
    rwa [klrDegree_sideRight] at hm
  · rw [zero_smul]
    exact zero_mem _

theorem toHom_one_smul_mem (d : ℤ) (x : M.carrier) (hx : x ∈ M.grading d) :
    ι.toHom 1 • x ∈ M.grading d := by
  rw [toHom_one, Finset.sum_smul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hm := ι.toHom_gen_tmul_one_smul_mem M (.idem i) d x hx
  rwa [show G.klrDegree (Gen.idem i : Gen I ν.degree) = 0 from rfl, add_zero] at hm

@[instance_reducible]
def resModuleK : Module k (ι.ringHom.cornerSubgroup M.carrier) :=
  Module.compHom _ (algebraMap k (G.KlrPairHull k ν ν'))

attribute [local instance] resModuleK

theorem coe_smul_k (c : k) (x : ι.ringHom.cornerSubgroup M.carrier) :
    ((c • x : ι.ringHom.cornerSubgroup M.carrier) : M.carrier) = c • (x : M.carrier) := by
  change ι.toHom (algebraMap k (G.KlrPairHull k ν ν') c) • (x : M.carrier) = _
  rw [Algebra.algebraMap_eq_smul_one, ι.map_smul, smul_assoc]
  exact congrArg (c • ·) x.2

def resGrading (d : ℤ) : Submodule k (ι.ringHom.cornerSubgroup M.carrier) where
  carrier := {x | (x : M.carrier) ∈ M.grading d}
  add_mem' hx hy := (M.grading d).add_mem hx hy
  zero_mem' := (M.grading d).zero_mem
  smul_mem' c x hx := by
    change ((c • x : ι.ringHom.cornerSubgroup M.carrier) : M.carrier) ∈ M.grading d
    rw [coe_smul_k]
    exact (M.grading d).smul_mem c hx

theorem resGrading_isInternal : DirectSum.IsInternal (ι.resGrading M) := by
  obtain ⟨hind, htop⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · let S : ι.ringHom.cornerSubgroup M.carrier →ₗ[k] M.carrier :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := ι.coe_smul_k M }
    refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (j) (_ : j ≠ d), ι.resGrading M j).map S ≤ ⨆ (j) (_ : j ≠ d), M.grading j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_le_iff_le_comap.2 fun y hy => hy
    exact Subtype.ext ((Submodule.disjoint_def.1 (iSupIndep_def.1 hind d)) (x : M.carrier) hx
      (hle (Submodule.mem_map_of_mem hx')))
  · let f : M.carrier →+ ι.ringHom.cornerSubgroup M.carrier :=
      { toFun := fun y => ⟨ι.toHom 1 • y,
          show ι.toHom 1 • ι.toHom 1 • y = ι.toHom 1 • y by rw [← mul_smul, toHom_one_mul_self]⟩
        map_zero' := Subtype.ext (smul_zero _)
        map_add' := fun a b => Subtype.ext (smul_add _ a b) }
    refine eq_top_iff.2 fun x _ => ?_
    have hx : f (x : M.carrier) = x := Subtype.ext x.2
    rw [← hx]
    have hy : (x : M.carrier) ∈ ⨆ d, M.grading d := htop ▸ Submodule.mem_top
    exact Submodule.iSup_induction (motive := fun y => f y ∈ ⨆ d, ι.resGrading M d) _ hy
      (fun d y hy => Submodule.mem_iSup_of_mem d (ι.toHom_one_smul_mem M d y hy))
      (by rw [map_zero]; exact zero_mem _) fun a b ha hb => by rw [map_add]; exact add_mem ha hb

def gradedResObj : G.GradedKlrPairModule.{v} k ν ν' where
  carrier := ι.ringHom.cornerSubgroup M.carrier
  instTower := ⟨fun c b x => by
    change (c • b) • x = (algebraMap k (G.KlrPairHull k ν ν') c) • (b • x)
    exact (congrArg (· • x) (Algebra.smul_def c b)).trans (mul_smul _ _ _)⟩
  grading := ι.resGrading M
  isInternal := ι.resGrading_isInternal M
  genL_smul_mem g d x hx := ι.toHom_gen_tmul_one_smul_mem M g d x.1 hx
  genR_smul_mem g d x hx := ι.toHom_one_tmul_gen_smul_mem M g d x.1 hx
  unit_smul x := Subtype.ext <| by
    change ι.toHom (G.klrUnit k ν ⊗ₜ G.klrUnit k ν') • (x : M.carrier) = x
    rw [← ι.map_unit_left, ← ι.map_unit_right, ← Algebra.TensorProduct.one_def]
    exact x.2

end SimpleGraph.KlrParabolicInclusion
