import Canon.Topology.ThreeManifold.FiberedClass
import Canon.Lemmas.Topology.CircleClass


open Real

namespace FibersOverCircle.Agreement

noncomputable def fstTriv : Bundle.Trivialization (Circle × Circle)
    (ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) where
  toOpenPartialHomeomorph :=
    (Homeomorph.refl (Circle × Circle × Circle)).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun := fun _ _ => rfl

noncomputable def firstLoop : Path (1 : Circle × Circle × Circle) 1 where
  toFun t := (Circle.expCovering t, 1)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.expCovering_apply]
  target' := by simp [Circle.expCovering_apply, Circle.exp_two_pi]

/-- The first projection of the three-torus sends the loop in the first factor to `1`. -/
theorem inducedClassOfMap_fst_firstLoop :
    Circle.inducedClassOfMap (ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) 1
      (FundamentalGroup.Concat.mk firstLoop) = Multiplicative.ofAdd 1 := by
  refine (Circle.ofAdd_round_monodromy_exp _ _).trans
    ((Circle.fundamentalGroupEquiv_apply_eq_iff
      (firstLoop.map ContinuousMap.fst.continuous)
      ⟨fun t => 2 * π * (t : ℝ), by fun_prop⟩ (fun _ => rfl) 1).2 ?_)
  simp

theorem fibersOverCircle_torus :
    FibersOverCircle (Circle × Circle × Circle) 1
        (Circle.inducedClassOfMap ContinuousMap.fst 1) ∧
      Function.Surjective
        (Circle.inducedClassOfMap (ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) 1) := by
  refine ⟨⟨Circle × Circle, inferInstance, ContinuousMap.fst,
    fun b => ⟨fstTriv, Set.mem_univ b⟩, rfl⟩, fun n => ?_⟩
  refine ⟨FundamentalGroup.Concat.mk firstLoop ^ Multiplicative.toAdd n, ?_⟩
  rw [map_zpow, inducedClassOfMap_fst_firstLoop, ← ofAdd_zsmul, smul_eq_mul, mul_one,
    ofAdd_toAdd]

end FibersOverCircle.Agreement
