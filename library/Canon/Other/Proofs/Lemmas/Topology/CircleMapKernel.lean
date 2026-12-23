import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# Maps to the circle from real classes that die on a space

A non-zero real class that is zero on a space mapping into its space gives an integral one, as
first homology is finitely generated, and so a map to the circle with a lift over that space and
none on its own.

## Main results

* `Canon.exists_circleMap_of_realClass`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A non-zero real class killed by `j` gives a map to the circle with a lift after `j` and none
before. -/
theorem exists_circleMap_of_realClass [T2Space X] [ParacompactSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [AddGroup.FG (singularHomology 1 X)]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) (j : C(Y, X))
    {u : RealFirstCohomology X} (hu : u ≠ 0) (hj : RealFirstCohomology.map j u = 0) :
    ∃ f : C(X, Circle), (∃ θ : C(Y, ℝ), ∀ y, Circle.exp (θ y) = f (j y)) ∧
      ¬ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  classical
  obtain ⟨φ, hφ, hφj⟩ : ∃ φ : singularHomology 1 X →+ ℤ, φ ≠ 0 ∧
      φ.comp (singularHomologyMap 1 j) = 0 := by
    by_contra! hall
    set A := (singularHomologyMap 1 j).range
    have hle : A ≤ u.ker := by
      rintro _ ⟨z, rfl⟩
      exact DFunLike.congr_fun hj z
    have : AddGroup.FG (singularHomology 1 X ⧸ A) :=
      AddGroup.fg_of_surjective (f := QuotientAddGroup.mk' A) (QuotientAddGroup.mk'_surjective A)
    refine hu (AddMonoidHom.ext fun a => ?_)
    have h := addMonoidHom_real_apply_eq_zero (a := QuotientAddGroup.mk' A a) (fun ψ => ?_)
      (QuotientAddGroup.lift A u hle)
    · simpa using h
    · have h0 : ψ.comp (QuotientAddGroup.mk' A) = 0 := by
        by_contra hne
        refine hall _ hne (AddMonoidHom.ext fun z => ?_)
        show ψ (QuotientAddGroup.mk' A (singularHomologyMap 1 j z)) = 0
        rw [show QuotientAddGroup.mk' A (singularHomologyMap 1 j z) = 0 from
          (QuotientAddGroup.eq_zero_iff _).2 ⟨z, rfl⟩, map_zero]
      exact DFunLike.congr_fun h0 a
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap hloc (j y₀)
    (φ.comp (Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.toLinearMap.toAddMonoidHom)
  refine ⟨f, CircleMaps.exists_lift_of_circleTurns_eq_zero (f.comp j) y₀ a ha
    (AddMonoidHom.ext fun z => ?_), fun ⟨θ, hθ⟩ => hφ (AddMonoidHom.ext fun w => ?_)⟩
  · obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
    obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
    obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ((f.comp j).comp q.toContinuousMap) a (by simp [ha])
    rw [circleTurns_abelianizedClass (f.comp j) y₀ a ha q L hL0 fun t => congrFun hL t,
      ← circleTurns_abelianizedClass f (j y₀) a ha (q.map j.continuous) L hL0
        fun t => congrFun hL t, hf, AddMonoidHom.zero_apply]
    have h := DFunLike.congr_fun hφj ((Hurewicz.hurewiczIso y₀).toLinearEquiv
      (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)))
    have hn := Hurewicz.toHomology_naturality y₀ j
      (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧))
    have h0 : φ.comp (Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.toLinearMap.toAddMonoidHom
        (abelianizedClass (FundamentalGroup.fromPath ⟦q.map j.continuous⟧)) = 0 :=
      (congrArg φ hn).symm.trans h
    exact (congrArg (fun k : ℤ => 2 * Real.pi * (k : ℝ)) h0).trans (by simp)
  · obtain ⟨z, rfl⟩ := (Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.surjective w
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
    obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
    let L : C(I, ℝ) := ⟨fun t => θ (q t) - θ (j y₀) + a, by fun_prop⟩
    have ht := circleTurns_abelianizedClass f (j y₀) a ha q L
      (show θ (q 0) - θ (j y₀) + a = a by rw [q.source]; ring) fun t => by
        show Circle.exp (θ (q t) - θ (j y₀) + a) = f (q t)
        rw [Circle.exp_add, Circle.exp_sub, hθ, hθ, ha, div_mul_cancel]
    rw [hf, show L 1 = a from show θ (q 1) - θ (j y₀) + a = a by rw [q.target]; ring] at ht
    simp only [sub_self, mul_eq_zero, Int.cast_eq_zero] at ht
    exact ht.resolve_left (by simp [Real.pi_ne_zero])

end Canon

end
