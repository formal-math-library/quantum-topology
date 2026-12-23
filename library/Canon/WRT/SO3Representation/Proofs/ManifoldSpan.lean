/-
The spaces of the SO(3) theory are spanned by 3-manifolds without links.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.SeparatingTest
import Canon.WRT.LarsenWang.Proofs.Irreducible
import Canon.WRT.SO3Representation.ManifoldTheory
import Canon.WRT.SO3Representation.Proofs.MappingCylinder
import Canon.WRT.SO3Representation.Proofs.Sphere

/-!
# The `SO(3)` theory is spanned by 3-manifolds without links

Let `r ≥ 5` be prime and `A` a primitive `2r`-th root of unity.  In the theory `V_r` at `A` the
3-manifolds with boundary a surface `S` may contain framed links.  The vectors of those without
links span a subspace that mapping cylinders keep, so they span `V_r(S)`, as the quantum
representation is irreducible.  Hence the construction with 3-manifolds alone gives the same space.

## Main results

* `RefinedNotions.SO3Theory.exists_linearEquiv_withLinks`: the two constructions give one space.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions FurtherNotions.QuantumAction
open private finite_and_exists_and_eq_bot_or_eq_top from Canon.WRT.LarsenWang.Proofs.Irreducible

noncomputable section

namespace RefinedNotions.SO3Theory

/-- The vector of a combination of 3-manifolds in the theory with links: each of them is taken with
the empty link. -/
def linkVector (r : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    (Filling S →₀ ℂ) →ₗ[ℂ] WRT.StateSpace r A S :=
  (WRT.stateKernel r A S).mkQ ∘ₗ Finsupp.lmapDomain ℂ ℂ fun M => ⟨M.1, M.2, ∅⟩

variable {r : ℕ} {A : ℂˣ} {S : ExtendedSurface}

theorem linkVector_single {E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) :
    linkVector r A S (Finsupp.single ⟨⟨E, inferInstance⟩, M⟩ 1) = WRT.StateSpace.mk r A M ∅ :=
  congrArg (WRT.stateKernel r A S).mkQ Finsupp.mapDomain_single

/-- Where the 3-manifolds without links span the space, the combinations with the vector zero are
those that closed 3-manifolds without links cannot tell from zero. -/
theorem ker_linkVector (hr : 3 ≤ r) (hA : orderOf A = 2 * r)
    (hspan : LinearMap.range (linkVector r A S) = ⊤) :
    LinearMap.ker (linkVector r A S) = stateKernel r A S := by
  obtain ⟨hval, -, -, -, hform⟩ := exists_tqft_proved r hr A hA
  obtain ⟨β, hβ⟩ := hform S
  let b (M M' : Filling S) : ℂ :=
    β (linkVector r A S (Finsupp.single M 1)) (linkVector r A S (Finsupp.single M' 1))
  have hb (M M' : Filling S) {z : ℂ} (hz : IsGluedValue r A M.2 ∅ M'.2.reverse ∅ z) :
      z = b M M' := by
    obtain ⟨X, LX, j₁, j₂, hg, hL, hz⟩ := hz
    have := M.1.2
    have := M'.1.2
    exact ((congrArg₂ (fun v w => β v w) (linkVector_single M.2) (linkVector_single M'.2)).trans
      (hβ _ _ M.2 ∅ M'.2 ∅ X LX j₁ j₂ hg hL z hz)).symm
  have hb' (M M' : Filling S) : IsGluedValue r A M.2 ∅ M'.2.reverse ∅ (b M M') := by
    have := M.1.2
    have := M'.1.2
    obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := ExtendedBordismB.exists_gluing_links M.2 M'.2.reverse ∅ ∅
    obtain ⟨z, hz, -⟩ := hval _ _ X J
    have h : IsGluedValue r A M.2 ∅ M'.2.reverse ∅ z := ⟨X, J, j₁, j₂, hg, hJ, hz⟩
    rwa [← hb M M' h]
  have hsum (x : Filling S →₀ ℂ) (M' : Filling S) :
      Finsupp.linearCombination ℂ (fun M => b M M') x =
        β (linkVector r A S x) (linkVector r A S (Finsupp.single M' 1)) := by
    refine LinearMap.congr_fun (f := Finsupp.linearCombination ℂ fun M => b M M')
      (g := (β.flip (linkVector r A S (Finsupp.single M' 1))).comp (linkVector r A S)) ?_ x
    exact Finsupp.lhom_ext' fun M => LinearMap.ext_ring (by simp [b])
  have hker (x : Filling S →₀ ℂ) : x ∈ stateKernel r A S ↔
      ∀ M' : Filling S, β (linkVector r A S x) (linkVector r A S (Finsupp.single M' 1)) = 0 := by
    simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker, ← hsum]
    refine ⟨fun h M' => h M'.1 M'.2.reverse ⟨fun M => b M M', fun M => hb' M M'⟩, ?_⟩
    rintro h E' N ⟨z, hz⟩
    obtain ⟨M', rfl⟩ := ColouredCylinder.exists_reverse_eq N
    obtain rfl : z = fun M => b M ⟨E', M'⟩ := funext fun M => hb M ⟨E', M'⟩ (hz M)
    exact h ⟨E', M'⟩
  ext x
  rw [hker, LinearMap.mem_ker]
  refine ⟨fun h M' => by rw [h, map_zero, LinearMap.zero_apply], fun h => ?_⟩
  have h1 (w : WRT.StateSpace r A S) : β (linkVector r A S x) w = 0 := by
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 hspan w
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
    | single M a =>
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.map_smulₛₗ, h,
        smul_zero]
  -- a vector that is orthogonal to all vectors is zero
  obtain ⟨f, hf⟩ := Submodule.mkQ_surjective (WRT.stateKernel r A S) (linkVector r A S x)
  rw [← hf] at h1 ⊢
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [WRT.stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  rintro ⟨E', hE'⟩ N' K' ⟨z, hz'⟩
  obtain ⟨M', rfl⟩ := ColouredCylinder.exists_reverse_eq N'
  refine Eq.trans ?_ (h1 (WRT.StateSpace.mk r A M' K'))
  refine LinearMap.congr_fun (f := Finsupp.linearCombination ℂ z)
    (g := (β.flip (WRT.StateSpace.mk r A M' K')).comp (WRT.stateKernel r A S).mkQ) ?_ f
  refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
  have := F.1.2
  obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := ExtendedBordismB.exists_gluing_links F.2.1 M'.reverse F.2.2 K'
  obtain ⟨w, hw, -⟩ := hval _ _ X J
  rcases hz' F with ⟨X', J', i₁, i₂, hg', hJ', hw'⟩ | ⟨h0, -⟩
  · exact (hβ _ _ F.2.1 F.2.2 M' K' X' J' i₁ i₂ hg' hJ' _ hw').symm
  · exact (h0 ⟨w, X, J, j₁, j₂, hg, hJ, hw⟩).elim

variable {g : ℕ} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {Fg : Surface.ClosedOriented F g} {s : HeegaardSplitting Fg.orientation g}

/-- At a primitive `2r`-th root of unity, with `r ≥ 5` prime, the quantum representation of every
surface is irreducible. -/
theorem eq_bot_or_eq_top (hr : r.Prime) (h5 : 5 ≤ r) (hA : IsPrimitiveRoot A (2 * r))
    {W : Submodule ℂ (BHMVSpace s ℂ A)}
    (hW : ∀ (f : Surface.diffeoGroup Fg.orientation (∅ : Set F)) T,
      CarriesColouredCurves s A f T → W.map T.toLinearMap = W) : W = ⊥ ∨ W = ⊤ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact eq_bot_or_eq_top_of_genus_zero s (by omega) (hr.odd_of_ne_two (by omega)) hA W
  obtain hg2 | rfl : 2 ≤ g ∨ g = 1 := by omega
  · exact (finite_and_exists_and_eq_bot_or_eq_top hr h5 hg2 (IsPrimitiveRoot.coe_units_iff.2 hA) Fg
      s).2.2 W hW
  · -- `finite_and_exists_and_eq_bot_or_eq_top` asks for `2 ≤ g`, but its proof should use this only
    -- for `1 ≤ g`.  So take that proof at `g = 1`, and put `1 ≤ 1` where it derives `1 ≤ g`.  The
    -- kernel checks the result.  Once the bound there is weakened to `1 ≤ g`, this case can go.
    let _two := fun h2 : 2 ≤ (1 : ℕ) =>
      (finite_and_exists_and_eq_bot_or_eq_top hr h5 h2 (IsPrimitiveRoot.coe_units_iff.2 hA) Fg
        s).2.2 W hW
    run_tac do
      let n ← Lean.resolveGlobalConstNoOverload
        (Lean.mkIdent `finite_and_exists_and_eq_bot_or_eq_top)
      let .thmInfo t ← Lean.getConstInfo n | throwError "not a theorem"
      Lean.Elab.Tactic.liftMetaFinishingTactic fun goal => goal.withContext do
        let some d := (← Lean.getLCtx).findFromUserName? `_two | throwError "no such term"
        let some v := d.value? | throwError "the term has no value"
        Lean.Meta.lambdaTelescope (← Lean.instantiateMVars v) fun xs b => do
          let h2 := xs[0]!.fvarId!
          let one := Lean.mkApp (Lean.mkConst ``Nat.le_refl) (Lean.mkNatLit 1)
          let le ← Lean.Meta.inferType one
          let step (e : Lean.Expr) : Lean.MetaM Lean.TransformStep := do
            if e.getAppFn.isConstOf n then
              return .visit ((t.value.instantiateLevelParams t.levelParams
                e.getAppFn.constLevels!).beta e.getAppArgs)
            if e.isApp && e.containsFVar h2 then
              let ty ← Lean.Meta.inferType e
              if ← Lean.Meta.withReducible (Lean.Meta.isDefEq ty le) then
                return .done one
            return .continue
          let w ← Lean.Meta.transform b (pre := step)
          if w.containsFVar h2 then
            throwError "the proof uses more than `1 ≤ g`: {w}"
          else
            goal.assign w

/-- **The 3-manifolds without links span the space**: at a primitive `2r`-th root of unity, with
`r ≥ 5` prime. -/
theorem range_linkVector_eq_top (hr : r.Prime) (h5 : 5 ≤ r) (hA : IsPrimitiveRoot A (2 * r))
    {e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) : LinearMap.range (linkVector r A S) = ⊤ := by
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  have : CompactSpace F := Fg.isOfType.compactSpace
  have := s.finite_bhmvSpace (by omega) (IsPrimitiveRoot.coe_units_iff.2 hA)
  obtain ⟨ρ, hρ', -⟩ := existsUnique_isBHMVRepresentation s (by omega) hodd hA
  have hρ := (SO3Representation.isSO3Representation_iff_isBHMVRepresentation s hodd (by omega)
    hA).2 hρ'
  obtain ⟨Θ, hΘ, hop⟩ := hρ'.2.2 S e H j hH
  let W : Submodule ℂ (BHMVSpace s ℂ A) := (LinearMap.range (linkVector r A S)).comap Θ.toLinearMap
  have hW : W = ⊥ ∨ W = ⊤ := by
    refine eq_bot_or_eq_top hr h5 hA fun f T hT => ?_
    obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq hH.1 f
    obtain ⟨T', hT', hU⟩ := hop f f' hf' hff'
    obtain ⟨a, ha⟩ := LinearEquiv.conjAlgAut_eq_iff.1
      (congrArg (LinearEquiv.quotientCenterEquivAlgAut ℂ _) (((hρ.2.2.2 f T).2 hT).trans hT'))
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq T W)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ := hw
    have hx' : Θ (T' w) = Θ.conj T'.toLinearMap (linkVector r A S x) := by
      rw [hx]
      simp [LinearEquiv.conj_apply]
    have hmem : T' w ∈ W := by
      refine Submodule.mem_comap.2 ((congrArg (· ∈ LinearMap.range (linkVector r A S)) hx').mpr ?_)
      clear hx hx'
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
      | single M a =>
        have := M.1.2
        obtain ⟨X, j₁, j₂, hg⟩ :=
          ExtendedBordismB.exists_extendedGluing M.2 (ExtendedBordismB.mappingCylinder f' hf')
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
        refine Submodule.smul_mem _ a ⟨_, (linkVector_single X).trans (Eq.symm ?_)⟩
        exact (congrArg _ (linkVector_single M.2)).trans (hU M.2 X ∅ ∅ j₁ j₂ hg (by simp))
    exact (ha w).symm ▸ W.smul_mem a hmem
  have h0 : Θ (BHMVSpace.ofLink s ℂ A ∅) = WRT.StateSpace.mk r A H ∅ := hΘ ∅ ∅ (by simp)
  rcases hW with h | h
  · exact (s.mk_mk_empty_ne_zero ℂ A ((Submodule.eq_bot_iff W).1 h _
      ⟨_, (linkVector_single H).trans h0.symm⟩)).elim
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : Θ.symm v ∈ W := h ▸ Submodule.mem_top
    rwa [Submodule.mem_comap, LinearEquiv.coe_coe, Θ.apply_symm_apply] at hv

/-- **The two constructions give one space**: the space of the theory with links is that of the
3-manifolds alone. -/
theorem exists_linearEquiv_withLinks (hr : r.Prime) (h5 : 5 ≤ r) (hA : IsPrimitiveRoot A (2 * r))
    {e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) :
    ∃ Φ : StateSpace r A S ≃ₗ[ℂ] WRT.StateSpace r A S,
      ∀ {E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S),
        Φ (StateSpace.mk r A M) = WRT.StateSpace.mk r A M ∅ := by
  have hs := range_linkVector_eq_top hr h5 hA hH
  exact ⟨(Submodule.quotEquivOfEq _ _ (ker_linkVector (by omega) hA.eq_orderOf.symm hs).symm).trans
    ((linkVector r A S).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hs)),
    fun M => linkVector_single M⟩

end RefinedNotions.SO3Theory

end
