/-
Translates of a line that a power of its transformation keeps are the line.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.SurgeryClass
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Surface.ConjugacyProblem.Proofs.Double.Loops
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Ends

/-!
# The stabiliser of a line

On a marked surface two powers of an essential simple closed curve are conjugate only by a power
of it, so a translate of a line over it is the line as soon as a non-zero power of the
transformation of the line keeps the translate.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.mem_zpowers_of_conj_zpow`: the fundamental group.
* `NormalSurfaces.Conjugacy.eq_of_zpow_smul_range_eq`: the translates.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff Pointwise
open FundamentalGroup (fromPath)

namespace NormalSurfaces.Conjugacy

/-- **Powers of an essential simple closed curve are conjugate only by a power of it.** -/
theorem MarkedSurface.mem_zpowers_of_conj_zpow {G : ℕ} (M : MarkedSurface G)
    (γ : SimpleClosedCurve (𝓡 2) M.carrier) (hγ : ∀ z, ¬ LoopHomotopic γ.toFun fun _ => z)
    {a : FundamentalGroup M.carrier (γ 0)} {i j : ℤ} (hj : j ≠ 0)
    (h : a * fromPath (Path.Homotopic.Quotient.mk
        (periodLoop γ.contMDiff_toFun.continuous γ.periodic)) ^ j * a⁻¹ =
      fromPath (Path.Homotopic.Quotient.mk
        (periodLoop γ.contMDiff_toFun.continuous γ.periodic)) ^ i) :
    a ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk
      (periodLoop γ.contMDiff_toFun.continuous γ.periodic))) := by
  set ρ := periodLoop γ.contMDiff_toFun.continuous γ.periodic
  set g := fromPath (Path.Homotopic.Quotient.mk ρ)
  obtain ⟨o⟩ := M.nonempty_orientation
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M.carrier
  obtain ⟨_, hpairs⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) o (γ 0)
  have hg : g ≠ 1 := fun e => hγ _ (loopHomotopic_const_of_periodLoop_eq_one _ _ e)
  let S : ClosedOrientedManifold 2 := { carrier := M.carrier, orientation := o }
  have : ConnectedSpace S.carrier := M.isOfType.connectedSpace
  obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S
    (Surface.IsOfType.isSurfaceOfType M.isOfType)
  have hcomm : ∀ c : FundamentalGroup M.carrier (γ 0), Commute c g → c ∈ Subgroup.zpowers g :=
    fun c hc => SimpleClosedCurve.mem_zpowers_of_commute (S := S) M.two_le
      ((homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface G))
      γ ρ (fun _ => rfl) hg hc
  -- the conjugate commutes with the curve, as otherwise the two would be free
  have hc : Commute (a * g * a⁻¹) g := by
    by_contra hn
    have hw : FreeGroup.of (0 : Fin 2) ^ j = FreeGroup.of (1 : Fin 2) ^ i :=
      hpairs _ _ hn (by
      simp only [map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [conj_zpow, h])
    have := congrArg (fun w => (FreeGroup.lift
      (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ))) w).toAdd) hw
    simp at this
    exact hj this
  obtain ⟨m, hm : g ^ m = a * g * a⁻¹⟩ := hcomm _ hc
  have hroot : (a⁻¹ * g * a) ^ m = g := by
    conv_lhs => rw [show a⁻¹ * g * a = a⁻¹ * g * a⁻¹⁻¹ by rw [inv_inv], conj_zpow, hm]
    group
  rcases Int.natAbs_eq_iff.1 (γ.natAbs_eq_one_of_zpow_eq o ρ (fun _ => rfl) hg hroot)
    with rfl | rfl
  · refine hcomm a (mul_inv_eq_iff_eq_mul.1 ?_)
    rw [← hm, Nat.cast_one, zpow_one]
  -- an element that inverts the curve would be an involution
  exfalso
  have hflip : a * g * a⁻¹ = g⁻¹ := by rw [← hm, Nat.cast_one, zpow_neg_one]
  obtain ⟨n, hn : g ^ n = a * a⟩ := hcomm (a * a) (mul_inv_eq_iff_eq_mul.1 (by
    calc a * a * g * (a * a)⁻¹ = a * (a * g * a⁻¹) * a⁻¹ := by group
      _ = a * g⁻¹ * a⁻¹ := by rw [hflip]
      _ = (a * g * a⁻¹)⁻¹ := conj_inv.symm
      _ = g := by rw [hflip, inv_inv]))
  have h2 : g ^ (n + n) = 1 := by
    have h4 : a * g ^ n * a⁻¹ = g ^ (-n) := by rw [← conj_zpow, hflip, inv_zpow, zpow_neg]
    rw [hn, show a * (a * a) * a⁻¹ = a * a by group, ← hn] at h4
    rw [zpow_add]
    nth_rewrite 1 [h4]
    rw [zpow_neg, inv_mul_cancel]
  have := (isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) o (γ 0)).1
  have hn0 : n + n = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right hg).1 h2
  have ha : a = 1 := (pow_eq_one_iff_left (n := 2) two_ne_zero).1 (by
    rw [pow_two, ← hn, show n = 0 by omega, zpow_zero])
  rw [ha, one_mul, inv_one, mul_one] at hflip
  exact hg ((pow_eq_one_iff_left (n := 2) two_ne_zero).1
    (by rw [pow_two]; nth_rewrite 1 [hflip]; exact inv_mul_cancel g))

/-- **A translate of a line which a power of its transformation keeps is the line.** -/
theorem eq_of_zpow_smul_range_eq {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → M.carrier}
    (hp : IsCoveringMap p) (hs : Surjective p) {L : Line p}
    (hL : ∀ z, ¬ LoopHomotopic L.curve.toFun fun _ => z) (d : Canon.deckTransformations p) {j : ℤ}
    (hj : j ≠ 0) (h : L.elt ^ j • (d • L.range) = d • L.range) : d • L.range = L.range := by
  obtain ⟨i, hi⟩ : ∃ i : ℤ, d⁻¹ * L.elt ^ j * d = L.elt ^ i := by
    have hkeep : (d⁻¹ * L.elt ^ j * d) • L.range = L.range := by
      rw [mul_smul, mul_smul, h, inv_smul_smul]
    obtain ⟨t, ht⟩ : (d⁻¹ * L.elt ^ j * d) • L.lift 0 ∈ L.range :=
      hkeep.le (smul_mem_smul_set ⟨0, rfl⟩)
    obtain ⟨m, hm⟩ := L.curve.injective_mod 0 t
      (by rw [← L.proj, ← L.proj, ht]; exact ((d⁻¹ * L.elt ^ j * d).2 _).symm)
    refine ⟨m, eq_of_smul_eq_smul hp (e := L.lift 0) (ht.symm.trans ?_)⟩
    rw [← L.lift_add_int]
    rw [hm]
  have hq := isQuotientCoveringMap_deckTransformations hp hs
  set Φ := hq.fundamentalGroupToMulOpposite (x := L.curve 0) ⟨L.lift 0, L.proj 0⟩
  set ρ := periodLoop L.curve.contMDiff_toFun.continuous L.curve.periodic
  set g := fromPath (Path.Homotopic.Quotient.mk ρ)
  have hg : (Φ g).unop = L.elt := by
    refine eq_of_smul_eq_smul hp (e := L.lift 0)
      ((hq.unop_fundamentalGroupToMulOpposite_smul (e := ⟨L.lift 0, L.proj 0⟩) (γ := g)).trans ?_)
    show hp.liftPath ρ.toContinuousMap (L.lift 0) _ 1 = L.elt • L.lift 0
    rw [← L.add_one, ← (hp.eq_liftPath_iff'
      (Γ := L.lift.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (show ρ.toContinuousMap 0 = p (L.lift 0) by
        rw [Path.coe_toContinuousMap, Path.source, L.proj])).2
      ⟨funext fun t => (L.proj _).trans rfl, rfl⟩, zero_add]
    rfl
  obtain ⟨a, ha⟩ := hq.fundamentalGroupToMulOpposite_surjective (x := L.curve 0)
    ⟨L.lift 0, L.proj 0⟩ (.op d)
  obtain ⟨m, hm : g ^ m = a⟩ := M.mem_zpowers_of_conj_zpow L.curve hL (a := a) (i := i) hj
    (hq.fundamentalGroupToMulOpposite_injective ⟨L.lift 0, L.proj 0⟩
      (MulOpposite.unop_injective (by
        simp only [map_mul, map_inv, map_zpow, ha, MulOpposite.unop_mul, MulOpposite.unop_inv,
          MulOpposite.unop_op, MulOpposite.unop_zpow]
        rw [show (Φ g).unop = L.elt from hg, ← mul_assoc, hi])))
  have hd : d = L.elt ^ m := by
    rw [← MulOpposite.unop_op d, ← ha, ← hm, map_zpow, MulOpposite.unop_zpow, hg]
  rw [hd, L.zpow_smul_range]

end NormalSurfaces.Conjugacy

end
