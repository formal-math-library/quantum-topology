/-
The moduli space and connection for the group SU(1).
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.QuantumRep.SUnRankOne
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.Surface.ExtensionAut.Sanity
import Canon.Surface.PuncturedExtension.Sanity

/-!
# Witnesses for `n = 1`

For `n = 1` the moduli space is one irreducible point and its prequantum bundle is the unit circle:
a section of the `k`-th power is determined by its value at one point, every section is holomorphic
and the zero operators induce the connection of the projectivised bundle, whose flat line is unique.

## Main definitions

* `QuantumRep.SUn.RankOne.quantumModuli`: the prequantised moduli space for `(g, n) = (2, 1)`.

## Main results

* `QuantumRep.SUn.RankOne.exists_marking_disc_induces`: markings that fit the orientation and let
  every mapping class act.
* `QuantumRep.SUn.RankOne.isCovariantConstant_translate`: for `n = 1` translations keep families
  flat.
-/

noncomputable section

namespace QuantumRep.SUn.RankOne

open FlatConnection Matrix
open scoped Manifold ContDiff MatrixGroups

attribute [local instance] finrank_real_complex_fact'

variable {g : ℕ} {d : ZMod 1} (Q : QuantumModuli g 1 d) {k : ℕ+}

/-- Translation by every automorphism, with every lift, keeps the covariantly constant families. -/
theorem isCovariantConstant_translate
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    (hT : Q.IsCovariantConstant k (zeroOperator Q)
      (isProjectiveHitchinConnection_zero Q k).toIsHitchinOperator T)
    (α : SurfaceGroupExtension.centreAut g) (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    Q.IsCovariantConstant k (zeroOperator Q)
      (isProjectiveHitchinConnection_zero Q k).toIsHitchinOperator (Q.translate α Ψ T) := by
  have hfib : ∀ h (hh : IsTeichmullerPoint h),
      Q.translate α Ψ T h ∈ Q.verlindeFibre k h hh ∧ Q.translate α Ψ T h ≠ 0 := fun h hh => by
    have hh' := FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp hh α
    refine ⟨(FurtherTheory.Faithful.comp_symm_mem_verlindeFibre_iff hh hh' Ψ).2 (hT.1 _ hh').1,
      fun h0 => (hT.1 _ hh').2 (funext fun p => ?_)⟩
    have h1 := congrFun h0 (Ψ.restrict p)
    rwa [show Q.translate α Ψ T h (Ψ.restrict p) = T (h.comp α.1.toMonoidHom)
      (Ψ.restrict.symm (Ψ.restrict p)) from rfl, Equiv.symm_apply_apply] at h1
  refine ⟨hfib, fun h h' hh hh' _ => ?_, fun c hc t => ?_⟩
  · obtain ⟨a, -, ha⟩ := exists_eq_smul Q (hfib h hh).1.1 (hfib h' hh').1.1 (hfib h hh).2
      (hfib h' hh').2
    exact ⟨a, ha⟩
  · obtain ⟨a, ha⟩ := hT.2.2 _ (FurtherTheory.Faithful.Marking.isSmoothMarkingCurve_comp hc α) t
    exact ⟨a, fun p => ha (Ψ.restrict.symm p)⟩

/-- All covariantly constant families give one section of the projectivised bundle. -/
theorem flatSections_proportional {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ) →ₗ[ℂ]
          ({p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ)}
    {hu : Q.IsHitchinOperator k u}
    {T T' : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    (hT : Q.IsCovariantConstant k u hu T) (hT' : Q.IsCovariantConstant k u hu T')
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    ∃ a : ℂ, T' h = a • T h :=
  let ⟨a, _, ha⟩ := exists_eq_smul Q (hT.1 h hh).1.1 (hT'.1 h hh).1.1 (hT.1 h hh).2 (hT'.1 h hh).2
  ⟨a, ha⟩

/-- The powers of the unit section are holomorphic, so no fibre of the Verlinde bundle is zero. -/
theorem verlindeFibre_ne_bot (k : ℕ+) (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : quantumModuli.verlindeFibre k h hh ≠ ⊥ := by
  suffices h' : ∃ f ∈ quantumModuli.verlindeFibre k h hh, ∀ r, f r ≠ 0 by
    obtain ⟨f, hf, hne⟩ := h'
    exact fun e => hne (⟨1, mem_overIrreducible 1⟩ : overIrreducible)
      (congrFun ((Submodule.mem_bot ℂ).1 (e ▸ hf)) _)
  induction k using PNat.recOn with
  | one => exact ⟨_, conjCoordinate_mem_verlindeFibre h hh,
      fun r => (map_ne_zero _).2 (Circle.coe_ne_zero r.1)⟩
  | succ k ih =>
    obtain ⟨f, hf, hne⟩ := ih
    exact ⟨_, FurtherTheory.Faithful.mul_mem_verlindeFibre hf
        (conjCoordinate_mem_verlindeFibre h hh),
      fun r => mul_ne_zero (hne r) ((map_ne_zero _).2 (Circle.coe_ne_zero r.1))⟩

section Marking

open Surface.PunctureMarking Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Some marking sends the anticlockwise circle of an oriented disc about the puncture to the
central generator. -/
theorem exists_marking_disc {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 0 < g) (p : S)
    (q : ({p}ᶜ : Set S)) :
    ∃ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))) (δ : Path (c 1) q),
      IsOpenEmbedding D ∧ D 0 = p ∧
        (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0 ∧
        (∀ z, (c z : S) = D (Surface.circlePlane z)) ∧
        μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨D, c, hD, h0, ho, hc⟩ := exists_preservesAt_disc Sg.orientation p
  let δ := PathConnectedSpace.somePath (c 1) q
  obtain ⟨μ, m, hl⟩ := exists_liesOver hg Sg.isOfType p q
  have hz : loopClass c δ ∈ Surface.punctureKernel p q :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  set z : Surface.PuncturedExtension p q := QuotientGroup.mk (loopClass c δ)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre g ^ j = μ z := by
    rw [← Subgroup.mem_zpowers_iff, ← FlatConnection.SUnModuli.Sanity.ker_toSurfaceGroup,
      MonoidHom.mem_ker]
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hz]
    exact map_one m
  obtain ⟨i, hi⟩ : ∃ i : ℤ, μ z ^ i = SurfaceGroupExtension.centre g := by
    obtain ⟨w, hw⟩ := μ.surjective (SurfaceGroupExtension.centre g)
    induction w using QuotientGroup.induction_on with
    | _ y =>
      have hy : y ∈ Surface.punctureKernel p q := by
        rw [mem_punctureKernel]
        refine m.map_eq_one_iff.1 ((hl y).symm.trans ?_)
        rw [hw, FlatConnection.SUnModuli.Sanity.toSurfaceGroup_centre]
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
        (Surface.PuncturedExtension.Sanity.mk_mem_zpowers hD h0 c hc δ hy)
      exact ⟨i, by rw [← map_zpow, hi, hw]⟩
  have hij : j * i = 1 := FlatConnection.SUnModuli.Sanity.centre_zpow_injective g hg
    (by dsimp only; rw [_root_.zpow_mul, hj, hi, zpow_one])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hij with rfl | rfl
  · exact ⟨μ, D, c, δ, hD, h0, ho, hc, by rw [zpow_one] at hj; exact hj.symm⟩
  · obtain ⟨τ, hτ, -⟩ := FlatConnection.SUnModuli.Sanity.exists_centre_inv g
    refine ⟨μ.trans τ, D, c, δ, hD, h0, ho, hc, ?_⟩
    rw [_root_.zpow_neg_one] at hj
    rw [MulEquiv.trans_apply, ← hj, map_inv, hτ, inv_inv]

/-- Such a marking lets every mapping class fixing the puncture induce an automorphism fixing the
central generator. -/
theorem exists_marking_disc_induces {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 0 < g) (p : S)
    (q : ({p}ᶜ : Set S)) :
    ∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      (∃ (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))) (δ : Path (c 1) q),
        IsOpenEmbedding D ∧ D 0 = p ∧
          (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0 ∧
          (∀ z, (c z : S) = D (Surface.circlePlane z)) ∧
          μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g) ∧
        ∀ φ, ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨μ, hμ⟩ := exists_marking_disc Sg hg p q
  obtain ⟨μ₀, m, hl⟩ := exists_liesOver hg Sg.isOfType p q
  refine ⟨μ, hμ, fun φ => ?_⟩
  obtain ⟨α, hα⟩ := Surface.Mod.InducesExtensionAut.exists_induces (Sg := Sg) hl φ
  obtain ⟨D, c, δ, hD, h0, -, hc, e⟩ := hμ
  have hz : loopClass c δ ∈ Surface.punctureKernel p q :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre g ^ j =
      μ₀ (QuotientGroup.mk (loopClass c δ)) := by
    rw [← Subgroup.mem_zpowers_iff, ← FlatConnection.SUnModuli.Sanity.ker_toSurfaceGroup,
      MonoidHom.mem_ker]
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hz]
    exact map_one m
  let τ : MulAut (SurfaceGroupExtension g) := μ₀.symm.trans μ
  have hτ : τ (SurfaceGroupExtension.centre g ^ j) = SurfaceGroupExtension.centre g := by
    rw [hj]
    simpa [τ] using e
  have hfix : (α : MulAut (SurfaceGroupExtension g)) (SurfaceGroupExtension.centre g) =
      SurfaceGroupExtension.centre g := α.2
  have hβ : τ * (α : MulAut (SurfaceGroupExtension g)) * τ⁻¹ ∈
      SurfaceGroupExtension.centreAut g := by
    show τ ((α : MulAut (SurfaceGroupExtension g)) (τ⁻¹ (SurfaceGroupExtension.centre g))) = _
    conv_lhs => rw [← hτ]
    rw [MulAut.inv_apply, MulEquiv.symm_apply_apply, map_zpow, hfix, hτ]
  refine ⟨⟨_, hβ⟩, ?_⟩
  have h := Surface.Mod.InducesExtensionAut.trans_marking (Sg := Sg) τ
    (β := ⟨_, hβ⟩) rfl hα
  rwa [show μ₀.trans τ = μ from MulEquiv.ext fun x => by simp [τ]] at h

end Marking

end QuantumRep.SUn.RankOne

end
