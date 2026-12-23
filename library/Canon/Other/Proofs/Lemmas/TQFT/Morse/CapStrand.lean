import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Ends
import Canon.Other.Proofs.TQFT.Disc
import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The cap beside a strand

On a disjoint union critical points and Hessians are those of the parts. So the height of the
disc beside the height of the cylinder is an adapted Morse function with one critical point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Canon.Examples.CapStrand

open Canon.Manifold Canon.TQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {a : M → ℝ} {b : M' → ℝ}

theorem isCriticalPoint_inl_iff (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (x : M) : IsCriticalPoint I (Sum.elim a b) (Sum.inl x) ↔ IsCriticalPoint I a x := by
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x) :=
    (ha.sumElim hb).contMDiffAt.mdifferentiableAt (by simp)
  have h : mfderiv I 𝓘(ℝ, ℝ) a x = mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x) := by
    have hc := mfderiv_comp (I' := I) x hF ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) x)
    rw [Sum.elim_comp_inl] at hc
    refine hc.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x))
      (DFunLike.congr_fun (differential_inl (I := I) (M' := M') x) v)
  exact ⟨fun hx ↦ ⟨ha.contMDiffAt.mdifferentiableAt (by simp), h.trans hx.2⟩,
    fun hx ↦ ⟨hF, h.symm.trans hx.2⟩⟩

theorem isCriticalPoint_inr_iff (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (x : M') : IsCriticalPoint I (Sum.elim a b) (Sum.inr x) ↔ IsCriticalPoint I b x := by
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x) :=
    (ha.sumElim hb).contMDiffAt.mdifferentiableAt (by simp)
  have h : mfderiv I 𝓘(ℝ, ℝ) b x = mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x) := by
    have hc := mfderiv_comp (I' := I) x hF ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) x)
    rw [Sum.elim_comp_inr] at hc
    refine hc.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x))
      (DFunLike.congr_fun (differential_inr (I := I) (M := M) x) v)
  exact ⟨fun hx ↦ ⟨hb.contMDiffAt.mdifferentiableAt (by simp), h.trans hx.2⟩,
    fun hx ↦ ⟨hF, h.symm.trans hx.2⟩⟩

theorem isMorseFunction_sumElim (ha : IsMorseFunction I a) (hb : IsMorseFunction I b) :
    IsMorseFunction I (Sum.elim a b) := by
  refine ⟨ha.1.sumElim hb.1, ?_⟩
  rintro (x | x) hx
  · obtain ⟨hi, -, -, hu⟩ := ha.2 x ((isCriticalPoint_inl_iff ha.1 hb.1 x).1 hx)
    have : Nonempty H := nonempty_of_chartedSpace x
    refine ⟨?_, (ha.1.sumElim hb.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun u h ↦ hu u fun v ↦ ?_⟩
    · simpa [ModelWithCorners.IsInteriorPoint, extChartAt, ChartedSpace.sum_chartAt_inl,
          Sum.inl_injective.extend_apply] using hi
    · refine Eq.trans ?_ (h v)
      simp [chartHessian, extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply,
          Function.comp_def]
  · obtain ⟨hi, -, -, hu⟩ := hb.2 x ((isCriticalPoint_inr_iff ha.1 hb.1 x).1 hx)
    have : Nonempty H := nonempty_of_chartedSpace x
    refine ⟨?_, (ha.1.sumElim hb.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun u h ↦ hu u fun v ↦ ?_⟩
    · simpa [ModelWithCorners.IsInteriorPoint, extChartAt, ChartedSpace.sum_chartAt_inr,
          Sum.inr_injective.extend_apply] using hi
    · refine Eq.trans ?_ (h v)
      simp [chartHessian, extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply,
          Function.comp_def]

/-- The height on the cylinder over the circle. -/
def coord (p : Circle × Icc (0 : ℝ) 1) : ℝ := p.2

theorem not_isCriticalPoint_coord (p : Circle × Icc (0 : ℝ) 1) :
    ¬ IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) coord p := fun h => by
  have hc := mfderiv_comp (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ, ℝ)) p
    ((contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (x := p))
  rw [show (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.snd = coord from rfl, mfderiv_snd, h.2] at hc
  exact zero_ne_one (α := ℝ)
    ((DFunLike.congr_fun hc ((0 : TangentSpace (𝓡 1) p.1), (1 : TangentSpace (𝓡∂ 1) p.2))).trans
      (mfderiv_subtypeVal_Icc_one p.2))

theorem isMorseFunction_coord : IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) coord :=
  ⟨contMDiff_subtypeVal_Icc.comp contMDiff_snd, fun p hp => absurd hp (not_isCriticalPoint_coord p)⟩

/-- The cap beside a strand. -/
def capStrand :
    Bordism (circle.disjointUnion circle) ((ClosedOrientedManifold.empty 1).disjointUnion circle) :=
  discTo.sum (Bordism.cylinder (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
    (isOrientationPreserving_id circle.orientation))

theorem exists_morseFunction_capStrand : ∃ f : capStrand.carrier → ℝ,
    IsAdaptedMorseFunction (collarModel 1) f capStrand.inBoundary capStrand.outBoundary ∧
      ∃! x, IsCriticalPoint (collarModel 1) f x := by
  have hd := CollaredDisc.isAdaptedMorseFunction_height_neg_one
  have hu := CollaredDisc.existsUnique_isCriticalPoint_height (c := -1) (by norm_num)
  have hcrit : ∀ p, IsCriticalPoint (collarModel 1) (Sum.elim (CollaredDisc.height (-1)) coord) p →
      ∃ z, p = Sum.inl z ∧ IsCriticalPoint (collarModel 1) (CollaredDisc.height (-1)) z := by
    rintro (z | q) hp
    · exact ⟨z, rfl, (isCriticalPoint_inl_iff hd.isMorse.1 isMorseFunction_coord.1 z).1 hp⟩
    · exact absurd ((isCriticalPoint_inr_iff hd.isMorse.1 isMorseFunction_coord.1 q).1 hp)
        (not_isCriticalPoint_coord q)
  have hin : capStrand.inBoundary =
      Sum.elim (CollaredDisc.height (-1)) coord ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact (hd.preimage_zero.symm.subset ⟨(x, 0), rfl, rfl⟩ :)
      · exact (congrArg coord (cylinderCollarBot_zero x) :)
    · intro hp
      rcases p with z | ⟨x, t⟩
      · obtain ⟨⟨u, s⟩, rfl, h⟩ := hd.preimage_zero.subset hp
        exact ⟨Sum.inl u, congrArg Sum.inl h⟩
      · exact ⟨Sum.inr x, congrArg Sum.inr ((cylinderCollarBot_zero x).trans
          (Prod.ext rfl (Subtype.ext (Eq.symm hp))))⟩
  have hout : capStrand.outBoundary =
      Sum.elim (CollaredDisc.height (-1)) coord ⁻¹' {1} := by
    ext p
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
      · exact (congrArg coord (cylinderCollarTop_zero x) :)
    · intro hp
      rcases p with z | ⟨x, t⟩
      · exact (hd.preimage_one.subset hp).elim
      · exact ⟨Sum.inr x, congrArg Sum.inr ((cylinderCollarTop_zero x).trans
          (Prod.ext rfl (Subtype.ext (Eq.symm hp))))⟩
  refine ⟨Sum.elim (CollaredDisc.height (-1)) coord,
    ⟨isMorseFunction_sumElim hd.isMorse isMorseFunction_coord, ?_, hin.symm, hout.symm,
      capStrand.boundary_eq_union, ?_, ?_, ?_⟩, ?_⟩
  · rintro (z | q)
    exacts [hd.mem_Icc z, q.2.2]
  · refine (hd.finite_criticalPoints.image Sum.inl).subset fun p hp ↦ ?_
    obtain ⟨z, rfl, hz⟩ := hcrit p hp
    exact ⟨z, hz, rfl⟩
  · intro p hp q hq _
    obtain ⟨z, rfl, hz⟩ := hcrit p hp
    obtain ⟨w, rfl, hw⟩ := hcrit q hq
    exact congrArg Sum.inl (hu.unique hz hw)
  · intro p hp
    obtain ⟨z, rfl, hz⟩ := hcrit p hp
    exact hd.criticalValue_mem_Ioo hz
  · obtain ⟨z, hz, huniq⟩ := hu
    refine ⟨Sum.inl z, (isCriticalPoint_inl_iff hd.isMorse.1 isMorseFunction_coord.1 z).2 hz,
      fun p hp ↦ ?_⟩
    obtain ⟨w, rfl, hw⟩ := hcrit p hp
    exact congrArg Sum.inl (huniq w hw)

end Canon.Examples.CapStrand
