import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Stretching the vectors of a tangle

Multiplying the vectors of a tangle by a positive number gives an isotopic tangle with the same
points and the same signed ends.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Bundle

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed point with its vector multiplied by a number. -/
def scalePoint (k : ℝ) (q : FramedPoint F) : FramedPoint F := ⟨q.proj, k • q.2⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
@[simp] lemma proj_scalePoint (k : ℝ) (q : FramedPoint F) : (scalePoint k q).proj = q.proj := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma vector_scalePoint (k : ℝ) (q : FramedPoint F) :
    (scalePoint k q).vector = k • q.vector := rfl

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- Multiplying the vectors of a smooth family by smooth numbers gives a smooth family. -/
lemma contMDiffWithinAt_smul_framedPoint {f : P → ℝ} {g : P → FramedPoint F} {s : Set P} {t : P}
    (hf : ContMDiffWithinAt I 𝓘(ℝ) ∞ f s t)
    (hg : ContMDiffWithinAt I thickeningModel.tangent ∞ g s t) :
    ContMDiffWithinAt I thickeningModel.tangent ∞
      (fun u => (⟨(g u).proj, f u • (g u).2⟩ : FramedPoint F)) s t := by
  obtain ⟨hp, h2⟩ := Bundle.contMDiffWithinAt_totalSpace.1 hg
  refine Bundle.contMDiffWithinAt_totalSpace.2 ⟨hp, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
    (TangentSpace thickeningModel : F × ℝ → Type _) (g t).proj
  have hev : ∀ᶠ u in 𝓝[s] t, (g u).proj ∈ e.baseSet :=
    hp.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
  refine (hf.smul h2).congr_of_eventuallyEq (hev.mono fun u hu => ?_) ?_
  · exact (e.linear ℝ hu).map_smul _ _
  · exact (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' _)).map_smul _ _

end Smooth

variable {k : ℝ}

/-- A tangle with positively multiplied vectors is a tangle. -/
lemma IsTangleBand.scale {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) (hk : 0 < k) :
    IsTangleBand (fun i t => scalePoint k (loop i t)) fun i t => scalePoint k (arc i t) := by
  have key : ∀ {v : EuclideanSpace ℝ (Fin 2) × ℝ} (q : FramedPoint F),
      LinearIndependent ℝ ![v, q.vector] →
        LinearIndependent ℝ ![v, (scalePoint k q).vector] := fun {v} q hi => by
    have e := hi.units_smul ![1, Units.mk0 _ hk.ne']
    convert e using 1
    funext j
    fin_cases j <;> simp [vector_scalePoint, Units.smul_def]
  refine
    { loops :=
        { smooth := fun i t => ?_
          periodic := fun i t => congrArg (scalePoint k) (h.loops.periodic i t)
          injective := h.loops.injective
          independent := fun i t => key _ (h.loops.independent i t) }
      smooth := fun i t ht => ?_
      injective := h.injective
      disjoint := h.disjoint
      loop_height := h.loop_height
      arc_height := h.arc_height
      loop_interior := h.loop_interior
      arc_interior := h.arc_interior
      end_boundary := h.end_boundary
      transverse := h.transverse
      independent := fun i t ht => key _ (h.independent i t ht)
      vertical := fun i b => ?_
      heights_ne := h.heights_ne }
  · exact contMDiffWithinAt_univ.1 (contMDiffWithinAt_smul_framedPoint contMDiffWithinAt_const
      (h.loops.smooth i t).contMDiffWithinAt)
  · exact contMDiffWithinAt_smul_framedPoint contMDiffWithinAt_const (h.smooth i t ht)
  · obtain ⟨c, hc, e⟩ := h.vertical i b
    refine ⟨k * c, mul_pos hk hc, ?_⟩
    rw [vector_scalePoint, e, Prod.smul_mk, smul_zero, smul_eq_mul]

namespace StatedTangle

/-- The stated tangle with its vectors multiplied by a positive number. -/
def scale (T : StatedTangle F) (hk : 0 < k) : StatedTangle F :=
  ⟨⟨T.numLoops, T.numArcs, fun i t => scalePoint k (T.loop i t),
    fun i t => scalePoint k (T.arc i t), T.isTangleBand.scale hk⟩, T.state⟩

variable (T : StatedTangle F) (hk : 0 < k)

lemma support_scale : (T.scale hk).support = scalePoint k '' T.support := by
  simp only [Tangle.support, scale, image_union, image_iUnion, image_image, ← range_comp]
  rfl

lemma statedEnds_scale : (T.scale hk).statedEnds = T.statedEnds := rfl

/-- The multiplication is an isotopy. -/
theorem isIsotopic_scale : T.IsIsotopic (T.scale hk) := by
  set σ := Real.smoothTransition
  set M : ℝ → ℝ := fun s => 1 + σ s * (k - 1)
  have hM : ContDiff ℝ ∞ M :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hM0 : ∀ s, 0 < M s := fun s => by
    have a := Real.smoothTransition.nonneg s
    show 0 < 1 + σ s * (k - 1)
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one s) with e | e
    · rw [show σ s = 1 from e]
      linarith
    · nlinarith [mul_nonneg a hk.le]
  have hfam : ∀ {γ : ℝ → FramedPoint F} {J : Set ℝ},
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ J →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ => scalePoint (M p.1) (γ p.2)) (univ ×ˢ J) := fun {γ J} hγ p hp =>
    contMDiffWithinAt_smul_framedPoint (f := fun p : ℝ × ℝ => M p.1)
      ((hM.comp contDiff_fst).contMDiff p).contMDiffWithinAt
      ((hγ p.2 hp.2).comp p (contDiff_snd.contMDiff p).contMDiffWithinAt fun q hq => hq.2)
  have hzero : ∀ q : FramedPoint F, scalePoint (M 0) q = q := fun q => by
    show (⟨q.proj, (1 + σ 0 * (k - 1)) • q.2⟩ : FramedPoint F) = q
    simp [σ, Real.smoothTransition.zero]
  have hone : ∀ q : FramedPoint F, scalePoint (M 1) q = scalePoint k q := fun q => by
    show (⟨q.proj, (1 + σ 1 * (k - 1)) • q.2⟩ : FramedPoint F) = _
    simp [σ, Real.smoothTransition.one, scalePoint]
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i p => scalePoint (M p.1) (T.loop i p.2), fun i p => scalePoint (M p.1) (T.arc i p.2),
    fun i => ?_, fun i => hfam (T.isTangleBand.smooth i),
    fun s => T.isTangleBand.scale (hM0 s), fun i t => hzero _, fun i t _ => hzero _,
    fun i t => hone _, fun i t _ => hone _⟩, fun i b => congrArg T.state
        (Prod.ext rfl (Bool.false_xor b))⟩
  rw [← contMDiffOn_univ, ← univ_prod_univ]
  exact hfam (T.isTangleBand.loops.smooth i).contMDiffOn

end StatedTangle

end Canon.Skein

end
