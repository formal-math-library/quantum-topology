/-
The embedding of `L²_1` in `L^p` on a closed manifold.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Dimension

/-!
# The embedding of `L²_1` in `L^p` on a closed manifold

On a closed three-manifold the functions of Sobolev class `L²_1` are of class `L⁶`, and so of class
`L^p` for every `p ≤ 6`; on a closed manifold of dimension `n` they are of class `L^p` for every
finite `p` with `-n / p ≤ 1 - n / 2`.  The inclusion is bounded.  Here it is a continuous linear map
from the space of functions of class `L²_1`, recorded with their weak derivatives along a frame, to
the space `L^p`.

## Main definitions

* `Published3.Manifold.frameSobolevToLp he hp hn`: the inclusion of `L²_1` in `L^p`.
-/

open MeasureTheory Set Module Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace Published3.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **embedding of `L²_1` in `L^p`** on a closed manifold `M`, for functions with values in `V`:
the continuous linear map that sends a function of class `L²_1`, recorded with its weak derivatives
along the frame `e`, to its class in `L^p`.  On a three-manifold the exponents are `1 ≤ p ≤ 6`; in
dimension `n` they are the finite `p ≥ 1` whose scaling weight `-n / p` is at most that of `L²_1`,
which is `1 - n / 2`.

See more: bohn-intro-sw-3-manifolds p.42
See more: bohn-intro-sw-3-manifolds p.34
See more: bohn-intro-sw-3-manifolds p.119
See more: bohn-intro-sw-3-manifolds p.118
Convention: the source's case `k₁ = 1`, `p₁ = 2`, `k₂ = 0`, for the trivial bundle with fibre `V`; the space `L²_1` is `Manifold.frameSobolevJets`. -/
def frameSobolevToLp (he : IsLocalFrameOn I E ∞ e univ) {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hn : -(finrank ℝ E / p.toReal) ≤ 1 - finrank ℝ E / 2) :
    ↥(frameSobolevJets V he) →L[ℝ] Lp V p (frameVolume e) :=
  have h := SobolevEmbedding.exists_eLpNorm_fst_le_of_dim (V := V) he hp1.out hp (by linarith)
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun J => MemLp.toLp (fun x => (J.1 x).1) (h.elim fun _ h => (h J).1)
      map_add' := fun J K => by
        refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_add _ _)
        filter_upwards [Lp.coeFn_add J.1 K.1] with x hx
        exact congrArg Prod.fst hx
      map_smul' := fun r J => by
        refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_const_smul r _)
        filter_upwards [Lp.coeFn_smul r J.1] with x hx
        exact congrArg Prod.fst hx }
    (h.elim fun C hC => ⟨C, fun J => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (Lp.eLpNorm_ne_top J.1)) (hC J).2).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      rfl⟩)

end Published3.Manifold
