import Canon.TangleGeneral.Higher.Proofs.Members
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Members from turning frames

A turn from a smooth horizontal frame to the frame of the last coordinates determines the
coordinates along the plane: the pairings with the columns of the frame, followed by the inverse
of their Gram map, are a continuous left inverse.

## Main definitions

* `TangleGeneral.Higher.pairing`: the pairings with the columns of a frame.
* `TangleGeneral.Higher.leftInverse`: the left inverse of a frame.
* `TangleGeneral.Higher.Member.ofFrame`: the member of a height and a turning frame.

## Main results

* `TangleGeneral.Higher.leftInverse_apply`: it is a left inverse of an injective frame.
* `TangleGeneral.Higher.continuousAt_leftInverse`: it is continuous at injective frames.
* `TangleGeneral.Higher.Member.lineAt_ofFrame_spatial`: naturality in the simplex.
-/

open HigherBord ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n m N : ℕ}

/-- The pairings with the columns of a frame. -/
def pairing (L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) : (Fin N → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => ∑ i, L (Pi.single j 1) i • ContinuousLinearMap.proj i

/-- Pairing a value of the frame with the values gives the sum of the squares. -/
theorem sum_mul_pairing (L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) (v : Fin m → ℝ) :
    ∑ j, v j * pairing L (L v) j = ∑ i, L v i * L v i := by
  have h : L v = ∑ j, v j • L (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  have h' : ∀ i, L v i = ∑ j, v j * L (Pi.single j 1) i := fun i => by
    simpa using congrFun h i
  calc ∑ j, v j * pairing L (L v) j
      = ∑ i, ∑ j, v j * L (Pi.single j 1) i * L v i := by
        rw [Finset.sum_comm]
        simp [pairing, Finset.mul_sum, mul_assoc]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← h' i]

/-- The Gram map of an injective frame is invertible. -/
theorem isUnit_pairing_comp {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Function.Injective L) :
    IsUnit ((pairing L).comp L) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
  have hinj : Function.Injective ((pairing L).comp L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hL ?_
    have h := sum_mul_pairing L v
    simp only [ContinuousLinearMap.comp_apply] at hv
    simp only [hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    refine (funext fun i => ?_ : L v = L 0)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (L v i)).1 h.symm i
      (Finset.mem_univ i)
    simpa using this
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := ((pairing L).comp L).toLinearMap).1 hinj⟩

/-- The left inverse of a frame. -/
def leftInverse (L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) : (Fin N → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (Ring.inverse ((pairing L).comp L)).comp (pairing L)

/-- **It is a left inverse of an injective frame.** -/
theorem leftInverse_apply {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Function.Injective L)
    (v : Fin m → ℝ) : leftInverse L (L v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_pairing_comp hL)) v

/-- The pairings depend continuously on the frame. -/
theorem continuous_pairing :
    Continuous (pairing : ((Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) → _) := by
  refine continuous_clm_apply.2 fun w => continuous_pi fun j => ?_
  simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  fun_prop

/-- **The left inverse is continuous at injective frames.** -/
theorem continuousAt_leftInverse {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hL : Function.Injective L) : ContinuousAt leftInverse L := by
  obtain ⟨u, hu⟩ := isUnit_pairing_comp hL
  have h : ContinuousAt (fun L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) => (pairing L).comp L) L :=
    (continuous_pairing.clm_comp continuous_id).continuousAt
  have hi : ContinuousAt (fun L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) =>
      Ring.inverse ((pairing L).comp L)) L :=
    ContinuousAt.comp (g := Ring.inverse) (f := fun L => (pairing L).comp L)
      (by rw [← hu]; exact NormedRing.inverse_continuousAt u) h
  exact hi.clm_comp continuous_pairing.continuousAt

variable {l : ℕ}

/-- The projection of a parameter to the extended simplex along the first vertex. -/
def toSimplex (σ : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨σ + Pi.single 0 (1 - ∑ i, σ i), by simp [Finset.sum_add_distrib, Finset.sum_pi_single']⟩

/-- The projection is continuous. -/
theorem continuous_toSimplex : Continuous (toSimplex (l := l)) :=
  ((continuous_id.add ((continuous_single (A := fun _ => ℝ) 0).comp
    (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)))).subtype_mk
      _).congr fun _ => rfl

/-- It fixes the extended simplex. -/
@[simp]
theorem toSimplex_val (s : ExtSimplex l) : toSimplex s.1 = s :=
  Subtype.ext (by simp [toSimplex, s.2])

/-- A horizontal frame is injective. -/
theorem injective_of_horizontalIncl {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (h : Function.Injective ((horizontalIncl k n).comp L)) : Function.Injective L :=
  fun _ _ e => h (congrArg (horizontalIncl k n) e)

/-- **The member of a height and a turning frame.** -/
def Member.ofFrame (dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hdir : ContDiff ℝ ∞ dir) (height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (hheight : ContDiff ℝ ∞ height)
    (turn : C(ExtSimplex l × unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
    (hinj : ∀ q, Function.Injective (turn q))
    (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
    (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n) : Member k n l where
  dir := dir
  along σ := leftInverse (dir (toSimplex σ).1)
  height := height
  turn := turn
  smooth_dir := hdir
  continuous_along := continuous_iff_continuousAt.2 fun σ =>
    ContinuousAt.comp (g := leftInverse) (f := fun σ => dir (toSimplex σ).1)
      (continuousAt_leftInverse (injective_of_horizontalIncl
        (h0 (toSimplex σ) ▸ hinj (toSimplex σ, 0))))
      (hdir.continuous.comp (continuous_subtype_val.comp continuous_toSimplex)).continuousAt
  along_dir s v := by
    rw [toSimplex_val]
    exact leftInverse_apply (injective_of_horizontalIncl (h0 s ▸ hinj (s, 0))) v
  smooth_height := hheight
  continuous_turn := turn.continuous
  injective_turn := hinj
  turn_zero := h0
  turn_one := h1

/-- **The sheared turns of such members commute with maps of vertices.** -/
theorem Member.lineAt_ofFrame_spatial {m : ℕ}
    (dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hdir : ContDiff ℝ ∞ dir) (height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (hheight : ContDiff ℝ ∞ height)
    (turn : C(ExtSimplex l × unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
    (hinj : ∀ q, Function.Injective (turn q))
    (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
    (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n) (f : Fin (m + 1) → Fin (l + 1)) :
    (ofFrame (fun σ => dir (ExtSimplex.pushforward f σ))
        (hdir.comp (ExtSimplex.pushforward f).contDiff)
        (fun q => height (q.1, ExtSimplex.pushforward f q.2))
        (hheight.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)))
        (turn.comp ⟨fun q => (ExtSimplex.map f q.1, q.2),
          ((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd⟩)
        (fun _ => hinj _) (fun s => h0 (ExtSimplex.map f s))
        (fun s => h1 (ExtSimplex.map f s))).lineAt =
      ((ofFrame dir hdir height hheight turn hinj h0 h1).spatial f).lineAt := by
  funext q
  have h : ∀ s : ExtSimplex m, (toSimplex (ExtSimplex.pushforward f s.1)).1 =
      ExtSimplex.pushforward f (toSimplex s.1).1 := fun s => by
    rw [toSimplex_val]
    exact congrArg Subtype.val (toSimplex_val (ExtSimplex.map f s))
  simp only [lineAt]
  show turn _ + _ = turn _ + _
  simp only [ofFrame, spatial, h]
  rfl

end TangleGeneral.Higher
