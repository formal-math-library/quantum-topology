/-
Tests for locally flat embeddings relative to a boundary.
-/
import Canon.Topology.Knot.Concordance.TopologicallySlice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for `IsLocallyFlatEmbedding`

The model half-plane in the closed half-space is locally flat relative to the bounding
hyperplane, and the plane of the first two coordinates of `ℝ⁴` is locally flat with empty
boundary.  A point of `ℝ⁴` is not locally flat, and the half-plane is not locally flat when the
whole half-space is declared to be the boundary.
-/

open Set Real Topology

namespace LocallyFlatEmbeddingSanity

/-- The model half-space `ℝ³ × [0,∞)`. -/
abbrev HalfSpace := {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3}

/-- The model half-plane `ℝ × 0 × 0 × [0,∞)` in the half-space. -/
abbrev HalfPlane := {v : HalfSpace // v.1 1 = 0 ∧ v.1 2 = 0}

/-- A vector of `ℝ⁴` from its coordinates. -/
noncomputable def vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![a, b, c, d]

/-- A vector of `ℝ⁴` depends continuously on its coordinates. -/
lemma continuous_vec4 {Y : Type*} [TopologicalSpace Y] {f g k l : Y → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) (hl : Continuous l) :
    Continuous fun y => vec4 (f y) (g y) (k y) (l y) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hk
  · exact hl

/-- The chart of the whole space carries the points of a subset onto that subset. -/
lemma image_univ_homeomorph {X : Type*} [TopologicalSpace X] (K : Set X) :
    (Homeomorph.Set.univ X) '' {u | (u : X) ∈ K} = K := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hw
    exact ⟨⟨w, mem_univ w⟩, hw, rfl⟩

/-- The open set `{v 3 > 0}` of the half-space. -/
def posSet : Set HalfSpace := {v | 0 < v.1 3}

/-- The log chart `v ↦ (v 0, log (v 3), v 1, v 2)` of `{v 3 > 0}` onto `ℝ⁴`. -/
noncomputable def logChart : posSet ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun u := vec4 (u.1.1 0) (Real.log (u.1.1 3)) (u.1.1 1) (u.1.1 2)
  invFun w := ⟨⟨vec4 (w 0) (w 2) (w 3) (Real.exp (w 1)), (Real.exp_pos (w 1)).le⟩,
    Real.exp_pos (w 1)⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact Real.exp_log u.2
  right_inv w := by
    ext i
    fin_cases i
    · rfl
    · exact Real.log_exp (w 1)
    · rfl
    · rfl
  continuous_toFun := continuous_vec4 (by fun_prop)
    (Continuous.log (by fun_prop) fun u => (show (0 : ℝ) < (u : HalfSpace).1 3 from u.2).ne')
    (by fun_prop) (by fun_prop)
  continuous_invFun :=
    ((continuous_vec4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _).subtype_mk _

/-- The model half-plane is locally flat in the model half-space relative to the boundary
hyperplane `{v 3 = 0}`: the half-space chart at points of the boundary, the log chart off it. -/
theorem isLocallyFlatEmbedding_halfPlane :
    IsLocallyFlatEmbedding {v : HalfSpace | v.1 3 = 0} (Subtype.val : HalfPlane → HalfSpace) := by
  refine ⟨IsEmbedding.subtypeVal, fun p _ => ⟨fun hpB => ?_, fun _ => ?_⟩⟩
  · have hp : p.1 3 ≠ 0 := hpB
    refine ⟨posSet, isOpen_lt continuous_const (by fun_prop), lt_of_le_of_ne p.2 hp.symm,
      logChart, ?_⟩
    rw [Homeomorph.image_eq_preimage_symm]
    ext w
    rw [mem_preimage, mem_ofPred_eq, Subtype.range_coe_subtype]
    exact Iff.rfl
  · exact ⟨univ, isOpen_univ, mem_univ _, Homeomorph.Set.univ HalfSpace,
      by rw [image_univ_homeomorph, Subtype.range_coe_subtype], image_univ_homeomorph _⟩

/-- The plane `ℝ² × 0` of `ℝ⁴` is locally flat, with empty boundary: the print's model. -/
theorem isLocallyFlatEmbedding_plane :
    IsLocallyFlatEmbedding (∅ : Set (EuclideanSpace ℝ (Fin 4)))
      (fun v : EuclideanSpace ℝ (Fin 2) => (WithLp.toLp 2 ![v 0, v 1, 0, 0] :
        EuclideanSpace ℝ (Fin 4))) := by
  have hf : Continuous fun w : EuclideanSpace ℝ (Fin 4) =>
      (WithLp.toLp 2 ![w 0, w 1] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
  have hemb := Function.LeftInverse.isEmbedding (f := fun w : EuclideanSpace ℝ (Fin 4) =>
      (WithLp.toLp 2 ![w 0, w 1] : EuclideanSpace ℝ (Fin 2)))
    (g := fun v : EuclideanSpace ℝ (Fin 2) => vec4 (v 0) (v 1) 0 0)
    (fun v => by ext i; fin_cases i <;> rfl) hf
    (continuous_vec4 (by fun_prop) (by fun_prop) continuous_const continuous_const)
  refine ⟨hemb, fun p _ => ⟨fun _ => ⟨univ, isOpen_univ, mem_univ _,
    Homeomorph.Set.univ _, ?_⟩, fun h => absurd h (notMem_empty p)⟩⟩
  rw [image_univ_homeomorph]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h2, h3⟩
    refine ⟨WithLp.toLp 2 ![w 0, w 1], ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm

/-- A point of `ℝ⁴` is not locally flat: a chart would carry one point onto a plane. -/
theorem not_isLocallyFlatEmbedding_point :
    ¬ IsLocallyFlatEmbedding (∅ : Set (EuclideanSpace ℝ (Fin 4)))
      (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin 4))) := by
  rintro ⟨-, h⟩
  obtain ⟨U, -, -, e, he⟩ := (h 0 ⟨(), rfl⟩).1 (notMem_empty 0)
  have hs : ({u : U | (u : EuclideanSpace ℝ (Fin 4)) ∈
      range fun _ : Unit => (0 : EuclideanSpace ℝ (Fin 4))}).Subsingleton := by
    rintro u ⟨y, hy⟩ u' ⟨y', hy'⟩
    exact Subtype.ext (hy.symm.trans hy')
  have hsub := hs.image e
  rw [he] at hsub
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
    (hsub (show vec4 1 0 0 0 ∈ _ from ⟨rfl, rfl⟩) (show vec4 0 0 0 0 ∈ _ from ⟨rfl, rfl⟩))
  exact one_ne_zero (h1 : (1 : ℝ) = 0)

/-- A locally flat embedding is a topological embedding. -/
theorem isLocallyFlatEmbedding_isEmbedding {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {B : Set X} {ι : S → X} (h : IsLocallyFlatEmbedding B ι) : IsEmbedding ι :=
  h.1

/-- T7. With the whole half-space declared boundary the half-plane is not locally flat: a
half-space chart carries `U ∩ B = U` onto all of the half-space, not onto `{v 3 = 0}`. -/
theorem not_isLocallyFlatEmbedding_halfPlane_univ :
    ¬ IsLocallyFlatEmbedding (univ : Set HalfSpace) (Subtype.val : HalfPlane → HalfSpace) := by
  rintro ⟨-, h⟩
  let p0 : HalfPlane := ⟨⟨vec4 0 0 0 0, le_rfl⟩, rfl, rfl⟩
  obtain ⟨U, -, -, e, -, hB⟩ := (h p0.1 ⟨p0, rfl⟩).2 (mem_univ _)
  have hq : (⟨vec4 0 0 0 1, zero_le_one⟩ : HalfSpace) ∈ e '' {u : U | (u : HalfSpace) ∈ univ} :=
    ⟨e.symm _, mem_univ _, e.apply_symm_apply _⟩
  rw [hB] at hq
  exact one_ne_zero (hq : (1 : ℝ) = 0)

/-- The log chart at `(1, 2, 3, e⁴)`, where `0 < v 3`, is `(1, 4, 2, 3)`; the fallback
`(v 0, 0, v 1, v 2)` reads `0` in place of `4`. -/
theorem logChart_vec4_exp :
    logChart ⟨⟨vec4 1 2 3 (Real.exp 4), (Real.exp_pos 4).le⟩, Real.exp_pos 4⟩ = vec4 1 4 2 3 := by
  ext i
  fin_cases i
  · rfl
  · exact Real.log_exp 4
  · rfl
  · rfl


end LocallyFlatEmbeddingSanity
