import Canon.TangleGeneral.Higher.Proofs.Box.Graph
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SaddleGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The families of graphs of small saddles and their critical points

The graph of a small saddle is a graph over its moving plane on all of it.  The vectors with
vanishing rows and their complement for the Hessian at the centre span the plane, and as the
Hessians have opposite signs on the two at every point, the centre is the only critical point of
the height.  A saddle is thin in boxes when inside them it meets intervals only where its height
has a differential along the planes which allows the cut.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.toGraph`: the family of graphs.
* `TangleGeneral.Higher.SaddleGraph.spatial`: the saddle over a map of vertices.
* `TangleGeneral.Higher.SaddleGraph.IsThin`: saddles whose boxes cut them well.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isCompl_others_negatives`: the two spaces span the plane.
* `TangleGeneral.Higher.SaddleGraph.fderiv_height_eq_zero_iff`: **the only critical point.**
* `TangleGeneral.Higher.SaddleGraph.tangentMap_toGraph`: the differentials of the family.
-/

open Set Function HigherBord Module
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The last unit vector has no coordinates along a horizontal frame. -/
theorem leftInverse_lastUnit_of_last {m k n : ℕ}
    {L : (Fin m → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (h : ∀ v, L v (Fin.last (k + n)) = 0) :
    leftInverse L (lastUnit k n) = 0 := by
  have hp : pairing L (lastUnit k n) = 0 := by
    funext i
    simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases eq_or_ne r (Fin.last (k + n) : Fin (k + (n + 1))) with rfl | hr
    · rw [h, zero_mul]
    · simp [lastUnit, hr]
  simp [leftInverse, hp]

namespace SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l)

/-- The heights are smooth along the planes. -/
theorem contDiff_height (s : ExtSimplex l) : ContDiff ℝ ∞ (Γ.height s) := by
  have h : Γ.height s = fun v ↦ Γ.rest v (toSimplex s.1) (Fin.last (k + n)) := by
    funext v
    simp [height, toSimplex_val]
  rw [h]
  exact ((contDiff_apply ℝ ℝ (Fin.last (k + n))).comp
    (Γ.contDiff_rest.comp (contDiff_id.prodMk contDiff_const)) :)

/-- Their differentials vanish at the centres. -/
theorem fderiv_height_zero (s : ExtSimplex l) : fderiv ℝ (Γ.height s) 0 = 0 :=
  Γ.fderiv_last_zero s

/-- The Hessians are symmetric. -/
theorem hessian_symm (s : ExtSimplex l) (v a b : Fin (n + 1) → ℝ) :
    Γ.hessian s v a b = Γ.hessian s v b a :=
  ((Γ.contDiff_height s).contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.2 le_top)).eq a b

/-- **The vectors with vanishing rows and their complement span the plane.** -/
theorem isCompl_others_negatives (s : ExtSimplex l) : IsCompl (Γ.others s) (Γ.negatives s) := by
  have hbot : Γ.others s ⊓ Γ.negatives s = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz ↦
    by_contra fun h ↦ (Γ.hessian_pos s 0 z h hz.1).ne' (hz.2 z hz.1)
  refine ⟨disjoint_iff.2 hbot, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  let H : (Fin (n + 1) → ℝ) →ₗ[ℝ] Module.Dual ℝ (Γ.others s) :=
    { toFun := fun z ↦ (Γ.hessian s 0 z).toLinearMap.domRestrict (Γ.others s)
      map_add' := fun a b ↦ by ext y; simp
      map_smul' := fun a z ↦ by ext y; simp }
  have hker : LinearMap.ker H ≤ Γ.negatives s := fun z hz y hy ↦
    LinearMap.congr_fun (hz : H z = 0) ⟨y, hy⟩
  have h₁ := H.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range H).finrank_le
  have h₃ := Submodule.finrank_mono hker
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (Γ.others s) (Γ.negatives s)
  have h₅ := (Γ.others s ⊔ Γ.negatives s).finrank_le
  rw [hbot, finrank_bot, add_zero] at h₄
  rw [Subspace.dual_finrank_eq] at h₂
  omega

/-- **The centre is the only critical point of the height.** -/
theorem fderiv_height_eq_zero_iff (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (Γ.height s) v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ by_contra fun hne ↦ ?_, fun hv ↦ hv ▸ Γ.fderiv_height_zero s⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((Γ.isCompl_others_negatives s).sup_eq_top ▸ Submodule.mem_top (x := v))
  set g : ℝ → ℝ := fun t ↦ fderiv ℝ (Γ.height s) (t • (a + b)) (a - b)
  have hg : ∀ t, HasDerivAt g (Γ.hessian s (t • (a + b)) (a + b) (a - b)) t := fun t ↦ by
    have h := (((Γ.contDiff_height s).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
      ).differentiable one_ne_zero (t • (a + b))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id (𝕜 := ℝ) t).smul_const (a + b))
    rw [one_smul] at h
    refine (h.clm_apply (hasDerivAt_const (𝕜 := ℝ) t (a - b))).congr_deriv ?_
    simp [hessian]
  have hpos : ∀ t : ℝ, 0 < Γ.hessian s (t • (a + b)) (a + b) (a - b) := fun t ↦ by
    set B := Γ.hessian s (t • (a + b))
    have he : B (a + b) (a - b) = B a a - B b b := by
      have := Γ.hessian_symm s (t • (a + b)) a b
      simp only [map_add, map_sub, add_apply]
      linarith
    rw [he]
    have h₁ : a ≠ 0 → 0 < B a a := fun h ↦ Γ.hessian_pos s _ a h ha
    have h₂ : b ≠ 0 → B b b < 0 := fun h ↦ Γ.hessian_neg s _ b h fun y hy ↦ hb y hy
    rcases eq_or_ne a 0 with rfl | h
    · rw [zero_add] at hne
      simpa using h₂ hne
    · rcases eq_or_ne b 0 with rfl | h'
      · simpa using h₁ h
      · linarith [h₁ h, h₂ h']
  have hmono : StrictMono g := strictMono_of_deriv_pos fun t ↦ by
    rw [(hg t).deriv]
    exact hpos t
  have h01 := hmono zero_lt_one
  simp only [g, zero_smul, one_smul, Γ.fderiv_height_zero, hv, zero_apply, lt_self_iff_false]
    at h01

/-- The frames at the projected parameters are smooth. -/
theorem contDiff_frame : ContDiff ℝ ∞ fun y ↦ Γ.frame (toSimplex y) :=
  (contDiff_toSimplex_of_isSmooth Γ.smooth_frame)

/-- So are the centres. -/
theorem contDiff_centre : ContDiff ℝ ∞ fun y ↦ Γ.centre (toSimplex y) :=
  contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (Γ.smooth_centre i))

/-- The coordinates along the planes at the projected parameters are smooth. -/
theorem contDiff_leftInverse_frame : ContDiff ℝ ∞ fun y ↦ leftInverse (Γ.frame (toSimplex y)) :=
  contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.comp (g := leftInverse)
    (f := fun y ↦ Γ.frame (toSimplex y)) y (contDiffAt_leftInverse (Γ.injective_frame _))
    Γ.contDiff_frame.contDiffAt

/-- The coordinates from the centres are smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ fun q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) ↦
    Γ.coord q.1 (toSimplex q.2) :=
  (Γ.contDiff_leftInverse_frame.comp contDiff_snd).clm_apply
    (contDiff_fst.sub (Γ.contDiff_centre.comp contDiff_snd))

/-- The points are smooth. -/
theorem contDiff_point : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    Γ.point q.1 (toSimplex q.2) :=
  ((Γ.contDiff_centre.comp contDiff_snd).add
    ((Γ.contDiff_frame.comp contDiff_snd).clm_apply contDiff_fst)).add Γ.contDiff_rest

/-- **The family of graphs of a saddle.** -/
def toGraph : Graph k (n + 1) l where
  u y := leftInverse (Γ.frame (toSimplex y))
  sheet q := Γ.point (q.1 - leftInverse (Γ.frame (toSimplex q.2)) (Γ.centre (toSimplex q.2)))
    (toSimplex q.2)
  dom := Set.univ
  smooth_u := Γ.contDiff_leftInverse_frame
  isOpen_dom := isOpen_univ
  smooth_sheet := (Γ.contDiff_point.comp ((contDiff_fst.sub
    ((Γ.contDiff_leftInverse_frame.comp contDiff_snd).clm_apply
      (Γ.contDiff_centre.comp contDiff_snd))).prodMk contDiff_snd)).contDiffOn
  pairing q _ := by
    have h := Γ.coord_point (q.1 - leftInverse (Γ.frame (toSimplex q.2))
      (Γ.centre (toSimplex q.2))) (toSimplex q.2)
    rw [coord, map_sub] at h
    exact sub_left_inj.1 h

/-- The coordinates of a position are those from the centre. -/
theorem param_sub_eq_coord (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    (Γ.toGraph.param (w, s.1)).1 - leftInverse (Γ.frame s) (Γ.centre s) = Γ.coord w s := by
  simp [Graph.param, toGraph, coord, toSimplex_val]

/-- **The positions on the graph.** -/
theorem mem_carrier_iff (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    (w, s.1) ∈ Γ.toGraph.carrier ↔ w = Γ.point (Γ.coord w s) s := by
  rw [← Γ.param_sub_eq_coord w s]
  simp [Graph.carrier, Graph.param, toGraph, toSimplex_val]

/-- The differential of the displacements along the plane. -/
def restSlope (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  fderiv ℝ (fun w ↦ Γ.rest w s) v

/-- The displacements are differentiable along the planes. -/
theorem hasFDerivAt_rest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    HasFDerivAt (fun w ↦ Γ.rest w s) (Γ.restSlope v s) v := by
  refine DifferentiableAt.hasFDerivAt ?_
  have h : (fun w ↦ Γ.rest w s) = fun w ↦ Γ.rest w (toSimplex s.1) := by simp [toSimplex_val]
  rw [h]
  exact ((Γ.contDiff_rest.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) v :)

/-- They have no coordinates along the plane. -/
theorem leftInverse_restSlope (v w : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    leftInverse (Γ.frame s) (Γ.restSlope v s w) = 0 := by
  have h := ((leftInverse (Γ.frame s)).hasFDerivAt.comp v (Γ.hasFDerivAt_rest v s))
  have h0 : HasFDerivAt (leftInverse (Γ.frame s) ∘ fun u ↦ Γ.rest u s)
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) v := by
    rw [show leftInverse (Γ.frame s) ∘ (fun u ↦ Γ.rest u s) = fun _ ↦ 0 from
      funext fun u ↦ Γ.leftInverse_rest s u]
    exact hasFDerivAt_const _ _
  exact DFunLike.congr_fun (h.unique h0) w

/-- Their last coordinate is the differential of the height. -/
theorem restSlope_last (v w : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.restSlope v s w (Fin.last (k + n)) = fderiv ℝ (Γ.height s) v w := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
    (Fin.last (k + n))).hasFDerivAt.comp v (Γ.hasFDerivAt_rest v s)
  exact (DFunLike.congr_fun h.fderiv w).symm

/-- **The differentials of the family along the planes.** -/
theorem tangentMap_toGraph (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    Γ.toGraph.tangentMap (Γ.toGraph.param (w, s.1)) =
      Γ.frame s + Γ.restSlope (Γ.coord w s) s := by
  set τ := (Γ.toGraph.param (w, s.1)).1
  have h₁ : HasFDerivAt (fun τ' ↦ Γ.toGraph.sheet (τ', s.1))
      (Γ.toGraph.tangentMap (Γ.toGraph.param (w, s.1))) τ :=
    HasFDerivAt.comp (g := Γ.toGraph.sheet) τ
      ((Γ.toGraph.differentiableAt_sheet (Set.mem_univ _)).hasFDerivAt :
        HasFDerivAt _ (fderiv ℝ Γ.toGraph.sheet (Γ.toGraph.param (w, s.1))) (τ, s.1))
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))
  have hs : HasFDerivAt (fun τ' ↦ τ' - leftInverse (Γ.frame s) (Γ.centre s))
      (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) τ := (hasFDerivAt_id τ).sub_const _
  have hd : HasFDerivAt (fun v ↦ Γ.rest v s) (Γ.restSlope (Γ.coord w s) s)
      (τ - leftInverse (Γ.frame s) (Γ.centre s)) := by
    rw [show τ - leftInverse (Γ.frame s) (Γ.centre s) = Γ.coord w s from
      Γ.param_sub_eq_coord w s]
    exact Γ.hasFDerivAt_rest _ s
  have h₂ : HasFDerivAt (fun τ' ↦ Γ.centre s +
        Γ.frame s (τ' - leftInverse (Γ.frame s) (Γ.centre s)) +
          Γ.rest (τ' - leftInverse (Γ.frame s) (Γ.centre s)) s)
      (Γ.frame s + Γ.restSlope (Γ.coord w s) s) τ :=
    ((((Γ.frame s).hasFDerivAt.comp τ hs).const_add _).add
      (HasFDerivAt.comp (g := fun v ↦ Γ.rest v s) τ hd hs)).congr_fderiv rfl
  refine h₁.unique ?_
  simpa [toGraph, toSimplex_val, point] using h₂

/-- **The saddle over a map of vertices.** -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) : SaddleGraph k n j m where
  centre s := Γ.centre (ExtSimplex.map f s)
  frame s := Γ.frame (ExtSimplex.map f s)
  rest v s := Γ.rest v (ExtSimplex.map f s)
  smooth_centre i := (Γ.smooth_centre i).comp_map f
  smooth_frame := Γ.smooth_frame.comp_map f
  injective_frame _ := Γ.injective_frame _
  frame_last _ := Γ.frame_last _
  exists_row_axis _ := Γ.exists_row_axis _
  contDiff_rest := by
    have h : ∀ y : Fin (m + 1) → ℝ, ExtSimplex.map f (toSimplex y) =
        toSimplex (ExtSimplex.pushforward f (toSimplex y).1) := fun y ↦
      (toSimplex_val (ExtSimplex.map f (toSimplex y))).symm
    simp only [h]
    exact Γ.contDiff_rest.comp (contDiff_fst.prodMk
      ((ExtSimplex.pushforward f).contDiff.comp (contDiff_toSimplex.comp contDiff_snd)))
  leftInverse_rest _ := Γ.leftInverse_rest _
  rest_zero _ := Γ.rest_zero _
  fderiv_last_zero _ := Γ.fderiv_last_zero _
  hessian_pos _ := Γ.hessian_pos _
  hessian_neg _ := Γ.hessian_neg _

/-- **Thin in boxes**: inside them the intervals off the rows are missed, those of the rows are
missed where the height is critical off the rows, and the centre is inside and outside those of
the last coordinate. -/
structure IsThin {K : Fin (k + (n + 1)) → ℕ} (I : ∀ i, IntSimplex (K i) l) : Prop where
  /-- The intervals off the rows are missed. -/
  other_notMem : ∀ s v, (Γ.point v s, s) ∈ boxFamily I →
    ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j → ∀ a,
      ¬ ((I r.castSucc).a a s ≤ Γ.point v s r.castSucc ∧
        Γ.point v s r.castSucc ≤ (I r.castSucc).b a s)
  /-- Those of the rows are missed where the height is critical off the rows. -/
  fold_notMem : ∀ s v, (Γ.point v s, s) ∈ boxFamily I →
    (∀ z ∈ Γ.others s, fderiv ℝ (Γ.height s) v z = 0) →
      ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → ∀ a,
        ¬ ((I r.castSucc).a a s ≤ Γ.point v s r.castSucc ∧
          Γ.point v s r.castSucc ≤ (I r.castSucc).b a s)
  /-- The centres are in the boxes. -/
  centre_mem : ∀ s, (Γ.centre s, s) ∈ boxFamily I
  /-- They are outside the intervals of the last coordinate. -/
  centre_notMem_last : ∀ s a, ¬ ((I (Fin.last (k + n))).a a s ≤ Γ.centre s (Fin.last (k + n)) ∧
    Γ.centre s (Fin.last (k + n)) ≤ (I (Fin.last (k + n))).b a s)

end SaddleGraph

end TangleGeneral.Higher

end
