import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations
import Canon.TangleGeneral.Higher.Proofs.Pairs.Shear
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The parameters of pairs over the labels of caps

The cap of a pair over a plane onto the rows turns as the sheared path of frames, and this is not
a fibration from the parameters of pairs to the labels of caps.  Adjoining a path of labels from
this turn makes it one, with a retraction to the parameters which is a trivial fibration.  A
small change of the starting frame puts any plane onto the rows, so every component of the labels
meets those of pairs, and every label has parameters over it.

## Main definitions

* `TangleGeneral.Higher.pairParameters p`, `pairLabel p`: the parameters with paths and their
  labels.

## Main results

* `TangleGeneral.Higher.exists_joined_rowFrames`: every path of frames is joined to one from a
  plane onto the rows.
* `TangleGeneral.Higher.surjective_mapπ₀_shearedFrames`: every component of labels meets pairs.
* `TangleGeneral.Higher.exists_pairLabel_eq`: every label has parameters over it.
-/

open CategoryTheory Opposite Simplicial HomotopicalAlgebra HigherBord HigherCat
open SSet.modelCategoryQuillen
open TangleGeneral.Glued (withPaths withPathsFst withConstPaths pathEndValue)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **Some change of the starting frame reaches the rows**: every small positive multiple but
finitely many. -/
theorem exists_rowChange (p : Fin (n + 1)) (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    ∃ W : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ), ∀ δ : ℝ, 0 < δ →
      ∃ s, 0 < s ∧ s < δ ∧ IsOntoRows p (L + s • W) := by
  classical
  let W : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
    ∑ a, (ContinuousLinearMap.proj a).smulRight
      (if h : HasRow p a then
        (Pi.single ⟨k + n + a - (p + 1), by have := Fin.le_def.1 h.1; have := h.2; omega⟩ 1 :
          Fin (k + n) → ℝ)
      else 0)
  refine ⟨W, fun δ hδ ↦ ?_⟩
  let T : Module.End ℝ (Fin (n + 1) → ℝ) := ((readRows p).comp L).toLinearMap
  obtain ⟨s, ⟨hs₀, hs₁⟩, hs⟩ := ((Set.Ioo_infinite hδ).sdiff
    (T.finite_hasEigenvalue.preimage neg_injective.injOn)).nonempty
  refine ⟨s, hs₀, hs₁, isOntoRows_iff.2 ⟨1, ?_⟩⟩
  rw [show ((readRows p).comp (L + s • W)).comp
    (1 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) = (readRows p).comp (L + s • W) from rfl]
  set M := (readRows p).comp (L + s • W) + offRows p with hM
  have hW : ∀ (v : Fin (n + 1) → ℝ) a, HasRow p a → readRows p (W v) a = v a := by
    intro v a ha
    have hr : k + n + a - (p + 1) < k + n := by have := Fin.le_def.1 ha.1; have := ha.2; omega
    rw [readRows_apply ha _ ⟨_, hr⟩ (by have := Fin.le_def.1 ha.1; have := ha.2; simp; omega)]
    simp only [W, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ ?_) (by simp)]
    · simp [ha]
    · by_cases hrow : HasRow p b
      · rw [dif_pos hrow, Pi.single_eq_of_ne, mul_zero]
        intro e
        have := congrArg Fin.val e
        have := Fin.le_def.1 ha.1
        have := Fin.le_def.1 hrow.1
        have := ha.2
        have := hrow.2
        exact hb (Fin.ext (by simp only at *; omega))
      · simp [hrow]
  have hinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hne ↦ hs ?_
    show T.HasEigenvalue (-s)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
    funext a
    have h := congrFun hv a
    by_cases ha : HasRow p a
    · simp only [hM, add_apply, Pi.add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add,
        map_smul, Pi.smul_apply, offRows_of_hasRow ha, hW v a ha, smul_eq_mul, add_zero,
        Pi.zero_apply] at h
      show readRows p (L v) a = (-s • v) a
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
      linarith
    · simp only [hM, add_apply, Pi.add_apply, ContinuousLinearMap.comp_apply,
        readRows_of_not_hasRow ha, offRows_of_not_hasRow ha, zero_add, Pi.zero_apply] at h
      show readRows p (L v) a = (-s • v) a
      simp [readRows_of_not_hasRow ha, h]
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective (f := M.toLinearMap).1 hinj⟩

/-- **Every path of frames is joined to one from a plane onto the rows.** -/
theorem exists_joined_rowFrames (f : CapFrames k n) (p : Fin (n + 1)) :
    ∃ g : RowFrames k n p, Joined f g.1 := by
  obtain ⟨W, hW⟩ := exists_rowChange p (startDir f)
  let B := inversesAlong (ContinuousMap.const Unit f) ()
  let w : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := (horizontalIncl k n).comp W
  obtain ⟨s, hs₀, hs, hrow⟩ := hW ((‖B‖ * ‖w‖ + 1)⁻¹) (by positivity)
  have hsmall : ‖B‖ * ‖s • w‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs₀.le]
    have h' := (mul_lt_mul_of_pos_left hs (by positivity : 0 < ‖B‖ * ‖w‖ + 1))
    rw [mul_inv_cancel₀ (by positivity)] at h'
    linarith
  let vec : I × I → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    fun q ↦ f.1 q.2 + ((q.1 : ℝ) * (1 - (q.2 : ℝ))) • (s • w)
  have hc : Continuous vec := (f.1.continuous.comp continuous_snd).add
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).smul continuous_const)
  let P : C(I, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨vec, hc⟩ : C(I × I, _)).curry
  have hspec : ∀ u, (∀ t, Function.Injective (P u t)) ∧
      (∀ v, P u 0 v (Fin.last (k + n)) = 0) ∧ P u 1 = lastFrame k n := fun u ↦ by
    refine ⟨fun t ↦ injective_add_of_norm_lt (f.2.1 t) ?_ (B.norm_coe_le_norm t) hsmall,
      fun v ↦ ?_, ?_⟩
    · rw [abs_of_nonneg (mul_nonneg u.2.1 (sub_nonneg.2 t.2.2))]
      exact mul_le_one₀ u.2.2 (sub_nonneg.2 t.2.2) (by linarith [t.2.1])
    · show vec (u, 0) v (Fin.last (k + n)) = 0
      simp [vec, w, f.2.2.1 v, horizontalIncl_last]
    · show vec (u, 1) = lastFrame k n
      simpa [vec] using f.2.2.2
  let Q : C(I, CapFrames k n) := ⟨fun u ↦ ⟨P u, hspec u⟩, P.continuous.subtype_mk _⟩
  have hend : startDir (Q 1) = startDir f + s • W := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    show horizontal k n (vec (1, 0) v) i = _
    simp [vec, w, startDir, horizontal, horizontalIncl]
  exact ⟨⟨Q 1, show IsOntoRows p (startDir (Q 1)) from hend ▸ hrow⟩,
    ⟨{ toContinuousMap := Q
       source' := Subtype.ext (ContinuousMap.ext fun t ↦ show vec (0, t) = f.1 t by simp [vec])
       target' := rfl }⟩⟩

/-- Joined points are vertices of one component of the families of points. -/
theorem π₀_mk_vertex_eq_of_joined {X : Type} [TopologicalSpace X] {a b : X} (h : Joined a b) :
    SSet.π₀.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop X)
        (ContinuousMap.const (ExtSimplex 0) a : C(ExtSimplex 0, X)) =
      SSet.π₀.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop X)
        (ContinuousMap.const (ExtSimplex 0) b : C(ExtSimplex 0, X)) := by
  let γ := h.somePath
  let e₁ : (ContinuousMap.yonedaPresheaf extSimplexTop X : SSet.{0}) _⦋1⦌ :=
    show C(ExtSimplex 1, X) from ⟨fun s ↦ γ.extend (s.1 1),
      γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hsrc : ∀ z : ExtSimplex 0, (ExtSimplex.map (1 : Fin 2).succAbove z).1 1 = 0 :=
    fun z ↦ ExtSimplex.map_succAbove_val_self (1 : Fin 2) z
  have htgt : ∀ z : ExtSimplex 0, (ExtSimplex.map (0 : Fin 2).succAbove z).1 1 = 1 := fun z ↦ by
    have h : ∑ i : Fin 2, (ExtSimplex.map (0 : Fin 2).succAbove z).1 i = 1 :=
      (ExtSimplex.map (0 : Fin 2).succAbove z).2
    rwa [Fin.sum_univ_two, ExtSimplex.map_succAbove_val_self (0 : Fin 2) z, zero_add] at h
  refine SSet.π₀.sound (SSet.Edge.mk e₁ ?_ ?_)
  · exact ContinuousMap.ext fun z ↦ (congrArg γ.extend (hsrc z)).trans γ.extend_zero
  · exact ContinuousMap.ext fun z ↦ (congrArg γ.extend (htgt z)).trans γ.extend_one

variable (k) in
/-- **The parameters of pairs with paths of labels** from the turns of their caps. -/
abbrev pairParameters (p : Fin (n + 2)) : SSet.{0} :=
  withPaths (shearedFrames (k := k) p)

/-- **The labels at the ends of the paths.** -/
abbrev pairLabel (p : Fin (n + 2)) :
    pairParameters k p ⟶ (smoothFrameSet k (n + 1) : SSet.{0}) :=
  pathEndValue (shearedFrames p)

/-- The parameters with paths form a Kan complex. -/
instance kanComplex_pairParameters (p : Fin (n + 2)) : SSet.KanComplex (pairParameters k p) :=
  Glued.kanComplex_withPaths _

/-- **The labels are a fibration.** -/
instance fibration_pairLabel (p : Fin (n + 2)) : Fibration (pairLabel (k := k) p) :=
  Glued.fibration_pathEndValue _

/-- **Every component of the labels of caps meets the turns of pairs.** -/
theorem surjective_mapπ₀_shearedFrames (p : Fin (n + 2)) :
    Function.Surjective (SSet.mapπ₀ (shearedFrames (k := k) p)) := by
  intro c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  let f : CapFrames k (n + 1) := smoothPoint y ⟨Pi.single 0 1, by simp⟩
  obtain ⟨g, hg⟩ := exists_joined_rowFrames f p
  let x : (rowFrameSet k (n + 1) p : SSet.{0}) _⦋0⦌ :=
    ⟨(ContinuousMap.const (ExtSimplex 0) g : C(ExtSimplex 0, RowFrames k (n + 1) p)),
      ⟨fun _ ↦ startDir g.1, contDiff_const, fun _ ↦ rfl⟩⟩
  let x' : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋0⦌ :=
    ⟨(ContinuousMap.const (ExtSimplex 0) g.1 : C(ExtSimplex 0, CapFrames k (n + 1))),
      ⟨fun _ ↦ startDir g.1, contDiff_const, fun _ ↦ rfl⟩⟩
  refine ⟨SSet.π₀.mk x, (?_ : _ = SSet.π₀.mk x').trans
    (isWeakEquivalence_smoothFrameSet_ι.bijective_mapπ₀.1 ?_)⟩
  · let incl : (rowFrameSet k (n + 1) p : SSet.{0}) ⟶ (smoothFrameSet k (n + 1) : SSet.{0}) :=
      { app := fun L ↦ ↾fun x ↦
          ⟨((⟨Subtype.val, continuous_subtype_val⟩ :
              C(RowFrames k (n + 1) p, CapFrames k (n + 1))).comp (smoothPoint x) :
            C(ExtSimplex L.unop.len, CapFrames k (n + 1))), x.2⟩
        naturality := fun _ _ _ ↦ rfl }
    have h : Canon.IsHomotopic (shearedFrames p) incl := by
      have h : Canon.IsHomotopic (rowShear (k := k) p).map (𝟙 _) :=
        congrArg Bridge.toMappingComponent (rowShear (k := k) p).mk_map
      exact (h.postcomp incl).trans
        (.of_eq (Category.id_comp incl))
    exact (SSet.mapπ₀_mk _ _).trans (h.π₀_mk_eq x)
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine Eq.trans ?_ ((π₀_mk_vertex_eq_of_joined hg).symm.trans ?_)
    · rfl
    · refine congrArg SSet.π₀.mk (ContinuousMap.ext fun s ↦ ?_)
      exact congrArg (smoothPoint y) (Subsingleton.elim _ _)

/-- **Every label has parameters of pairs over it.** -/
theorem exists_pairLabel_eq (p : Fin (n + 2)) (t : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋0⦌) :
    ∃ a, (pairLabel (k := k) p).app (op ⦋0⦌) a = t := by
  obtain ⟨c, hc⟩ := surjective_mapπ₀_shearedFrames (k := k) p (SSet.π₀.mk t)
  obtain ⟨a, -, ha⟩ := DimensionOne.exists_mk_eq_and_app_eq (pairLabel (k := k) p)
    (SSet.mapπ₀ (withConstPaths (shearedFrames p)) c) (by
      rw [← SSet.mapπ₀_comp_apply, Glued.withConstPaths_pathEndValue, hc])
  exact ⟨a, ha⟩

end TangleGeneral.Higher

end
