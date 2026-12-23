import Canon.Lemmas.TangleGeneral.Turn.IndependentLoops
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parameters
import Canon.TangleGeneral.Higher.Proofs.Pairs.RowStarts
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.FlippedMember

/-!
# The components of the parameters over the rows

Paths of frames with the same start which are homotopic as paths of injective maps are joined
among the paths from planes onto the rows, and so is a path with one that has a path of such
starts put before it.  In codimension at least two the injective maps have null loops and the
starts form one component.  In codimension one every loop of injective maps comes from a loop of
starts, and these have two components.  So every path from a plane onto the rows is joined to the
turn of a graph or to this turn reflected in the axis of space.

## Main definitions

* `TangleGeneral.Higher.graphFrames j n`, `flippedFrames j n`: the turn of a graph and the
  reflected one.

## Main results

* `TangleGeneral.Higher.joined_graphFrames_or`: **every path is joined to one of them.**
* `TangleGeneral.Higher.exists_π₀_mk_eq_graphFrames`: **every component of the parameters has a
  constant vertex at one of them.**
-/

open CategoryTheory Function Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Values (graphTurn graphDir injective_graphTurn graphAlong_graphDir
  axisFlip_axisFlip axisFlip_horizontalIncl axisFlip_apply)
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Higher

section General

variable {k n : ℕ} {p : Fin (n + 2)}

/-- A path of frames as a path of injective maps. -/
def CapFrames.injectivePath (f : CapFrames k n) :
    Path (X := InjectiveMaps (n + 1) (k + (n + 1))) ⟨f.1 0, f.2.1 0⟩
      ⟨lastFrame k n, f.2.2.2 ▸ f.2.1 1⟩ where
  toFun t := ⟨f.1 t, f.2.1 t⟩
  continuous_toFun := f.1.continuous.subtype_mk _
  source' := rfl
  target' := Subtype.ext f.2.2.2

/-- The horizontal maps onto the rows. -/
def IsRowStartMap (p : Fin (n + 2))
    (L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) : Prop :=
  (∀ v, L v (Fin.last (k + (n + 1))) = 0) ∧ IsOntoRows p ((horizontal k (n + 1)).comp L)

/-- A family of paths from horizontal maps onto the rows joins its ends. -/
theorem joined_of_family
    (Q : I → I → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (hc : Continuous ↿Q)
    (hinj : ∀ u t, Injective (Q u t)) (h0 : ∀ u, IsRowStartMap p (Q u 0))
    (h1 : ∀ u, Q u 1 = lastFrame k (n + 1)) {f g : RowFrames k (n + 1) p}
    (hf : ∀ t, Q 0 t = f.1.1 t) (hg : ∀ t, Q 1 t = g.1.1 t) : Joined f g := by
  let P : C(I, C(I, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ))) :=
    (⟨↿Q, hc⟩ : C(I × I, _)).curry
  let F : C(I, CapFrames k (n + 1)) :=
    ⟨fun u ↦ ⟨P u, hinj u, (h0 u).1, h1 u⟩, P.continuous.subtype_mk _⟩
  exact ⟨{ toFun := fun u ↦ ⟨F u, (h0 u).2⟩
           continuous_toFun := F.continuous.subtype_mk _
           source' := Subtype.ext (Subtype.ext (ContinuousMap.ext hf))
           target' := Subtype.ext (Subtype.ext (ContinuousMap.ext hg)) }⟩

/-- Every start of parameters over the rows is horizontal and onto them. -/
theorem isRowStartMap_zero (f : RowFrames k (n + 1) p) : IsRowStartMap p (f.1.1 0) :=
  ⟨f.1.2.2.1, f.2⟩

/-- **A path homotopic to another with a path of starts before it is joined to it.** -/
theorem joined_of_homotopic_trans (f g : RowFrames k (n + 1) p)
    (δ : Path (X := InjectiveMaps (n + 2) (k + (n + 2))) ⟨f.1.1 0, f.1.2.1 0⟩
      ⟨g.1.1 0, g.1.2.1 0⟩)
    (hδ : ∀ s, IsRowStartMap p (δ s).1)
    (h : (f.1.injectivePath).Homotopic (δ.trans g.1.injectivePath)) : Joined f g := by
  let T := δ.trans g.1.injectivePath
  let mid : RowFrames k (n + 1) p :=
    ⟨⟨⟨fun t ↦ (T t).1, continuous_subtype_val.comp T.continuous⟩, fun t ↦ (T t).2,
      by simpa using f.1.2.2.1, by simp⟩,
      by
        show IsOntoRows p ((horizontal k (n + 1)).comp (T 0).1)
        rw [T.source]
        exact f.2⟩
  obtain ⟨F⟩ := h
  have hF : Joined f mid := joined_of_family (fun u t ↦ (F (u, t)).1)
    (continuous_subtype_val.comp F.continuous) (fun u t ↦ (F (u, t)).2)
    (fun u ↦ by
      rw [F.source u]
      exact isRowStartMap_zero f)
    (fun u ↦ by rw [F.target u]) (fun t ↦ by rw [F.apply_zero]; rfl)
    (fun t ↦ by rw [F.apply_one]; rfl)
  refine hF.trans (joined_of_family
    (fun u t ↦ (T.extend ((u : ℝ) / 2 + (1 - (u : ℝ) / 2) * t)).1) ?_
    (fun u t ↦ (T.extend _).2) (fun u ↦ ?_) (fun u ↦ ?_) (fun t ↦ ?_) fun t ↦ ?_)
  · exact continuous_subtype_val.comp (T.continuous_extend.comp (by fun_prop))
  · have e : T.extend ((u : ℝ) / 2 + (1 - (u : ℝ) / 2) * (0 : I)) = δ u := by
      have hu : (u : ℝ) / 2 ∈ unitInterval := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      simp only [Set.Icc.coe_zero, mul_zero, add_zero]
      rw [T.extend_apply hu, Path.trans_apply,
        dif_pos (show (u : ℝ) / 2 ≤ 1 / 2 by linarith [u.2.2])]
      exact congrArg δ (Subtype.ext (by simp only; ring))
    rw [e]
    exact hδ u
  · simp [T.extend_one]
  · simp [mid]
  · by_cases ht : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_zero, add_zero]
      have hh : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
      rw [T.extend_apply hh, Path.trans_apply, dif_pos le_rfl]
      simp
    · have hh : (1 / 2 + (1 - 1 / 2) * t : ℝ) ∈ unitInterval :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      have hlt : ¬ (1 / 2 + (1 - 1 / 2) * t : ℝ) ≤ 1 / 2 := by
        have : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        linarith
      simp only [Set.Icc.coe_one]
      rw [T.extend_apply hh, Path.trans_apply, dif_neg hlt]
      exact congrArg (fun s ↦ g.1.1 s) (Subtype.ext (by simp only; ring))

/-- A path of starts from one set as a path of injective maps. -/
theorem exists_path_of_joinedIn {D D₀ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (h : JoinedIn (rowStarts k p) D D₀) {L L₀ : InjectiveMaps (n + 2) (k + (n + 2))}
    (hL : L.1 = (horizontalIncl k (n + 1)).comp D)
    (hL₀ : L₀.1 = (horizontalIncl k (n + 1)).comp D₀) :
    ∃ δ : Path L L₀, ∀ s, IsRowStartMap p (δ s).1 := by
  have hinj : ∀ s, Injective ((horizontalIncl k (n + 1)).comp (h.somePath s)) := fun s ↦
    (LeftInverse.injective (g := horizontal k (n + 1)) horizontal_horizontalIncl).comp
      (h.somePath_mem s).1
  refine ⟨{ toFun := fun s ↦ ⟨(horizontalIncl k (n + 1)).comp (h.somePath s), hinj s⟩
            continuous_toFun :=
              (continuous_const.clm_comp h.somePath.continuous).subtype_mk _
            source' := Subtype.ext (by simp [hL])
            target' := Subtype.ext (by simp [hL₀]) }, fun s ↦ ⟨fun v ↦ horizontalIncl_last _, ?_⟩⟩
  have e : (horizontal k (n + 1)).comp ((horizontalIncl k (n + 1)).comp (h.somePath s)) =
      h.somePath s := ContinuousLinearMap.ext fun v ↦ horizontal_horizontalIncl _
  show IsOntoRows p _
  exact e.symm ▸ (h.somePath_mem s).2

/-- The start of a path from a plane onto the rows is injective and onto them. -/
theorem startDir_mem_rowStarts (f : RowFrames k (n + 1) p) : startDir f.1 ∈ rowStarts k p :=
  ⟨fun v w h ↦ f.1.2.1 0 (by
    rw [← horizontalIncl_comp_startDir, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h]), f.2⟩

/-- **Paths with starts in one component are joined** in codimension at least two. -/
theorem joined_of_joinedIn_startDir (hk : 2 ≤ k) {f g : RowFrames k (n + 1) p}
    (h : JoinedIn (rowStarts k p) (startDir f.1) (startDir g.1)) : Joined f g := by
  obtain ⟨δ, hδ⟩ := exists_path_of_joinedIn h
    (L := ⟨f.1.1 0, f.1.2.1 0⟩) (L₀ := ⟨g.1.1 0, g.1.2.1 0⟩)
    (horizontalIncl_comp_startDir _).symm (horizontalIncl_comp_startDir _).symm
  exact joined_of_homotopic_trans f g δ hδ (InjectiveMaps.homotopic (by omega) _ _)

/-- The horizontal injective maps in codimension one are onto the rows. -/
theorem isRowStartMap_of_horizontal (hk : k = 1) (g : RowFrames k (n + 1) p)
    {L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} (hL : Injective L)
    (h0 : ∀ v, L v (Fin.last (k + (n + 1))) = 0) : IsRowStartMap p L := by
  refine ⟨h0, fun w ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := g.2 w
  have hinj : Injective ((horizontal k (n + 1)).comp L) := fun v v' h ↦ hL (by
    rw [← horizontalIncl_horizontal (h0 v), ← horizontalIncl_horizontal (h0 v')]
    exact congrArg _ h)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((horizontal k (n + 1)).comp L).toLinearMap) (by simp [hk]; omega)).1 hinj
      (startDir g.1 τ)
  exact ⟨v, fun a ha ↦ (congrArg (fun x ↦ readRows p x a) hv).trans (hτ a ha)⟩

/-- **Paths with starts in one component are joined** in codimension one. -/
theorem joined_of_joinedIn_startDir_one (hk : k = 1) {f g : RowFrames k (n + 1) p}
    (h : JoinedIn (rowStarts k p) (startDir f.1) (startDir g.1)) : Joined f g := by
  obtain ⟨δ, hδ⟩ := exists_path_of_joinedIn h
    (L := ⟨f.1.1 0, f.1.2.1 0⟩) (L₀ := ⟨g.1.1 0, g.1.2.1 0⟩)
    (horizontalIncl_comp_startDir _).symm (horizontalIncl_comp_startDir _).symm
  let γf := f.1.injectivePath
  let γg := g.1.injectivePath
  obtain ⟨G, hG, hhom⟩ := InjectiveMaps.exists_horizontal_homotopic (by omega)
    (show k + (n + 2) = (n + 2) + 1 by omega)
    (show ((Fin.last (k + (n + 1)) : Fin (k + (n + 2))) : ℕ) = n + 2 by simp; omega)
    f.1.2.2.1 (γf.trans (γg.symm.trans δ.symm))
  refine joined_of_homotopic_trans f g (G.trans δ) (fun s ↦ ?_)
    (Path.Homotopic.Quotient.exact ?_)
  · rw [Path.trans_apply]
    split_ifs with hs
    · exact isRowStartMap_of_horizontal hk f (G ⟨_, _⟩).2 (hG _)
    · exact hδ _
  · have h' := congrArg (fun z ↦ (z.trans (Path.Homotopic.Quotient.mk δ)).trans
      (Path.Homotopic.Quotient.mk γg)) (Path.Homotopic.Quotient.eq.2 hhom)
    simpa [γf, γg] using h'

end General

/-- **The turn of a graph**, as a path of frames. -/
def graphFrames (j n : ℕ) : CapFrames (j + 1) n :=
  ⟨⟨fun t ↦ graphTurn j n t, by unfold graphTurn; fun_prop⟩, fun t ↦ injective_graphTurn _,
    fun v ↦ by simp [graphTurn, horizontalIncl_last],
    by simp [graphTurn]⟩

/-- **The turn of a graph reflected in the axis of space.** -/
def flippedFrames (j n : ℕ) : CapFrames (j + 1) n :=
  ⟨⟨fun t ↦ (TangleGeneral.Values.axisFlip j).comp (graphTurn j n t),
      by unfold graphTurn; fun_prop⟩,
    fun t v w h ↦ injective_graphTurn _ (by
      simpa using congrArg (TangleGeneral.Values.axisFlip (N := j + 1 + (n + 1)) j) h),
    fun v ↦ by simp [graphTurn, axisFlip_horizontalIncl, horizontalIncl_last],
    ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      simp only [graphTurn, ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply, axisFlip_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · simp [lastFrame]
      · simp [lastFrame, show j + 1 + (i : ℕ) ≠ j by omega]⟩

variable {j n : ℕ} {p : Fin (n + 2)}

/-- The start of the turn of a graph. -/
theorem startDir_graphFrames (j n : ℕ) : startDir (graphFrames j n) = graphDir j n :=
  ContinuousLinearMap.ext fun v ↦ by simp [startDir, graphFrames, graphTurn]

/-- The start of the reflected turn. -/
theorem startDir_flippedFrames (j n : ℕ) :
    startDir (flippedFrames j n) = (TangleGeneral.Values.axisFlip j).comp (graphDir j n) :=
  ContinuousLinearMap.ext fun v ↦ by
    simp [startDir, flippedFrames, graphTurn, axisFlip_horizontalIncl]

/-- The plane of a graph maps onto the rows. -/
theorem isOntoRows_graphDir (j : ℕ) (p : Fin (n + 2)) : IsOntoRows p (graphDir j (n + 1)) := by
  intro w
  refine ⟨fun i ↦ if h : (i : ℕ) + p - n < n + 2 then w ⟨_, h⟩ else 0, fun a ha ↦ ?_⟩
  have h₁ := Fin.le_def.1 ha.1
  have h₂ := ha.2
  rw [readRows_apply ha _ ⟨j + 1 + (n + 1) + a - (p + 1), by omega⟩ (by simp only; omega)]
  have e : (⟨j + 1 + (n + 1) + a - (p + 1) - j, by omega⟩ : Fin (n + 2)) =
      Fin.succ (⟨n + a - p, by omega⟩ : Fin (n + 1)) := Fin.ext (by simp; omega)
  simp only [graphDir, ContinuousLinearMap.pi_apply,
    dif_pos (show j ≤ j + 1 + (n + 1) + a - (p + 1) by omega), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, TangleGeneral.Values.planeTurned, e, Fin.cons_succ]
  rw [dif_pos (show ((Fin.castSucc (⟨n + a - p, by omega⟩ : Fin (n + 1))) : ℕ) + p - n < n + 2 by
    simp; omega)]
  exact congrArg w (Fin.ext (by simp; omega))

/-- Reflecting the axis of space is negating the last coordinate along the plane of a graph. -/
theorem axisFlip_comp_graphDir (j n : ℕ) :
    (TangleGeneral.Values.axisFlip j).comp (graphDir j n) = (graphDir j n).comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (Matrix.diagonal (update (1 : Fin (n + 1) → ℝ) (Fin.last n) (-1))))) := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, axisFlip_apply, graphDir,
    ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  by_cases h : j ≤ (r : ℕ)
  · simp only [dif_pos h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      TangleGeneral.Values.planeTurned, ContinuousLinearMap.pi_apply]
    rcases Fin.eq_zero_or_eq_succ (⟨(r : ℕ) - j, by omega⟩ : Fin (n + 1)) with e | ⟨a, e⟩
    · have hr : (r : ℕ) = j := by have := congrArg Fin.val e; simp at this; omega
      simp [hr, Matrix.mulVec_diagonal]
    · have hr : (r : ℕ) ≠ j := by have := congrArg Fin.val e; simp at this; omega
      simp [e, hr, Matrix.mulVec_diagonal, Fin.castSucc_ne_last]
  · simp [dif_neg h]

/-- The reflected plane maps onto the rows. -/
theorem isOntoRows_axisFlip_graphDir (j : ℕ) (p : Fin (n + 2)) :
    IsOntoRows p ((TangleGeneral.Values.axisFlip j).comp (graphDir j (n + 1))) := by
  intro w
  obtain ⟨τ, hτ⟩ := isOntoRows_graphDir j p w
  refine ⟨τ, fun a ha ↦ ?_⟩
  have h₁ := Fin.le_def.1 ha.1
  have h₂ := ha.2
  rw [← hτ a ha,
    readRows_apply ha _ ⟨j + 1 + (n + 1) + a - (p + 1), by omega⟩ (by simp only; omega),
    readRows_apply ha _ ⟨j + 1 + (n + 1) + a - (p + 1), by omega⟩ (by simp only; omega)]
  simp [axisFlip_apply, show j + 1 + (n + 1) + (a : ℕ) - (p + 1) ≠ j by omega]

variable (j p) in
/-- The turn of a graph from a plane onto the rows. -/
abbrev graphRowFrames : RowFrames (j + 1) (n + 1) p :=
  ⟨graphFrames j (n + 1), startDir_graphFrames j (n + 1) ▸ isOntoRows_graphDir j p⟩

variable (j p) in
/-- The reflected turn from a plane onto the rows. -/
abbrev flippedRowFrames : RowFrames (j + 1) (n + 1) p :=
  ⟨flippedFrames j (n + 1), startDir_flippedFrames j (n + 1) ▸ isOntoRows_axisFlip_graphDir j p⟩

/-- **Every path from a plane onto the rows is joined to the turn of a graph or to the reflected
one.** -/
theorem joined_graphFrames_or (f : RowFrames (j + 1) (n + 1) p) :
    Joined f (graphRowFrames j p) ∨ Joined f (flippedRowFrames j p) := by
  have hf := startDir_mem_rowStarts f
  have hg := startDir_mem_rowStarts (graphRowFrames j p)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have hR : (Matrix.diagonal
        (update (1 : Fin (n + 2) → ℝ) (Fin.last (n + 1)) (-1))).det < 0 := by
      simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
    refine (joinedIn_rowStarts_or (by omega) hf hg hR).imp
      (joined_of_joinedIn_startDir_one (by omega)) fun h ↦
        joined_of_joinedIn_startDir_one (by omega) ?_
    have e : startDir (flippedRowFrames j p).1 = (startDir (graphRowFrames j p).1).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin'
          (Matrix.diagonal (update (1 : Fin (n + 2) → ℝ) (Fin.last (n + 1)) (-1))))) := by
      rw [startDir_flippedFrames, startDir_graphFrames]
      exact axisFlip_comp_graphDir j (n + 1)
    rw [e]
    exact h
  · exact .inl (joined_of_joinedIn_startDir (by omega)
      (joinedIn_rowStarts (by omega) hf hg))

/-- The constant vertex at a path of frames. -/
def rowVertex {k : ℕ} (f : RowFrames k (n + 1) p) :
    (rowFrameSet k (n + 1) p : SSet.{0}) _⦋0⦌ :=
  ⟨(ContinuousMap.const (ExtSimplex 0) f : C(ExtSimplex 0, RowFrames k (n + 1) p)),
    ⟨fun _ ↦ startDir f.1, contDiff_const, fun _ ↦ rfl⟩⟩

/-- **Every component of the parameters has the constant vertex at the turn of a graph or at the
reflected one.** -/
theorem exists_π₀_mk_eq_graphFrames (c : SSet.π₀ (rowFrameSet (j + 1) (n + 1) p : SSet.{0})) :
    c = SSet.π₀.mk (rowVertex (graphRowFrames j p)) ∨
      c = SSet.π₀.mk (rowVertex (flippedRowFrames j p)) := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  let x : C(ExtSimplex 0, RowFrames (j + 1) (n + 1) p) := y.1
  let pt : ExtSimplex 0 := ⟨Pi.single 0 1, by simp⟩
  let f := x pt
  have hy : SSet.π₀.mk y = SSet.π₀.mk (rowVertex f) :=
    congrArg SSet.π₀.mk (Subtype.ext (ContinuousMap.ext fun s ↦
      congrArg x (Subsingleton.elim (α := ExtSimplex 0) s pt)))
  have key : ∀ g, Joined f g → SSet.π₀.mk (rowVertex f) = SSet.π₀.mk (rowVertex g) :=
    fun g h ↦ (hasSmoothing_startDirOn
      (isOpen_setOf_isOntoRows p)).isWeakEquivalence_smoothPart_ι.bijective_mapπ₀.1 (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        exact π₀_mk_vertex_eq_of_joined h)
  exact (joined_graphFrames_or f).imp (fun h ↦ hy.trans (key _ h)) fun h ↦ hy.trans (key _ h)

end TangleGeneral.Higher

end
