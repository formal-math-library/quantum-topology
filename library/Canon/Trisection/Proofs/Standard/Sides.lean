/-
The two sides of the configuration of a diagram with their cut systems.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Trisection.Proofs.Configuration
import Canon.Trisection.Proofs.Standard.SideSystems

/-!
# The sides of a configuration and their cut systems

In a configuration of a diagram either side is the closure of an open side with a collar along
the surface, and the curves of its colour form a maximal cut system of the surface which bounds
discs in it.

## Main definitions and results

* `HandleCalculus.Standard.levelCollar`: the thickened surface as a collar of one side.
* `HandleCalculus.IsLevelConfiguration.isSideCollar`, `…closure_side`.
* `HandleCalculus.Standard.exists_colourVertex`: a colour of a diagram as a maximal cut system.
* `HandleCalculus.IsLevelConfiguration.exists_sideDisc`: its discs.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Canon

namespace Standard

/-- The sign of the heights of the side `a`: they are reversed on the side `0`. -/
def sideSign (a : Fin 2) : ℝ := if a = 0 then -1 else 1

/-- The side sign squares to one. -/
theorem sideSign_mul_self (a : Fin 2) : sideSign a * sideSign a = 1 := by
  unfold sideSign
  split_ifs <;> norm_num

/-- The scaling of the line by the side sign, onto the coordinate line. -/
def heightLine (a : Fin 2) : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (sideSign a) (fun h => by
    simpa [h] using sideSign_mul_self a))).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm |>.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- The coordinate of a scaled height. -/
theorem heightLine_apply (a : Fin 2) (t : ℝ) : heightLine a t 0 = sideSign a * t := rfl

variable {S : Type} {Y : Type*}

/-- The thickened surface as a collar of the side `a`. -/
def levelCollar (c : S × EuclideanSpace ℝ (Fin 1) → Y) (a : Fin 2) (z : S × ℝ) : Y :=
  c (z.1, heightLine a z.2)

/-- The middle of the collar is the surface. -/
theorem levelCollar_zero (c : S × EuclideanSpace ℝ (Fin 1) → Y) (a : Fin 2) (p : S) :
    levelCollar c a (p, 0) = c (p, 0) := by
  simp [levelCollar]

end Standard

namespace IsLevelConfiguration

open Standard

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- A point of the thickened surface is in the other side when its height is non-negative. -/
theorem levelCollar_mem_other_iff (h : IsLevelConfiguration T Y c H) (a : Fin 2)
    (p : T.surface.carrier) (t : ℝ) : levelCollar c a (p, t) ∈ H a.rev ↔ 0 ≤ t := by
  fin_cases a
  · simp [levelCollar, h.mem_one_iff, heightLine_apply, sideSign]
  · simp [levelCollar, h.mem_zero_iff, heightLine_apply, sideSign]

/-- The two sides fill the manifold, in either order. -/
theorem union_rev (h : IsLevelConfiguration T Y c H) (a : Fin 2) :
    H a ∪ H a.rev = univ ∧ H a ∩ H a.rev = range fun x => c (x, 0) := by
  fin_cases a
  · exact ⟨h.union_eq, h.inter_eq⟩
  · exact ⟨(union_comm _ _).trans h.union_eq, (inter_comm _ _).trans h.inter_eq⟩

/-- The open side `a` with the thickened surface as its collar. -/
theorem isSideCollar (h : IsLevelConfiguration T Y c H) (a : Fin 2) :
    IsSideCollar (levelCollar c a) (H a.rev)ᶜ := by
  have hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
      fun z : T.surface.carrier × ℝ => (z.1, heightLine a z.2) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph
      (g := heightLine a) fun t => (heightLine a).toDiffeomorph.isLocalDiffeomorph t
  refine ⟨fun z => (hd z).comp _ _ (h.isLocalDiffeomorph _), fun z w e => ?_, fun p t => ?_,
    (h.isSmoothHandlebody a.rev).isCompact.isClosed.isOpen_compl, ?_⟩
  · have e' := h.isOpenEmbedding.injective e
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e'
    exact Prod.ext e'.1 e'.2
  · rw [mem_compl_iff, h.levelCollar_mem_other_iff, not_le]
  · rw [frontier_compl]
    refine subset_antisymm (fun x hx => ?_) ?_
    · have hx₁ : x ∈ H a.rev :=
        (h.isSmoothHandlebody a.rev).isCompact.isClosed.frontier_subset hx
      have hx₂ : x ∈ H a := by
        rw [← frontier_compl] at hx
        refine closure_minimal (fun y hy => ?_) (h.isSmoothHandlebody a).isCompact.isClosed
          (frontier_subset_closure hx)
        exact ((h.union_rev a).1.ge (mem_univ y)).resolve_right hy
      obtain ⟨p, rfl⟩ := (h.union_rev a).2.le ⟨hx₂, hx₁⟩
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, levelCollar_zero c a p⟩
    · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      refine ⟨subset_closure ((h.levelCollar_mem_other_iff a p 0).2 le_rfl), fun hi => ?_⟩
      have hc : Continuous fun t => levelCollar c a (p, t) :=
        h.isOpenEmbedding.continuous.comp
          (continuous_const.prodMk (heightLine a).continuous)
      obtain ⟨t, ht, ht'⟩ := (((hc.tendsto 0).eventually (isOpen_interior.mem_nhds hi)).filter_mono
        (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
      exact ((h.levelCollar_mem_other_iff a p t).1 (interior_subset ht)).not_gt ht'

/-- A side is the closure of its open side. -/
theorem closure_side (h : IsLevelConfiguration T Y c H) (a : Fin 2) :
    closure (H a.rev)ᶜ = H a := by
  refine subset_antisymm (closure_minimal (fun y hy =>
    ((h.union_rev a).1.ge (mem_univ y)).resolve_right hy)
    (h.isSmoothHandlebody a).isCompact.isClosed) fun x hx => ?_
  by_cases hx' : x ∈ H a.rev
  · obtain ⟨p, rfl⟩ := (h.union_rev a).2.le ⟨hx, hx'⟩
    exact frontier_subset_closure ((h.isSideCollar a).frontier_eq.ge
      ⟨(p, 0), ⟨mem_univ _, rfl⟩, levelCollar_zero c a p⟩)
  · exact subset_closure hx'

end IsLevelConfiguration

namespace Standard

variable (T : Trisection.Diagram)

/-- The curves of one colour, as simple closed curves. -/
def colourCurve (d : Fin 3) (i : Fin T.genus) : SimpleClosedCurve (𝓡 2) T.surface.carrier :=
  .ofCircle (T.curve d i) (T.isSmoothEmbedding d i)

/-- The curves of one colour form a cut system. -/
theorem isCutSystem_colourCurve (d : Fin 3) : IsCutSystem (colourCurve T d) := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram d
  refine ⟨fun i i' hii' => ?_, ?_⟩
  · show Disjoint (colourCurve T d i).range (colourCurve T d i').range
    rw [colourCurve, colourCurve, SimpleClosedCurve.range_ofCircle,
      SimpleClosedCurve.range_ofCircle]
    have : Disjoint (range (j ∘ T.curve d i)) (range (j ∘ T.curve d i')) :=
      hd.lower_disjoint hii'
    rw [range_comp, range_comp] at this
    exact (disjoint_image_iff hj.injective).1 this
  · simp only [colourCurve, SimpleClosedCurve.range_ofCircle]
    have := hd.lower_connected
    simp only [range_comp] at this
    rw [← hr, ← image_iUnion, ← image_univ, ← image_sdiff hj.injective, ← compl_eq_univ_sdiff]
      at this
    exact ⟨image_nonempty.1 this.1, hj.isInducing.isPreconnected_image.1 this.2⟩

/-- A colour as a maximal cut system, when the surface has one with as many curves. -/
theorem exists_colourVertex (o : ManifoldOrientation (𝓡 2) T.surface.carrier)
    (v : CutVertex T.genus T.surface.carrier) (d : Fin 3) :
    ∃ x : CutVertex T.genus T.surface.carrier, x.curve = colourCurve T d :=
  ⟨CutVertex.ofCutSystem o v (isCutSystem_colourCurve T d), rfl⟩

end Standard

namespace IsLevelConfiguration

open Standard

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- A curve of the colour of a side bounds a disc in it. -/
theorem exists_sideDisc (h : IsLevelConfiguration T Y c H) (a : Fin 2) (i : Fin T.genus) :
    ∃ D : ℂ → Y.carrier, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) (H a) ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 =
        (fun p => levelCollar c a (p, 0)) '' (colourCurve T (Fin.castSucc a) i).range := by
  obtain ⟨G, hG, hGm, -, hGr⟩ := h.exists_disc a i
  have : Nonempty Y.carrier := ⟨G ⟨0, mem_closedBall_self zero_le_one⟩⟩
  set D : ℂ → Y.carrier := extend Subtype.val G fun _ => Classical.arbitrary _
  have hD : ∀ z : closedBall (0 : ℂ) 1, D z = G z := Subtype.val_injective.extend_apply G _
  have hsph : D '' sphere 0 1 = range fun u => c (T.curve (Fin.castSucc a) i u, 0) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, ((hD ⟨z, sphere_subset_closedBall hz⟩).trans
        (hGr ⟨z, sphere_subset_closedBall hz⟩ ⟨z, hz⟩ rfl)).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, (hD ⟨u, sphere_subset_closedBall u.2⟩).trans (hGr _ u rfl)⟩
  refine ⟨D, ?_, fun z hz => hD ⟨z, hz⟩ ▸ hGm (mem_range_self _), fun z hz w hw e => ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (hG.continuous.congr fun z => (hD z).symm)
  · rw [hD ⟨z, sphere_subset_closedBall hz⟩, hD ⟨w, sphere_subset_closedBall hw⟩] at e
    exact congrArg Subtype.val (hG.injective e)
  · rw [hsph, colourCurve, SimpleClosedCurve.range_ofCircle, ← range_comp]
    simp only [comp_def, levelCollar_zero]

/-- The systems of a configuration: each colour of a side is a maximal cut system of the surface,
joined by neutral steps to every other one bounding discs in the side. -/
theorem exists_sideVertex (h : IsLevelConfiguration T Y c H)
    (o : ManifoldOrientation (𝓡 2) T.surface.carrier) (a : Fin 2) :
    ∃ x : CutVertex T.genus T.surface.carrier, x.curve = colourCurve T (Fin.castSucc a) ∧
      ∀ y : CutVertex T.genus T.surface.carrier,
        (∀ i, ∃ D : ℂ → Y.carrier, ContinuousOn D (closedBall 0 1) ∧
          MapsTo D (closedBall 0 1) (H a) ∧ InjOn D (sphere 0 1) ∧
          D '' sphere 0 1 = (fun p => levelCollar c a (p, 0)) '' (y.curve i).range) →
        x.IsNeutralChain y := by
  obtain ⟨v⟩ := nonempty_cutVertex (h.isSmoothHandlebody a) (h.isSideCollar a) (h.closure_side a)
  obtain ⟨x, hx⟩ := exists_colourVertex T o v (Fin.castSucc a)
  exact ⟨x, hx, fun y hy => isNeutralChain_of_discs (h.isSmoothHandlebody a) (h.isSideCollar a)
    (h.closure_side a) x y (fun i => hx ▸ h.exists_sideDisc a i) hy⟩

end IsLevelConfiguration

end HandleCalculus

end
