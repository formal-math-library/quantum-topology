import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Winding

/-!
# The surface under the arches

The decorated surface with, over each plane, two further points of opposite signs: the ends of an
arch, the first negative and the second positive, both of the colour of the arches. Its class is
the restriction of that of the tube to the bottom.

## Main definitions

* `Canon.DecoratedSurface.IsFingerPlanes.fingerSurface`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.DecoratedSurface

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → E2 → S.surface.carrier}

namespace IsFingerPlanes

variable (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)

/-- The end `b` of the arch `i`, with the first direction of its plane times the sign of the end,
negative for the first and positive for the second. -/
def endPoint (_hκ : S.IsFingerPlanes κ) (q : Fin n × Fin 2) :
    TangentBundle (𝓡 2) S.surface.carrier :=
  tangentMap (𝓡 2) (𝓡 2) (κ q.1) ⟨archPlace ((q.2 : ℕ) : ℝ),
    (if decide (q.2 = 1) then (1 : ℝ) else -1) • EuclideanSpace.single 0 1⟩

lemma endPoint_proj (q : Fin n × Fin 2) :
    (hκ.endPoint q).proj = κ q.1 (archPlace ((q.2 : ℕ) : ℝ)) := rfl

lemma endPoint_injective : Injective fun q ↦ (hκ.endPoint q).proj := by
  rintro ⟨i, b⟩ ⟨j, c⟩ (h : κ i _ = κ j _)
  obtain rfl : i = j := by
    by_contra hne
    exact (hκ.pairwise_disjoint hne).notMem_of_mem_left ⟨_, rfl⟩ ⟨_, h.symm⟩
  refine Prod.ext rfl ?_
  have := congrArg (fun v : E2 ↦ v 1) (hκ.injective i h)
  fin_cases b <;> fin_cases c <;> first | rfl | norm_num [archPlace] at this

/-- The points of the surface under the arches: those of the surface and the ends. -/
def bottomPoint (k : Fin (S.numPoints + n * 2)) : TangentBundle (𝓡 2) S.surface.carrier :=
  Sum.elim S.point (hκ.endPoint ∘ finProdFinEquiv.symm) (finSumFinEquiv.symm k)

/-- The set of these points. -/
abbrev bottomPoints : Set S.surface.carrier := range fun k ↦ (hκ.bottomPoint k).proj

lemma mem_bottomPoints {x : S.surface.carrier} :
    x ∈ hκ.bottomPoints ↔ x ∈ S.points ∨ ∃ q, (hκ.endPoint q).proj = x := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
    rcases e with i | j <;> simp only [bottomPoint, Equiv.symm_apply_apply]
    exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨_, rfl⟩]
  · rintro (⟨i, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨finSumFinEquiv (Sum.inl i), by simp [bottomPoint]⟩
    · exact ⟨finSumFinEquiv (Sum.inr (finProdFinEquiv q)), by simp [bottomPoint]⟩

/-- The graph meets the bottom in these points. -/
lemma bottom_mem_image_iff {x : S.surface.carrier} :
    ((x, 0) : S.Tube) ∈ (hκ.fingerGraph V).image ↔ x ∈ hκ.bottomPoints := by
  rw [hκ.image_fingerGraph, hκ.mem_bottomPoints]
  constructor
  · rintro (⟨hx, -⟩ | h)
    · exact Or.inl hx
    obtain ⟨j, ⟨y, s⟩, ⟨h0, hs⟩, e⟩ := mem_iUnion.1 h
    obtain rfl : s = 0 := congrArg Prod.snd e
    have hy : (y 1 - 1) * (y 1 + 1) = 0 := by
      have : (0 : ℝ) = (1 - y 1 ^ 2) / 2 := hs
      linarith
    have hy0 : y 0 = 0 := h0
    have he : κ j y = x := congrArg Prod.fst e
    refine Or.inr ⟨(j, if y 1 = 1 then 1 else 0), ?_⟩
    rw [endPoint_proj, ← he]
    refine congrArg (κ j) ?_
    rcases mul_eq_zero.1 hy with hy1 | hy1
    · rw [if_pos (by linarith)]
      ext k; fin_cases k <;> simp [archPlace, hy0]; linarith
    · rw [if_neg (by linarith)]
      ext k; fin_cases k <;> simp [archPlace, hy0]; linarith
  · rintro (hx | ⟨⟨i, b⟩, rfl⟩)
    · exact Or.inl ⟨hx, trivial⟩
    refine Or.inr (mem_iUnion.2 ⟨i, (archPlace ((b : ℕ) : ℝ), 0), ⟨by simp [archPlace], ?_⟩, rfl⟩)
    fin_cases b <;> norm_num [archPlace, Arch.height]

/-- The bottom of the tube, off the graph. -/
def bottom : C(↥(hκ.bottomPoints)ᶜ, ↥(hκ.fingerGraph V).imageᶜ) :=
  ⟨fun x ↦ ⟨(x.1, 0), fun h ↦ x.2 ((hκ.bottom_mem_image_iff V).1 h)⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

lemma mapsTo_bottom : MapsTo (hκ.bottom V) (Subtype.val ⁻¹' range S.basePoint)
    (Subtype.val ⁻¹' tubeBasePoints S) :=
  fun x hx ↦ Or.inl ⟨x.1, hx, S.identityBordism_inFace x.1⟩

variable {V} {a : ℂ}

/-- The value of the bottom class on a loop. -/
private lemma bottom_loop (γ : C(Circle, ↥(hκ.bottomPoints)ᶜ)) :
    RelativeCohomologyOne.toHomologyHom
        (RelativeCohomologyOne.map (hκ.bottom V) (hκ.mapsTo_bottom V) (hκ.fingerClass V a))
        (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom S.omega
          (loopHomologyClass ((hκ.fingerProjection V).comp ((hκ.bottom V).comp γ))) +
        CircleWinding.turnDegree a
          (CircleWinding.increment ((hκ.fingerUnit V).comp ((hκ.bottom V).comp γ))) := by
  rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass,
    fingerClass_loop]

/-- The class under the arches gives each point the degree of its colour. -/
theorem weightDegree_bottom (hV : UnrolledWeightModule.weightDegree (QuotientAddGroup.mk a) V)
    (k : Fin (S.numPoints + n * 2)) (γ : C(Circle, ↥(hκ.bottomPoints)ᶜ))
    (hγ : IsPointMeridian S.surface hκ.bottomPoints (hκ.bottomPoint k).proj γ) :
    UnrolledWeightModule.weightDegree
      ((if Sum.elim S.sign (fun j ↦ decide ((finProdFinEquiv.symm j).2 = 1))
            (finSumFinEquiv.symm k) then (-1 : ℤ) else 1) •
        RelativeCohomologyOne.toHomologyHom
          (RelativeCohomologyOne.map (hκ.bottom V) (hκ.mapsTo_bottom V) (hκ.fingerClass V a))
          (loopHomologyClass γ))
      (Sum.elim S.colour (fun _ ↦ V) (finSumFinEquiv.symm k)) := by
  obtain ⟨φ, hloc, hinj, hor, hP, h0, hw⟩ := hγ
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ (hloc x).contMDiffAt.continuousAt
  let disc : C(unitInterval × Circle, E2) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) • !₂[(p.2 : ℂ).re, (p.2 : ℂ).im],
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
          fin_cases j <;> simp <;> fun_prop)))⟩
  rw [bottom_loop]
  obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
  simp only [Equiv.symm_apply_apply]
  rcases e with i | j
  · -- an old point: no winding
    have hp : φ 0 = (S.point i).proj := by simpa [bottomPoint] using h0
    have hz : ∀ p, Arch.winding κ (φ (disc p), 0) ≠ 0 := fun p h ↦ by
      obtain ⟨j, ⟨y, s⟩, hy, he⟩ := mem_iUnion.1
        ((Arch.winding_eq_zero_iff hκ.isOpenEmbedding hκ.pairwise_disjoint).1 h)
      have hmem : ((φ (disc p), 0) : S.Tube) ∈ (hκ.fingerGraph V).image := by
        rw [hκ.image_fingerGraph]
        exact Or.inr (mem_iUnion.2 ⟨j, (y, s), hy, he⟩)
      have hx := (hP _).1 ((hκ.bottom_mem_image_iff V).1 hmem)
      exact (hκ.disjoint_points j).notMem_of_mem_left ⟨y, congrArg Prod.fst he⟩
        (by rw [show disc p = 0 from hx]; exact ⟨i, hp.symm⟩)
    have hinc : CircleWinding.increment ((hκ.fingerUnit V).comp ((hκ.bottom V).comp γ)) = 0 := by
      refine (CircleWinding.increment_eq_of_homotopic ⟨{
        toFun := fun p ↦ ⟨Arch.winding κ (φ (disc p), 0), hz p⟩
        continuous_toFun := ((Arch.continuous_winding hκ.isOpenEmbedding hκ.pairwise_disjoint).comp
          ((hφc.comp disc.continuous).prodMk continuous_const)).subtype_mk _
        map_zero_left := fun w ↦ Subtype.ext (by
          show Arch.winding κ (φ (disc (0, w)), 0) = Arch.winding κ ((γ w).1, 0)
          simp [disc, hw])
        map_one_left := fun w ↦ Subtype.ext (show Arch.winding κ (φ (disc (1, w)), 0) =
          ((ContinuousMap.const Circle (⟨Arch.winding κ (φ 0, 0), by
            simpa [disc] using hz (1, 1)⟩ : {z : ℂ // z ≠ 0})) w : ℂ) by simp [disc]) }⟩).trans
        (CircleWinding.increment_const _)
    rw [hinc, map_zero, add_zero]
    refine S.omega_meridian i _ ⟨φ, hloc, hinj, hor, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, hp,
      fun w ↦ hw w⟩
    · exact (hP x).1 (hκ.mem_bottomPoints.2 (Or.inl hx))
    · exact hx ▸ ⟨i, hp.symm⟩
  · -- an end: no turn on the surface
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hp : φ 0 = κ i (archPlace ((b : ℕ) : ℝ)) := by
      simpa [bottomPoint, endPoint_proj] using h0
    have hoff : ∀ p, φ (disc p) ∈ S.pointsᶜ := fun p h ↦ by
      have hx := (hP _).1 (hκ.mem_bottomPoints.2 (Or.inl h))
      rw [hx, hp] at h
      exact (hκ.disjoint_points i).notMem_of_mem_left ⟨_, rfl⟩ h
    have hS : loopHomologyClass ((hκ.fingerProjection V).comp ((hκ.bottom V).comp γ)) = 0 := by
      refine loopHomologyClass_eq_zero_of_homotopic_const
        (c := ⟨φ 0, by simpa [disc] using hoff (1, 1)⟩) ⟨{
        toFun := fun p ↦ ⟨φ (disc p), hoff p⟩
        continuous_toFun := (hφc.comp disc.continuous).subtype_mk _
        map_zero_left := fun w ↦ Subtype.ext (show φ (disc (0, w)) = (γ w).1 by
          simp [disc, hw])
        map_one_left := fun w ↦ Subtype.ext (show φ (disc (1, w)) = φ 0 by simp [disc]) }⟩
    rw [hS, map_zero, zero_add, hκ.increment_winding_pointMeridian
      (fun i b ↦ hκ.mem_bottomPoints.2 (Or.inr ⟨(i, b), rfl⟩)) i b
      ⟨φ, hloc, hinj, hor, hP, hp, hw⟩ _ fun w ↦ rfl,
      CircleWinding.turnDegree_int_mul]
    simp only [Sum.elim_inr, Equiv.symm_apply_apply]
    fin_cases b <;> simpa using hV

/-- The surface under the arches. -/
@[reducible]
def fingerSurface (hV : UnrolledWeightModule.weightDegree (QuotientAddGroup.mk a) V) :
    DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface
  numComponents := S.numComponents
  basePoint := S.basePoint
  bijective_component := S.bijective_component
  numPoints := S.numPoints + n * 2
  point := hκ.bottomPoint
  vector_ne_zero k := by
    suffices h : ∀ e, ((Sum.elim S.point (hκ.endPoint ∘ finProdFinEquiv.symm) e).2 : E2) ≠ 0 from
      h _
    rintro (i | j) h
    · exact S.vector_ne_zero i h
    · set q := finProdFinEquiv.symm j
      change (differential (𝓡 2) (𝓡 2) (κ q.1) (archPlace ((q.2 : ℕ) : ℝ))
        ((if decide (q.2 = 1) then (1 : ℝ) else -1) • (EuclideanSpace.single 0 1 : E2)) : E2) = 0
        at h
      have h1 := (bijective_differential (hκ.isLocalDiffeomorph q.1 (archPlace ((q.2 : ℕ) : ℝ)))
        (by simp)).1 (h.trans (map_zero _).symm)
      have h2 := congrArg (fun v : E2 ↦ v 0) h1
      split_ifs at h2 <;> simp at h2
  injective_point k l h := by
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨f, rfl⟩ := finSumFinEquiv.surjective l
    simp only [bottomPoint, Equiv.symm_apply_apply] at h
    rcases e with i | i <;> rcases f with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [S.injective_point h]
    · exact absurd ⟨i, h⟩
        ((hκ.disjoint_points _).notMem_of_mem_left ⟨_, rfl⟩ : (hκ.endPoint _).proj ∉ S.points)
    · exact absurd ⟨j, h.symm⟩
        ((hκ.disjoint_points _).notMem_of_mem_left ⟨_, rfl⟩ : (hκ.endPoint _).proj ∉ S.points)
    · rw [finProdFinEquiv.symm.injective (hκ.endPoint_injective h)]
  point_ne_basePoint k l h := by
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
    simp only [bottomPoint, Equiv.symm_apply_apply] at h
    rcases e with i | j
    · exact S.point_ne_basePoint i l h
    · exact (hκ.disjoint_basePoints _).notMem_of_mem_left ⟨_, rfl⟩ ⟨l, h.symm⟩
  sign k := Sum.elim S.sign (fun j ↦ decide ((finProdFinEquiv.symm j).2 = 1))
    (finSumFinEquiv.symm k)
  colour k := Sum.elim S.colour (fun _ ↦ V) (finSumFinEquiv.symm k)
  omega := RelativeCohomologyOne.map (hκ.bottom V) (hκ.mapsTo_bottom V) (hκ.fingerClass V a)
  omega_meridian := hκ.weightDegree_bottom hV

end IsFingerPlanes

end Canon.DecoratedSurface

end
