import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.Tangle.Higher.Point
import Mathlib.Topology.CompactOpen

/-!
# Labels in spaces of paths of planes

A map `π` from a space `X` to the Grassmannian gives the space of pairs of a point `x` and a path
of planes ending at `π x`, which lies over the Grassmannian by the start of the path. This file
shows that tangles with these labels only depend on `π` up to homotopy: deformation retractions
of `X`, homotopies of `π` and contractions of `X` give levelwise weak equivalences.

## Main definitions

* `TangleGeneral.Labels.PathSpace π`, `TangleGeneral.Labels.pathStart π`: the labels.
* `TangleGeneral.Labels.pathMap`: the map of labels of a map over the Grassmannian.
* `TangleGeneral.Labels.endIncl₀`, `TangleGeneral.Labels.endIncl₁`: the two ends of a cylinder.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_pathMap_of_retraction`: strong deformation retracts.
* `TangleGeneral.Labels.isWeakEquivalence_cylinder_zero`, `..._one`: homotopy invariance in `π`.
* `TangleGeneral.Labels.isWeakEquivalence_collapse`: contractible labels over a constant plane.
-/

open CategoryTheory Opposite Simplicial unitInterval

attribute [local instance] RealGrassmannian.topology

namespace TangleGeneral.Labels

open HigherTangle

variable {G : Type} [TopologicalSpace G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pairs of a point `x` and a path that ends at `π x`. -/
abbrev PathSpace (π : C(X, G)) : Type :=
  {z : X × C(I, G) // z.2 1 = π z.1}

/-- The start of the path. -/
def pathStart (π : C(X, G)) : C(PathSpace π, G) where
  toFun z := z.1.2 0
  continuous_toFun :=
    (ContinuousEvalConst.continuous_eval_const 0).comp
      (continuous_snd.comp continuous_subtype_val)

/-- A map commuting with the maps to `G` moves the point and keeps the path. -/
def pathMap {π : C(X, G)} {π' : C(Y, G)} (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    C(PathSpace π, PathSpace π') where
  toFun z := ⟨(f z.1.1, z.1.2), z.2.trans (hf _).symm⟩
  continuous_toFun := ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- A homotopy of maps commuting with the maps to `G` gives one of the maps of paths. -/
def pathHomotopy {π : C(X, G)} {π' : C(Y, G)} (c : C(I × X, Y))
    (hc : ∀ u x, π' (c (u, x)) = π x) : C(I × PathSpace π, PathSpace π') where
  toFun w := ⟨(c (w.1, w.2.1.1), w.2.1.2), w.2.2.trans (hc _ _).symm⟩
  continuous_toFun := ((c.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd)))).prodMk (continuous_snd.comp
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- A path followed by the image of a track, at a time in `[0, 2]`. -/
noncomputable def follow {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x) :
    C(PathSpace π × ℝ, G) where
  toFun w := if w.2 ≤ 1 then w.1.1.2 (Set.projIcc 0 1 zero_le_one w.2)
    else π (c (Set.projIcc 0 1 zero_le_one (w.2 - 1), w.1.1.1))
  continuous_toFun := by
    refine Continuous.if_le (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd)))
      (π.continuous.comp (c.continuous.comp
      (((continuous_projIcc (h := zero_le_one' ℝ)).comp
          (continuous_snd.sub continuous_const)).prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))))
      continuous_snd continuous_const fun w hw => ?_
    show w.1.1.2 (Set.projIcc 0 1 zero_le_one w.2) =
      π (c (Set.projIcc 0 1 zero_le_one (w.2 - 1), w.1.1.1))
    rw [hw, sub_self, Set.projIcc_left, Set.projIcc_right]
    exact w.1.2.trans (congrArg π (hc _).symm)

/-- Up to the time `1` one follows the path. -/
theorem follow_of_le {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x) (z : PathSpace π)
    {a : ℝ} (ha : a ≤ 1) : follow c hc (z, a) = z.1.2 (Set.projIcc 0 1 zero_le_one a) :=
  if_pos ha

/-- From the time `1` one follows the image of the track. -/
theorem follow_of_ge {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x) (z : PathSpace π)
    {a : ℝ} (ha : 1 ≤ a) :
    follow c hc (z, a) = π (c (Set.projIcc 0 1 zero_le_one (a - 1), z.1.1)) := by
  rcases ha.lt_or_eq with h | rfl
  · exact if_neg h.not_ge
  · rw [follow_of_le c hc z le_rfl, sub_self, Set.projIcc_left, Set.projIcc_right]
    exact z.2.trans (congrArg π (hc _).symm)

/-- The point carried along the track up to the time `1 - u`, with the path followed by the track
up to there. -/
noncomputable def followHomotopy {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x) :
    C(I × PathSpace π, PathSpace π) where
  toFun w := ⟨(c (σ w.1, w.2.1.1),
    ⟨fun t => follow c hc (w.2, (2 - (w.1 : ℝ)) * t), (follow c hc).continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))⟩), by
    change follow c hc (w.2, (2 - (w.1 : ℝ)) * ((1 : I) : ℝ)) = π (c (σ w.1, w.2.1.1))
    rw [follow_of_ge c hc _ (by rw [Set.Icc.coe_one, mul_one]; linarith [w.1.2.2])]
    refine congrArg (fun u => π (c (u, w.2.1.1))) ?_
    rw [Set.Icc.coe_one, mul_one, show (2 - (w.1 : ℝ)) - 1 = (σ w.1 : ℝ) by
      rw [coe_symm_eq]; ring, Set.projIcc_val]⟩
  continuous_toFun := by
    refine ((c.continuous.comp ((continuous_symm.comp continuous_fst).prodMk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd)))).prodMk ?_).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((follow c hc).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk ((continuous_const.sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd))))

/-- Following a track keeps the start. -/
theorem pathStart_followHomotopy {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x)
    (u : I) (z : PathSpace π) : pathStart π (followHomotopy c hc (u, z)) = pathStart π z := by
  change follow c hc (z, (2 - (u : ℝ)) * ((0 : I) : ℝ)) = z.1.2 0
  rw [Set.Icc.coe_zero, mul_zero, follow_of_le c hc z zero_le_one, Set.projIcc_left]
  rfl

/-- At `1` nothing has been followed. -/
theorem followHomotopy_one {π : C(X, G)} (c : C(I × X, X)) (hc : ∀ x, c (0, x) = x)
    (z : PathSpace π) : followHomotopy c hc (1, z) = z := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
  · change c (σ 1, z.1.1) = z.1.1
    rw [symm_one, hc]
  · change follow c hc (z, (2 - ((1 : I) : ℝ)) * t) = z.1.2 t
    rw [Set.Icc.coe_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul,
      follow_of_le c hc z t.2.2, Set.projIcc_val]

variable {r e n : ℕ}

/-- A strong deformation retract of the labels gives a levelwise weak equivalence. -/
theorem isWeakEquivalence_pathMap_of_retraction
    {π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    {π' : C(Y, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (i : C(Y, X)) (hi : ∀ y, π (i y) = π' y) (p : C(X, Y)) (hp : ∀ y, p (i y) = y)
    (c : C(I × X, X)) (hc₀ : ∀ x, c (0, x) = x) (hc₁ : ∀ x, c (1, x) = i (p x))
    (hci : ∀ u y, c (u, i y) = i y) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((Labelled.map (a := pathStart π') (a' := pathStart π) (pathMap i hi)
        fun _ => rfl).app K) := by
  let back : C(PathSpace π, PathSpace π') :=
    ⟨fun z => ⟨(p z.1.1, (followHomotopy c hc₀ (0, z)).1.2), by
        refine (followHomotopy c hc₀ (0, z)).2.trans ?_
        change π (c (σ 0, z.1.1)) = _
        rw [symm_zero, hc₁, hi]⟩,
      continuous_induced_rng.2
        ((p.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp ((followHomotopy c hc₀).continuous.comp
          (Continuous.prodMk_right (0 : I))))))⟩
  let H' : C(I × PathSpace π', PathSpace π') :=
    ⟨fun w => ⟨(w.2.1.1, (followHomotopy c hc₀ (w.1, pathMap i hi w.2)).1.2), by
        refine (followHomotopy c hc₀ (w.1, pathMap i hi w.2)).2.trans ?_
        change π (c (σ w.1, i w.2.1.1)) = _
        rw [hci, hi]⟩,
      continuous_induced_rng.2
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp ((followHomotopy c hc₀).continuous.comp
          (continuous_fst.prodMk ((pathMap i hi).continuous.comp continuous_snd))))))⟩
  refine Labelled.isWeakEquivalence_map_app (pathMap i hi) (fun _ => rfl) back
    (fun z => pathStart_followHomotopy c hc₀ 0 z) H'
    (fun u z => pathStart_followHomotopy c hc₀ u (pathMap i hi z)) (fun z => ?_) (fun z => ?_)
    (followHomotopy c hc₀) (pathStart_followHomotopy c hc₀) (fun z => ?_)
    (followHomotopy_one c hc₀) K
  · exact Subtype.ext (Prod.ext (hp z.1.1).symm rfl)
  · exact Subtype.ext (Prod.ext rfl
      (congrArg (fun z => z.1.2) (followHomotopy_one c hc₀ (pathMap i hi z))))
  · refine Subtype.ext (Prod.ext ?_ rfl)
    change c (σ 0, z.1.1) = i (p z.1.1)
    rw [symm_zero, hc₁]

/-- The end at `0` of a cylinder. -/
def endIncl₀ (X : Type) [TopologicalSpace X] : C(X, I × X) :=
  (ContinuousMap.const X 0).prodMk (ContinuousMap.id X)

/-- The end at `1` of a cylinder. -/
def endIncl₁ (X : Type) [TopologicalSpace X] : C(X, I × X) :=
  (ContinuousMap.const X 1).prodMk (ContinuousMap.id X)

/-- A homotopy of the maps to the Grassmannian gives a levelwise weak equivalence from its
start. -/
theorem isWeakEquivalence_cylinder_zero
    {π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (H : C(I × X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (hH : ∀ x, H (0, x) = π x) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π) (a' := pathStart H)
      (pathMap (endIncl₀ X) hH) fun _ => rfl).app K) :=
  isWeakEquivalence_pathMap_of_retraction (endIncl₀ X) hH ContinuousMap.snd (fun _ => rfl)
    ⟨fun w => (σ w.1 * w.2.1, w.2.2), ((continuous_symm.comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
    (fun w => Prod.ext (by simp) rfl) (fun w => Prod.ext (by simp [endIncl₀]) rfl)
    (fun u x => Prod.ext (by simp [endIncl₀]) rfl) K

/-- A homotopy of the maps to the Grassmannian gives a levelwise weak equivalence from its
end. -/
theorem isWeakEquivalence_cylinder_one
    {π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (H : C(I × X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (hH : ∀ x, H (1, x) = π x) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π) (a' := pathStart H)
      (pathMap (endIncl₁ X) hH) fun _ => rfl).app K) :=
  isWeakEquivalence_pathMap_of_retraction (endIncl₁ X) hH ContinuousMap.snd (fun _ => rfl)
    ⟨fun w => (σ (σ w.1 * σ w.2.1), w.2.2), (continuous_symm.comp
      ((continuous_symm.comp continuous_fst).mul (continuous_symm.comp
        (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)⟩
    (fun w => Prod.ext (by simp) rfl) (fun w => Prod.ext (by simp [endIncl₁]) rfl)
    (fun u x => Prod.ext (by simp [endIncl₁]) rfl) K

/-- Over a constant plane a contractible space of labels may be collapsed to a point. -/
theorem isWeakEquivalence_collapse
    (P : RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))
    (x₀ : X) (c : C(I × X, X)) (hc₀ : ∀ x, c (0, x) = x₀) (hc₁ : ∀ x, c (1, x) = x)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((Labelled.map (a := pathStart (ContinuousMap.const X P))
        (a' := pathStart (ContinuousMap.const PUnit P))
        (pathMap (ContinuousMap.const X PUnit.unit) fun _ => rfl) fun _ => rfl).app K) :=
  Labelled.isWeakEquivalence_map_app _ (fun _ => rfl)
    (pathMap (ContinuousMap.const PUnit x₀) fun _ => rfl) (fun _ => rfl)
    (pathHomotopy c fun _ _ => rfl) (fun _ _ => rfl)
    (fun z => Subtype.ext (Prod.ext (hc₀ z.1.1) rfl))
    (fun z => Subtype.ext (Prod.ext (hc₁ z.1.1) rfl))
    ⟨fun w => w.2, continuous_snd⟩ (fun _ _ => rfl)
    (fun _ => Subtype.ext (Prod.ext rfl rfl)) (fun _ => rfl) K

end TangleGeneral.Labels
