import Canon.TangleGeneral.Labels.Proofs.Invariance
import Mathlib.Topology.Homotopy.Basic

/-!
# Framed tangles as tangles with one label

Framed tangles are the tangles with labels in the space of paths of planes that end at the base
plane. Hence tangles with labels in a contractible space are levelwise weakly equivalent to
framed tangles.

## Main definitions

* `TangleGeneral.Labels.toTang`, `TangleGeneral.Labels.ofTang`: the two comparison maps.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_toTang`: the comparison with framed tangles.
* `TangleGeneral.Labels.exists_contraction_to_basePoint`: over a contractible space of labels
  every map to the Grassmannian is homotopic to the base plane, given one path of planes.
-/

open CategoryTheory Opposite Simplicial unitInterval

attribute [local instance] RealGrassmannian.topology

namespace TangleGeneral.Labels

open HigherBord HigherTangle

variable {r e n : ℕ}

/-- The constant map to the base plane. -/
noncomputable abbrev baseMap (r e n : ℕ) :
    C(PUnit, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  ContinuousMap.const PUnit (basePoint r e n)

/-- The base plane is the only point of the Grassmannian with the plane `ℝ^r × ℝ^e × 0`. -/
theorem eq_basePoint {P : RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))}
    (h : P.toSubmodule = basePlane r e n) : P = basePoint r e n :=
  Subtype.ext (ContinuousLinearMap.IsStarProjection.ext P.2.1 (basePoint r e n).2.1
    (h.trans (Submodule.range_starProjection _).symm))

variable {k : Fin (e + n) → ℕ} {l : ℕ}

/-- The framing of a labelled simplex with one label. -/
noncomputable def toTangSimplex (ρ : LabelledSimplex (pathStart (baseMap r e n)) k l) :
    TangSimplex r e n k l where
  toPBordSimplex := ρ.toPBordSimplex
  framing s :=
    { isSubmanifold := ρ.isSubmanifold s
      toFun := fun x t => (ρ.label ⟨(x.1, s), x.2⟩).1.2 t
      continuous_toFun := continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
        (ρ.label.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_const).subtype_mk _)))).prodMk continuous_snd)
      map_zero := fun x => ρ.toSubmodule_label ⟨(x.1, s), x.2⟩
      map_one := fun x => by
        rw [(ρ.label ⟨(x.1, s), x.2⟩).2]
        exact Submodule.range_starProjection _ }
  continuous_framing := continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
    (ρ.label.continuous.comp continuous_fst))).prodMk continuous_snd)

/-- The label of a framed tangle. -/
noncomputable def ofTangSimplex (ρ : TangSimplex r e n k l) :
    LabelledSimplex (pathStart (baseMap r e n)) k l where
  toPBordSimplex := ρ.toPBordSimplex
  isSubmanifold s := (ρ.framing s).isSubmanifold
  label :=
    { toFun := fun q => ⟨(PUnit.unit,
        (⟨_, ρ.continuous_framing⟩ : C(points ρ.M × I, _)).curry q),
        eq_basePoint ((ρ.framing q.1.2).map_one ⟨q.1.1, q.2⟩)⟩
      continuous_toFun := (continuous_const.prodMk
        (⟨_, ρ.continuous_framing⟩ : C(points ρ.M × I, _)).curry.continuous).subtype_mk _ }
  toSubmodule_label q := (ρ.framing q.1.2).map_zero ⟨q.1.1, q.2⟩

/-- The labelled tangles with one label as framed tangles. -/
noncomputable def toTang (r e n : ℕ) : Labelled (pathStart (baseMap r e n)) ⟶ Tang r e n where
  app K :=
    { app := fun _ => TypeCat.ofHom toTangSimplex
      naturality := fun L L' φ => by
        ext ρ : 3
        exact TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl }
  naturality K K' g := by
    ext L ρ : 4
    exact TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

/-- Framed tangles as labelled tangles with one label. -/
noncomputable def ofTang (r e n : ℕ) : Tang r e n ⟶ Labelled (pathStart (baseMap r e n)) where
  app K :=
    { app := fun _ => TypeCat.ofHom ofTangSimplex
      naturality := fun L L' φ => by
        ext ρ : 3
        exact LabelledSimplex.ext_label rfl fun _ _ _ => rfl }
  naturality K K' g := by
    ext L ρ : 4
    exact LabelledSimplex.ext_label rfl fun _ _ _ => rfl

/-- Framed tangles are the tangles with one label. -/
noncomputable def tangIso (r e n : ℕ) : Labelled (pathStart (baseMap r e n)) ≅ Tang r e n where
  hom := toTang r e n
  inv := ofTang r e n
  hom_inv_id := by
    ext K L ρ
    exact LabelledSimplex.ext_label rfl fun _ _ _ => rfl
  inv_hom_id := by
    ext K L ρ
    exact TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

/-- The comparison with framed tangles is a weak equivalence on every level. -/
theorem isWeakEquivalence_toTang (r e n : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toTang r e n).app K) :=
  HigherCat.isWeakEquivalence_of_isIso ((tangIso r e n).app K).hom

/-- Over a contractible space of labels every map to the Grassmannian is homotopic to the base
plane, given a path to it from the plane of the centre of the contraction. -/
theorem exists_contraction_to_basePoint {X : Type} [TopologicalSpace X]
    (π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (x₀ : X) (c : C(I × X, X)) (hc₀ : ∀ x, c (0, x) = x₀) (hc₁ : ∀ x, c (1, x) = x)
    (γ : C(I, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (hγ₀ : γ 0 = π x₀) (hγ₁ : γ 1 = basePoint r e n) :
    ∃ H : C(I × X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))),
      (∀ x, H (0, x) = π x) ∧ ∀ x, H (1, x) = basePoint r e n :=
  let h₁ : π.Homotopy (ContinuousMap.const X (π x₀)) :=
    ⟨⟨fun w => π (c (σ w.1, w.2)), π.continuous.comp (c.continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
      fun x => by simp [hc₁], fun x => by simp [hc₀]⟩
  let h₂ : (ContinuousMap.const X (π x₀)).Homotopy (ContinuousMap.const X (basePoint r e n)) :=
    ⟨⟨fun w => γ w.1, γ.continuous.comp continuous_fst⟩, fun _ => hγ₀, fun _ => hγ₁⟩
  ⟨(h₁.trans h₂).toContinuousMap, (h₁.trans h₂).apply_zero, (h₁.trans h₂).apply_one⟩

end TangleGeneral.Labels
