import Canon.Other.Proofs.Lemmas.TQFT.Extended.BordismCurves
import Canon.TangleGeneral.Generic.Proofs.ThinProjections

/-!
# Generic cones of moves put tangles in thin position along all coordinates

A tangle of dimension `n` in `k + n` coordinates is cut along all of them.  It is thin when on
each line fixing the coordinates after the `i`-th the values of the `i`-th at which the tangle
fails to submerse onto the coordinates from `i` on have empty interior.  In the first `k`
coordinates all points fail, so these are the projections of the fibres over the times; in the
last `n` they are the critical values.  For a generic apex every point of a cone of small moves
puts a submanifold in this position.

## Main definitions

* `TangleGeneral.Generic.IsTimeThinImage X f`: thinness of the image of `X` along all coordinates.

## Main results

* `TangleGeneral.Generic.exists_dense_isTimeThinImage`: generic cones are thin.
-/

open Set Function
open scoped ContDiff Topology

namespace TangleGeneral.Generic

variable {N k n : ℕ}

/-- The image of `X` under `x ↦ x + f x` is thin along all coordinates: on each line fixing the
coordinates after the `i`-th, the values of the `i`-th at which the image fails to submerse onto
the coordinates from `i` on have empty interior. -/
def IsTimeThinImage (X : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (y : Fin N → ℝ),
    interior ((fun x => (x + f x) i) '' {x : Fin N → ℝ | x ∈ X ∧
      (∀ j, i < j → (x + f x) j = y j) ∧
        ∃ w : Fin N → ℝ, ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
          ∀ j, i ≤ j → (v + fderiv ℝ f x v) j = w j}) = ∅

/-- The splitting of the coordinates into the first `k` and the last `n`. -/
noncomputable def splitCoordinates (k n : ℕ) :
    (Fin (k + n) → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (fun a => x (Fin.castAdd n a), fun b => x (Fin.natAdd k b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => Fin.addCases z.1 z.2
      left_inv := fun x => funext fun j => by
        induction j using Fin.addCases <;> simp
      right_inv := fun z => by ext <;> simp }

/-- The last coordinates of a split point. -/
theorem splitCoordinates_snd (x : Fin (k + n) → ℝ) (b : Fin n) :
    (splitCoordinates k n x).2 b = x (Fin.natAdd k b) :=
  rfl

/-- Tangent vectors of the image under a linear equivalence come from tangent vectors. -/
theorem symm_mem_span_tangentConeAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : V ≃L[ℝ] W) {X : Set V} {x : V} {v : W}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ (S '' X) (S x))) :
    S.symm v ∈ Submodule.span ℝ (tangentConeAt ℝ X x) := by
  have hmaps : MapsTo (S.symm : W →L[ℝ] V) (tangentConeAt ℝ (S '' X) (S x))
      (tangentConeAt ℝ X x) := fun u hu => by
    have h' := ((S.symm : W →L[ℝ] V).hasFDerivWithinAt
      (x := S x) (s := S '' X)).mapsTo_tangent_cone hu
    simpa [Set.image_image] using h'
  exact (Submodule.span_mono hmaps.image_subset)
    (Submodule.apply_mem_span_image_of_mem_span ((S.symm : W →L[ℝ] V) : W →ₗ[ℝ] V) hv)

/-- The derivative of a move read in other linear coordinates. -/
theorem fderiv_conj_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : V ≃L[ℝ] W) (f : V → V) (x : V) (v : W) :
    fderiv ℝ (S ∘ f ∘ S.symm) (S x) v = S (fderiv ℝ f x (S.symm v)) := by
  rw [S.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv, S.symm_apply_apply]
  rfl

/-- A set is thin along all coordinates when its split is spatially thin for the split move. -/
theorem IsSpatiallyThinImage.isTimeThinImage {X : Set (Fin (k + n) → ℝ)}
    {f : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    (h : IsSpatiallyThinImage (splitCoordinates k n '' X)
      (splitCoordinates k n ∘ f ∘ (splitCoordinates k n).symm)) :
    IsTimeThinImage X f := by
  have hmove : ∀ x, splitCoordinates k n x +
      (splitCoordinates k n ∘ f ∘ (splitCoordinates k n).symm) (splitCoordinates k n x) =
        splitCoordinates k n (x + f x) := fun x => by
    simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply, map_add]
  intro i y
  induction i using Fin.addCases with
  | left a =>
    refine subset_empty_iff.1 ((interior_mono ?_).trans
      (h.interior_position a (fun b => y (Fin.natAdd k b))).le)
    rintro _ ⟨x, ⟨hx, hy, -⟩, rfl⟩
    refine ⟨splitCoordinates k n (x + f x),
      ⟨⟨_, mem_image_of_mem _ hx, hmove x⟩, funext fun b => ?_⟩, rfl⟩
    exact hy _ (Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
  | right b =>
    refine subset_empty_iff.1 ((interior_mono ?_).trans
      (h.interior_critical b (fun c => y (Fin.natAdd k c))).le)
    rintro _ ⟨x, ⟨hx, hy, w, hw⟩, rfl⟩
    refine ⟨_, ⟨mem_image_of_mem _ hx, fun c hc => ?_, fun c => w (Fin.natAdd k c), ?_⟩, ?_⟩
    · rw [hmove, splitCoordinates_snd]
      exact hy _ (Fin.lt_def.2 (by
        simp only [Fin.val_natAdd]; exact Nat.add_lt_add_left (Fin.lt_def.1 hc) k))
    · rintro ⟨v, hv, hvw⟩
      refine hw ⟨_, symm_mem_span_tangentConeAt _ hv, fun j hj => ?_⟩
      induction j using Fin.addCases with
      | left a =>
        exact absurd hj (by simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      | right c =>
        have hj' : b ≤ c := by
          simp only [Fin.le_def, Fin.val_natAdd] at hj ⊢
          omega
        refine Eq.trans ?_ (hvw c hj')
        refine (splitCoordinates_snd _ c).symm.trans ?_
        rw [fderiv_conj_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
    · simp only [hmove, splitCoordinates_snd]

/-- **Generic cones are thin along all coordinates.** There is a finite-dimensional space of
smooth perturbations of `ℝ^(k+n)` such that for every submanifold of dimension `n` and every
smooth family of at most `l` parameters the apices of the cones on it all of whose points move
the submanifold to thin position are dense. -/
theorem exists_dense_isTimeThinImage (k n l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) → Fin (k + n) → ℝ),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × (Fin (k + n) → ℝ) => ev z.1 z.2) ∧
      ∀ X : Set (Fin (k + n) → ℝ), Canon.IsSubmanifold n X → ∀ (J : Type) [Fintype J],
        Fintype.card J ≤ l → ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
          Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsTimeThinImage X (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K, ev, hev, h⟩ := exists_dense_isSpatiallyThinImage k n l
  let S := splitCoordinates k n
  let ev' : (Fin K → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) → Fin (k + n) → ℝ :=
    { toFun := fun c x => S.symm (ev c (S x))
      map_add' := fun c d => by funext x; simp
      map_smul' := fun r c => by funext x; simp }
  refine ⟨K, ev', S.symm.contDiff.comp (hev.comp (contDiff_fst.prodMk
    (S.contDiff.comp contDiff_snd))), fun X hX J _ hJ g hg => ?_⟩
  refine (h (S '' X) (hX.image_equiv S) J hJ g hg).mono fun p hp w θ hθ => ?_
  refine IsSpatiallyThinImage.isTimeThinImage ?_
  convert hp w θ hθ using 1
  funext z
  change S (S.symm (ev _ (S (S.symm z)))) = _
  simp

end TangleGeneral.Generic
