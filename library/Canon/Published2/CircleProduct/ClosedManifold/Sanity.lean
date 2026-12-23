/-
Tests for the product of the circle and a closed oriented manifold.
-/
import Canon.Bordism.CircleReduction
import Canon.Bordism.Reverse
import Canon.Bordism.SphereTimesCircle
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Published2.CircleProduct.ClosedManifold

/-!
# Tests for the closed oriented manifold `S¹ × X`

* The exchange of the factors, to `X × S¹`, preserves orientation exactly for `X` of even dimension.
* The product with the two-sphere is `S² × S¹`.
* The product with a closed curve is a product with the circle in the sense of the reduction of
  field theories, through `(z, x) ↦ (x, z⁻¹)`.
* Reversing the orientation of `X` reverses that of `S¹ × X`.
-/

noncomputable section

namespace Published2.CircleProductSanity

open BordismB CircleProduct Module
open scoped Manifold ContDiff

variable {d : ℕ} (X : ClosedOrientedManifold d)

/-- The identity map from `S¹ × X` to the product manifold preserves orientation. -/
private theorem preserves_toProd : (closedManifold X).orientation.Preserves
    (Surface.circleOrientation.prod X.orientation) (toProd X) :=
  Manifold.ModelChange.preserves_equiv_symm (M := Circle × X.carrier) _ _ _

/-- The exchange of the factors, from `S¹ × X` to `X × S¹`. -/
private def swap : (closedManifold X).carrier ≃ₘ^∞⟮𝓡 (d + 1), (𝓡 d).prod (𝓡 1)⟯ X.carrier × Circle :=
  (toProd X).trans (Diffeomorph.prodComm (𝓡 1) (𝓡 d) Circle X.carrier ∞)

private theorem preserves_swap {o : Manifold.Orientation ((𝓡 d).prod (𝓡 1)) (X.carrier × Circle)}
    (h : (Surface.circleOrientation.prod X.orientation).Preserves o Prod.swap) :
    (closedManifold X).orientation.Preserves o (swap X) :=
  Manifold.Orientation.Preserves.diffeomorph_trans (preserves_toProd X)
    (g := Diffeomorph.prodComm (𝓡 1) (𝓡 d) Circle X.carrier ∞) h

private theorem reverses_swap (h : Odd d) : (closedManifold X).orientation.Reverses
    (X.orientation.prod Surface.circleOrientation) (swap X) :=
  preserves_swap X (Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simpa using h))

/-- The exchange of the factors preserves orientation exactly when the dimension of `X` is even. -/
theorem preserves_swap_iff [Nonempty X.carrier] : (closedManifold X).orientation.Preserves
    (X.orientation.prod Surface.circleOrientation) (fun p => ((toProd X p).2, (toProd X p).1)) ↔
      Even d := by
  refine ⟨fun h => ?_, fun h =>
    preserves_swap X (Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using h))⟩
  by_contra hd
  let p : (closedManifold X).carrier := (toProd X).symm (1, Classical.arbitrary X.carrier)
  exact (h p).not_neg (reverses_swap X (Nat.not_even_iff_odd.1 hd) p)

/-- The product of the circle and the two-sphere is `S² × S¹`. -/
theorem isSphereTimesCircle : (closedManifold (.sphere 2)).IsSphereTimesCircle :=
  ⟨swap _, (preserves_swap_iff (.sphere 2)).2 even_two⟩

/-- Reversing the orientation of `X` reverses the orientation of `S¹ × X`. -/
theorem closedManifold_reverse : closedManifold X.reverse = (closedManifold X).reverse := by
  have h : Manifold.ModelChange.orientation (M := Circle × X.carrier) (h := chartAt_mem_source X)
      (contMDiffOn_model d 1) (contMDiffOn_model_symm d 1)
        (Surface.circleOrientation.prod (-X.orientation)) = -(closedManifold X).orientation := by
    rw [Manifold.Orientation.prod_neg, Manifold.ModelChange.orientation_neg]
    rfl
  exact congrArg (fun o : Manifold.Orientation (𝓡 (d + 1)) (Space X) =>
    ({ carrier := Space X, orientation := o } : ClosedOrientedManifold (d + 1))) h

/-- The product of the circle and a closed curve `M` is the product `M × S¹` used for the reduction
of field theories along the circle, through the map `(z, x) ↦ (x, z⁻¹)`. -/
theorem exists_isCircleProduct (M : ClosedOrientedManifold 1) :
    ∃ e : (closedManifold M).carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle,
      (∀ p, e p = ((toProd M p).2, (toProd M p).1⁻¹)) ∧
        ∃ L, (closedManifold M).IsCircleProduct L M e := by
  let c : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    ⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩
  have h : (M.orientation.prod (-Surface.circleOrientation)).Preserves
      (M.orientation.prod Surface.circleOrientation)
      ((Diffeomorph.refl (𝓡 1) M.carrier ∞).prodCongr c) :=
    Manifold.Orientation.Preserves.prodMap M.orientation.preservesAt_id
      (fun z => (Surface.reverses_circleOrientation_inv z).of_neg_right) mdifferentiable_id
      (c.mdifferentiable (by simp))
  rw [Manifold.Orientation.prod_neg] at h
  exact ⟨(swap M).trans ((Diffeomorph.refl (𝓡 1) M.carrier ∞).prodCongr c), fun _ => rfl, _,
    (reverses_swap M odd_one).diffeomorph_trans h, rfl⟩

end Published2.CircleProductSanity

end
