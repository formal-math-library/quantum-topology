import Canon.CGP.DecoratedCobordism
import Canon.CGP.Sphere.Sanity
import Canon.Published2.DecoratedSurface.Opposite

/-!
# Tests for the opposite of a decorated surface
-/

namespace Published2.DecoratedSurface.Sanity

open scoped Manifold Topology
open AlgebraicTopology BordismB CGP Filter QuantumGroup.UnrolledSl2 RibbonGraphB

variable {r : ℕ}

/-- A marked point and its opposite have different signs, the same place and the same colour. -/
theorem oppositePoint_fields {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    (oppositePoint p).positive ≠ p.positive ∧ (oppositePoint p).pt = p.pt ∧
      (oppositePoint p).colour = p.colour :=
  ⟨Bool.not_ne_self _, rfl, rfl⟩

/-- **Turning a cobordism over.** Turn the cube by half a turn about a horizontal axis, so that its top
face becomes its bottom face. A ribbon that ends there at the marked point `p` of an outgoing surface ends
now at the opposite of `p`, a marked point of the opposite surface, which is incoming. -/
theorem isProductEnd_halfTurn [NeZero r] {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {x : ℝ × ℝ} {v : ℝ × ℝ} {V : WeightModuleB r} {s : Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ true (x, v, V, s) p) :
    IsProductEnd (F := F.reverse) c {q | (1 - q.1, q.2.1, 1 - q.2.2) ∈ N}
      (fun q => φ (1 - q.1, q.2.1, 1 - q.2.2)) false ((1 - x.1, x.2), (-v.1, v.2), V, !s)
      (oppositePoint p) := by
  obtain ⟨hV, hs, g, k, U, δ, hU, hx, hδ, hk, hk01, hlim, hg, hd, hφ⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : ℝ × ℝ → ℝ × ℝ, t = fun q => (1 - q.1, q.2) := ⟨_, rfl⟩
  have htx : t (1 - x.1, x.2) = x := by simp [ht]
  have hr : HasFDerivAt t ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (1 - x.1, x.2) := ht ▸ (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g x := by
    by_contra hn
    rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hd
    exact p.vec_ne_zero (neg_eq_zero.1 hd.symm)
  refine ⟨hV, congrArg not hs, g ∘ t, fun u => 1 - k u, t ⁻¹' U, δ,
    hU.preimage (by rw [ht]; fun_prop), (congrArg (· ∈ U) htx).mpr hx, hδ, continuousOn_const.sub hk, fun u hu => ?_, ?_,
    (congrArg g htx).trans hg, ?_, fun q hq u hu => ?_⟩
  · exact ⟨sub_pos.2 (hk01 u hu).2, sub_lt_self 1 (hk01 u hu).1⟩
  · simpa [level] using hlim.const_sub 1
  · have h₁ := mfderiv_comp (1 - x.1, x.2) (htx.symm ▸ hg') hr.hasMFDerivAt.mdifferentiableAt
    rw [hr.hasMFDerivAt.mfderiv, htx] at h₁
    refine (DFunLike.congr_fun h₁ (-v.1, v.2)).trans (Eq.trans ?_ hd)
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g x) (Prod.ext (neg_neg v.1) rfl)
  · have h₁ := hφ _ hq u hu
    rw [ht] at h₁
    show (1 - q.1, q.2, 1 - (1 - k u)) ∈ N ∧ φ (1 - q.1, q.2, 1 - (1 - k u)) = c (_, g (t q))
    rw [sub_sub_cancel, ht]
    exact h₁

/-- The opposite of the opposite of a marked point is this point again. -/
theorem oppositePoint_oppositePoint {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    (oppositePoint (oppositePoint p)).positive = p.positive ∧
      (oppositePoint (oppositePoint p)).vec = p.vec :=
  ⟨Bool.not_not _, rfl⟩

/-- The opposite of the first marked point of the spheres `Ŝ_k`, a positive point coloured by `V_0`
and framed by the vector `(0, 1, 0)`: it is negative and framed by the same vector. -/
theorem oppositePoint_sphereLeftMark :
    (oppositePoint (sphereLeftMark r)).positive = false ∧
      spaceVector leftPole (oppositePoint (sphereLeftMark r)).vec = EuclideanSpace.single 1 1 :=
  ⟨rfl, (Sphere.Sanity.sphereLeftMark_fields r).2.2.2.2⟩

/-- The opposite of the decorated sphere `Ŝ_k`: the point at `(-1, 0, 0)` is now negative, every
marked point is framed by the old vector `(0, 1, 0)`, and the base point `(0, 0, -1)` and the Lagrangian
subspace are the old ones. -/
theorem opposite_sphere [NeZero r] (k : ℤ) :
    (∃ p ∈ (opposite (CGP.sphere r k)).marks, p.pt = leftPole ∧ p.positive = false) ∧
      (∀ p ∈ (opposite (CGP.sphere r k)).marks, spaceVector p.pt p.vec = EuclideanSpace.single 1 1) ∧
      (∀ i, (opposite (CGP.sphere r k)).base i = bottomPole) ∧
      (opposite (CGP.sphere r k)).lagrangian = (CGP.sphere r k).lagrangian := by
  refine ⟨⟨_, ⟨sphereLeftMark r, Or.inl (Or.inl rfl), rfl⟩, rfl, rfl⟩, ?_, fun _ => rfl, rfl⟩
  rintro _ ⟨p, (rfl | rfl) | ⟨-, rfl⟩, rfl⟩
  · exact (Sphere.Sanity.sphereLeftMark_fields r).2.2.2.2
  · exact (Sphere.Sanity.sphereRightMark_fields r).2.2.2.2
  · exact (Sphere.Sanity.sphereTopMark_fields r k).2.2.2.2

/-- The opposite surface has the other orientation. -/
theorem orientation_opposite (S : CGP.DecoratedSurface r) :
    S.surface.orientation.Reverses (opposite S).surface.orientation id :=
  Manifold.Orientation.reverses_neg_iff.2 fun x => Manifold.Orientation.preservesAt_id _ x

/-- The class of the opposite surface has the same value on every closed curve. -/
theorem evalLoop_opposite (S : CGP.DecoratedSurface r)
    {y : ↥(MarkedPoint.pt '' (opposite S).marks)ᶜ} (γ : Path y y)
    {z : ↥(MarkedPoint.pt '' S.marks)ᶜ} (δ : Path z z)
    (h : ∀ t, (γ t).1 = (δ t).1) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        (opposite S).cohomologyClass =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ δ
        S.cohomologyClass := by
  refine (relativeCohomology.evalLoop_map _ _ _ _).trans ?_
  have hz : z = ⟨y.1, fun hy => y.2 ((pt_image_oppositePoint S.marks).superset hy)⟩ :=
    Subtype.ext ((congrArg Subtype.val δ.source).symm.trans
      ((h 0).symm.trans (congrArg Subtype.val γ.source)))
  subst hz
  congr 2
  ext t
  exact h t

/-- A decorated surface with a point is different from its opposite. -/
theorem opposite_ne (S : CGP.DecoratedSurface r) (x : S.surface.carrier) : opposite S ≠ S := by
  have h1 : ∀ M : ClosedOrientedManifold 2, M.reverse = M → -M.orientation = M.orientation := by
    rintro ⟨⟩ h
    simpa [ClosedOrientedManifold.reverse] using h
  intro h
  have h2 := congrArg (fun o => o.toFun x) (h1 S.surface (congrArg (fun T => T.surface) h))
  exact Module.Ray.ne_neg_self _ h2.symm

/-- The empty decorated surface has an opposite without points. -/
theorem isEmpty_opposite_empty : IsEmpty (opposite (CGP.DecoratedSurface.empty r)).surface.carrier :=
  CGP.DecoratedSurface.isEmpty_surface_empty r

end Published2.DecoratedSurface.Sanity
