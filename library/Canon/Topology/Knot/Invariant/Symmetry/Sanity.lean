/-
Tests for `Canon.Topology.Knot.Invariant.Symmetry`.
-/
import Canon.Topology.Knot.Invariant.Symmetry
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilChiral

/-!
# Tests for `Canon.Topology.Knot.Invariant.Symmetry`

## Mirror image and inverse of a knot

The tests of `ParametrizedKnot.mirror` and `ParametrizedKnot.inverse` go through the dictionary
between maps of the circle and periodic curves (`Canon.Lemmas.Knot.CircleMap`), which turns the
two operations into `Knot.Link.mirror` and `Knot.Link.reverse`.
-/

namespace ParametrizedKnot

namespace SymmetrySanity

open scoped Manifold ContDiff

/-! ### The reflection -/

section Reflection

/-- The map used for the mirror image is `(x, y, z) ↦ (x, y, -z)`. -/
theorem mirrorMap_apply_eq (p : EuclideanSpace ℝ (Fin 3)) :
    mirrorMap p = !₂[p 0, p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [mirrorMap]
  ring

/-- The map used for the mirror image is the orthogonal reflection of `ℝ³` across the plane
`z = 0`, the plane orthogonal to the third basis vector. -/
theorem mirrorMap_eq_reflection (p : EuclideanSpace ℝ (Fin 3)) :
    mirrorMap p =
      (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection p := by
  rw [InnerProductGeometry.reflection_orthogonal_single_two, mirrorMap_apply_eq]

/-- The map used for the mirror image of a map of the circle is the reflection `Knot.mirrorMap`
used for the mirror image `Knot.Link.mirror` of a periodic curve. -/
theorem mirrorMap_eq_knot_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    mirrorMap p = Knot.mirrorMap p := by
  rw [mirrorMap_apply_eq, Knot.mirrorMap_apply]

/-- The points that the reflection fixes are those of the plane `z = 0`: it is a reflection
across a plane, not the antipodal map, which fixes the origin only. -/
theorem mirrorMap_eq_self_iff (p : EuclideanSpace ℝ (Fin 3)) : mirrorMap p = p ↔ p 2 = 0 := by
  rw [mirrorMap_apply_eq]
  constructor
  · intro h
    have h2 : -p 2 = p 2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    linarith
  · intro h
    ext i
    fin_cases i <;> simp [h]

/-- The reflection sends the third basis vector to its opposite. -/
theorem mirrorMap_single_two :
    mirrorMap (EuclideanSpace.single 2 (1 : ℝ)) = -EuclideanSpace.single 2 (1 : ℝ) := by
  rw [mirrorMap_apply_eq]
  ext i
  fin_cases i <;> simp

/-- The reflection reverses the orientation of `ℝ³`: its determinant is `-1`. -/
theorem det_mirrorMap :
    LinearMap.det (mirrorMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have e : (mirrorMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ((ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection).toLinearMap :=
    LinearMap.ext fun p => mirrorMap_eq_reflection p
  rw [e, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

/-- The reflection is an involution. -/
theorem mirrorMap_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) : mirrorMap (mirrorMap p) = p := by
  rw [mirrorMap_apply_eq, mirrorMap_apply_eq]
  ext i
  fin_cases i <;> simp

/-- The reflection keeps distances. -/
theorem dist_mirrorMap (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (mirrorMap p) (mirrorMap q) = dist p q := by
  rw [mirrorMap_eq_reflection, mirrorMap_eq_reflection, LinearIsometryEquiv.dist_map]

end Reflection

/-! ### The mirror image -/

section Mirror

variable (k : ParametrizedKnot)

/-- The mirror image changes the sign of the third coordinate of every point of the knot. -/
theorem mirror_apply_eq (z : Circle) : k.mirror z = !₂[k z 0, k z 1, -k z 2] :=
  mirrorMap_apply_eq (k z)

/-- Taking the mirror image twice gives the knot back, as a map of the circle. -/
theorem mirror_mirror : k.mirror.mirror = k :=
  DFunLike.ext _ _ fun z => mirrorMap_mirrorMap (k z)

/-- The mirror image of a map of the circle and the mirror image `Knot.Link.mirror` of a periodic
curve are the same operation: the periodic curve of the mirror image is the mirror image of the
periodic curve. -/
theorem toLink_mirror : k.mirror.toLink = k.toLink.mirror :=
  Knot.Link.ext fun i t => by
    rw [toLink_apply]
    exact mirrorMap_apply_eq (k (Circle.exp t))

/-- The same in the other direction: the map of the circle of the mirror image of a periodic
curve is the mirror image of its map of the circle. -/
theorem toParametrizedKnot_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.mirror.toParametrizedKnot = K.toParametrizedKnot.mirror := by
  have h := toLink_mirror K.toParametrizedKnot
  rw [Knot.Link.toParametrizedKnot_toLink] at h
  rw [← h, toLink_toParametrizedKnot]

/-- The mirror image is well defined on isotopy classes: the mirror images of isotopic knots are
isotopic. -/
theorem mirror_isotopic_mirror {f g : ParametrizedKnot} (h : f.Isotopic g) :
    f.mirror.Isotopic g.mirror := by
  rw [← toLink_isotopicB_iff] at h ⊢
  rw [toLink_mirror, toLink_mirror]
  exact h.mirror

/-- Two knots are isotopic exactly when their mirror images are. -/
theorem mirror_isotopic_mirror_iff {f g : ParametrizedKnot} :
    f.mirror.Isotopic g.mirror ↔ f.Isotopic g := by
  refine ⟨fun h => ?_, mirror_isotopic_mirror⟩
  have h' := mirror_isotopic_mirror h
  rwa [mirror_mirror, mirror_mirror] at h'

/-- The mirror image induces a map of the set of knot types, and this map is an involution. -/
theorem exists_involutive_knotType_mirror :
    ∃ m : KnotType → KnotType, (∀ f : ParametrizedKnot, m (KnotType.mk f) = KnotType.mk f.mirror) ∧
      Function.Involutive m := by
  have key : ∀ f : ParametrizedKnot,
      KnotType.mk (Classical.choose (KnotType.mk_surjective (KnotType.mk f))).mirror =
        KnotType.mk f.mirror := fun f =>
    KnotType.mk_eq_mk_iff.2 (mirror_isotopic_mirror
      (KnotType.mk_eq_mk_iff.1 (Classical.choose_spec (KnotType.mk_surjective (KnotType.mk f)))))
  refine ⟨fun K => KnotType.mk (Classical.choose (KnotType.mk_surjective K)).mirror, key, ?_⟩
  intro K
  obtain ⟨f, rfl⟩ := KnotType.mk_surjective K
  show KnotType.mk (Classical.choose (KnotType.mk_surjective (KnotType.mk
    (Classical.choose (KnotType.mk_surjective (KnotType.mk f))).mirror))).mirror = KnotType.mk f
  rw [key f, key f.mirror, mirror_mirror]

/-- The reflection across any other plane gives the same knot type: if `g` is `f` followed by the
reflection across the plane through the point `p` orthogonal to the unit vector `v`, then `g` is
isotopic to the mirror image of `f`. -/
theorem mirror_isotopic_of_reflection (f g : ParametrizedKnot) (p v : EuclideanSpace ℝ (Fin 3))
    (hv : ‖v‖ = 1)
    (h : ∀ z, g z = EuclideanGeometry.reflection (AffineSubspace.mk' p (ℝ ∙ v)ᗮ) (f z)) :
    f.mirror.Isotopic g := by
  rw [← toLink_isotopicB_iff]
  refine Knot.Link.isotopic_of_reflections f.toLink f.mirror.toLink g.toLink
    (v₀ := (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (v₁ := v) (by simp) hv
    0 p (fun i t => ?_) (fun i t => ?_)
  · rw [sub_zero, ← InnerProductGeometry.reflection_orthogonal_singleton_apply (by simp)]
    exact mirrorMap_eq_reflection _
  · rw [toLink_apply, h, InnerProductGeometry.reflection_mk'_orthogonal_singleton_apply hv]
    rfl

/-- For every plane through the origin, given by a unit normal vector `v`, the knot followed by
the reflection across that plane is again a knot, and it is isotopic to the mirror image: the
knot type of the mirror image does not depend on the plane. -/
theorem exists_reflection_isotopic_mirror (f : ParametrizedKnot) (v : EuclideanSpace ℝ (Fin 3))
    (hv : ‖v‖ = 1) :
    ∃ g : ParametrizedKnot, (∀ z, g z = (ℝ ∙ v)ᗮ.reflection (f z)) ∧ f.mirror.Isotopic g := by
  have hg : ∀ z, (f.toLink.mapEquiv
      (ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv).toParametrizedKnot z =
        (ℝ ∙ v)ᗮ.reflection (f z) := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Knot.Link.toParametrizedKnot_exp]
    rfl
  refine ⟨_, hg, mirror_isotopic_of_reflection f _ 0 v hv fun z => ?_⟩
  rw [hg, InnerProductGeometry.reflection_mk'_orthogonal_singleton_apply hv, sub_zero,
    ← InnerProductGeometry.reflection_orthogonal_singleton_apply hv]

/-- The plane circle is its own mirror image. -/
theorem mirror_standardCircle : standardCircle.mirror = standardCircle :=
  DFunLike.ext _ _ fun z => by
    have h2 : standardCircle z 2 = 0 := rfl
    rw [mirror_apply_eq]
    ext i
    fin_cases i
    · rfl
    · rfl
    · show -(standardCircle z 2) = standardCircle z 2
      rw [h2, neg_zero]

/-- The mirror image of the trefoil of this model, the left trefoil
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, is the right trefoil. -/
theorem mirror_trefoil : trefoil.mirror = Knot.rightTrefoil.toParametrizedKnot := by
  rw [← Knot.toParametrizedKnot_leftTrefoil, ← toParametrizedKnot_mirror]
  rfl

/-- **The trefoil is not isotopic to its mirror image**: the mirror image of the left trefoil is
a different knot, the right trefoil. -/
theorem not_isotopic_trefoil_mirror : ¬ trefoil.Isotopic trefoil.mirror := by
  rw [mirror_trefoil, ← Knot.toParametrizedKnot_leftTrefoil,
    Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.not_isotopic_leftTrefoil_rightTrefoil

/-- The trefoil and its mirror image have different knot types. -/
theorem mk_mirror_trefoil_ne : KnotType.mk trefoil.mirror ≠ KnotType.mk trefoil :=
  fun h => not_isotopic_trefoil_mirror (KnotType.mk_eq_mk_iff.1 h.symm)

/-- **The figure-eight knot is isotopic to its mirror image.** -/
theorem figureEight_isotopic_mirror :
    Knot.figureEight.toParametrizedKnot.Isotopic Knot.figureEight.toParametrizedKnot.mirror := by
  rw [← toParametrizedKnot_mirror, Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.figureEight_isotopic_mirror

end Mirror

/-! ### The inverse -/

section Inverse

variable (k : ParametrizedKnot)

/-- The inverse runs through the knot backwards: the point `e^{it}` of the circle goes where the
knot sends `e^{-it}`. -/
theorem inverse_exp (t : ℝ) : k.inverse (Circle.exp t) = k (Circle.exp (-t)) := by
  rw [inverse_apply, Circle.exp_neg]

/-- The inverse is the knot composed with the complex conjugation `z ↦ z̄` of the unit circle. -/
theorem inverse_apply_of_conj (z w : Circle) (h : (w : ℂ) = (starRingEnd ℂ) (z : ℂ)) :
    k.inverse z = k w := by
  rw [inverse_apply]
  congr 1
  exact Circle.ext ((Circle.coe_inv_eq_conj z).trans h.symm)

/-- Taking the inverse twice gives the knot back, as a map of the circle. -/
theorem inverse_inverse : k.inverse.inverse = k :=
  DFunLike.ext _ _ fun z => by rw [inverse_apply, inverse_apply, inv_inv]

/-- The velocity of the inverse at the parameter `t` is the opposite of the velocity of the knot
at the parameter `-t`: the inverse carries the opposite orientation. -/
theorem deriv_inverse (t : ℝ) :
    deriv (fun s => k.inverse (Circle.exp s)) t = -deriv (fun s => k (Circle.exp s)) (-t) := by
  have e : (fun s => k.inverse (Circle.exp s)) = fun s => (fun u => k (Circle.exp u)) (-s) :=
    funext fun s => inverse_exp k s
  rw [e]
  exact deriv_comp_neg (fun u => k (Circle.exp u)) t

/-- The inverse of a map of the circle and the reverse `Knot.Link.reverse` of a periodic curve
are the same operation: the periodic curve of the inverse is the reverse of the periodic
curve. -/
theorem toLink_inverse : k.inverse.toLink = k.toLink.reverse :=
  Knot.Link.ext fun i t => by
    rw [toLink_apply, Knot.Link.reverse_apply, toLink_apply, inverse_exp]

/-- The same in the other direction: the map of the circle of the reverse of a periodic curve is
the inverse of its map of the circle. -/
theorem toParametrizedKnot_reverse
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.reverse.toParametrizedKnot = K.toParametrizedKnot.inverse := by
  have h := toLink_inverse K.toParametrizedKnot
  rw [Knot.Link.toParametrizedKnot_toLink] at h
  rw [← h, toLink_toParametrizedKnot]

/-- The inverse is well defined on isotopy classes: the inverses of isotopic knots are
isotopic. -/
theorem inverse_isotopic_inverse {f g : ParametrizedKnot} (h : f.Isotopic g) :
    f.inverse.Isotopic g.inverse := by
  rw [← toLink_isotopicB_iff] at h ⊢
  rw [toLink_inverse, toLink_inverse]
  exact h.reverse

/-- Two knots are isotopic exactly when their inverses are. -/
theorem inverse_isotopic_inverse_iff {f g : ParametrizedKnot} :
    f.inverse.Isotopic g.inverse ↔ f.Isotopic g := by
  refine ⟨fun h => ?_, inverse_isotopic_inverse⟩
  have h' := inverse_isotopic_inverse h
  rwa [inverse_inverse, inverse_inverse] at h'

/-- The inverse induces a map of the set of knot types, and this map is an involution. -/
theorem exists_involutive_knotType_inverse :
    ∃ m : KnotType → KnotType,
      (∀ f : ParametrizedKnot, m (KnotType.mk f) = KnotType.mk f.inverse) ∧
        Function.Involutive m := by
  have key : ∀ f : ParametrizedKnot,
      KnotType.mk (Classical.choose (KnotType.mk_surjective (KnotType.mk f))).inverse =
        KnotType.mk f.inverse := fun f =>
    KnotType.mk_eq_mk_iff.2 (inverse_isotopic_inverse
      (KnotType.mk_eq_mk_iff.1 (Classical.choose_spec (KnotType.mk_surjective (KnotType.mk f)))))
  refine ⟨fun K => KnotType.mk (Classical.choose (KnotType.mk_surjective K)).inverse, key, ?_⟩
  intro K
  obtain ⟨f, rfl⟩ := KnotType.mk_surjective K
  show KnotType.mk (Classical.choose (KnotType.mk_surjective (KnotType.mk
    (Classical.choose (KnotType.mk_surjective (KnotType.mk f))).inverse))).inverse = KnotType.mk f
  rw [key f, key f.inverse, inverse_inverse]

/-- The inverse is the knot run through an orientation reversing diffeomorphism of the circle: a
reparametrization of degree `-1`. -/
theorem reparam_neg_one_inverse : Reparam (-1) k k.inverse := by
  refine ⟨fun z => z⁻¹, ⟨fun t => -t, contDiff_neg, fun t => ?_, fun t => ?_, fun t => ?_⟩, rfl⟩
  · rw [deriv_neg]
    norm_num
  · push_cast
    ring
  · rw [Circle.exp_neg]

/-- The inverse is never the knot run through an orientation preserving diffeomorphism of the
circle: as oriented parametrized curves a knot and its inverse differ, whatever the knot. -/
theorem not_reparam_one_inverse : ¬ Reparam 1 k k.inverse := by
  rintro ⟨φ, ⟨φ', hφ', hpos, -, hφ⟩, hk⟩
  have hinv : ∀ z, φ z = z⁻¹ := fun z => (k.injective' (congrFun hk z)).symm
  have hexp : ∀ t : ℝ, Complex.exp ((φ' t : ℂ) * Complex.I) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have h1 : Circle.exp (φ' t) = Circle.exp (-t) :=
      (hφ t).symm.trans ((hinv _).trans (Circle.exp_neg t).symm)
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    simpa only [Circle.coe_exp] using h2
  have hd : ∀ t : ℝ, deriv φ' t = -1 := by
    intro t
    have hφd : HasDerivAt φ' (deriv φ' t) t := (hφ'.differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((φ' s : ℂ) * Complex.I))
        (Complex.exp ((φ' t : ℂ) * Complex.I) * (((deriv φ' t : ℝ) : ℂ) * Complex.I)) t :=
      (hφd.ofReal_comp.mul_const Complex.I).cexp
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (((-s : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * (((-1 : ℝ) : ℂ) * Complex.I)) t :=
      (((hasDerivAt_neg t).ofReal_comp).mul_const Complex.I).cexp
    have hfun : (fun s : ℝ => Complex.exp ((φ' s : ℂ) * Complex.I)) =
        fun s : ℝ => Complex.exp (((-s : ℝ) : ℂ) * Complex.I) := funext hexp
    rw [hfun, hexp t] at h1
    have h3 := h1.unique h2
    have h4 := mul_left_cancel₀ (Complex.exp_ne_zero _) h3
    have h5 := mul_right_cancel₀ Complex.I_ne_zero h4
    exact_mod_cast h5
  have h0 := hpos 0
  rw [hd 0] at h0
  norm_num at h0

/-- Every orientation reversing reparametrization of a knot is isotopic to its inverse: the
choice of the diffeomorphism of the circle that runs it backwards does not matter. -/
theorem inverse_isotopic_of_reparam_neg_one {g : ParametrizedKnot} (h : Reparam (-1) k g) :
    k.inverse.Isotopic g := by
  obtain ⟨φ, ⟨φ', hφ', hpos, hper, hφ⟩, hg⟩ := h
  refine Reparam.isotopic ⟨fun z => (φ z)⁻¹, ⟨fun t => -φ' t, hφ'.neg, fun t => ?_, fun t => ?_,
    fun t => ?_⟩, ?_⟩
  · have h1 := hpos t
    have e : deriv (fun t => -φ' t) t = -deriv φ' t := deriv.neg
    rw [e]
    push_cast at h1 ⊢
    linarith
  · have h1 := hper t
    push_cast at h1 ⊢
    linarith
  · show (φ (Circle.exp t))⁻¹ = Circle.exp (-φ' t)
    rw [hφ, Circle.exp_neg]
  · funext z
    rw [hg, Function.comp_apply, Function.comp_apply, inverse_apply, inv_inv]

/-- **The trefoil is invertible**: it is isotopic to its inverse. -/
theorem trefoil_isotopic_inverse : trefoil.Isotopic trefoil.inverse := by
  rw [← Knot.toParametrizedKnot_leftTrefoil, ← toParametrizedKnot_reverse,
    Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.leftTrefoil_isotopic_reverse

/-- The plane circle is isotopic to its inverse, the circle run clockwise. -/
theorem standardCircle_isotopic_inverse : standardCircle.Isotopic standardCircle.inverse := by
  rw [← Knot.toParametrizedKnot_unknot, ← toParametrizedKnot_reverse,
    Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.unknot_isotopic_reverse

/-- The figure-eight knot is isotopic to its inverse. -/
theorem figureEight_isotopic_inverse :
    Knot.figureEight.toParametrizedKnot.Isotopic
      Knot.figureEight.toParametrizedKnot.inverse := by
  rw [← toParametrizedKnot_reverse, Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.figureEight_isotopic_reverse

/-- The two operations commute: the inverse of the mirror image is the mirror image of the
inverse. -/
theorem inverse_mirror : k.mirror.inverse = k.inverse.mirror := rfl

/-- The trefoil is not isotopic to the inverse of its mirror image either. -/
theorem not_isotopic_trefoil_inverse_mirror : ¬ trefoil.Isotopic trefoil.mirror.inverse := by
  rw [mirror_trefoil, ← Knot.toParametrizedKnot_leftTrefoil, ← toParametrizedKnot_reverse,
    Knot.Link.toParametrizedKnot_isotopic_iff]
  exact Knot.not_isotopic_leftTrefoil_reverse_rightTrefoil

end Inverse

end SymmetrySanity

end ParametrizedKnot
