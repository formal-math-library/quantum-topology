/-
Tests of the reduced stated skein algebra of a punctured bordered surface.
-/
import Canon.Skein.Stated.ReducedQuotient
import Canon.Skein.ReducedStated.Sanity
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Lemmas.Skein.TriangleTorusCorners
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.PuncturedBorderedCompl

/-!
# Tests of the reduced stated skein algebra of a punctured bordered surface

* For a punctured bordered surface, `Skein.StatedSkein.Reduced` is the reduced stated skein
  algebra `Skein.ReducedStatedSkein` of Costantino and Lê, with the same quotient map.
* The quotient map is surjective, its kernel is the ideal of bad arcs, the class of a bad arc and
  its products with other elements vanish, and the quotient has the universal property: it is
  the only algebra onto which the stated skein algebra maps with the ideal of bad arcs as
  kernel.
* A punctured bordered surface without boundary has no boundary puncture, and nothing is divided
  out.  The once-punctured torus is an example.
* The bigon: the half-plane without the origin is a punctured bordered surface with two boundary
  punctures.  The arcs around the origin with two different states vanish in its reduced stated
  skein algebra, for any ring; at `r² = -1` in characteristic three the arcs with two equal
  states do not vanish, the algebra is not zero and the quotient map is not injective.
* The triangle: its reduced stated skein algebra is the quantum torus of Costantino and Lê's
  Theorem 7.11, and around each corner the arc with the states `-`, `+` dies while the one with
  the states `+`, `-` survives over every nonzero ring, which fixes the sense of turning.
-/

namespace Skein.ReducedQuotientSanity

open Set PuncturedHalfPlane
open scoped Manifold ContDiff

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
  (hS : Surface.IsPuncturedBordered o) (R : Type*) [CommRing R] (r : Rˣ)

/-- For a punctured bordered surface the quotient is the reduced stated skein algebra
`Skein.ReducedStatedSkein`: an isomorphism of algebras carries one quotient map to the other. -/
theorem exists_algEquiv_reducedStatedSkein :
    ∃ e : StatedSkein.Reduced o hS R r ≃ₐ[R] ReducedStatedSkein o R r,
      ∀ x, e (StatedSkein.toReduced o hS R r x) = ReducedStatedSkein.ofStatedSkein o R r x :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

/-- Every element of the quotient is the class of an element of the stated skein algebra. -/
theorem toReduced_surjective : Function.Surjective (StatedSkein.toReduced o hS R r) :=
  ReducedStatedSanity.ofStatedSkein_surjective o R r

/-- The class of an element is zero exactly when the element lies in the ideal of bad arcs. -/
theorem toReduced_eq_zero_iff (x : StatedSkein o R r) :
    StatedSkein.toReduced o hS R r x = 0 ↔ x ∈ StatedSkein.badArcIdeal o R r :=
  ReducedStatedSanity.ofStatedSkein_eq_zero_iff o R r x

/-- Two elements have the same class exactly when their difference lies in the ideal of bad
arcs. -/
theorem toReduced_eq_iff (x y : StatedSkein o R r) :
    StatedSkein.toReduced o hS R r x = StatedSkein.toReduced o hS R r y ↔
      x - y ∈ StatedSkein.badArcIdeal o R r :=
  ReducedStatedSanity.ofStatedSkein_eq_iff o R r x y

/-- The element that a bad arc represents is zero in the quotient, and so is its product with
any two elements, one on each side: the ideal that is divided out is two-sided. -/
theorem mul_toReduced_mk_mul {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    (h : T.IsBadArc o) (x y : StatedSkein.Reduced o hS R r) :
    StatedSkein.toReduced o hS R r (StatedSkein.mk o R r T) = 0 ∧
      x * StatedSkein.toReduced o hS R r (StatedSkein.mk o R r T) * y = 0 := by
  have h0 : StatedSkein.toReduced o hS R r (StatedSkein.mk o R r T) = 0 :=
    ReducedStatedSanity.ofStatedSkein_mk_eq_zero o R r h
  exact ⟨h0, by rw [h0, mul_zero, zero_mul]⟩

/-- **Universal property of the quotient.**  A homomorphism of algebras on the stated skein
algebra that vanishes on the elements that bad arcs represent factors through the quotient map,
by a unique homomorphism of algebras. -/
theorem existsUnique_lift {B : Type*} [Ring B] [Algebra R B] (φ : StatedSkein o R r →ₐ[R] B)
    (h : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ, T.IsBadArc o →
      φ (StatedSkein.mk o R r T) = 0) :
    ∃! φ' : StatedSkein.Reduced o hS R r →ₐ[R] B,
      ∀ x, φ' (StatedSkein.toReduced o hS R r x) = φ x :=
  ReducedStatedSanity.existsUnique_lift o R r φ h

/-- **The quotient is determined by its kernel.**  An algebra `A` with a surjective homomorphism
of algebras from the stated skein algebra whose kernel is the ideal of bad arcs is the quotient:
there is exactly one isomorphism of algebras from the quotient to `A` that carries the quotient
map to the given homomorphism. -/
theorem existsUnique_algEquiv {A : Type*} [Ring A] [Algebra R A] (π : StatedSkein o R r →ₐ[R] A)
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ x ∈ StatedSkein.badArcIdeal o R r) :
    ∃! e : StatedSkein.Reduced o hS R r ≃ₐ[R] A,
      ∀ x, e (StatedSkein.toReduced o hS R r x) = π x := by
  obtain ⟨φ', hφ', -⟩ := existsUnique_lift o hS R r π fun T hT =>
    (hker _).2 (ReducedStatedSanity.mk_mem_badArcIdeal o R r hT)
  have hinj : Function.Injective φ' := by
    intro a b hab
    obtain ⟨x, rfl⟩ := toReduced_surjective o hS R r a
    obtain ⟨y, rfl⟩ := toReduced_surjective o hS R r b
    rw [hφ', hφ', ← sub_eq_zero, ← map_sub, hker] at hab
    exact (toReduced_eq_iff o hS R r x y).2 hab
  have hsurj : Function.Surjective φ' := fun a => by
    obtain ⟨x, rfl⟩ := hπ a
    exact ⟨_, hφ' x⟩
  refine ⟨AlgEquiv.ofBijective φ' ⟨hinj, hsurj⟩, hφ', fun e he => ?_⟩
  refine AlgEquiv.ext fun a => ?_
  obtain ⟨x, rfl⟩ := toReduced_surjective o hS R r a
  rw [he]
  exact (hφ' x).symm

/-- On a punctured bordered surface without boundary punctures there is no bad arc and nothing
is divided out: the quotient map is bijective. -/
theorem toReduced_bijective_of_forall_not_isOrientedCorner
    (h : ∀ ψ : EuclideanHalfSpace 2 → S, ¬IsOrientedCorner o ψ) :
    Function.Bijective (StatedSkein.toReduced o hS R r) :=
  (ReducedStatedSanity.ofStatedSkein_bijective_of_forall_not_isOrientedCorner o R r h).2

/-- On a punctured bordered surface without boundary, a closed surface minus finitely many
points, the quotient map is bijective: the reduced stated skein algebra is the stated skein
algebra. -/
theorem toReduced_bijective_of_boundary_eq_empty (h : (𝓡∂ 2).boundary S = ∅) :
    Function.Bijective (StatedSkein.toReduced o hS R r) := by
  refine ⟨fun x y hxy => ?_, toReduced_surjective o hS R r⟩
  have hbot : StatedSkein.badArcIdeal o R r ≤ ⊥ :=
    (ReducedStatedSanity.badArcIdeal_le_iff o R r _).2 fun T hT =>
      absurd hT (ReducedStatedSanity.not_isBadArc_of_boundary_eq_empty o h T)
  exact sub_eq_zero.1
    ((TwoSidedIdeal.mem_bot _).1 (hbot ((toReduced_eq_iff o hS R r x y).1 hxy)))

end General

/-- Example without boundary: the once-punctured torus is a punctured bordered surface, and the
quotient map onto its reduced stated skein algebra is bijective, for every ring of coefficients
and every unit. -/
theorem toReduced_bijective_puncturedTorus
    (oK : Manifold.Orientation (𝓡∂ 2) Manifold.TorusOverHalfSpace)
    (p : Manifold.TorusOverHalfSpace) (R : Type*) [CommRing R] (r : Rˣ) :
    Function.Bijective (StatedSkein.toReduced (oK.restrictOpens ⟨{p}ᶜ, isOpen_compl_singleton⟩)
      (Surface.PuncturedBorderedSanity.isPuncturedBordered_torus_compl_singleton oK p) R r) := by
  refine toReduced_bijective_of_boundary_eq_empty _ _ R r (eq_empty_iff_forall_notMem.2 ?_)
  intro x hx
  have h : (x : Manifold.TorusOverHalfSpace) ∈
      (𝓡∂ 2).boundary Manifold.TorusOverHalfSpace := hx
  rw [Manifold.TorusOverHalfSpace.boundary_eq_empty] at h
  exact h

section Bigon

/-- The bigon: the half-plane without the origin, with the orientation of the half-plane, is a
punctured bordered surface.  The closed half-plane is the closed disc minus one point of its
boundary circle, and the origin is a second point of that circle. -/
theorem isPuncturedBordered_puncturedHalfPlane :
    Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  (Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane
    halfPlaneOrientation).restrictOpens (finite_singleton 0) puncturedHalfPlane rfl

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- Example: the half-plane without the origin is a punctured bordered surface; the arc around
the origin with the state `-` on the end met first and the state `+` on the end met second,
counterclockwise around the origin, is a bad arc, and the element it represents is zero in the
reduced stated skein algebra. -/
theorem toReduced_mk_cornerTangle :
    (cornerTangle (-1 : ℤˣ) 1).IsBadArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ∧
      ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
        StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane) hS R r
          (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
            (cornerTangle (-1) 1)) = 0 :=
  ⟨ReducedStatedSanity.isBadArc_cornerTangle, isPuncturedBordered_puncturedHalfPlane,
    (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle R r).2⟩

/-- The same arc with the states `+`, `-` represents the bad arc of the second boundary puncture
of the half-plane without the origin, the point at infinity, and it is zero in the reduced
stated skein algebra as well. -/
theorem toReduced_mk_cornerTangle_pos_neg :
    ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
      StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane) hS R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle 1 (-1))) = 0 :=
  ⟨isPuncturedBordered_puncturedHalfPlane,
    (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_pos_neg R r).2.2⟩

variable {R} {r}

/-- Something that is not divided out: the arc around the origin with one and the same state on
both ends is not zero in the reduced stated skein algebra of the half-plane without the origin,
when `3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem toReduced_mk_cornerTangle_same_ne_zero [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
      StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane) hS R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle ε ε)) ≠ 0 :=
  ⟨isPuncturedBordered_puncturedHalfPlane,
    ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_same_ne_zero h3 hr ε⟩

/-- The reduced stated skein algebra of the half-plane without the origin is not the zero ring,
when `3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem nontrivial_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
      Nontrivial (StatedSkein.Reduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        hS R r) :=
  ⟨isPuncturedBordered_puncturedHalfPlane,
    ReducedStatedSanity.nontrivial_puncturedHalfPlane h3 hr⟩

/-- The quotient map of the half-plane without the origin is not injective, when `3 = 0` and
`r² = -1` in a non-trivial ring of coefficients: the bad arc around the origin is not zero in
the stated skein algebra and is zero in the reduced one. -/
theorem not_injective_toReduced_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (-1) 1) ≠ 0 ∧
      ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
        ¬Function.Injective
          (StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
            hS R r) := by
  have hne : StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle (-1) 1) ≠ 0 := by
    have h := ReducedStatedSanity.mk_cornerTangle_neg_ne_zero h3 hr (-1)
    rwa [neg_neg] at h
  exact ⟨hne, isPuncturedBordered_puncturedHalfPlane,
    (ReducedStatedSanity.not_injective_ofStatedSkein_puncturedHalfPlane h3 hr).2⟩

/-- The same over the field with nine elements `𝔽₃[i]` at its unit `i`, where `3 = 0` and
`i² = -1`: the reduced stated skein algebra of the half-plane without the origin is not zero,
the arcs around the origin with two equal states are not zero in it, and the bad arc is zero in
it although it is not zero in the stated skein algebra. -/
theorem reduced_puncturedHalfPlane_F9 :
    ∃ hS : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane),
      Nontrivial (StatedSkein.Reduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        hS F9 F9.i) ∧
      (∀ ε : ℤˣ, StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        hS F9 F9.i
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle ε ε)) ≠ 0) ∧
      StatedSkein.toReduced (halfPlaneOrientation.restrictOpens puncturedHalfPlane) hS F9 F9.i
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle (-1) 1)) = 0 ∧
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (cornerTangle (-1) 1) ≠ 0 :=
  ⟨isPuncturedBordered_puncturedHalfPlane,
    ReducedStatedSanity.nontrivial_puncturedHalfPlane F9.three_eq_zero F9.i_sq,
    ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_same_ne_zero F9.three_eq_zero F9.i_sq,
    (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle F9 F9.i).2,
    (not_injective_toReduced_puncturedHalfPlane F9.three_eq_zero F9.i_sq).1⟩

end Bigon

section Triangle

universe u

open TriangleQuantumTorus in
/-- **The triangle.**  Its reduced stated skein algebra is the quantum torus of the triangle, by
the values of the quantum trace: an arc around a corner from the side met first counterclockwise
to the side met second goes to a power of a generator for equal states, to `0` for the states
`-`, `+` and to a unit monomial for the states `+`, `-`. -/
theorem exists_algEquiv_triangle (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ hS : Surface.IsPuncturedBordered Surface.ModelTriangle.orientation.{u},
    ∃ e : StatedSkein.Reduced Surface.ModelTriangle.orientation.{u} hS R r ≃ₐ[R]
        TriangleQuantumTorus R (r ^ 2),
      ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) Surface.ModelTriangle.{u})
        (p₁ p₂ : Surface.ModelTriangle.{u} × ℝ),
        p₁.1 ∈ Surface.ModelTriangle.triangulation.{u}.edgeSet (i + 2) →
        p₂.1 ∈ Surface.ModelTriangle.triangulation.{u}.edgeSet (i + 1) →
        (∀ ε : ℤˣ, K.IsVerticalArc p₁ p₂ ε ε →
          e (StatedSkein.toReduced _ hS R r (StatedSkein.mk _ R r K)) =
            ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
              TriangleQuantumTorus R (r ^ 2))) ∧
        (K.IsVerticalArc p₁ p₂ (-1) 1 →
          e (StatedSkein.toReduced _ hS R r (StatedSkein.mk _ R r K)) = 0) ∧
        (K.IsVerticalArc p₁ p₂ 1 (-1) →
          e (StatedSkein.toReduced _ hS R r (StatedSkein.mk _ R r K)) =
            ((r⁻¹ : Rˣ) : R) • ((genUnit (r ^ 2) (i + 1) : TriangleQuantumTorus R (r ^ 2)) *
              ((genUnit (r ^ 2) (i + 2))⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ))) :=
  ⟨Surface.IdealRealization.isPuncturedBordered_of_sideLeTwo,
    ReducedStatedSkein.exists_algEquiv_triangleTorus.{u} R r⟩

/-- **Counterclockwise, not clockwise.**  In the triangle some corner arc with the states `+`,
`-`, read counterclockwise around its corner, is not zero in the reduced stated skein algebra,
over every nonzero ring and for every unit. -/
theorem exists_isCornerArc_pos_neg_toReduced_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (r : Rˣ) :
    ∃ (hS : Surface.IsPuncturedBordered Surface.ModelTriangle.orientation.{u})
      (K : StatedSurfaceTangle (𝓡∂ 2) Surface.ModelTriangle.{u}),
      K.IsCornerArc Surface.ModelTriangle.orientation.{u} 1 (-1) ∧
        StatedSkein.toReduced _ hS R r (StatedSkein.mk _ R r K) ≠ 0 := by
  obtain ⟨hS, e, he⟩ := exists_algEquiv_triangle.{u} R r
  obtain ⟨K, p₁, p₂, hK, hv, h₁, h₂⟩ := exists_isCornerArc_isVerticalArc.{u} (0 + 2) 1 (-1)
  rw [(by decide : (0 : Fin 3) + 2 + 2 = 0 + 1)] at h₂
  refine ⟨hS, K, hK, fun h => ?_⟩
  have hval := (he 0 K p₁ p₂ h₁ h₂).2.2 hv
  rw [h, map_zero, eq_comm, (r⁻¹).isUnit.smul_eq_zero, ← Units.val_mul] at hval
  have : Nontrivial (TriangleQuantumTorus R (r ^ 2)) :=
    ⟨1, 0, fun h' => QuantumTorus.e_ne_zero (0 : Fin 3 → ℤ) (QuantumTorus.e_zero.trans h')⟩
  exact Units.ne_zero _ hval

end Triangle

end Skein.ReducedQuotientSanity
