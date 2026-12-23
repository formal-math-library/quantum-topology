/-
The cusps of a Kleinian group: its action on the parabolic fixed points, horoballs at them, and
conjugate groups.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Published2.Horoball

/-!
# Cusps of a Kleinian group

The cusps of a hyperbolic 3-manifold `H³/Γ` lift to the parabolic fixed points of `Γ` on the sphere
at infinity `ℂ ∪ {∞}`. The group permutes them, and an embedded neighbourhood of the cusps lifts to
a family of disjoint horoballs that is permuted in the same way. A Möbius transformation carries the
parabolic fixed points of a group to those of the conjugate group.

## Main definitions

* `Published2.KleinianCusps.cuspAction hΓ`: the action of `Γ` on its parabolic fixed points.
* `Published2.KleinianCusps.IsHoroballFamily Γ B`: the sets `B p` are disjoint horoballs at the
  parabolic fixed points `p`, permuted by `Γ`.
* `Published2.KleinianCusps.conjHomeomorph g`: the homeomorphism that the Möbius transformation `g`
  gives between the cusp compactifications of two conjugate groups.
-/

open Hyperbolic Set
open scoped MatrixGroups OnePoint Pointwise

noncomputable section

namespace Published2.KleinianCusps

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Matrices with the same isometry act in the same way at infinity. -/
private theorem moebiusAtInfinity_congr {g h : SL(2, ℂ)} (e : moebius g = moebius h)
    (p : OnePoint ℂ) : moebiusAtInfinity g p = moebiusAtInfinity h p := by
  have h1 : moebius (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  rw [← mul_inv_cancel_left h g, moebiusAtInfinity_mul]
  rcases (moebius_eq_one_iff _).1 h1 with h2 | h2 <;> rw [h2]
  · rw [moebiusAtInfinity_one]
  · rw [moebiusAtInfinity_neg_one]

/-- The **action of a Kleinian group on its cusps**: an element of `Γ`, the isometry of a matrix of
`SL(2, ℂ)`, moves the parabolic fixed points of `Γ` by the Möbius transformation of this matrix.

See more: standard textbooks
Convention: the group consists of orientation-preserving isometries, discrete or not; the cusps are the parabolic fixed points on `ℂ ∪ {∞}`, not their classes. -/
@[reducible]
def cuspAction (hΓ : Γ ≤ orientationPreserving) :
    MulAction Γ {p : OnePoint ℂ // IsParabolicFixedPoint Γ p} where
  smul γ p := ⟨moebiusAtInfinity (hΓ γ.2).choose p,
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity
      (by rw [(hΓ γ.2).choose_spec]; exact γ.2) p.2⟩
  one_smul p := Subtype.ext ((moebiusAtInfinity_congr
    ((hΓ (1 : Γ).2).choose_spec.trans (map_one moebius).symm) p).trans (moebiusAtInfinity_one p))
  mul_smul γ δ p := Subtype.ext ((moebiusAtInfinity_congr ((hΓ (γ * δ).2).choose_spec.trans (by
    rw [map_mul, (hΓ γ.2).choose_spec, (hΓ δ.2).choose_spec]; rfl)) p).trans
      (moebiusAtInfinity_mul _ _ p))

/-- The sets `B p` form a **family of disjoint horoballs at the cusps** of the Kleinian group `Γ`:
for each parabolic fixed point `p` of `Γ` the set `B p` is an open horoball at `p`, an element of
`Γ` that carries `p` to `q` carries `B p` to `B q`, and different horoballs are disjoint. Such a
family consists of the lifts of an embedded horoball neighbourhood of the cusps of `H³/Γ`.

See more: purcell-hyperbolic-knot-theory p.304
Convention: the horoballs are open and may be tangent; `Γ` is any group of isometries, and its elements act on the cusps through matrices, so that for the source's groups, which preserve the orientation, all of them count. -/
structure IsHoroballFamily (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (B : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p} → Set UpperHalfSpace) : Prop where
  /-- Each set is a horoball at its point. -/
  isHoroball : ∀ p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}, Horoball.IsHoroball p (B p)
  /-- The group permutes the horoballs as it permutes the cusps. -/
  image_eq : ∀ (g : SL(2, ℂ)) (p q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}),
    moebius g ∈ Γ → moebiusAtInfinity g p = q → moebius g '' B p = B q
  /-- Different horoballs are disjoint. -/
  disjoint : Pairwise fun p q => Disjoint (B p) (B q)

/-- Conjugation by a Möbius transformation, on the matrices of the elements of a group. -/
private theorem moebius_mem_iff (g h : SL(2, ℂ)) :
    moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ MulAut.conj (moebius g) • Γ := by
  rw [map_mul, map_mul, map_inv]
  exact (Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj (moebius g))).symm

/-- The Möbius transformation `g` on hyperbolic space with the parabolic fixed points of `Γ`. -/
private def cuspidalHomeomorph (g : SL(2, ℂ)) :
    CuspidalHalfSpace Γ ≃ₜ CuspidalHalfSpace (MulAut.conj (moebius g) • Γ) where
  toFun := CuspidalHalfSpace.map g (moebius_mem_iff g)
  invFun := CuspidalHalfSpace.map g⁻¹ fun h => by
    rw [moebius_mem_iff g (g⁻¹ * h * g⁻¹⁻¹)]
    simp [mul_assoc]
  left_inv := by
    rintro (x | p)
    · exact congrArg Sum.inl (inv_smul_smul g x)
    · exact congrArg Sum.inr (Subtype.ext (moebiusAtInfinity_inv_apply g p))
  right_inv := by
    rintro (x | p)
    · exact congrArg Sum.inl (smul_inv_smul g x)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have h := moebiusAtInfinity_inv_apply g⁻¹ p
      rwa [inv_inv] at h

/-- The homeomorphism between the **cusp compactifications of conjugate groups** `Γ` and `g Γ g⁻¹`
that is given by the Möbius transformation `g`: the class of a point of hyperbolic space, or of a
parabolic fixed point, goes to the class of its image under `g`.

See more: standard textbooks
Convention: the conjugate group acts at `g x` as `Γ` does at `x`; the groups need not be discrete. -/
def conjHomeomorph (g : SL(2, ℂ)) :
    CuspCompactification Γ ≃ₜ CuspCompactification (MulAut.conj (moebius g) • Γ) :=
  Homeomorph.Quot.congr (cuspidalHomeomorph g) (by
    rintro (x | p) (y | q)
    · constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨_, Subgroup.smul_mem_pointwise_smul γ _ Γ hγ,
          congrArg (moebius g) (congrArg γ (inv_smul_smul g x))⟩
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩
        exact ⟨γ, hγ, (congrArg γ (inv_smul_smul g x)).symm.trans (smul_left_cancel g h)⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · constructor
      · rintro ⟨a, ha, h⟩
        refine ⟨g * a * g⁻¹, (moebius_mem_iff g a).1 ha, ?_⟩
        change moebiusAtInfinity (g * a * g⁻¹) (moebiusAtInfinity g p) = moebiusAtInfinity g q
        rw [← h, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
      · rintro ⟨b, hb, h⟩
        refine ⟨g⁻¹ * b * g, (moebius_mem_iff g _).2 (by simpa [mul_assoc] using hb), ?_⟩
        change moebiusAtInfinity b (moebiusAtInfinity g p) = moebiusAtInfinity g q at h
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, h, moebiusAtInfinity_inv_apply])

end Published2.KleinianCusps
