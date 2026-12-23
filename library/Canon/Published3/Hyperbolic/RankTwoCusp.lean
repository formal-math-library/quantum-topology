/-
The quotient of hyperbolic 3-space by two independent parabolic translations.
-/
import Canon.Hyperbolic.Manifold
import Canon.Published3.Hyperbolic.ParabolicGroup
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Rank-2 cusps

Two translations of the upper half-space by complex numbers that are linearly independent over the
real numbers generate a free abelian group of parabolic isometries.  The quotient of the closed
horoball of height one by this group is a rank-2 cusp, the product of a Euclidean torus and the ray
`[1, ∞)`.

The quotient of the whole of hyperbolic 3-space by the group is a complete hyperbolic manifold, in
which the rank-2 cusp is a closed neighbourhood of an end.

## Main definitions

* `Published3.Hyperbolic.RankTwoCusp b`: the rank-2 cusp of a real basis `b` of `ℂ`.
* `Published3.Hyperbolic.rankTwoCuspHomeomorph b`: the rank-2 cusp is the product of a Euclidean
  torus and a ray.
* `Published3.Hyperbolic.cuspStructure b`: the complete hyperbolic structure of the orbit space of
  hyperbolic 3-space.
-/

noncomputable section

namespace Published3.Hyperbolic

open _root_.Hyperbolic

variable (b : Module.Basis (Fin 2) ℝ ℂ)

/-- The closed horoball `{(z, t) | 1 ≤ t}` of height one about the point at infinity, with the
action of the parabolic group of rank two of `b`. -/
def unitHoroball : SubMulAction (parabolicGroup b) UpperHalfSpace where
  carrier := {p | 1 ≤ p.t}
  smul_mem' g p hp := by
    obtain ⟨m, n, h⟩ := mem_closure_pair_translation.1 g.2
    change 1 ≤ (g.1 p).t
    rw [h]
    exact hp

/-- The **rank-2 cusp** `H / G` of a real basis `b` of `ℂ`: the quotient of the closed horoball
`H = {(z, t) | 1 ≤ t}` by the parabolic group `G` of rank two of `b`, which the translations
`(z, t) ↦ (z + b₀, t)` and `(z, t) ↦ (z + b₁, t)` generate.

See more: purcell-hyperbolic-knot-theory p.101
See more: purcell-hyperbolic-knot-theory p.102 -/
abbrev RankTwoCusp : Type :=
  MulAction.orbitRel.Quotient (parabolicGroup b) (unitHoroball b)

/-- The class in the torus `ℂ / (ℤ b₀ + ℤ b₁)` and the height of a point of the horoball. -/
private def torusAndHeight (p : unitHoroball b) :
    (ℂ ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup) × Set.Ici (1 : ℝ) :=
  (QuotientAddGroup.mk p.1.z, ⟨p.1.t, p.2⟩)

/-- Two points of the horoball have the same class and height exactly when they have the same
orbit. -/
private theorem torusAndHeight_eq_iff (p q : unitHoroball b) :
    torusAndHeight b p = torusAndHeight b q ↔
      MulAction.orbitRel (parabolicGroup b) (unitHoroball b) p q := by
  have h : -p.1.z + q.1.z ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup ↔
      ∃ m n : ℤ, p.1.z = q.1.z + (m * b 0 + n * b 1) := by
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨-c 0, -c 1, ?_⟩
      rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul] at hc
      push_cast
      linear_combination hc
    · rintro ⟨m, n, h⟩
      refine ⟨![-m, -n], ?_⟩
      rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination h
  refine Prod.ext_iff.trans ((and_congr (QuotientAddGroup.eq.trans h) Subtype.ext_iff).trans ?_)
  constructor
  · rintro ⟨⟨m, n, h⟩, ht⟩
    exact ⟨⟨_, mem_closure_pair_translation.2 ⟨m, n, rfl⟩⟩,
      Subtype.ext (UpperHalfSpace.ext h.symm ht.symm)⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hg
    exact ⟨⟨m, n, rfl⟩, rfl⟩

/-- The class in the torus and the height form an open quotient map. -/
private theorem isOpenQuotientMap_torusAndHeight : IsOpenQuotientMap (torusAndHeight b) := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  let e : unitHoroball b ≃ₜ ℂ × Set.Ici (1 : ℝ) :=
    { toFun := fun p => (p.1.z, ⟨p.1.t, p.2⟩)
      invFun := fun q => ⟨UpperHalfSpace.mk q.1 q.2 (one_pos.trans_le q.2.2), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (hz.comp continuous_subtype_val).prodMk
        ((ht.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)) _) _ }
  exact (QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id).comp e.isOpenQuotientMap

/-- The rank-2 cusp **is a Euclidean torus times a ray**: the homeomorphism onto the product of the
torus `ℂ / (ℤ b₀ + ℤ b₁)` and the ray `[1, ∞)` that sends the orbit of the point `(z, t)` to the
pair of the class of `z` and `t`.

See more: purcell-hyperbolic-knot-theory p.102 -/
def rankTwoCuspHomeomorph : RankTwoCusp b ≃ₜ
    (ℂ ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup) × Set.Ici (1 : ℝ) :=
  (Equiv.ofBijective (Quotient.lift (torusAndHeight b) fun p q => (torusAndHeight_eq_iff b p q).2)
    ⟨fun p q => Quotient.inductionOn₂ p q fun p q h =>
      Quotient.sound ((torusAndHeight_eq_iff b p q).1 h),
    fun m => let ⟨p, hp⟩ := (isOpenQuotientMap_torusAndHeight b).surjective m
      ⟨Quotient.mk _ p, hp⟩⟩).toHomeomorphOfContinuousOpen
    ((isOpenQuotientMap_torusAndHeight b).continuous.quotient_lift _)
    (.of_comp continuous_quotient_mk' Quotient.mk_surjective
      (isOpenQuotientMap_torusAndHeight b).isOpenMap)

/-- The **complete hyperbolic structure of `H³/G`** for the parabolic group `G` of rank two of `b`:
hyperbolic 3-space covers its orbit space, and `G` is the group of the covering.  The orbits of the
points of height at least one form the rank-2 cusp `H/G`.

See more: purcell-hyperbolic-knot-theory p.99
See more: purcell-hyperbolic-knot-theory p.102
See more: thurston-gt3m-notes p.108
Convention: the whole of hyperbolic space is divided by the group, not only a horoball. -/
def cuspStructure :
    CompleteStructure (MulAction.orbitRel.Quotient (parabolicGroup b) UpperHalfSpace) where
  Γ := parabolicGroup b
  free := eq_one_of_mem_closure_pair_translation_of_fixed (b 0) (b 1)
  properlyDiscontinuous := finite_closure_pair_translation_closedBall_inter (by
    convert b.linearIndependent using 1
    exact funext fun i => by fin_cases i <;> rfl)
  homeomorph := Homeomorph.refl _

end Published3.Hyperbolic
