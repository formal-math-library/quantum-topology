import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Manifold.Surface.HyperellipticInvolution
import Mathlib.LinearAlgebra.Determinant

/-!
# The half turn of the standard surface

The half turn of space about the axis through the centres of the holes preserves the rounded
profile. On the surface it fixes exactly the `2 * g + 2` points where the boundary circles meet the
axis, and there it is minus the identity on tangent planes, so it preserves orientation: it is a
hyperelliptic involution of the standard surface of each genus, and by the classification every
closed oriented surface has one.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Topology

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The half turn of space about the first axis. -/
def axisTurn : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 0, -q 1, -q 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

/-- The coordinates of a turned point. -/
theorem axisTurn_apply (q : Space) : axisTurn q = !₂[q 0, -q 1, -q 2] := rfl

/-- The half turn is an involution of space. -/
theorem axisTurn_axisTurn (q : Space) : axisTurn (axisTurn q) = q := by
  ext i
  fin_cases i <;> simp [axisTurn_apply]

/-- The half turn keeps the rounded profile. -/
theorem rounded_axisTurn (q : Space) : rounded g (axisTurn q) = rounded g q := by
  have h : ∀ k : Option (Fin g), factor g k (axisTurn q) = factor g k q := fun k => by
    cases k <;> simp [factor, axisTurn_apply]
  simp only [rounded, profile, h]
  simp [axisTurn_apply]

variable (g) in
/-- The half turn of the standard surface. -/
def halfTurn : Surface g ≃ₜ Surface g where
  toFun x := ⟨axisTurn (incl x), (rounded_axisTurn _).trans (toFun_incl x)⟩
  invFun x := ⟨axisTurn (incl x), (rounded_axisTurn _).trans (toFun_incl x)⟩
  left_inv _ := isEmbedding_incl.injective (axisTurn_axisTurn _)
  right_inv _ := isEmbedding_incl.injective (axisTurn_axisTurn _)
  continuous_toFun :=
    (axisTurn.continuous.comp isEmbedding_incl.continuous).subtype_mk _
  continuous_invFun :=
    (axisTurn.continuous.comp isEmbedding_incl.continuous).subtype_mk _

/-- The half turn in coordinates of space. -/
theorem incl_halfTurn (x : Surface g) : incl (halfTurn g x) = axisTurn (incl x) := rfl

/-- The half turn is smooth. -/
theorem contMDiff_halfTurn : ContMDiff (𝓡 2) (𝓡 2) ∞ (halfTurn g) :=
  contMDiff_of_incl (axisTurn.contDiff.contMDiff.comp contMDiff_incl)

/-- The half turn is a diffeomorphism. -/
theorem halfTurn_mem_diffeomorphismGroup :
    halfTurn g ∈ diffeomorphismGroup (𝓡 2) (Surface g) :=
  ⟨contMDiff_halfTurn, contMDiff_halfTurn⟩

/-- The radius of a boundary circle. -/
def circleRadius (g : ℕ) : Option (Fin g) → ℝ
  | none => 3 * (g : ℝ) + 2
  | some _ => 1

/-- The radii are positive. -/
theorem circleRadius_pos (k : Option (Fin g)) : 0 < circleRadius g k := by
  cases k <;> simp only [circleRadius] <;> positivity

/-- A boundary circle in coordinates. -/
theorem factor_eq_zero_iff (k : Option (Fin g)) (q : Space) :
    factor g k q = 0 ↔ (q 0 - centre g k) ^ 2 + q 1 ^ 2 = circleRadius g k ^ 2 := by
  cases k <;> simp only [factor, centre, circleRadius] <;> constructor <;> intro h <;> linarith

/-- The points where the boundary circles meet the axis, as points of space. -/
def axisPointCoord (z : Option (Fin g) × Bool) : Space :=
  !₂[centre g z.1 + sign z.2 * circleRadius g z.1, 0, 0]

/-- These points are on the boundary circles. -/
theorem factor_axisPointCoord (z : Option (Fin g) × Bool) :
    factor g z.1 (axisPointCoord z) = 0 := by
  rw [factor_eq_zero_iff]
  obtain ⟨k, b⟩ := z
  cases b <;> simp [axisPointCoord, sign]

/-- The points where the boundary circles meet the axis, on the surface. -/
def axisPoint (z : Option (Fin g) × Bool) : Surface g :=
  ⟨axisPointCoord z, by
    show rounded g (axisPointCoord z) = 0
    simp [rounded, profile_eq_zero (factor_axisPointCoord z)]
    simp [axisPointCoord]⟩

/-- A point of the surface in space. -/
theorem incl_axisPoint (z : Option (Fin g) × Bool) : incl (axisPoint z) = axisPointCoord z := rfl

/-- Different circles and different sides give different points. -/
theorem injective_axisPoint : Function.Injective (axisPoint (g := g)) := by
  intro z z' h
  have h' : axisPointCoord z = axisPointCoord z' := congrArg incl h
  obtain ⟨k, b⟩ := z
  obtain ⟨k', b'⟩ := z'
  obtain rfl : k = k' := by
    by_contra hk
    have h0 := factor_axisPointCoord (g := g) (k', b')
    rw [← h'] at h0
    exact (factor_pos_of_nonpos h0.le fun e => hk e.symm).ne'
      (factor_axisPointCoord (g := g) (k, b))
  have hr := circleRadius_pos k
  have h0 := congrArg (fun v : Space => v 0) h'
  cases b <;> cases b' <;> simp [axisPointCoord, sign] at h0 ⊢ <;> linarith

/-- The half turn fixes exactly the points where the boundary circles meet the axis. -/
theorem fixedPoints_halfTurn :
    Function.fixedPoints (halfTurn g) = range (axisPoint (g := g)) := by
  ext x
  constructor
  · intro hx
    have e := congrArg incl hx
    rw [incl_halfTurn] at e
    have h1 : incl x 1 = 0 := by
      have := congrArg (fun v : Space => v 1) e
      simp [axisTurn_apply] at this
      linarith
    have h2 : incl x 2 = 0 := by
      have := congrArg (fun v : Space => v 2) e
      simp [axisTurn_apply] at this
      linarith
    obtain ⟨k, hk⟩ := (height_eq_zero_iff x).1 h2
    rw [factor_eq_zero_iff, h1] at hk
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hk
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h | h
    · refine ⟨(k, true), isEmbedding_incl.injective ?_⟩
      ext i
      fin_cases i <;> simp [incl_axisPoint, axisPointCoord, sign, h1, h2]; linarith
    · refine ⟨(k, false), isEmbedding_incl.injective ?_⟩
      ext i
      fin_cases i <;> simp [incl_axisPoint, axisPointCoord, sign, h1, h2]; linarith
  · rintro ⟨z, rfl⟩
    refine isEmbedding_incl.injective ?_
    ext i
    fin_cases i <;> simp [incl_halfTurn, axisTurn_apply, incl_axisPoint, axisPointCoord]

/-- The half turn is minus the identity on the tangent plane at a fixed point. -/
theorem differential_halfTurn_axisPoint (z : Option (Fin g) × Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 2) (halfTurn g) (axisPoint z) v = -v := by
  set p := axisPoint z
  have hι : ContMDiff (𝓡 2) (𝓡 3) ∞ (incl (f := regular g)) := contMDiff_incl
  have hfix : halfTurn g p = p :=
    show p ∈ Function.fixedPoints (halfTurn g) from fixedPoints_halfTurn ▸ mem_range_self z
  have hR : MDifferentiableAt (𝓡 3) (𝓡 3) axisTurn (incl p) :=
    axisTurn.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have h₁ := differential_comp (I := 𝓡 2) (J := 𝓡 2) (K := 𝓡 3) (f := halfTurn g) (g := incl)
    (x := p) (hι.mdifferentiableAt (by simp)) (contMDiff_halfTurn.mdifferentiableAt (by simp))
  have h₂ := differential_comp (I := 𝓡 2) (J := 𝓡 3) (K := 𝓡 3) (f := incl) (g := axisTurn)
    (x := p) hR (hι.mdifferentiableAt (by simp))
  have hD : differential (𝓡 3) (𝓡 3) axisTurn (incl p) = axisTurn := by
    show mfderiv (𝓡 3) (𝓡 3) axisTurn (incl p) = _
    rw [mfderiv_eq_fderiv, axisTurn.fderiv]
  have key : differential (𝓡 2) (𝓡 3) incl p (differential (𝓡 2) (𝓡 2) (halfTurn g) p v) =
      axisTurn (differential (𝓡 2) (𝓡 3) incl p v) := by
    have e := DFunLike.congr_fun (h₁.symm.trans
      ((congrArg (fun f => differential (𝓡 2) (𝓡 3) f p)
        (funext fun y => incl_halfTurn y : incl ∘ halfTurn g = axisTurn ∘ incl)).trans h₂)) v
    rw [hfix, hD] at e
    exact e
  set w : Space := differential (𝓡 2) (𝓡 3) incl p v
  have hw : fderiv ℝ (rounded g) (incl p) w = 0 :=
    StandardCollar.fderiv_rounded_differential_incl g p v
  have hz : axisPointCoord z 2 = 0 := by simp [axisPointCoord]
  obtain ⟨c, hc, hD0, hD1⟩ := exists_fderiv_rounded_horizontal (factor_axisPointCoord z) hz
  have hw0 : w 0 = 0 := by
    have hd : w = w 0 • EuclideanSpace.single (0 : Fin 3) 1 +
        w 1 • EuclideanSpace.single (1 : Fin 3) 1 + w 2 • EuclideanSpace.single (2 : Fin 3) 1 := by
      ext i; fin_cases i <;> simp
    rw [incl_axisPoint, hd, map_add, map_add, map_smul, map_smul, map_smul, hD0, hD1,
      fderiv_rounded_vertical, hz] at hw
    have hr := circleRadius_pos z.1
    have hne : sign z.2 * circleRadius g z.1 ≠ 0 :=
      mul_ne_zero (by cases z.2 <;> simp [sign]) hr.ne'
    simpa [axisPointCoord, hc, hne] using hw
  refine injective_differential_incl p ?_
  rw [map_neg, key]
  show axisTurn w = -w
  ext i
  fin_cases i <;> simp [axisTurn_apply, hw0]

/-- The half turn preserves every orientation of the surface. -/
theorem isOrientationPreserving_halfTurn (o : ManifoldOrientation (𝓡 2) (Surface g)) :
    IsOrientationPreserving o o (halfTurn g) := fun y => by
  set p := axisPoint (g := g) (none, true)
  have hfix : halfTurn g p = p :=
    show p ∈ Function.fixedPoints (halfTurn g) from fixedPoints_halfTurn ▸ mem_range_self _
  have hp : PreservesOrientationAt o o (halfTurn g) p := by
    unfold PreservesOrientationAt
    rw [hfix, show (differential (𝓡 2) (𝓡 2) (halfTurn g) p).toLinearMap =
      (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) from
      LinearMap.ext fun v => differential_halfTurn_axisPoint _ v]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [show (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (-1 : ℝ) • LinearMap.id by simp, LinearMap.det_smul, finrank_euclideanSpace_fin]
    simp
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (contMDiff_halfTurn.of_le (by simp)) y)
    (fun y _ => bijective_differential_of_leftInverse
      (contMDiff_halfTurn.mdifferentiableAt (by simp))
      (contMDiff_halfTurn.mdifferentiableAt (by simp)) (halfTurn g).left_inv)
    (mem_univ p) hp (mem_univ y)

/-- The half turn as an orientation preserving diffeomorphism. -/
theorem halfTurn_mem (o : ManifoldOrientation (𝓡 2) (Surface g)) :
    halfTurn g ∈ markedDiffeomorphismGroup o ∅ :=
  ⟨halfTurn_mem_diffeomorphismGroup, isOrientationPreserving_halfTurn o, image_empty _⟩

/-- The half turn is a hyperelliptic involution of the standard surface. -/
theorem isHyperellipticDiffeomorphism_halfTurn (o : ManifoldOrientation (𝓡 2) (Surface g)) :
    IsHyperellipticDiffeomorphism g ⟨halfTurn g, halfTurn_mem o⟩ := by
  refine ⟨isSurfaceOfType g, ?_, ?_⟩
  · ext x : 2
    exact (halfTurn g).left_inv x
  · show (Function.fixedPoints (halfTurn g)).ncard = _
    rw [fixedPoints_halfTurn, ← Nat.card_coe_set_eq, Nat.card_range_of_injective
        injective_axisPoint,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
    ring

/-- Every closed oriented surface of genus `g` has a hyperelliptic involution. -/
theorem exists_isHyperellipticInvolution (S : ClosedOrientedManifold 2) {g : ℕ}
    (h : IsSurfaceOfType g 0 S.carrier) :
    ∃ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
      MappingClassGroup.IsHyperellipticInvolution g ι := by
  obtain ⟨e, he⟩ : ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e :=
    exists_diffeomorph_of_isSurfaceOfType S h
  set o := StandardCollar.orientation g
  have hd : (e.toHomeomorph.trans (halfTurn g)).trans e.toHomeomorph.symm ∈
      markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier) :=
    ⟨⟨e.symm.contMDiff.comp (contMDiff_halfTurn.comp e.contMDiff),
      e.symm.contMDiff.comp (contMDiff_halfTurn.comp e.contMDiff)⟩,
      he.symm_diffeomorph.comp ((isOrientationPreserving_halfTurn o).comp he
        (contMDiff_halfTurn.mdifferentiable (by simp)) (e.mdifferentiable (by simp)))
        (e.symm.mdifferentiable (by simp))
        ((contMDiff_halfTurn.comp e.contMDiff).mdifferentiable (by simp)),
      image_empty _⟩
  obtain ⟨-, h2, hn⟩ := isHyperellipticDiffeomorphism_halfTurn (g := g) o
  refine ⟨_, ⟨⟨_, hd⟩, ⟨h, ?_, ?_⟩, rfl⟩⟩
  · ext x : 2
    show e.symm (halfTurn g (e (e.symm (halfTurn g (e x))))) = x
    rw [e.apply_symm_apply, show halfTurn g (halfTurn g (e x)) = e x from
      (halfTurn g).left_inv (e x), e.symm_apply_apply]
  · rw [← hn, ← Set.ncard_image_of_injective (Function.fixedPoints (halfTurn g))
      e.symm.injective]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨e x, (congrArg e hx).symm.trans (e.apply_symm_apply _) |>.symm, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      show e.symm (halfTurn g (e (e.symm y))) = e.symm y
      rw [e.apply_symm_apply, show halfTurn g y = y from hy]

end Canon.StandardSurface
