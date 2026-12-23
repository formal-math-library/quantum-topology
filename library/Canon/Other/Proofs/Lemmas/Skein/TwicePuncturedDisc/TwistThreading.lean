import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Twist
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CollarKills
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.KinkClass

/-!
# Threading along a circle with one twist

When `A ^ (4N) = 1`, threading `T_N` along a circle round both punctures with one twist gives
`(-1) ^ N A ^ (∓(N² + 2N))` times `T_N` of the outer loop. The collar makes the skein module of
the disc a module over the punctured torus in which the meridian and the twisted longitude act on
the lowest level by scalars.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Polynomial

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The twist of Chebyshev polynomials for a linear map on an algebra that absorbs a meridian and a
twisted core on the right. -/
theorem map_aeval_chebyshev_twist {R B M : Type*} [CommRing R] [Ring B] [Algebra R B]
    [AddCommGroup M] [Module R M] (f : B →ₗ[R] M) {a b c : B} {x y : R} (hxy : x * y = 1)
    (h₁ : x • (a * b) - y • (b * a) = (x ^ 2 - y ^ 2) • c)
    (h₂ : x • (b * c) - y • (c * b) = (x ^ 2 - y ^ 2) • a)
    (ha : ∀ w, f (w * a) = -(x ^ 2 + y ^ 2) • f w)
    (hc : ∀ w, f (w * c) = -x ^ 3 • f (w * b)) {N : ℕ} (hN : x ^ (4 * N) = 1) :
    f (aeval c (Chebyshev.C R (N : ℤ))) =
      ChebyshevTwist.twist x N • f (aeval b (Chebyshev.C R (N : ℤ))) := by
  let ρ : B →ₐ[R] Module.End R (B →ₗ[R] M) := AlgHom.ofLinearMap
    { toFun := fun p => LinearMap.lcomp R M (LinearMap.mulRight R p)
      map_add' := fun p q => LinearMap.ext fun φ => LinearMap.ext fun w => by
        simp [mul_add]
      map_smul' := fun k p => LinearMap.ext fun φ => LinearMap.ext fun w => by simp }
    (LinearMap.ext fun φ => LinearMap.ext fun w => by simp)
    fun p q => LinearMap.ext fun φ => LinearMap.ext fun w => by simp [mul_assoc]
  have hρ : ∀ (p : B) (φ : B →ₗ[R] M) (w : B), ρ p φ w = φ (w * p) := fun _ _ _ => rfl
  have k₁ : ∀ φ, x • ρ a (ρ b φ) - y • ρ b (ρ a φ) = (x ^ 2 - y ^ 2) • ρ c φ := fun φ =>
    LinearMap.ext fun w => by
      have hw := congrArg (fun p => φ (w * p)) h₁
      simp only [mul_sub, mul_smul_comm, map_sub, map_smul] at hw
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, hρ, mul_assoc] using hw
  have k₂ : ∀ φ, x • ρ b (ρ c φ) - y • ρ c (ρ b φ) = (x ^ 2 - y ^ 2) • ρ a φ := fun φ =>
    LinearMap.ext fun w => by
      have hw := congrArg (fun p => φ (w * p)) h₂
      simp only [mul_sub, mul_smul_comm, map_sub, map_smul] at hw
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, hρ, mul_assoc] using hw
  have h := ChebyshevTwist.aeval_C_apply (b := ρ b) (a := ρ a) (c := ρ c) (e := f) hxy k₁ k₂
    (LinearMap.ext fun w => by simp [hρ, ha]) (LinearMap.ext fun w => by simp [hρ, hc]) hN
  have h1 := DFunLike.congr_fun h 1
  simpa only [aeval_algHom_apply, hρ, LinearMap.smul_apply, one_mul] using h1

variable {n : ℕ} {X F Y G : Fin n → ℝ → (ℝ × ℝ) × ℝ}

lemma disjoint_empty_image
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)) :
    Disjoint L.image (FramedLink.emptyLink discModel
        (twicePuncturedDisc × openUnitInterval)).image := by
  simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- An isotopy beside the empty link is an isotopy. -/
lemma isIsotopic_of_union_empty
    {L L' : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (h : (L.union (FramedLink.emptyLink _ _) (disjoint_empty_image L)).IsIsotopic
      (L'.union (FramedLink.emptyLink _ _) (disjoint_empty_image L'))) : L.IsIsotopic L' := by
  have hs : ∀ K : FramedLink discModel (twicePuncturedDisc × openUnitInterval),
      (K.union (FramedLink.emptyLink _ _)
          (disjoint_empty_image K)).support = K.support := fun K => by
    rw [FramedLink.support_union]
    simp [FramedLink.support, FramedLink.emptyLink]
  exact .trans _ _ _ (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq (hs L).symm) h)
    (FramedLink.isIsotopic_of_support_eq (hs L'))

lemma disjoint_empty_univ :
    Disjoint (FramedLink.emptyLink discModel (twicePuncturedDisc × openUnitInterval)).image
      (univ : Set (twicePuncturedDisc × openUnitInterval)) := by
  simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The middle longitude of the collar is the outer loop. -/
lemma isIsotopic_collar_longitude :
    (x₁.flatLift.map contMDiff_collar collar_injective
      isOrientationPreserving_collar.injective_mfderiv).IsIsotopic loopOuter.flatLift := by
  have hm := isDiscSpaceLink_longitude (r := 1 / 2) (c := 1) (v := 0) (by norm_num)
    one_ne_zero (by simp)
  have e1 := fun t => (longitudeShape_zero (1 / 2) t).1
  have e2 := fun t => (longitudeShape_zero (1 / 2) t).2 1
  have h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((2 * π * t, 0), 1 / 2))
      fun _ t => (1 : ℝ) • shellOut (2 * π * t, 0) := by
    simpa only [e1, e2] using hm
  refine .trans _ h.link _ (FramedLink.isIsotopic_of_support_eq ?_)
    (.trans _ _ _ (isIsotopic_of_union_empty (isIsotopic_longitude (by norm_num) one_ne_zero h
      isDiscSpaceLink_roundVertical _ disjoint_empty_univ (fun _ _ _ => mem_univ _) _ _))
      (isIsotopic_roundVertical _))
  rw [FramedLink.support_map, IsDiscSpaceLink.support_link]
  refine image_support_collar (fun _ _ => by norm_num) ?_
  rw [iUnion_const, x₁, image_support_flatLift, flatLift_curve, support_angleLink, iUnion_fin_one]
  exact congrArg range (funext fun t => congrArg (framedPoint 1 · _) (by simp [mul_comm t]))

/-- A middle diagonal of the collar is the circle with a twist. -/
lemma isIsotopic_collar_diagonal (e : ℤ) (he : (e : ℝ) = 1 ∨ (e : ℝ) = -1) :
    ((restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
        (diagonalCurve_ne_puncture he)).flatLift.map contMDiff_collar collar_injective
      isOrientationPreserving_collar.injective_mfderiv).IsIsotopic
      (isDiscSpaceLink_roundTurning (e := e) (by rcases he with h | h <;> simp [h])).link := by
  have hm := isDiscSpaceLink_diagonal (r := 1 / 2) (c := 1) (v := 0) he (by norm_num)
    one_pos (by simp)
  have e1 := fun t => (diagonalShape_zero he (1 / 2) t).1
  have e2 := fun t => (diagonalShape_zero he (1 / 2) t).2 1
  have h : IsDiscSpaceLink (n := 1)
      (fun _ t => shellAngle ((2 * π * t, π + (e : ℝ) * (2 * π * t)), 1 / 2))
      fun _ t => (1 : ℝ) • shellOut (2 * π * t, π + (e : ℝ) * (2 * π * t)) := by
    simpa only [e1, e2] using hm
  refine .trans _ h.link _ (FramedLink.isIsotopic_of_support_eq ?_)
    (isIsotopic_of_union_empty (isIsotopic_diagonal he (by norm_num) one_pos h _ _
      disjoint_empty_univ (fun _ _ _ => mem_univ _) _ _))
  rw [FramedLink.support_map, IsDiscSpaceLink.support_link]
  refine image_support_collar (fun _ _ => by norm_num) ?_
  rw [iUnion_const, image_support_flatLift,
    show ((1, Circle.exp π) : Torus) = angleMap 1 ((0, π) : ℝ × ℝ) by simp [angleMap],
    flatLift_curve_angleMap, support_angleLink, iUnion_fin_one]
  refine congrArg range (funext fun t => congrArg (framedPoint 1 · _) ?_)
  simp
  constructor <;> ring

lemma roundTurning_link_eq {e σ : ℝ} (he : e ≠ 0) (hσ : σ ≠ 0) (h : e = σ) :
    (isDiscSpaceLink_roundTurning he).link = (isDiscSpaceLink_twistedCircle hσ).link := by
  subst h
  have h1 : (fun _ : Fin 1 => roundPoint) = fun _ t => (twistedCircle e t).1 :=
    funext fun _ => funext fun t => (twistedCircle_eq e t).1.symm
  have h2 : (fun _ : Fin 1 => roundFrame (fun s => e * cos (2 * π * s)) fun s => sin (2 * π * s)) =
      fun _ t => (twistedCircle e t).2 := funext fun _ => funext fun t =>
          (twistedCircle_eq e t).2.symm
  congr 1

variable {R : Type*} [CommRing R] (A : Rˣ)

lemma mk_roundVertical :
    SkeinModule.mk (thickeningOrientation orientation) R A isDiscSpaceLink_roundVertical.link =
      SkeinAlgebra.mk orientation R A loopOuter.flatLift :=
  SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_roundVertical _)

lemma mk_roundTurning_one :
    SkeinModule.mk (thickeningOrientation orientation) R A
        (isDiscSpaceLink_roundTurning (e := ((1 : ℤ) : ℝ)) (by simp)).link =
      -(↑A⁻¹ : R) ^ 3 • SkeinModule.mk (thickeningOrientation orientation) R A
        isDiscSpaceLink_roundVertical.link := by
  rw [mk_roundVertical, roundTurning_link_eq
      (e := ((1 : ℤ) : ℝ)) (by simp) one_ne_zero Int.cast_one]
  exact mk_twistedCircle_one A

lemma mk_roundTurning_neg_one :
    SkeinModule.mk (thickeningOrientation orientation) R A
        (isDiscSpaceLink_roundTurning (e := ((-1 : ℤ) : ℝ)) (by simp)).link =
      -(A : R) ^ 3 • SkeinModule.mk (thickeningOrientation orientation) R A
        isDiscSpaceLink_roundVertical.link := by
  rw [mk_roundVertical, roundTurning_link_eq
      (e := ((-1 : ℤ) : ℝ)) (by simp) (show (-1 : ℝ) ≠ 0 by norm_num) (by simp)]
  exact mk_twistedCircle_neg_one A

variable {N : ℕ}

/-- The threaded outer loop from the collar. -/
lemma collarSkein_aeval_x₁ (P : R[X]) :
    collarSkein R A (aeval (puncturedClass A x₁) P) =
      aeval (SkeinAlgebra.mk orientation R A loopOuter.flatLift) P :=
  (((SkeinAlgebra.isThreading_flatLift (P := P) x₁).map contMDiff_collar collar_injective
    isOrientationPreserving_collar).unique
      ((SkeinModule.isThreading_congr isIsotopic_collar_longitude).2
        (SkeinAlgebra.isThreading_flatLift (P := P) loopOuter)))

/-- **Threading along the positively twisted circle.** -/
theorem isThreading_twistedCircle_one (hA : (A : R) ^ (4 * N) = 1) :
    SkeinModule.IsThreading (thickeningOrientation orientation) A (Chebyshev.C R (N : ℤ))
      (isDiscSpaceLink_twistedCircle (σ := 1) one_ne_zero).link
      (ChebyshevTwist.twist (↑A⁻¹ : R) N •
        (show SkeinModule (thickeningOrientation orientation) R A from
          aeval (SkeinAlgebra.mk orientation R A loopOuter.flatLift)
            (Chebyshev.C R (N : ℤ)))) := by
  obtain ⟨r₁, -, r₃⟩ := commutator_relations (R := R) A
  have hy : (↑A⁻¹ : R) * A = 1 := A.inv_mul
  have key := map_aeval_chebyshev_twist (collarSkein R A) (a := puncturedClass A x₂)
    (b := puncturedClass A x₁) (c := puncturedClass A x₃) hy
    (by rw [← neg_inj, neg_sub, r₁, ← neg_smul, neg_sub])
    (by rw [← neg_inj, neg_sub, r₃, ← neg_smul, neg_sub])
    (fun w => by rw [add_comm ((↑A⁻¹ : R) ^ 2)]; exact collarSkein_mul_x₂ w)
    (collarSkein_mul_diagonal_eq 1 (.inl (by simp)) (mk_roundTurning_one A))
    (N := N) (by rw [← Units.val_pow_eq_pow_val, inv_pow, Units.val_eq_one, inv_eq_one,
      ← Units.val_eq_one, Units.val_pow_eq_pow_val, hA])
  rw [collarSkein_aeval_x₁] at key
  rw [← key]
  refine (SkeinModule.isThreading_congr ?_).1 ((SkeinAlgebra.isThreading_flatLift x₃).map
    contMDiff_collar collar_injective isOrientationPreserving_collar)
  have h := isIsotopic_collar_diagonal 1 (.inl (by simp))
  rwa [roundTurning_link_eq (e := ((1 : ℤ) : ℝ)) (by simp) one_ne_zero Int.cast_one] at h

/-- **Threading along the negatively twisted circle.** -/
theorem isThreading_twistedCircle_neg_one (hA : (A : R) ^ (4 * N) = 1) :
    SkeinModule.IsThreading (thickeningOrientation orientation) A (Chebyshev.C R (N : ℤ))
      (isDiscSpaceLink_twistedCircle (σ := -1) (by norm_num)).link
      (ChebyshevTwist.twist (A : R) N •
        (show SkeinModule (thickeningOrientation orientation) R A from
          aeval (SkeinAlgebra.mk orientation R A loopOuter.flatLift)
            (Chebyshev.C R (N : ℤ)))) := by
  obtain ⟨r₁, r₂, -⟩ := commutator_relations (R := R) A
  have s₁ := congrArg (quarterTurnSymmetry A) r₁
  have s₂ := congrArg (quarterTurnSymmetry A) r₂
  simp only [map_sub, map_smul, map_mul, quarterTurnSymmetry_x₁, quarterTurnSymmetry_x₂,
    quarterTurnSymmetry_x₃] at s₁ s₂
  have key := map_aeval_chebyshev_twist (collarSkein R A) (a := puncturedClass A x₂)
    (b := puncturedClass A x₁) (c := puncturedClass A otherResolution) (x := (A : R))
    (y := (↑A⁻¹ : R)) A.mul_inv s₁ s₂ (fun w => collarSkein_mul_x₂ w)
    (collarSkein_mul_diagonal_eq (-1) (.inr (by simp)) (mk_roundTurning_neg_one A))
    (N := N) hA
  rw [collarSkein_aeval_x₁] at key
  rw [← key]
  refine (SkeinModule.isThreading_congr ?_).1
      ((SkeinAlgebra.isThreading_flatLift otherResolution).map
    contMDiff_collar collar_injective isOrientationPreserving_collar)
  have h := isIsotopic_collar_diagonal (-1) (.inr (by simp))
  rwa [roundTurning_link_eq
      (e := ((-1 : ℤ) : ℝ)) (by simp) (show (-1 : ℝ) ≠ 0 by norm_num) (by simp)] at h

end Canon.Skein.TwicePuncturedDisc

end
