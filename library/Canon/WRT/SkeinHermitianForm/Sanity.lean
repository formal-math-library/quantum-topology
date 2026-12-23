/-
Tests and examples for the Hermitian form of the skein-theoretic spaces.
-/
import Canon.WRT.SkeinHermitianForm
import Canon.WRT.HeegaardSplitting.Sanity
import Canon.WRT.Pair
import Canon.Lemmas.Skein.SimpleSkein
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.KappaSquare
import Canon.Lemmas.WRT.CliffordFormFive
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.SkeinHermitianFormLaws
import Canon.Lemmas.WRT.SkeinLines
import Canon.Lemmas.WRT.SphereForm
import Canon.Lemmas.WRT.SphereKink
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# Tests for `WRT.IsBHMVHermitianForm`

* Systems of meridians: the empty one of the sphere, the circle `{1} × S¹` of the Clifford torus;
  a repeated circle is none, and no two circles of a system meet or are parallel.
* Level three: on every splitting the form exists, is positive and gives the handlebody the norm
  one.
* The sphere: at every odd index and every root of the theory the form exists, and the ball has
  the norm of `η`, the value `1 / D` of the 3-sphere.
* Mirror images: a twisted unknot in the collar of the equator pairs on the two sides to
  conjugate numbers, which differ.
* The Kirby colour at `p = 5`: a coloured meridian is worth `D²`, so the solid torus bounded by
  the Clifford torus has the norm one, the value of `S² × S¹`, in every such form.
* The stacking order: at `p = 5` the Clifford torus has a form, and the solid torus with its
  core is orthogonal to the empty one, the meridians lying above the mirror image.
* The properties: mirror images are adjoint, the diagonal is real, there is one form.
* Non-examples: zero, the negative of a form, and every form outside the parameters.
-/

namespace WRT.SkeinHermitianFormSanity

open scoped Manifold ContDiff
open Skein QuantumRep Metric

noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Systems of meridians -/

section Systems

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}

/-- A circle repeated is no system of meridians: the circles are disjoint. -/
theorem not_isMeridianSystem_repeat (s : HeegaardSplitting oF g) (hg : 2 ≤ g) {C : Set F}
    (hC : C.Nonempty) : ¬ s.IsMeridianSystem fun _ => C := fun h =>
  hC.ne_empty (disjoint_self.1
    (h.2.1 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)))

/-- Different circles that meet are no system of meridians. -/
theorem not_isMeridianSystem_of_mem (s : HeegaardSplitting oF g) {γ : Fin g → Set F} {i j : Fin g}
    (hij : i ≠ j) {x : F} (hi : x ∈ γ i) (hj : x ∈ γ j) : ¬ s.IsMeridianSystem γ := fun h =>
  Set.disjoint_left.1 (h.2.1 hij) hi hj

/-- A smooth loop on a surface has dense complement. -/
private theorem dense_compl_of_isSmoothLoop {C : Set F} (hC : Surface.IsSmoothLoop (𝓡 2) C) :
    Dense Cᶜ := by
  obtain ⟨c, hc, -, -, rfl⟩ := hC
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  have hs : IsOpen (c ⁻¹' (extChartAt (𝓡 2) x).source) :=
    (isOpen_extChartAt_source x).preimage hc.continuous
  have hd := Manifold.dense_compl_image_of_contMDiffOn (f := extChartAt (𝓡 2) x ∘ c) hs
    ((contMDiffOn_extChartAt (n := 1)).comp (hc.of_le (by norm_num)).contMDiffOn fun z hz => by
      simpa using hz) (by simp)
  obtain ⟨z, ⟨⟨hzt, hzO⟩, hz⟩⟩ := hd.inter_open_nonempty
    ((extChartAt (𝓡 2) x).target ∩ (extChartAt (𝓡 2) x).symm ⁻¹' O)
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO)
    ⟨extChartAt (𝓡 2) x x, mem_extChartAt_target x, by simpa using hx⟩
  refine ⟨(extChartAt (𝓡 2) x).symm z, hzO, ?_⟩
  rintro ⟨t, ht⟩
  refine hz ⟨t, ?_, ?_⟩
  · rw [Set.mem_preimage, ht]
    exact (extChartAt (𝓡 2) x).map_target hzt
  · rw [Function.comp_apply, ht, (extChartAt (𝓡 2) x).right_inv hzt]

/-- **Parallel circles** are no system of meridians, even if neither of them separates the surface:
no two circles of a system together bound a piece of the surface. -/
theorem not_isMeridianSystem_parallel (s : HeegaardSplitting oF g) {γ : Fin g → Set F}
    {i j : Fin g} {U : Set F} (hU : IsOpen U) (h0 : U.Nonempty) (h1 : closure U ≠ Set.univ)
    (hfr : frontier U ⊆ γ i ∪ γ j) : ¬ s.IsMeridianSystem γ := by
  rintro ⟨hsm, -, hconn, -⟩
  have := s.compactSpace
  have hd : Dense (⋃ i, γ i)ᶜ := by
    rw [Set.compl_iUnion]
    refine dense_iInter_of_isOpen (fun i => ?_) fun i => dense_compl_of_isSmoothLoop (hsm i)
    obtain ⟨c, hc, -, -, hi⟩ := hsm i
    exact hi ▸ (isCompact_range hc.continuous).isClosed.isOpen_compl
  obtain ⟨x, hxU, hx⟩ := hd.inter_open_nonempty U hU h0
  obtain ⟨y, hyU, hy⟩ := hd.inter_open_nonempty (closure U)ᶜ isClosed_closure.isOpen_compl
    (Set.nonempty_compl.2 h1)
  obtain ⟨z, -, hzU, hz⟩ := hconn.isPreconnected U (closure U)ᶜ hU isClosed_closure.isOpen_compl
    (fun z hz => by
      by_contra h
      rw [Set.mem_union, not_or, Set.notMem_compl_iff] at h
      exact hz ((hfr (hU.frontier_eq ▸ ⟨h.2, h.1⟩)).elim (Set.mem_iUnion_of_mem i)
        (Set.mem_iUnion_of_mem j))) ⟨x, hx, hxU⟩ ⟨y, hy, hyU⟩
  exact hz (subset_closure hzU)

end Systems

/-! ### Level three -/

section Lines

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {A : ℂˣ}

/-- **Level three.**  At a primitive sixth root of unity every splitting has the form; it is
positive definite and gives the vector of the handlebody the norm one, as `D = 1`. -/
theorem exists_form_level_three (hA : IsPrimitiveRoot A (2 * 3)) :
    ∃ B, IsBHMVHermitianForm s 3 A B ∧ (∀ v, v ≠ 0 → 0 < (B v v).re) ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
  have hA2 : (A : ℂ) ^ 2 = A - 1 := by
    have hA' : IsPrimitiveRoot (A : ℂ) (2 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA
    have h3 : (A : ℂ) ^ 3 = -1 :=
      (hA'.pow (by norm_num) (show 2 * 3 = 3 * 2 by norm_num)).eq_neg_one_of_two_right
    have h1 : (A : ℂ) + 1 ≠ 0 := fun h => by
      refine hA'.pow_ne_one_of_pos_of_lt (show (2 : ℕ) ≠ 0 by norm_num) (by norm_num) ?_
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
    refine mul_left_cancel₀ h1 ?_
    linear_combination h3
  have hn : ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ = Real.sqrt 3 := by
    have hi : ((A⁻¹ : ℂˣ) : ℂ) = 1 - A := by
      rw [Units.val_inv_eq_inv_val, QuantumRep.inv_eq_one_sub_of_sq_eq_sub_one hA2]
    have h2 := congrArg norm (show ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = -3 by
      rw [hi]; linear_combination 4 * hA2)
    rw [norm_pow, norm_neg, RCLike.norm_ofNat] at h2
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨B, h1, h2, h3, h4⟩ := s.exists_form_of_line (s.eq_smul_of_sixth hA2) (fun _ => 1)
    (fun L => by rw [s.skeinOperator_eq_one_of_sixth hA2, one_smul]) (fun _ _ _ => map_one _) 1
  refine ⟨B, .of_adjoint (by decide) le_rfl hA h1 h2 ?_ ?_ (fun γ _ => ⟨fun i => ?_, fun w => ?_⟩),
    h4 one_pos, h3.trans (by norm_num)⟩
  · rw [h3, hn, Nat.cast_ofNat, div_self (Real.sqrt_ne_zero'.2 (by norm_num)), one_zpow]
  · rw [colouredStabilizer, twistedColor_levelColours_three, Polynomial.eval_one, hn,
      Real.sq_sqrt (by norm_num), Nat.cast_ofNat, div_self (by norm_num), Complex.ofReal_one]
  · rw [curveClass, s.skeinOperator_eq_one_of_sixth hA2, Module.End.one_apply]
    have hi : ((A⁻¹ : ℂˣ) : ℂ) = 1 - A := by
      rw [Units.val_inv_eq_inv_val, QuantumRep.inv_eq_one_sub_of_sq_eq_sub_one hA2]
    rw [hi, show -((A : ℂ) ^ 2) - (1 - (A : ℂ)) ^ 2 = 1 by linear_combination (-2) * hA2, one_smul]
  · obtain ⟨a, ha⟩ := s.eq_smul_of_sixth hA2 w
    refine ⟨a, ?_⟩
    obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
    have h1 : kirbyColouredSystem oF 3 A γ = 1 := by
      simp [kirbyColouredSystem, twistedColor_levelColours_three]
    rw [h1, s.skeinOperator_one, Module.End.one_apply, ha]

/-- The diagonal values of a form are real. -/
theorem form_self_im {p : ℕ} {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsBHMVHermitianForm s p A B) (v : BHMVSpace s ℂ A) : (B v v).im = 0 :=
  Complex.conj_eq_iff_im.1 (hB.2.1 v v).symm

/-- **Outside the parameters there is no form**: the index is odd and at least three, and the
parameter has order twice the index.  So there is none of the index nine at a sixth root. -/
theorem not_form_of_parameters {p : ℕ} (h : Even p ∨ p < 3 ∨ orderOf A ≠ 2 * p)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) :
    ¬ IsBHMVHermitianForm s p A B := fun hB => by
  rcases h with h | h | h
  · exact (Nat.not_odd_iff_even.2 h) hB.1.1
  · have := hB.1.2.1; omega
  · exact h hB.1.2.2.eq_orderOf.symm

end Lines

/-! ### The sphere -/

/-- The form of the sphere at every index of the theory, from the bracket. -/
theorem exists_form_hemisphere {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * p)) :
    ∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      IsBHMVHermitianForm s p A B ∧
        B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = ‖eta p A‖ := by
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨oN, hoN⟩ := Hemisphere.exists_preserves_bicollar (Manifold.sphereOrientation 2) v
  let s := HeegaardSplittingSanity.hemisphereSplitting v oN hoN
  obtain ⟨r, hr, hinj, hor, hrb⟩ := Hemisphere.exists_reflection v hoN
  obtain ⟨ζ, hζe, hζ, hone⟩ := s.exists_sphereValue ℂ A
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hc := conj_eq_inv_of_isPrimitiveRoot hA (by omega)
  have hspan : ∀ w, w = ζ w • BHMVSpace.ofLink s ℂ A ∅ := fun w => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) w
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (Hemisphere.span_mk_empty (R := ℂ) v (show s.lower = Hemisphere.lower v from rfl)
        s.lowerOrientation A ▸ Submodule.mem_top :
          u ∈ Submodule.span ℂ {SkeinModule.mk s.lowerOrientation ℂ A ∅})
    show BHMVSpace.mk s ℂ A _ = ζ (BHMVSpace.mk s ℂ A _) • BHMVSpace.ofLink s ℂ A ∅
    rw [map_smul, map_smul]
    exact ((congrArg (fun t => (a * t) • BHMVSpace.ofLink s ℂ A ∅) hζe).trans
      (by rw [mul_one]; rfl)).symm
  set D := Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖
  obtain ⟨B, hherm, hval, hB⟩ := s.exists_mirror_form hspan hc
    (s.sphereValue_mirrorConj hr hinj hor hrb hc hζ) D⁻¹
  refine ⟨s, B, ⟨⟨hp, h3, hA⟩, hherm, fun γ _ L₁ L₂ L₂' u z hL hu hz => ?_⟩, ?_⟩
  · rw [hval, mirrorConj_mk _ hc hL, hone z (ζ (BHMVSpace.mk s ℂ A u)) (hz.symm.trans (hζ u)), hu,
      show kirbyColouredSystem (Manifold.sphereOrientation 2) p A γ = 1 from rfl, one_mul,
      zero_add, pow_one, Complex.ofReal_inv]
  · rw [hB, hζe, map_one, mul_one, mul_one, eta, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_div]

/-- On the sphere the empty system is a system of meridians. -/
theorem isMeridianSystem_sphere (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
    (γ : Fin 0 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : s.IsMeridianSystem γ :=
  ⟨fun i => i.elim0, fun i => i.elim0, by
    rw [Set.iUnion_of_empty, Set.compl_empty]
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact isConnected_univ, fun i => i.elim0⟩

/-- **Non-examples**: on the sphere neither the zero form nor the negative of a form is a form of
the theory. -/
theorem not_form_zero_neg (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0) {p : ℕ}
    {A : ℂˣ} {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsBHMVHermitianForm s p A B) :
    ¬ IsBHMVHermitianForm s p A 0 ∧ ¬ IsBHMVHermitianForm s p A (-B) := by
  have hγ := isMeridianSystem_sphere s fun i => i.elim0
  obtain ⟨ζ, hζe, hζ, -⟩ := s.exists_sphereValue ℂ A
  have key : ∀ C, IsBHMVHermitianForm s p A C →
      C (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
        ((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ)⁻¹ := fun C hC => by
    have h := hC.apply_skeinOperator hγ hζ hC.conj_parameter 1 (BHMVSpace.ofLink s ℂ A ∅)
    rwa [s.skeinOperator_one, Module.End.one_apply, mirrorConj_one, mul_one,
      show kirbyColouredSystem (Manifold.sphereOrientation 2) p A (fun i : Fin 0 => i.elim0) = 1
        from rfl, s.skeinOperator_one, Module.End.one_apply, hζe, mul_one, zero_add, pow_one] at h
  have hne : ((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (totalDimension_ne_zero hB.1.2.2 hB.1.2.1))
  refine ⟨fun h => hne ((key 0 h).symm.trans rfl), fun h => hne ?_⟩
  have e := key (-B) h
  rw [LinearMap.neg_apply, LinearMap.neg_apply, key B hB] at e
  linear_combination (-1 / 2 : ℂ) * e

/-- **Mirror images give conjugate values.**  At a primitive tenth root of unity some framed
link of the collar of the equator pairs with the ball to the number `c / D` on the left and to
`conj c / D` on the right, and these differ. -/
theorem exists_form_sphere_twist {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5)) :
    ∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ)
      (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)) (c : ℂ),
      IsBHMVHermitianForm s 5 A B ∧
        SkeinModule.mk (thickenedOrientation (Manifold.sphereOrientation 2)) ℂ A L =
          c • (1 : SkeinAlgebra (Manifold.sphereOrientation 2) ℂ A) ∧
        starRingEnd ℂ c ≠ c ∧
        B (BHMVSpace.ofLink s ℂ A ∅)
            (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation
              (Manifold.sphereOrientation 2)) ℂ A L) (BHMVSpace.ofLink s ℂ A ∅)) =
          starRingEnd ℂ c * ‖eta 5 A‖ := by
  obtain ⟨s, B, hB, hv⟩ := exists_form_hemisphere (p := 5) (by decide) (by norm_num) hA
  obtain ⟨L, hL⟩ := Hemisphere.exists_twisted_unknot (Manifold.sphereOrientation 2)
  set c : ℂ := -(A : ℂ) ^ 3 * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
  refine ⟨s, B, L, c, hB, hL ℂ A, ?_, ?_⟩
  · have hA' : IsPrimitiveRoot (A : ℂ) (2 * 5) := IsPrimitiveRoot.coe_units_iff.2 hA
    have hc := conj_eq_inv_of_isPrimitiveRoot hA (by norm_num)
    have h5 : (A : ℂ) ^ 5 = -1 :=
      (hA'.pow (by norm_num) (show 2 * 5 = 5 * 2 by norm_num)).eq_neg_one_of_two_right
    have hi : ((A⁻¹ : ℂˣ) : ℂ) = -(A : ℂ) ^ 4 := by
      rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right]
      linear_combination (-1 : ℂ) * h5
    intro h
    simp only [c, map_mul, map_sub, map_neg, map_pow, hc, hi] at h
    have hne : ∀ k ∈ Finset.Icc 1 9, (A : ℂ) ^ k ≠ 1 := fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact hA'.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h6 : ((A : ℂ) ^ 6 - 1) * ((A : ℂ) ^ 4 + 1) = 0 := by grind
    rcases mul_eq_zero.1 h6 with h6 | h6
    · exact hne 6 (by simp) (sub_eq_zero.1 h6)
    · refine hne 8 (by simp) ?_
      linear_combination ((A : ℂ) ^ 4 - 1) * h6
  · rw [hL ℂ A, s.skeinOperator_smul_one, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ,
      hv, smul_eq_mul]

/-- The value of the coloured circle at `p = 5`. -/
theorem colouredStabilizer_five {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5)) :
    colouredStabilizer A (levelColours 5) 0 =
      ((5 / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * 5) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hc := conj_eq_inv_of_isPrimitiveRoot hA (by norm_num)
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  have h5 : (A : ℂ) ^ 5 = -1 :=
    (hA'.pow (by norm_num) (show 2 * 5 = 5 * 2 by norm_num)).eq_neg_one_of_two_right
  have hne := sq_sub_inv_sq_ne_zero hA (by norm_num)
  have h1 : (A : ℂ) + 1 ≠ 0 := fun h => by
    refine hA'.pow_ne_one_of_pos_of_lt (show (2 : ℕ) ≠ 0 by norm_num) (by norm_num) ?_
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  have h4 : (A : ℂ) ^ 4 - (A : ℂ) ^ 3 + (A : ℂ) ^ 2 - (A : ℂ) + 1 = 0 := by
    refine mul_left_cancel₀ h1 ?_
    linear_combination h5
  have hn : ((‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      -(((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_pow, map_pow, hc,
      show starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) by rw [← hc, starRingEnd_self_apply]]
    ring
  rw [Complex.ofReal_div, hn, eq_div_iff (neg_ne_zero.2 (pow_ne_zero 2 hne))]
  have hl : levelColours 5 = {0, 2} := by decide
  have hi : ((A⁻¹ : ℂˣ) : ℂ) = -(A : ℂ) ^ 4 := by
    rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right]
    linear_combination (-1 : ℂ) * h5
  simp only [colouredStabilizer, twistedColor, hl, Finset.sum_pair (show (0 : ℕ) ≠ 2 by norm_num),
    Nat.cast_zero, Nat.cast_ofNat, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_two,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, zpow_zero, Units.val_one,
    mul_one, Units.val_pow_eq_pow_val, ← inv_pow]
  rw [hi]
  push_cast
  grind

/-! ### The properties -/

section Laws

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {p : ℕ} {A : ℂˣ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- **Mirror images are adjoint**, where the collar moves the handlebody to every vector. -/
theorem form_adjoint (hB : IsBHMVHermitianForm s p A B) (hex : ∃ γ, s.IsMeridianSystem γ)
    (hcyc : ∀ w, ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w)
    (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)))
    (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
      B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w) :=
  hB.adjoint hex hcyc L L' hL v w

/-- **There is one form**, where the collar moves the handlebody to every vector. -/
theorem form_unique (hB : IsBHMVHermitianForm s p A B)
    {B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB' : IsBHMVHermitianForm s p A B') (hex : ∃ γ, s.IsMeridianSystem γ)
    (hcyc : ∀ w, ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w) : B = B' :=
  hB.eq_of_cyclic hB' hex hcyc

/-- **The Kirby colour at `p = 5`**: meridians that multiply the handlebody by the value of a
circle multiply it, coloured, by `(5 / |A² - A⁻²|²) ^ g`, the power `D ^ (2 g)`. -/
theorem kirbyColouredSystem_five (hA : IsPrimitiveRoot A (2 * 5)) {γ : Fin g → Set F}
    (hδ : ∀ i, skeinOperator s ℂ A (curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅) :
    skeinOperator s ℂ A (kirbyColouredSystem oF 5 A γ) (BHMVSpace.ofLink s ℂ A ∅) =
      ((5 / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) ^ g •
        BHMVSpace.ofLink s ℂ A ∅ := by
  rw [skeinOperator_kirbyColouredSystem_empty hδ, colouredStabilizer_five hA]

end Laws

/-! ### The Clifford torus -/

/-- The circle `{1} × S¹` of the Clifford torus is a system of meridians of the first solid
torus: it bounds the flat disc where the first coordinate is positive. -/
theorem isMeridianSystem_torusCurve {s : HeegaardSplitting _root_.Surface.torusOrientation 1}
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) :
    s.IsMeridianSystem fun _ => torusCurve 0 1 := by
  refine ⟨fun _ => isSmoothLoop_torusCurve (isCoprime_zero_left.2 isUnit_one),
    fun i j h => absurd (Subsingleton.elim i j) h, ?_, fun _ => ?_⟩
  · have h1 : Circle.exp '' Set.Ioo 0 (2 * Real.pi) = {1}ᶜ := by
      ext u
      constructor
      · rintro ⟨t, ⟨h0, h2⟩, rfl⟩ ht
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Set.mem_singleton_iff.1 ht)
        rcases le_or_gt n 0 with h | h
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith [Real.pi_pos]
      · intro hu
        rcases lt_trichotomy (Complex.arg u) 0 with h | h | h
        · refine ⟨Complex.arg u + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
          · linarith [Complex.neg_pi_lt_arg (u : ℂ), Real.pi_pos]
          · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
        · exact absurd (by rw [← Circle.exp_arg u, h, Circle.exp_zero]; rfl) hu
        · exact ⟨Complex.arg u, ⟨h, by linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]⟩,
            Circle.exp_arg u⟩
    have h2 : (⋃ _ : Fin 1, torusCurve 0 1)ᶜ = (Circle.exp '' Set.Ioo 0 (2 * Real.pi)) ×ˢ
        (Set.univ : Set Circle) := by
      rw [Set.iUnion_const, h1]
      ext ⟨u, w⟩
      simp [torusCurve, eq_comm]
    rw [h2]
    exact ((isConnected_Ioo Real.two_pi_pos).image _ Circle.exp.continuous.continuousOn).prod
      isConnected_univ
  · -- the flat disc
    let b : ℂ → ℂ := fun w => (√2 * max 1 ‖w‖)⁻¹ • w
    have hb2 : ∀ w, ‖b w‖ ^ 2 ≤ 1 / 2 := fun w => by
      have hm : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, mul_pow,
        Real.sq_sqrt two_pos.le, inv_mul_le_iff₀ (by positivity)]
      nlinarith [le_max_right 1 ‖w‖, norm_nonneg w]
    let a : ℂ → ℂ := fun w => ((√(1 - ‖b w‖ ^ 2) : ℝ) : ℂ)
    have hab : ∀ w, ‖a w‖ ^ 2 + ‖b w‖ ^ 2 = 1 := fun w => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith [hb2 w]), sub_add_cancel]
    have hbc : Continuous b :=
      ((continuous_const.mul (continuous_const.max continuous_norm)).inv₀ fun w =>
        (mul_pos (Real.sqrt_pos.2 two_pos) (lt_max_of_lt_left one_pos)).ne').smul continuous_id
    have hrim : ∀ w : Circle, b w = ((√(1 / 2) : ℝ) : ℂ) * (w : ℂ) := fun w => by
      simp only [b, Circle.norm_coe, max_self, mul_one, Complex.real_smul, one_div, Real.sqrt_inv]
    refine ⟨fun w => Complex.spherePair (a w) (b w) (hab w),
      (Complex.continuous_spherePair hab (Complex.continuous_ofReal.comp
        (continuous_const.sub (hbc.norm.pow 2)).sqrt) hbc).continuousOn, fun w _ h => ?_, ?_, ?_⟩
    · rw [hu, Clifford.mem_upper_iff, Clifford.normSq₂_spherePair] at h
      linarith [hb2 w]
    · intro w hw w' hw' h
      have h' := (Complex.spherePair_eq_iff.1 h).2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity))
        ((hrim ⟨w, hw⟩).symm.trans (h'.trans (hrim ⟨w', hw'⟩)))
    · have h0 : Clifford.weight 0 = 1 / 2 := by simp [Clifford.weight]
      have hmap : ∀ w : Circle, Complex.spherePair (a w) (b w) (hab w) =
          Clifford.bicollar ((1, w), 0) := fun w => by
        refine Complex.spherePair_eq_iff.2 ⟨?_, by rw [hrim, h0]⟩
        simp only [a, hrim, h0, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num),
          Circle.coe_one]
      rw [hb]
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(1, ⟨w, hw⟩), ⟨⟨w, hw⟩, Prod.ext (zpow_zero _) (zpow_one _)⟩, (hmap ⟨w, hw⟩).symm⟩
      · rintro ⟨q, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, w.2, by simpa using hmap w⟩

/-- **`S² × S¹` at `p = 5`**: there is a splitting along the Clifford torus with a system of
meridians, and there the empty solid torus has the norm one in every form of the theory. -/
theorem form_norm_solidTorus_five {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5)) :
    ∃ s : HeegaardSplitting _root_.Surface.torusOrientation 1, (∃ γ, s.IsMeridianSystem γ) ∧
      ∀ B, IsBHMVHermitianForm s 5 A B →
        B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
  obtain ⟨s, hl, hu, hb⟩ := Clifford.exists_heegaardSplitting
  refine ⟨s, ⟨_, isMeridianSystem_torusCurve hu hb⟩, fun B hB => ?_⟩
  have hm : ∀ _ : Fin 1, skeinOperator s ℂ A
      (curveClass _root_.Surface.torusOrientation ℂ A (torusCurve 0 1))
      (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅ := fun _ => by
    refine (Clifford.skeinOperator_meridian_mk_empty s hl hb A).trans ?_
    rw [← neg_smul]
    congr 1
    ring
  have hΩ := kirbyColouredSystem_five s hA (γ := fun _ : Fin 1 => torusCurve 0 1) hm
  have h := hB.2.2 _ (isMeridianSystem_torusCurve hu hb) ∅ ∅ ∅
    (((5 / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) •
      SkeinModule.mk s.lowerOrientation ℂ A ∅) _ (by simp) (by
      rw [← SkeinAlgebra.one_def, mul_one, hΩ, pow_one, map_smul]
      rfl) (by
      rw [map_smul, SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
        s.preserves_lower (L' := ∅) (by simp)])
  rw [← SkeinAlgebra.one_def, s.skeinOperator_one, Module.End.one_apply] at h
  rw [h, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_eq_one, Nat.cast_ofNat, div_pow,
    Real.sq_sqrt (by norm_num)]
  refine inv_mul_cancel₀ (div_ne_zero (by norm_num) (pow_ne_zero 2 ?_))
  exact norm_ne_zero_iff.2 (sq_sub_inv_sq_ne_zero hA (by norm_num))

/-- **The mirror image lies below the meridians.**  On the Clifford torus at `p = 5` the form
exists, and in it the empty solid torus and the one with its core are orthogonal: they are
`S² × S¹` with and without a knot round the circle. -/
theorem exists_form_longitude_five {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5)) :
    ∃ (s : HeegaardSplitting _root_.Surface.torusOrientation 1)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar ∧
        (s.IsMeridianSystem fun _ => torusCurve 0 1) ∧ IsBHMVHermitianForm s 5 A B ∧
        B (BHMVSpace.ofLink s ℂ A ∅) (skeinOperator s ℂ A
          (curveClass _root_.Surface.torusOrientation ℂ A (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ A ∅)) = 0 := by
  obtain ⟨s, hl, hu, hb⟩ := Clifford.exists_heegaardSplitting
  obtain ⟨B, hB, h0⟩ := Clifford.exists_isBHMVHermitianForm_five s hl hb hA
  exact ⟨s, B, hl, hb, isMeridianSystem_torusCurve hu hb, hB, h0⟩

end

end WRT.SkeinHermitianFormSanity
