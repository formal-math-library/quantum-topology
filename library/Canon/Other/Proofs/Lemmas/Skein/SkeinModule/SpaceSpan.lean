import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.FilledLoop
import Canon.Other.Proofs.Lemmas.Skein.Threading.TrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Plane

/-!
# The skein modules of the thickened plane and of space are spanned by the empty link

By the smooth Schoenflies theorem every simple closed curve of the plane is `-(A² + A⁻²)` in the
skein algebra of the plane, which simple curves generate; and every link of space is squeezed by
an isotopy into the thickened plane.
-/

noncomputable section

open Set Function Metric Module
open scoped Manifold ContDiff Real

namespace Canon.Skein.PlanarCircle

open PlaneCurves (IsLoop)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A simple closed curve of the plane as a loop in the complex plane. -/
lemma isLoop_curve (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    IsLoop fun t => Complex.equivRealProdCLM.symm (γ t) := by
  refine ⟨Complex.equivRealProdCLM.symm.contDiff.comp γ.contMDiff_toFun.contDiff,
    fun t => congrArg _ (γ.periodic t),
    fun s t h => γ.injective_mod s t (Complex.equivRealProdCLM.symm.injective h),
    fun t h => γ.immersion t ?_⟩
  have hd : HasDerivAt γ.toFun (deriv γ.toFun t) t := PlaneSpin.hasDerivAt_curve γ t
  have he : deriv (fun t => Complex.equivRealProdCLM.symm (γ t)) t =
      Complex.equivRealProdCLM.symm (deriv γ.toFun t) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).deriv
  rw [he, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective] at h
  exact (PlaneSpin.velocity_eq_deriv γ t).trans h

/-- A point of the plane lies on the unit circle when its complex coordinate has norm one. -/
lemma mem_range_unitCircle {p : ℝ × ℝ} :
    p ∈ unitCircle.range ↔ ‖Complex.equivRealProdCLM.symm p‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
  constructor
  · rintro ⟨t, rfl⟩
    simp [unitCircle, circleCurve]
  · intro h
    set z : ℂ := Complex.equivRealProdCLM.symm p
    have hn : ‖z‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]; exact h
    have hz : z ≠ 0 := fun h0 => by simp [h0] at hn
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
    show circleCurve _ = p
    refine Prod.ext ?_ ?_ <;> simp [circleCurve, e, Complex.cos_arg hz, Complex.sin_arg, hn, z]

/-- The unit circle is `-(A² + A⁻²)` in the skein algebra of the plane. -/
theorem mk_unitCircle : SkeinAlgebra.mk planeOrientation R A unitCircle.flatLift =
    algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  rw [Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk]
  exact mk_circleKnot R A

/-- A simple closed curve of an open subset of the plane without bounded holes lies over the unit
circle of an orientation preserving embedding of the plane in the subset. -/
theorem exists_embedding_unitCircle {U : TopologicalSpace.Opens (ℝ × ℝ)}
    (hU : ∀ p ∉ U, ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ p ∈ S ∧ ¬ Bornology.IsBounded S ∧
      Disjoint S (U : Set (ℝ × ℝ)))
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hγ : γ.range ⊆ U) :
    ∃ h : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ h ∧ Injective h ∧
      IsOrientationPreserving planeOrientation planeOrientation h ∧
      h '' unitCircle.range = γ.range ∧ range h ⊆ U := by
  obtain ⟨T, -, hT⟩ := (isLoop_curve γ).exists_motion_image_sphere
  let c := Complex.equivRealProdCLM
  let P : ℂ → ℝ × ℝ := fun z => c (T.toFun 1 z)
  have hT1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T.toFun 1) :=
    T.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
  have hU1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T.invFun 1) :=
    T.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)
  have hP : Continuous P := c.continuous.comp hT1.continuous
  have hPinv : Function.LeftInverse (T.invFun 1 ∘ c.symm) P := fun z => by simp [P, T.left_inv]
  have hPsph : P '' sphere 0 1 = γ.range := by
    rw [show P '' sphere 0 1 = c '' (T.toFun 1 '' sphere 0 1) from (image_image _ _ _).symm, hT,
      ← range_comp]
    exact congrArg range (funext fun t => c.apply_symm_apply _)
  -- the closed disc lies in the subset
  have hdisc : closedBall (0 : ℂ) 1 ⊆ P ⁻¹' U := by
    intro z hz
    by_contra hzU
    obtain ⟨S, hS, hzS, hSb, hSU⟩ := hU (P z) hzU
    have hout : S ∩ P '' sphere 0 1 = ∅ := by
      rw [hPsph]
      exact (hSU.mono_right hγ).inter_eq
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      rcases (mem_closedBall.1 hz).lt_or_eq with h | h
      · exact mem_ball.2 h
      · exact (eq_empty_iff_forall_notMem.1 hout (P z)
          ⟨hzS, mem_image_of_mem P (mem_sphere.2 h)⟩).elim
    let q : ℝ × ℝ → ℂ := T.invFun 1 ∘ c.symm
    have hq : Continuous q := hU1.continuous.comp c.symm.continuous
    have hPq : ∀ x, P (q x) = x := fun x => by simp [P, q, T.right_inv]
    have hsub : S ⊆ q ⁻¹' ball 0 1 ∪ q ⁻¹' (closedBall 0 1)ᶜ := fun x hx => by
      rcases lt_trichotomy (dist (q x) 0) 1 with h | h | h
      · exact .inl h
      · exact (eq_empty_iff_forall_notMem.1 hout x
          ⟨hx, q x, mem_sphere.2 h, hPq x⟩).elim
      · exact .inr fun h' => h.not_ge h'
    have hin : S ⊆ q ⁻¹' ball 0 1 :=
      hS.subset_left_of_subset_union (isOpen_ball.preimage hq)
        (isClosed_closedBall.isOpen_compl.preimage hq)
        (Disjoint.preimage _ (disjoint_compl_right.mono_left ball_subset_closedBall)) hsub
        ⟨P z, hzS, show q (P z) ∈ ball (0 : ℂ) 1 from (congrArg (· ∈ ball (0 : ℂ) 1) (hPinv z)).mpr hz1⟩
    exact hSb (((isCompact_closedBall (0 : ℂ) 1).image hP).isBounded.subset fun x hx =>
      ⟨q x, ball_subset_closedBall (hin hx), hPq x⟩)
  -- the plane squeezed into a slightly larger disc, fixing the unit circle
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (U.isOpen.preimage hP) hdisc
  rw [thickening_closedBall hδ zero_le_one] at hδU
  set ρ : ℝ := δ + 1
  have hρ : 1 < ρ := lt_add_of_pos_left 1 hδ
  set l : ℝ := (√(ρ ^ 2 - 1))⁻¹
  have hl : 0 < l := inv_pos.2 (Real.sqrt_pos.2 (by nlinarith))
  have hl2 : ρ * (√(1 + l ^ 2))⁻¹ * l = 1 := by
    have h : √(1 + l ^ 2) = ρ * l := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow]
      simp only [l, inv_pow]
      rw [Real.sq_sqrt (by nlinarith)]
      have : ρ ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [h]
    field_simp
  let s : ℂ → ℂ := fun z => ρ • OpenPartialHomeomorph.univUnitBall (l • z)
  have hs : ∀ z, ‖z‖ = 1 → s z = z := fun z hz => by
    simp only [s, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hl, hz, mul_one, smul_smul]
    rw [← mul_assoc, hl2, one_smul]
  have hsr : ∀ z, s z ∈ ball (0 : ℂ) ρ := fun z => by
    have h := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := l • z) (by simp [OpenPartialHomeomorph.univUnitBall_source])
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at h
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc ρ * _ < ρ * 1 := mul_lt_mul_of_pos_left h (by linarith)
      _ = ρ := mul_one ρ
  have hss : ContDiff ℝ ∞ s :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_const_smul l)).const_smul ρ
  let e : ℂ → ℝ × ℝ := P ∘ s
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ e :=
    (c.contDiff.contMDiff.comp hT1).comp hss.contMDiff
  let e' : ℝ × ℝ → ℂ := fun x =>
    l⁻¹ • OpenPartialHomeomorph.univUnitBall.symm (ρ⁻¹ • T.invFun 1 (c.symm x))
  have hinv : Function.LeftInverse e' e := fun z => by
    simp only [e', e, comp_apply, P, s, c.symm_apply_apply, T.left_inv, smul_smul,
      inv_mul_cancel₀ (show ρ ≠ 0 by linarith), one_smul]
    rw [OpenPartialHomeomorph.univUnitBall.left_inv (by simp [OpenPartialHomeomorph.univUnitBall_source]), smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]
  have he' : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) e' (e z) := fun z => by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine ContMDiffAt.comp (e z) (g := fun w : ℂ => l⁻¹ • w)
      (contDiff_const_smul (l⁻¹)).contMDiff.contMDiffAt ?_
    refine ContMDiffAt.comp (e z) (g := OpenPartialHomeomorph.univUnitBall.symm)
      (f := fun x : ℝ × ℝ => ρ⁻¹ • T.invFun 1 (c.symm x)) ?_
      (((contDiff_const_smul ρ⁻¹).contMDiff.comp hU1).comp c.symm.contDiff.contMDiff).contMDiffAt
    refine (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds ?_)).contMDiffAt
    simp only [e, comp_apply, P, c.symm_apply_apply, T.left_inv, s, smul_smul,
      inv_mul_cancel₀ (show ρ ≠ 0 by linarith), one_smul]
    rw [← OpenPartialHomeomorph.univUnitBall_target]
    exact (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := l • z)
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
  obtain ⟨L, hL, ho⟩ := exists_orientedCoords (o := planeOrientation)
    (by simp) he fun z v w hvw => by
      have h := mfderiv_comp z (he' z) (he.mdifferentiableAt (n := ∞) (by simp))
      rw [hinv.comp_eq_id, mfderiv_id] at h
      exact (DFunLike.congr_fun h v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h w).symm)
  have hnorm : ∀ p, ‖L p‖ = ‖c.symm p‖ ∧ ∃ q, L q = c.symm p := by
    intro p
    rcases hL with rfl | rfl
    · exact ⟨rfl, p, rfl⟩
    · refine ⟨?_, axisReflection p, ?_⟩
      · simp [complexCoords, axisReflection, c, Complex.norm_eq_sqrt_sq_add_sq]
      · simp [complexCoords, axisReflection, c]
  have hLinj : Function.Injective L := by
    rcases hL with rfl | rfl
    · exact c.symm.injective
    · exact c.symm.injective.comp
        (Function.Involutive.bijective fun a => by simp [axisReflection]).1
  have hL' : L '' unitCircle.range = sphere (0 : ℂ) 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [(hnorm p).1]
      exact mem_range_unitCircle.1 hp
    · intro hz
      obtain ⟨q, hq⟩ := (hnorm (c z)).2
      rw [c.symm_apply_apply] at hq
      refine ⟨q, mem_range_unitCircle.2 ?_, hq⟩
      rw [← (hnorm q).1, hq, hz]
  refine ⟨e ∘ L, he.contDiff.comp L.contDiff, hinv.injective.comp hLinj, ho, ?_, ?_⟩
  · rw [image_comp, hL', ← hPsph, image_comp]
    refine congrArg (P '' ·) (Subset.antisymm ?_ fun z hz =>
      ⟨z, hz, hs z (mem_sphere_zero_iff_norm.1 hz)⟩)
    rintro _ ⟨z, hz, rfl⟩
    rwa [hs z (mem_sphere_zero_iff_norm.1 hz)]
  · rintro _ ⟨p, rfl⟩
    exact hδU (hsr (L p))

/-- Every simple closed curve of the plane is `-(A² + A⁻²)` in the skein algebra of the plane. -/
theorem mk_flatLift_eq_algebraMap (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    SkeinAlgebra.mk planeOrientation R A γ.flatLift =
      algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  obtain ⟨h, hs, hinj, ho, hrange, -⟩ := exists_embedding_unitCircle (U := ⊤)
    (fun _ hp => absurd trivial hp) γ (subset_univ _)
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A hs.contMDiff hinj ho unitCircle γ hrange,
    mk_unitCircle, AlgHom.commutes]

/-- In an open subset of the plane without bounded holes every simple closed curve is
`-(A² + A⁻²)`, so every element of its skein algebra is a scalar. -/
theorem exists_eq_algebraMap_restrict {U : TopologicalSpace.Opens (ℝ × ℝ)}
    (hU : ∀ p ∉ U, ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ p ∈ S ∧ ¬ Bornology.IsBounded S ∧
      Disjoint S (U : Set (ℝ × ℝ)))
    (x : SkeinAlgebra (planeOrientation.restrict U) R A) : ∃ r : R, x = algebraMap R _ r := by
  have hle : Algebra.adjoin R (range fun γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U =>
      SkeinAlgebra.mk (planeOrientation.restrict U) R A γ.flatLift) ≤ ⊥ :=
    Algebra.adjoin_le (range_subset_iff.2 fun γ => Algebra.mem_bot.2 (by
      have hv := contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)
      have hvi := (planeOrientation.isOrientationPreserving_restrict U).injective_mfderiv
      let γ' : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
        { toFun := fun t => (γ t : ℝ × ℝ)
          contMDiff_toFun := hv.comp γ.contMDiff_toFun
          periodic := fun t => congrArg Subtype.val (γ.periodic t)
          injective_mod := fun a b e => γ.injective_mod a b (Subtype.ext e)
          immersion := fun t e => γ.immersion t (hvi _ (((mfderiv_comp_apply t
            (hv.mdifferentiableAt (by simp))
            (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans e).trans
              (map_zero _).symm)) }
      have hγ' : γ'.range = Subtype.val '' γ.range := range_comp Subtype.val γ.toFun
      obtain ⟨h, hs, hinj, ho, hrange, hmem⟩ := exists_embedding_unitCircle hU γ'
        (hγ'.trans_subset (image_subset_iff.2 fun q _ => q.2))
      let f : ℝ × ℝ → U := fun q => ⟨h q, hmem (mem_range_self q)⟩
      have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f := fun q =>
        (ContMDiffWithinAt.subtypeVal_comp_iff _ f univ q).1 (hs.contMDiff q)
      have hfi : Injective f := fun a b e => hinj (congrArg Subtype.val e :)
      have hfo : IsOrientationPreserving planeOrientation (planeOrientation.restrict U) f :=
        fun q => PreservesOrientationAt.of_comp_left (o'' := planeOrientation) (g := Subtype.val)
          (planeOrientation.isOrientationPreserving_restrict U _) (ho q)
          (hv.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      refine ⟨-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2), ?_⟩
      rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A hf hfi hfo unitCircle γ
        (Subtype.val_injective.image_injective (by rw [image_image, ← hγ', ← hrange])),
        mk_unitCircle, AlgHom.commutes]))
  have hx : x ∈ Algebra.adjoin R (range fun γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U =>
      SkeinAlgebra.mk (planeOrientation.restrict U) R A γ.flatLift) := by
    rw [SkeinAlgebra.adjoin_simpleClosedCurve_eq_top _ R A (by simp)]
    trivial
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hle hx)
  exact ⟨r, hr.symm⟩

/-- Every element of the skein algebra of the plane is a multiple of the empty link. -/
theorem exists_eq_algebraMap (x : SkeinAlgebra planeOrientation R A) :
    ∃ r : R, x = algebraMap R _ r := by
  have hx : x ∈ Algebra.adjoin R (range fun γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) =>
      SkeinAlgebra.mk planeOrientation R A γ.flatLift) := by
    rw [SkeinAlgebra.adjoin_simpleClosedCurve_eq_top planeOrientation R A (by simp)]
    trivial
  have hle : Algebra.adjoin R (range fun γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) =>
      SkeinAlgebra.mk planeOrientation R A γ.flatLift) ≤ ⊥ :=
    Algebra.adjoin_le (range_subset_iff.2 fun γ => Algebra.mem_bot.2
      ⟨_, (mk_flatLift_eq_algebraMap R A γ).symm⟩)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hle hx)
  exact ⟨r, hr.symm⟩

/-- Every link of space is a multiple of the empty link in the skein module of space. -/
theorem exists_mk_eq_smul_empty (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ t : R, SkeinModule.mk (standardOrientation 3) R A K =
      t • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  obtain ⟨C, hC⟩ := K.isCompact_image.exists_bound_of_continuousOn
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
  set D : ℝ := max C 0 + 1
  have hD : 0 < D := by positivity
  -- the affine family of squeezes of the height into the open unit interval
  let u : ℝ → ℝ := fun s => Real.smoothTransition s
  let a : ℝ → ℝ := fun s => 1 - u s + u s / (4 * D)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s x =>
    !₂[x 0, x 1, a s * x 2 + u s / 2]
  have ha : ∀ s, 0 < a s := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    rcases h1.eq_or_lt with h | h
    · simp [a, u, ← h]
    · have : 0 < u s / (4 * D) := by positivity
      simp only [a]
      linarith
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      g p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    have hu : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => u p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hx : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact (((contDiff_const.sub hu).add (hu.div_const _)).mul (hx 2)).add (hu.div_const _)
  have hleft : ∀ s, Function.LeftInverse
      (fun y : EuclideanSpace ℝ (Fin 3) => !₂[y 0, y 1, (y 2 - u s / 2) / a s]) (g s) :=
    fun s x => by
      ext i
      fin_cases i <;> simp [g, (ha s).ne']
  have hgs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hli : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞
      fun y : EuclideanSpace ℝ (Fin 3) => !₂[y 0, y 1, (y 2 - u s / 2) / a s] := fun s => by
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have himm : ∀ s x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (g s) x) := fun s x =>
    (bijective_differential_of_leftInverse ((hgs s).mdifferentiableAt (by simp))
      ((hli s).mdifferentiableAt (by simp)) (hleft s)).1
  have h0 : g 0 = id := funext fun x => by
    ext i
    fin_cases i <;> simp [g, a, u]
  let K' := K.map (hgs 1) (hleft 1).injective (himm 1)
  have hid : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x) := fun x => by
    rw [mfderiv_id]; exact Function.injective_id
  have hK' : SkeinModule.mk (standardOrientation 3) R A K =
      SkeinModule.mk (standardOrientation 3) R A K' := by
    have h := SkeinModule.mk_eq_mk_of_isIsotopic (o := standardOrientation 3) (R := R) (A := A)
      (Relation.EqvGen.rel _ _ (K.isotopyStep_map_family hg (fun s => (hleft s).injective) himm h0
        rfl contMDiff_id (hgs 1) Function.injective_id (hleft 1).injective hid (himm 1)))
    refine Eq.trans (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)) h
    rw [FramedLink.support_map, tangentMap_id, image_id]
  have hrange : K'.image ⊆ range PlaneSpin.spaceMap := by
    rw [FramedLink.image_map]
    rintro _ ⟨x, hx, rfl⟩
    have h2 : |x 2| < D := (hC x hx).trans_lt (by linarith [le_max_left C 0])
    obtain ⟨hl, hr⟩ := abs_lt.1 h2
    refine ⟨((x 0, x 1), ⟨g 1 x 2, ?_⟩), ?_⟩
    · simp only [g, a, u, Real.smoothTransition.one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, sub_self, zero_add]
      constructor <;> rw [← sub_pos] <;> field_simp <;> linarith
    · ext i
      fin_cases i <;> simp [PlaneSpin.spaceMap, g]
  obtain ⟨L, hL⟩ := FramedLink.exists_map_eq PlaneSpin.contMDiff_spaceMap
    PlaneSpin.spaceMap_injective
    (fun p => (WritheForm.isOrientationPreserving_spaceMap p).bijective) K' hrange
  obtain ⟨r, hr⟩ := exists_eq_algebraMap R A (SkeinAlgebra.mk planeOrientation R A L)
  refine ⟨r, hK'.trans ?_⟩
  rw [← hL, ← SkeinModule.map_mk (ho := WritheForm.isOrientationPreserving_spaceMap)]
  have hr' : SkeinModule.mk (thickeningOrientation planeOrientation) R A L =
      r • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
    rw [Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk] at hr
    exact hr
  rw [hr', map_smul, SkeinModule.map_mk]
  refine congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

end Canon.Skein.PlanarCircle

end
