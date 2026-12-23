/-
Standard structures of the standard spheres with a prescribed disc at one point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.DiscModel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HalvesChange
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.FixedPoint

/-!
# Standard structures with a given germ of a disc

A germ of a disc at a standard point which keeps both hemispheres and points north differs from
the standard disc there by a germ of the plane which keeps both half planes.  A motion of the
sphere which keeps the hemispheres carries the standard discs to discs of a standard structure
with that germ.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_standardStructure_eventuallyEq`.
-/

open BordismB BordismB.MarkedSurface Set Filter Metric Function
open BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

open ParametrizedSurface (StandardSphere)

/-- A map of the plane which preserves orientation at a point has positive determinant there. -/
theorem det_fderiv_pos_of_preservesAt {f : ℂ → ℂ} {z : ℂ}
    (hb : Bijective (fderiv ℝ f z)) (h : planeOrientation.PreservesAt planeOrientation f z) :
    0 < (fderiv ℝ f z).det := by
  by_contra hneg
  have hne : (fderiv ℝ f z).det ≠ 0 :=
    (LinearEquiv.ofBijective (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) hb).isUnit_det'.ne_zero
  refine h.not_neg ?_
  exact Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (o := planeOrientation)
    (o₂ := planeOrientation) rfl rfl (D := fderiv ℝ f z) mfderiv_eq_fderiv
    (lt_of_le_of_ne (not_lt.1 hneg) hne)

/-- The halves of a standard structure whose model has the sign of the first coordinate opposite
to that of the imaginary part are the hemispheres. -/
theorem lower_upper_eq_of_sign {n k : ℕ} {D : DiscFamily (standardSphere n)}
    (P : StandardSphere D.parametrized k)
    (hs : ∀ z : ℂ, SignType.sign ((P.model (z : OnePoint ℂ)).1 0) = SignType.sign (-z.im))
    (hi : (P.model OnePoint.infty).1 0 = 0) :
    P.lower = {x | 0 ≤ x.1 0} ∧ P.upper = {x | x.1 0 ≤ 0} := by
  have key : ∀ z : ℂ, (0 ≤ (P.model (z : OnePoint ℂ)).1 0 ↔ z.im ≤ 0) ∧
      ((P.model (z : OnePoint ℂ)).1 0 ≤ 0 ↔ 0 ≤ z.im) := fun z => by
    have h := hs z
    constructor
    · rw [← sign_nonneg_iff, h, sign_nonneg_iff, Left.nonneg_neg_iff]
    · rw [← sign_nonpos_iff, h, sign_nonpos_iff, Left.neg_nonpos_iff]
  constructor <;> ext x <;> obtain ⟨ξ, rfl⟩ := P.model.surjective x <;>
    simp only [StandardSphere.lower, StandardSphere.upper, P.model.injective.mem_set_image,
      mem_ofPred_eq] <;>
    induction ξ using OnePoint.rec <;> simp [hi, key]

/-- **Standard discs which keep the sides everywhere**: the standard discs can be taken so that
the whole of each disc lies in the plane of the model, with the side of a point that of the real
part of its parameter. -/
theorem exists_standardDiscs_sign (n : ℕ) :
    ∃ (F : (standardSphere n).points → ℂ → (standardSphere n).surface.carrier)
      (Φ : OnePoint ℂ ≃ₜ (standardSphere n).surface.carrier),
      (∀ x, IsMarkedDisc (standardSphere n) x (F x)) ∧
      (Pairwise fun x y => Disjoint (range (F x)) (range (F y))) ∧
      (∀ z : ℂ, Surface.PreservesOrientationAt (standardSphere n).surface.orientation
        (fun w : ℂ => Φ (w : OnePoint ℂ)) z) ∧
      (∀ (k : Fin n), ∀ w ∈ closedBall (0 : ℂ) 1,
        F (standardNumbering n k.rev) (Complex.I * w) =
          Φ ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)) ∧
      (∀ z : ℂ, SignType.sign ((Φ (z : OnePoint ℂ)).1 0) = SignType.sign (-z.im)) ∧
      (Φ OnePoint.infty).1 0 = 0 ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => Φ (z : OnePoint ℂ)) ∧
      ∀ x u, ∃ z : ℂ, F x u = Φ (z : OnePoint ℂ) ∧
        SignType.sign (-z.im) = SignType.sign u.re := by
  obtain ⟨F₀, Φ, hF₀, -, ho, hdisc, hs, hi, hloc, -⟩ := exists_standardDiscs n
  obtain ⟨g, σ, hg, hσ, hgb, hσg, hgσ, hgid, hrad⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (b := 3 / 4) (c := 1 / 2) (by norm_num) (by norm_num)
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-Complex.I / 2)
  let idx : (standardSphere n).points → Fin n := fun x => ((standardNumbering n).symm x).rev
  let t : Fin n → ℂ → ℂ := fun k u => 2 * (k : ℕ) + g (A u)
  let F : (standardSphere n).points → ℂ → (standardSphere n).surface.carrier := fun x u =>
    Φ (t (idx x) u : OnePoint ℂ)
  have hidx : ∀ k, idx (standardNumbering n k) = k.rev := fun k =>
    congrArg Fin.rev ((standardNumbering n).symm_apply_apply k)
  have hx : ∀ x, standardNumbering n (idx x).rev = x := fun x => by
    simp only [idx, Fin.rev_rev]
    exact (standardNumbering n).apply_symm_apply x
  have hgA : ∀ u, ‖u‖ ≤ 1 → g (A u) = A u := fun u hu => hgid _ (by simp [A]; linarith)
  have ht : ∀ {k l : Fin n} {u v : ℂ}, t k u = t l v → k = l := fun {k l u v} h => by
    have hr := congrArg Complex.re h
    simp only [t, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.natCast_re, Complex.natCast_im] at hr
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (g (A u))).trans (hgb _).le)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (g (A v))).trans (hgb _).le)
    refine Fin.ext (Nat.le_antisymm ?_ ?_) <;>
      refine Nat.lt_succ_iff.1 ((Nat.cast_lt (α := ℝ)).1 ?_) <;> push_cast <;> linarith
  have hdisc' : ∀ (k : Fin n), ∀ w ∈ closedBall (0 : ℂ) 1,
      F (standardNumbering n k.rev) (Complex.I * w) =
        Φ ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ) := fun k w hw => by
    refine congrArg Φ (congrArg _ ?_)
    show t (idx _) _ = _
    simp only [t, hidx, Fin.rev_rev]
    rw [hgA _ (by simpa using hw)]
    simp [A]
    linear_combination (-w / 2) * Complex.I_sq
  have hev : ∀ x, F x =ᶠ[𝓝 0] F₀ x := fun x => by
    obtain ⟨k, rfl⟩ := (Fin.revPerm.trans (standardNumbering n)).surjective x
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with u hu
    have e : Complex.I * (-Complex.I * u) = u := by linear_combination (-u) * Complex.I_sq
    have hu' : -Complex.I * u ∈ closedBall (0 : ℂ) 1 := by simpa using hu
    rw [← e]
    exact (hdisc' k _ hu').trans (hdisc k _ hu').symm
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := fun w =>
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      { toFun := g
        invFun := σ
        source := univ
        target := ball 0 (3 / 4)
        map_source' := fun w _ => mem_ball_zero_iff.2 (hgb w)
        map_target' := fun _ _ => trivial
        left_inv' := fun w _ => hσg w
        right_inv' := fun y hy => hgσ y (mem_ball_zero_iff.1 hy)
        open_source := isOpen_univ
        open_target := isOpen_ball
        contMDiffOn_toFun := hg.contMDiff.contMDiffOn
        contMDiffOn_invFun := hσ.contMDiffOn } (mem_univ w)
  have hAi : Injective A := fun u v h => by simpa [A] using h
  have hAl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A :=
    (LinearEquiv.ofBijective (A : ℂ →ₗ[ℝ] ℂ)
      ⟨hAi, LinearMap.surjective_of_injective (f := (A : ℂ →ₗ[ℝ] ℂ)) hAi⟩
      ).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine ⟨F, Φ, fun x => ?_, fun x y hxy => ?_, ho, hdisc', hs, hi, hloc, fun x u => ?_⟩
  · obtain ⟨h0, -, -, hpo, hray, -⟩ := hF₀ x
    refine ⟨(hev x).eq_of_nhds.trans h0, fun z => ?_,
      Φ.injective.comp (OnePoint.coe_injective.comp fun u v h =>
        hAi (LeftInverse.injective hσg (add_left_cancel h))),
      hpo.congr_of_eventuallyEq (hev x).symm, ?_, fun y hy => ?_⟩
    · refine (((hAl z).comp _ _ (hgl _)).comp _ _ (g := fun w : ℂ => 2 * (idx x : ℕ) + w) ?_).comp
        _ _ (hloc _)
      exact ({ toEquiv := Equiv.addLeft (2 * (idx x : ℕ) : ℂ)
               contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
               contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
        ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ).isLocalDiffeomorph _
    · rwa [(hev x).mfderiv_eq]
    · obtain ⟨u, hu⟩ := hy
      obtain ⟨l, rfl⟩ := (standardNumbering n).surjective y
      have h1 : F (standardNumbering n l) 0 = standardPoint n l :=
        (hev _).eq_of_nhds.trans (hF₀ _).1
      have h2 := ht (OnePoint.coe_injective (Φ.injective (hu.trans h1.symm)))
      rw [hidx] at h2
      rw [← hx x, h2, Fin.rev_rev]
  · show Disjoint (range (F x)) (range (F y))
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine hxy ?_
    rw [← hx x, ← hx y, ht (OnePoint.coe_injective (Φ.injective hv))]
  · obtain ⟨r, hr, e⟩ := hrad (A u)
    refine ⟨t (idx x) u, rfl, ?_⟩
    have e' : -(t (idx x) u).im = r / 2 * u.re := by
      simp only [t, e]
      simp [A]
      ring
    rw [e', sign_mul, sign_pos (half_pos hr), one_mul]

variable {n : ℕ}

/-- **A standard structure with a given germ of a disc** at one point: the holes are in their
order, the halves are the hemispheres and the discs have disjoint images. -/
theorem exists_standardStructure_eventuallyEq (k : Fin n)
    {P : ℂ → (standardSphere n).surface.carrier}
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P 0)
    (hP0 : P 0 = standardPoint n k.rev)
    (hor : planeOrientation.PreservesAt (standardSphere n).surface.orientation P 0)
    (hray : ∃ c : ℝ, 0 < c ∧ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) =
      c • (standardVector n k.rev : EuclideanSpace ℝ (Fin 2)))
    (hsign : ∀ᶠ u in 𝓝 (0 : ℂ), SignType.sign ((P u).1 0) = SignType.sign u.re) :
    ∃ (D : DiscFamily (standardSphere n)) (Q : StandardSphere D.parametrized n),
      (∀ j, Q.order j = standardNumbering n j.rev) ∧ Q.lower = {x | 0 ≤ x.1 0} ∧
      Q.upper = {x | x.1 0 ≤ 0} ∧
      (Pairwise fun x y => Disjoint (range (D.disc x)) (range (D.disc y))) ∧
      (∀ x u, SignType.sign ((D.disc x u).1 0) = SignType.sign u.re) ∧
      D.disc (standardNumbering n k.rev) =ᶠ[𝓝 0] P := by
  obtain ⟨F, Φ, hF, hdisj, ho, hdisc, hs, hi, hloc, hFs⟩ := exists_standardDiscs_sign n
  let x₀ : (standardSphere n).points := standardNumbering n k.rev
  let q : ℂ → (standardSphere n).surface.carrier := fun z => Φ (z : OnePoint ℂ)
  have hq : Injective q := Φ.injective.comp OnePoint.coe_injective
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-Complex.I / 2)
  let A' : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I)
  have hA'A : ∀ u, A (A' u) = u := fun u => by
    simp [A, A']; linear_combination (-u) * Complex.I_sq
  have hF₀ : F x₀ =ᶠ[𝓝 0] fun u => q (2 * (k : ℕ) + A u) := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with u hu
    have e : Complex.I * (-Complex.I * u) = u := by linear_combination (-u) * Complex.I_sq
    have h := hdisc k (-Complex.I * u) (by simpa using hu)
    rw [e] at h
    refine h.trans (congrArg Φ (congrArg _ ?_))
    simp [A]; ring
  obtain ⟨hFd, hFl, hFi, hFo, hFr, -⟩ := hF x₀
  -- the germ between the two discs
  let ψ : ℂ → ℂ := invFunOn (F x₀) univ ∘ P
  have hinv : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFunOn (F x₀) univ) (P 0) := by
    rw [hP0, show standardPoint n k.rev = F x₀ 0 from hFd.symm]
    exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hFi.injOn (mem_univ 0) (hFl 0)
  have hψl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ 0 := hP.comp _ _ hinv
  have hψ0 : ψ 0 = 0 := by
    show invFunOn (F x₀) univ (P 0) = 0
    rw [hP0, show standardPoint n k.rev = F x₀ 0 from hFd.symm]
    exact hFi.injOn.leftInvOn_invFunOn (mem_univ 0)
  have hrange : ∀ᶠ u in 𝓝 (0 : ℂ), F x₀ (ψ u) = P u := by
    have h : range (F x₀) ∈ 𝓝 (P 0) :=
      (hF x₀).isOpenEmbedding.isOpen_range.mem_nhds (by
        rw [hP0, show standardPoint n k.rev = F x₀ 0 from hFd.symm]
        exact mem_range_self 0)
    filter_upwards [hP.contMDiffAt.continuousAt.preimage_mem_nhds h] with u hu
    obtain ⟨v, hv⟩ := hu
    exact invFunOn_eq ⟨v, mem_univ v, hv⟩
  have hψd : DifferentiableAt ℝ ψ 0 :=
    (contMDiffAt_iff_contDiffAt.1 hψl.contMDiffAt).differentiableAt (by simp)
  have hψb : Bijective (fderiv ℝ ψ 0) := by
    rw [← mfderiv_eq_fderiv, ← hψl.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hψl.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hFm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0 := (hFl 0).mdifferentiableAt (by simp)
  have hchain : ∀ v, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0 (fderiv ℝ ψ 0 v) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v := fun v => by
    have e : F x₀ ∘ ψ =ᶠ[𝓝 0] P := hrange
    refine Eq.trans ?_ (DFunLike.congr_fun e.mfderiv_eq v)
    refine Eq.symm ((mfderiv_comp_apply_of_eq (0 : ℂ) hFm hψd.mdifferentiableAt hψ0 v).trans ?_)
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0) (DFunLike.congr_fun mfderiv_eq_fderiv v)
  have hψdet : 0 < (fderiv ℝ ψ 0).det := by
    refine det_fderiv_pos_of_preservesAt hψb ?_
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := F x₀)
      (by rw [hψ0]; exact hFo) (hor.congr_of_eventuallyEq (hrange.mono fun _ e => e.symm))
      (by rw [hψ0]; exact hFm) hψd.mdifferentiableAt
  have hψ1 : ∃ a : ℝ, 0 < a ∧ fderiv ℝ ψ 0 1 = a • (1 : ℂ) := by
    obtain ⟨c, hc, hv⟩ := hray
    obtain ⟨hne, e⟩ := hFr
    have key : ∀ (p : standardPoints n) (i : Fin n), (standardNumbering n).symm p = i →
        standardRay n p = rayOfNeZero ℝ (standardVector n i : EuclideanSpace ℝ (Fin 2))
          (standardVector_ne_zero n i) := by
      intro p i h
      subst h
      rfl
    obtain ⟨b, hb, hb'⟩ := ((ray_eq_iff hne (standardVector_ne_zero n k.rev)).1 (e.trans
      (key _ _ ((standardNumbering n).symm_apply_apply k.rev)))).exists_pos_left hne
        (standardVector_ne_zero n k.rev)
    refine ⟨c * b, mul_pos hc hb, ?_⟩
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0) := by
      rw [← (hFl 0).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hFl 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    refine hbij.1 ((hchain 1).trans (hv.trans (Eq.trans ?_ (ContinuousLinearMap.map_smul
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0) (c * b) (1 : ℂ)).symm)))
    show c • (standardVector n k.rev : EuclideanSpace ℝ (Fin 2)) =
      (c * b) • (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F x₀) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2))
    rw [← hb']
    exact smul_smul c b _
  have hψs : ∀ᶠ u in 𝓝 (0 : ℂ), SignType.sign (ψ u).re = SignType.sign u.re := by
    filter_upwards [hsign, hrange, (hψl.contMDiffAt.continuousAt.tendsto).eventually
      (hψ0.symm ▸ hF₀)] with u h1 h2 h3
    rw [← h1, ← h2, h3]
    refine (Eq.trans ?_ (hs _).symm)
    have e : -(2 * ((k : ℕ) : ℂ) + A (ψ u)).im = (ψ u).re / 2 := by
      simp [A]
      ring
    rw [e]
    rcases lt_trichotomy (ψ u).re 0 with h | h | h
    · rw [sign_neg h, sign_neg (by linarith)]
    · rw [h, zero_div]
    · rw [sign_pos h, sign_pos (by linarith)]
  -- the germ in the model and its motion
  let φ : ℂ → ℂ := fun y => A (ψ (A' y))
  obtain ⟨W, hWo, hW0, hWsm⟩ : ∃ W, IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ ∞ ψ W := by
    obtain ⟨Ψ, h0, heq⟩ := id hψl
    exact ⟨Ψ.source, Ψ.open_source, h0,
      (contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_toFun).congr heq⟩
  obtain ⟨V, hV, hVo, hV0⟩ := _root_.mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hW0) hψs)
  have hφd : HasFDerivAt φ (A.comp ((fderiv ℝ ψ 0).comp A')) 0 :=
    A.hasFDerivAt.comp 0 ((by simpa using hψd.hasFDerivAt :
      HasFDerivAt ψ (fderiv ℝ ψ 0) (A' 0)).comp 0 A'.hasFDerivAt)
  let E : Finset ℝ := Finset.univ.image fun j : Fin n => 2 * ((j : ℕ) : ℝ)
  let germ : ℝ → ℂ → ℂ := fun a => if a = 2 * ((k : ℕ) : ℝ) then φ else id
  obtain ⟨Θ, hΘ, hΘs, hΘE⟩ := exists_rowMotion E germ
    (fun a _ => by
      by_cases ha : a = 2 * ((k : ℕ) : ℝ)
      · refine ⟨A' ⁻¹' V, hVo.preimage A'.continuous, by simpa using hV0, ?_, fun y hy => ?_⟩
        · simp only [germ, if_pos ha]
          exact A.contDiff.comp_contDiffOn
            ((hWsm.mono fun u hu => (hV hu).1).comp A'.contDiff.contDiffOn fun _ hy => hy)
        · simp only [germ, if_pos ha, φ]
          have h : SignType.sign (ψ (A' y)).re = SignType.sign (A' y).re := (hV hy).2
          have e1 : (A (ψ (A' y))).im = -((ψ (A' y)).re / 2) := by simp [A]; ring
          have e2 : (A' y).re = -(2 * y.im) := by simp [A']
          rw [e2] at h
          rw [e1]
          rcases lt_trichotomy y.im 0 with hy | hy | hy
          · rw [sign_pos (show 0 < -(2 * y.im) by linarith)] at h
            rw [sign_neg hy, sign_neg (by linarith [sign_eq_one_iff.1 h])]
          · rw [hy, mul_zero, neg_zero, sign_zero] at h
            rw [hy, sign_eq_zero_iff.1 h]
            simp
          · rw [sign_neg (show -(2 * y.im) < 0 by linarith)] at h
            rw [sign_pos hy, sign_pos (by linarith [sign_eq_neg_one_iff.1 h])]
      · exact ⟨univ, isOpen_univ, trivial, by simpa [germ, ha] using contDiffOn_id,
          fun y _ => by simp [germ, ha]⟩)
    (fun a _ => by by_cases ha : a = 2 * ((k : ℕ) : ℝ) <;> simp [germ, ha, φ, hψ0])
    (fun a _ => by
      by_cases ha : a = 2 * ((k : ℕ) : ℝ)
      · simp only [germ, if_pos ha]
        rw [hφd.fderiv, ContinuousLinearMap.det]
        show 0 < LinearMap.det ((A : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) ∘ₗ (A' : ℂ →ₗ[ℝ] ℂ)))
        have h1 : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (A' : ℂ →ₗ[ℝ] ℂ) = 1 := by
          rw [← LinearMap.det_comp, show (A : ℂ →ₗ[ℝ] ℂ) ∘ₗ (A' : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from
            LinearMap.ext hA'A, LinearMap.det_id]
        rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, h1, mul_one]
        exact hψdet
      · simp [germ, ha, ContinuousLinearMap.det])
    fun a _ => by
      by_cases ha : a = 2 * ((k : ℕ) : ℝ)
      · obtain ⟨b, hb, hb'⟩ := hψ1
        refine ⟨b, hb, ?_⟩
        simp only [germ, if_pos ha]
        rw [hφd.fderiv]
        show A (fderiv ℝ ψ 0 (A' Complex.I)) = _
        rw [show A' Complex.I = (-2 : ℝ) • (1 : ℂ) by
            simp [A']
            linear_combination 2 * Complex.I_sq,
          map_smul, hb', map_smul, map_smul, show A 1 = (-(1 / 2) : ℝ) • Complex.I by
            simp [A]; ring, smul_smul, smul_smul]
        congr 1
        ring
      · exact ⟨1, one_pos, by simp [germ, ha]⟩
  obtain ⟨Θ', hΘ', hΘinv⟩ := hΘ.exists_inverse
  obtain ⟨hΘc, hΘ0, -, C, hC, -, hCid⟩ := id hΘ
  have hmd : ∀ {g : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry g) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => g p.1 p.2 := fun {g} h => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := Manifold.exists_diffeomorph_family_implant hq hloc hC
    (hmd hΘc) (hmd hΘ'.1) (fun t z => (hΘinv t z).2) (fun t z => (hΘinv t z).1) hΘ0 hCid
  let χ := Ξ 1
  have hχq : ∀ z, χ (q z) = q (Θ 1 z) := hΞq 1
  have hχi : χ (Φ OnePoint.infty) = Φ OnePoint.infty := hΞout 1 _ fun ⟨z, _, e⟩ =>
    OnePoint.coe_ne_infty z (Φ.injective e)
  have hχo : (standardSphere n).surface.orientation.Preserves
      (standardSphere n).surface.orientation χ :=
    (standardSphere n).surface.orientation.preserves_of_diffeomorph_family Ξ hΞ
      (Diffeomorph.ext hΞ0) 1
  -- the points are fixed and their rays kept
  have hpt : ∀ j : Fin n, q (2 * (j : ℕ) : ℂ) = standardPoint n j.rev := fun j => by
    have h := hdisc j 0 (by simp)
    rw [mul_zero, zero_div, add_zero] at h
    exact h.symm.trans (hF _).1
  have hE : ∀ j : Fin n, ((2 * (j : ℕ) : ℂ)) = (((2 * ((j : ℕ) : ℝ)) : ℝ) : ℂ) ∧
      2 * ((j : ℕ) : ℝ) ∈ E := fun j =>
    ⟨by push_cast; rfl, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hfix : ∀ x : (standardSphere n).points,
      χ (x : (standardSphere n).surface.carrier) = x := fun x => by
    obtain ⟨j, rfl⟩ := (Fin.revPerm.trans (standardNumbering n)).surjective x
    show χ (standardPoint n j.rev) = standardPoint n j.rev
    rw [← hpt, hχq, (hE j).1, (hΘE _ (hE j).2).1]
  let G : (standardSphere n).points → ℂ → (standardSphere n).surface.carrier := fun x => χ ∘ F x
  have hG : ∀ x, IsMarkedDisc (standardSphere n) x (G x) := fun x => by
    obtain ⟨h0, hl, hinj, hpo, ⟨hne, hr⟩, hy⟩ := hF x
    refine ⟨(congrArg χ h0).trans (hfix x), fun z => (hl z).comp _ _ (χ.isLocalDiffeomorph _),
      χ.injective.comp hinj, (hχo _).comp hpo (χ.contMDiff.mdifferentiableAt (by simp))
        ((hl 0).mdifferentiableAt (by simp)), ?_, fun y hy' => ?_⟩
    · obtain ⟨j, rfl⟩ := (Fin.revPerm.trans (standardNumbering n)).surjective x
      obtain ⟨d, hd, hd'⟩ := (hΘE _ (hE j).2).2.1 1
      set T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q (2 * (j : ℕ) : ℂ)
      have hqd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) q z := fun z =>
        (hloc z).mdifferentiableAt (by simp)
      have hFe : (F ((Fin.revPerm.trans (standardNumbering n)) j)) =ᶠ[𝓝 0]
          fun u => q (2 * (j : ℕ) + A u) := by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with u hu
        have e : Complex.I * (-Complex.I * u) = u := by linear_combination (-u) * Complex.I_sq
        have h := hdisc j (-Complex.I * u) (by simpa using hu)
        rw [e] at h
        refine h.trans (congrArg Φ (congrArg _ ?_))
        simp [A]; ring
      have hd1 : ∀ {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}, HasFDerivAt g L 0 → g 0 = (2 * (j : ℕ) : ℂ) →
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (q ∘ g) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = T (L 1) :=
        fun {g L} hg h0 => by
          refine (mfderiv_comp_apply_of_eq (0 : ℂ) (hqd _) hg.differentiableAt.mdifferentiableAt h0
            (1 : ℂ)).trans ?_
          rw [mfderiv_eq_fderiv, hg.fderiv]
          rfl
      have hin : HasFDerivAt (fun u => (2 * (j : ℕ) : ℂ) + A u) A 0 :=
        A.hasFDerivAt.const_add _
      have hout : HasFDerivAt (fun u => Θ 1 ((2 * (j : ℕ) : ℂ) + A u))
          ((fderiv ℝ (Θ 1) (2 * (j : ℕ) : ℂ)).comp A) 0 := by
        refine HasFDerivAt.comp 0 ?_ hin
        rw [map_zero, add_zero]
        exact ((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt
      have e0 := (DFunLike.congr_fun hFe.mfderiv_eq (1 : ℂ)).trans (hd1 hin (by simp))
      have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (G ((Fin.revPerm.trans (standardNumbering n)) j)) 0
          (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = d • T (A 1) := by
        have hev : G ((Fin.revPerm.trans (standardNumbering n)) j) =ᶠ[𝓝 0]
            q ∘ fun u => Θ 1 ((2 * (j : ℕ) : ℂ) + A u) :=
          hFe.mono fun u hu => (congrArg χ hu).trans (hχq _)
        refine (DFunLike.congr_fun hev.mfderiv_eq (1 : ℂ)).trans ((hd1 hout (by
          rw [map_zero, add_zero, (hE j).1, (hΘE _ (hE j).2).1])).trans ?_)
        rw [ContinuousLinearMap.comp_apply, show A 1 = (-(1 / 2) : ℝ) • Complex.I by
          simp [A]; ring, map_smul, (hE j).1, hd', map_smul, map_smul, map_smul, smul_comm]
      rw [← e0] at e1
      refine ⟨e1 ▸ smul_ne_zero hd.ne' hne, Eq.trans ?_ hr⟩
      exact (ray_eq_iff _ _).2 (e1 ▸ SameRay.sameRay_pos_smul_left _ hd)
    · obtain ⟨z, hz⟩ := hy'
      exact hy y ⟨z, χ.injective (hz.trans (hfix y).symm)⟩
  have hGd : Pairwise fun x y => Disjoint (range (G x)) (range (G y)) := fun x y hxy => by
    show Disjoint (range (χ ∘ F x)) (range (χ ∘ F y))
    rw [range_comp, range_comp]
    exact (hdisj hxy).image χ.injective.injOn (subset_univ _) (subset_univ _)
  let D : DiscFamily (standardSphere n) :=
    ⟨G, hG, fun x y h => (hGd h).mono (image_subset_range _ _) (image_subset_range _ _)⟩
  let Q : StandardSphere D.parametrized n :=
    { order := Fin.revPerm.trans (standardNumbering n)
      model := Φ.trans χ.toHomeomorph
      preserves := fun z => (ho z).comp_homeomorph (h := χ.toHomeomorph)
        (Φ.continuous.comp OnePoint.continuous_coe).continuousAt
        ((preserves_iff_homeomorphPreserves χ).1 hχo)
      disc_eq := fun j w hw => congrArg χ (hdisc j w hw) }
  obtain ⟨hlow, hupp⟩ := lower_upper_eq_of_sign Q (fun z => by
      show SignType.sign ((χ (q z)).1 0) = _
      rw [hχq]
      refine (hs _).trans ?_
      rw [Left.sign_neg, Left.sign_neg, hΘs]) (by
      show (χ (Φ OnePoint.infty)).1 0 = 0
      rw [hχi, hi])
  refine ⟨D, Q, fun j => rfl, hlow, hupp, hGd, fun x u => ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hFs x u
    show SignType.sign ((χ (F x u)).1 0) = _
    rw [show F x u = q z from hz, hχq, ← hz']
    refine (hs _).trans ?_
    rw [Left.sign_neg, Left.sign_neg, hΘs]
  -- the germ at the point
  have hg1 : ∀ᶠ u in 𝓝 (0 : ℂ), Θ 1 ((2 * (k : ℕ) : ℂ) + A u) = 2 * (k : ℕ) + A (ψ u) := by
    have h := (hΘE _ (hE k).2).2.2
    simp only [germ, if_pos rfl, φ] at h
    have ht : Tendsto (fun u : ℂ => (2 * (k : ℕ) : ℂ) + A u) (𝓝 0)
        (𝓝 ((2 * ((k : ℕ) : ℝ) : ℝ) : ℂ)) :=
      (continuous_const.add A.continuous).tendsto' 0 _ (by simp)
    filter_upwards [ht.eventually h] with u hu
    rw [hu, (hE k).1, add_sub_cancel_left]
    have hAA : A' (A u) = u := by
      simp [A, A']
      linear_combination (-u) * Complex.I_sq
    rw [hAA]
  filter_upwards [hF₀, hg1, hrange, (hψl.contMDiffAt.continuousAt.tendsto).eventually
    (hψ0.symm ▸ hF₀)] with u h1 h2 h3 h4
  show χ (F x₀ u) = P u
  rw [h1, hχq, h2, ← h4, h3]

end FarTopology.ConformalBlocks.Skein

end
