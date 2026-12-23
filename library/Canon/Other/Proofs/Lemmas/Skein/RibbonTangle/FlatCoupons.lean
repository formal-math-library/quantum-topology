import Canon.Other.Proofs.Lemmas.Analysis.SegmentSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Ambient
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Tangles with flat coupons

Every coupon of a tangle in the cube has a neighbourhood of its own that is the image of space
under coordinates in which it is a square about the origin of the horizontal plane. In these
coordinates it is shrunk, and near the centre the coordinates are turned into the standard ones.
So every tangle is moved, relative to its free ends, to one with flat coupons.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

/-- A smooth increasing function with values near the unit interval that is the translation by
`1 / 2` on `[-1/2, 1/2]`. -/
lemma exists_unitInterval_chart {μ : ℝ} (hμ : 0 < μ) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ (∀ y, 0 < deriv t y) ∧
      (∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), t y = 1 / 2 + y) ∧ ∀ y, t y ∈ Ioo (-μ) (1 + μ) := by
  obtain ⟨h, hh, hh', hid, hbd⟩ := exists_segment_squeeze one_pos hμ
  have hi : ∀ y, HasDerivAt (fun y => 1 / 2 + 1 / 2 * Torus.squash (2 * y))
      (deriv Torus.squash (2 * y)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
    exact ((((Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp y h1).const_mul
      (1 / 2)).const_add (1 / 2)).congr_deriv (by ring)
  have hd : ∀ y, HasDerivAt (fun y => h (1 / 2 + 1 / 2 * Torus.squash (2 * y)))
      (deriv h (1 / 2 + 1 / 2 * Torus.squash (2 * y)) * deriv Torus.squash (2 * y)) y := fun y =>
    (hh.differentiable (by simp) _).hasDerivAt.comp y (hi y)
  refine ⟨fun y => h (1 / 2 + 1 / 2 * Torus.squash (2 * y)), hh.comp (contDiff_const.add
    (contDiff_const.mul (Torus.contDiff_squash.comp (contDiff_const.mul contDiff_id)))),
    fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · exact (hd y).deriv ▸ mul_pos (hh' _) (Torus.deriv_squash_pos _)
  · have hy' : |2 * y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    show h (1 / 2 + 1 / 2 * Torus.squash (2 * y)) = 1 / 2 + y
    rw [Torus.squash_eq_self hy', hid _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    ring
  · obtain ⟨h1, h2⟩ := abs_lt.1 (Torus.squash_abs_lt (2 * y))
    exact hbd _ ⟨by linarith, by linarith⟩

/-- The point of the horizontal plane of a point of the square, the centre at the origin. -/
def centred (p : ℝ × ℝ) : Space := !₂[p.1 - 1 / 2, p.2 - 1 / 2, 0]

variable {σ : ℝ × ℝ → Space} {W : Set Space}

/-- An embedded square in an open set is the centred square of coordinates of an open part of the
set on all of space, positively oriented at the centre. -/
theorem exists_square_chart (hσ : ContDiff ℝ ∞ σ) (hinj : InjOn σ (Icc (0 : ℝ × ℝ) 1))
    (himm : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ σ p)) (hW : IsOpen W)
    (hσW : MapsTo σ (Icc (0 : ℝ × ℝ) 1) W) :
    ∃ e : Space → Space, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧ range e ⊆ W ∧
      0 < LinearMap.det (fderiv ℝ e 0).toLinearMap ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, e (centred p) = σ p := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have hLi : Injective L := fun a b h => by
    ext i
    fin_cases i
    · simpa [L] using congrArg Prod.fst h
    · simpa [L] using congrArg Prod.snd h
  set f : EuclideanSpace ℝ (Fin 2) → Space := σ ∘ L
  have hf : ContDiff ℝ ∞ f := hσ.comp L.contDiff
  have hdf : ∀ w, fderiv ℝ f w = (fderiv ℝ σ (L w)).comp L := fun w => by
    rw [fderiv_comp w (hσ.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  set ι : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[p.1, p.2]
  have hι : Continuous ι := by fun_prop
  have hLι : ∀ p, L (ι p) = p := fun p => by simp [L, ι]
  set K := ι '' Icc (0 : ℝ × ℝ) 1
  have hLK : ∀ w ∈ K, L w ∈ Icc (0 : ℝ × ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hLι]
  obtain ⟨O, hO, hKO, hOinj, hObij, hOW⟩ := DiscThickening.exists_isOpen_injOn_thicken hf
    (isCompact_Icc.image hι) (fun a ha b hb h => hLi (hinj (hLK a ha) (hLK b hb) h))
    (fun w hw => by rw [hdf]; exact (himm _ (hLK w hw)).comp hLi) hW
    fun w hw => hσW (hLK w hw)
  -- a box about the square
  obtain ⟨δ, hδ, hδO⟩ := (IsCompact.prod isCompact_Icc isCompact_singleton :
    IsCompact (Icc (0 : ℝ × ℝ) 1 ×ˢ {(0 : ℝ)})).exists_thickening_subset_open
      (hO.preimage ((hι.comp continuous_fst).prodMk continuous_snd))
      fun q hq => hKO ⟨⟨q.1, hq.1, rfl⟩, hq.2⟩
  have hbox : ∀ a b z : ℝ, a ∈ Ioo (-(δ / 2)) (1 + δ / 2) → b ∈ Ioo (-(δ / 2)) (1 + δ / 2) →
      |z| < δ / 2 → ((ι (a, b), z) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ O := fun a b z ha hb hz => by
    have hclamp : ∀ y ∈ Ioo (-(δ / 2)) (1 + δ / 2), ∃ y' ∈ Icc (0 : ℝ) 1, |y - y'| < δ := by
      intro y hy
      refine ⟨max 0 (min 1 y), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
      rw [abs_lt]
      rcases le_total y 0 with h | h <;> rcases le_total 1 y with h' | h' <;>
        constructor <;> simp [h, h'] <;> linarith [hy.1, hy.2]
    obtain ⟨a', ha', haa⟩ := hclamp a ha
    obtain ⟨b', hb', hbb⟩ := hclamp b hb
    refine @hδO ((a, b), z) (Metric.mem_thickening_iff.2
      ⟨((a', b'), 0), ⟨⟨⟨ha'.1, hb'.1⟩, ⟨ha'.2, hb'.2⟩⟩, rfl⟩, ?_⟩)
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨haa, hbb⟩, by linarith⟩
  obtain ⟨t, ht, ht', htid, htrange⟩ := exists_unitInterval_chart (half_pos hδ)
  set c := δ / 6
  have hc : 0 < c := by positivity
  set S : Space → Space := fun x => !₂[t (x 0), t (x 1), c * Torus.squash (x 2)]
  set Q : Space → EuclideanSpace ℝ (Fin 2) × ℝ := fun x => DiscThickening.splitting (S x)
  have hQapp : ∀ x, Q x = (ι (t (x 0), t (x 1)), c * Torus.squash (x 2)) := fun x => by
    simp [Q, S, ι, DiscThickening.splitting]
  have hQO : ∀ x, Q x ∈ O := fun x => by
    rw [hQapp]
    refine hbox _ _ _ (htrange _) (htrange _) ?_
    rw [abs_mul, abs_of_pos hc]
    calc c * |Torus.squash (x 2)| < c * 3 := mul_lt_mul_of_pos_left (Torus.squash_abs_lt _) hc
      _ = δ / 2 := by ring
  have hSs : ContDiff ℝ ∞ S := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    · exact contDiff_const.mul
        (Torus.contDiff_squash.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  set rate : Space → Fin 3 → ℝ := fun x =>
    ![deriv t (x 0), deriv t (x 1), c * deriv Torus.squash (x 2)]
  have hSd : ∀ x v i, fderiv ℝ S x v i = rate x i * v i := fun x v i => by
    have hi : HasFDerivAt (fun y => S y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ S x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        ((hSs.differentiable (by simp) x).hasFDerivAt)
    have key : ∀ {φ : ℝ → ℝ} {d : ℝ} (j : Fin 3), HasDerivAt φ d (x j) →
        HasFDerivAt (fun y : Space => φ (y j)) (d • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      fun j h => h.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    fin_cases i
    · exact DFunLike.congr_fun (hi.unique (by
        simpa [S] using key 0 (ht.differentiable (by simp) _).hasDerivAt)) v
    · exact DFunLike.congr_fun (hi.unique (by
        simpa [S] using key 1 (ht.differentiable (by simp) _).hasDerivAt)) v
    · exact DFunLike.congr_fun (hi.unique (by
        simpa [S] using key 2
          ((Torus.contDiff_squash.differentiable (by simp) (x 2)).hasDerivAt.const_mul c))) v
  have hrate : ∀ x i, 0 < rate x i := fun x i => by
    fin_cases i
    exacts [ht' _, ht' _, mul_pos hc (Torus.deriv_squash_pos _)]
  set e : Space → Space := DiscThickening.thicken f ∘ Q
  have hQs : ContDiff ℝ ∞ Q := DiscThickening.splitting.contDiff.comp hSs
  have hes : ContDiff ℝ ∞ e := (DiscThickening.contDiff_thicken hf).comp hQs
  have hed : ∀ x v, fderiv ℝ e x v = fderiv ℝ (DiscThickening.thicken f) (Q x)
      (DiscThickening.splitting (fderiv ℝ S x v)) := fun x v => by
    rw [fderiv_comp x ((DiscThickening.contDiff_thicken hf).differentiable (by simp) _)
      (hQs.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      show fderiv ℝ Q x = _ from DiscThickening.splitting.comp_fderiv (f := S) (x := x)]
    rfl
  have hinje : ∀ x, Injective (fderiv ℝ e x) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hed] at hv
    have h0 := DiscThickening.splitting.injective
      (((hObij _ (hQO x)).1 (hv.trans (map_zero _).symm)).trans (map_zero _).symm)
    ext i
    have := hSd x v i
    rw [h0] at this
    simpa [(hrate x i).ne'] using this.symm
  have hebij : ∀ x, Bijective (fderiv ℝ e x) := fun x => ⟨hinje x,
    LinearMap.surjective_of_injective (f := (fderiv ℝ e x).toLinearMap) (hinje x)⟩
  have hQinj : Injective Q := fun a b h => by
    rw [hQapp, hQapp, Prod.ext_iff] at h
    have h' : (t (a 0), t (a 1)) = (t (b 0), t (b 1)) :=
      (hLι _).symm.trans ((congrArg L h.1).trans (hLι _))
    ext i
    fin_cases i
    · exact (strictMono_of_deriv_pos ht').injective (congrArg Prod.fst h')
    · exact (strictMono_of_deriv_pos ht').injective (congrArg Prod.snd h')
    · exact Torus.squash_injective (mul_left_cancel₀ hc.ne' h.2)
  refine ⟨e, fun x => isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      hes.contMDiff.contMDiffOn (mem_univ x) (by rw [mfderiv_eq_fderiv]; exact hebij x),
    fun a b h => hQinj (hOinj (hQO a) (hQO b) h), ?_, ?_, fun p hp => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hOW (hQO x)
  · -- at the centre the coordinate vectors go to the two partial derivatives and their normal
    set w₀ := ι (1 / 2, 1 / 2)
    have hnear : ∀ y : ℝ, y = 0 → t y = 1 / 2 ∧ deriv t y = 1 := by
      rintro _ rfl
      refine ⟨by simpa using htid 0 (by norm_num), ?_⟩
      have he : t =ᶠ[𝓝 0] fun y => 1 / 2 + y :=
        eventuallyEq_of_mem (Icc_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
          (by norm_num)) htid
      rw [he.deriv_eq]
      simp
    have hQ0 : Q 0 = (w₀, 0) := by
      rw [hQapp]
      simp [w₀, hnear, Torus.squash_eq_self]
    have hval : ∀ v, fderiv ℝ e 0 v = fderiv ℝ f w₀ !₂[v 0, v 1] +
        (c * v 2) • DiscThickening.normalField f w₀ := fun v => by
      rw [hed, hQ0, ← DiscThickening.fderiv_thicken hf]
      congr 1
      simp [DiscThickening.splitting, hSd, rate, hnear, Torus.deriv_squash_eq_one]
    set a := fderiv ℝ f w₀ (EuclideanSpace.single 0 1) with ha
    set b := fderiv ℝ f w₀ (EuclideanSpace.single 1 1) with hb
    have k0 : fderiv ℝ e 0 (EuclideanSpace.single 0 1) = a := by
      rw [hval, ha]
      simp
      congr 1
      ext i; fin_cases i <;> simp
    have k1 : fderiv ℝ e 0 (EuclideanSpace.single 1 1) = b := by
      rw [hval, hb]
      simp
      congr 1
      ext i; fin_cases i <;> simp
    have k2 : fderiv ℝ e 0 (EuclideanSpace.single 2 1) = c • normalVector a b := by
      rw [hval]
      simp [DiscThickening.normalField, ← ha, ← hb, show (!₂[(0 : ℝ), 0] :
        EuclideanSpace ℝ (Fin 2)) = 0 by ext i; fin_cases i <;> simp]
    set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet : LinearMap.det (fderiv ℝ e 0).toLinearMap =
        c * Matrix.det (Matrix.of fun i j => ![a, b, normalVector a b] j i) := by
      rw [← LinearMap.det_toMatrix B]
      simp only [Matrix.det_fin_three, LinearMap.toMatrix_apply, Matrix.of_apply, B,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
        k0, k1, k2]
      simp
      ring
    rw [hdet, DiscThickening.det_cross]
    refine mul_pos hc ((add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _)).lt_of_ne fun h => ?_)
    have hn : normalVector a b = 0 := by
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (normalVector a b 0),
        sq_nonneg (normalVector a b 1), sq_nonneg (normalVector a b 2)]
    have hw₀ : L w₀ ∈ Icc (0 : ℝ × ℝ) 1 := hLK _ ⟨_, ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    exact one_ne_zero (DiscThickening.frame_normalField (f := f) (w := w₀)
      (by rw [hdf]; exact (himm _ hw₀).comp hLi) (a := 0) (b := 0) (c := (1 : ℝ))
      (by simp [DiscThickening.normalField, ← ha, ← hb, hn])).2.2
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    have hmid : ∀ y, 0 ≤ y → y ≤ 1 → t (y - 1 / 2) = y := fun y h0 h1 => by
      rw [htid _ ⟨by linarith, by linarith⟩]
      ring
    have hQp : Q (centred p) = (ι p, 0) := by
      rw [hQapp, show centred p 0 = p.1 - 1 / 2 from rfl, show centred p 1 = p.2 - 1 / 2 from rfl,
        show centred p 2 = 0 from rfl, hmid _ h1 h3, hmid _ h2 h4,
        Torus.squash_eq_self (by simp), mul_zero]
    show DiscThickening.thicken f (Q (centred p)) = σ p
    rw [hQp]
    simp [DiscThickening.thicken, f, hLι]

/-- An embedded square in an open set is made flat by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_flat (hσ : ContDiff ℝ ∞ σ) (hinj : InjOn σ (Icc (0 : ℝ × ℝ) 1))
    (himm : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ σ p)) (hW : IsOpen W)
    (hσW : MapsTo σ (Icc (0 : ℝ × ℝ) 1) W) :
    ∃ (g : Space → Space) (q : Space) (r : ℝ), IsIsotopicToIdIn (𝓡 3) W g ∧ 0 < r ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, g (σ p) = flatCoupon q r r p := by
  obtain ⟨e, he, heinj, heW, hdet, heσ⟩ := exists_square_chart hσ hinj himm hW hσW
  set o := ManifoldOrientation.ofVectorSpace (euclideanOrientation 3)
  set j : Space → Space := fun v => e 0 + v
  have hjd : ∀ x, fderiv ℝ j x = ContinuousLinearMap.id ℝ Space := fun x =>
    ((hasFDerivAt_id x).const_add (e 0)).fderiv
  have hj : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j 0 :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (mem_univ 0)
      (by rw [mfderiv_eq_fderiv, hjd]; exact bijective_id)
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_germ (o := o) (p := euclideanOrientation 3)
    (j := e) (j' := j) (he 0) hj
    ((preservesOrientation_self_iff_det_pos _ _).2 (by
      rwa [differential, mfderiv_eq_fderiv]))
    ((preservesOrientation_self_iff_det_pos _ _).2 (by
      rw [differential, mfderiv_eq_fderiv, hjd]; simp))
    (by simp [j]) hW (heW ⟨0, rfl⟩)
  obtain ⟨ε, hε, hεj⟩ := Metric.eventually_nhds_iff.1 hge
  set r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨D, hD, hDe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := r • ContinuousLinearMap.id ℝ Space) (by
      rw [show (r • ContinuousLinearMap.id ℝ Space).toLinearMap = r • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hr _) 1
  refine ⟨g ∘ extendById e D, j (r • centred 0), r,
    hg.comp (isIsotopicToIdIn_extendById_of_supported he heinj heW hD), hr, fun p hp => ?_⟩
  have hn : ‖centred p‖ ≤ 1 := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    simp [centred]
    nlinarith
  show g (extendById e D (σ p)) = _
  rw [← heσ p hp, extendById_apply heinj, hDe _ (mem_closedBall_zero_iff.2 hn),
    smul_apply, ContinuousLinearMap.id_apply, show g (e (r • centred p)) =
      j (r • centred p) from hεj (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      calc r * ‖centred p‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hn hr.le
        _ < ε := by simp only [r]; linarith)]
  ext i
  fin_cases i <;> simp [j, centred, flatCoupon] <;> ring

/-- Finitely many pairwise disjoint compact sets in an open set have pairwise disjoint open
neighbourhoods in it. -/
lemma exists_disjoint_nhds {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ} {K : Fin n → Set X}
    (hK : ∀ c, IsCompact (K c)) (hd : Pairwise fun c c' => Disjoint (K c) (K c')) {V : Set X}
    (hV : IsOpen V) (hKV : ∀ c, K c ⊆ V) :
    ∃ W : Fin n → Set X, (∀ c, IsOpen (W c)) ∧ (∀ c, K c ⊆ W c) ∧ (∀ c, W c ⊆ V) ∧
      Pairwise fun c c' => Disjoint (W c) (W c') := by
  have h : ∀ a b, a ≠ b → SeparatedNhds (K a) (K b) := fun a b hab =>
    SeparatedNhds.of_isCompact_isCompact (hK a) (hK b) (hd hab)
  choose U U' hU hU' hKU hKU' hUU' using h
  refine ⟨fun c => V ∩ ⋂ (d) (hcd : c ≠ d), U c d hcd ∩ U' d c (Ne.symm hcd), fun c =>
    hV.inter (isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun hcd =>
      (hU c d hcd).inter (hU' d c _)), fun c => subset_inter (hKV c) (subset_iInter₂ fun d hcd =>
      subset_inter (hKU c d hcd) (hKU' d c _)), fun c => inter_subset_left, fun a b hab => ?_⟩
  refine (hUU' a b hab).mono (fun x hx => ?_) fun x hx => ?_
  · exact (mem_iInter₂.1 hx.2 b hab).1
  · exact (mem_iInter₂.1 hx.2 a (Ne.symm hab)).2

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Every tangle in the cube is moved, relative to its free ends, to one with flat coupons. -/
theorem exists_hasFlatCoupons {G : Tangle κ Coupon} {δ : ℝ} (hG : IsBoxed G δ) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ), RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' := by
  set S := Icc (0 : ℝ × ℝ) 1
  have hs : ∀ c, ContDiff ℝ ∞ (G.coupon c) := fun c => (G.smooth_coupon c).contDiff
  obtain ⟨W, hWo, hKW, hWV, hWd⟩ := exists_disjoint_nhds (K := fun c => G.coupon c '' S)
    (fun c => isCompact_Icc.image (hs c).continuous) (fun c c' hne => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      exact hne (congrArg Prod.fst (G.injOn_coupon (x₁ := (c', q)) hq (x₂ := (c, p)) hp h)).symm))
    (isOpen_betweenCollars δ) fun c => image_subset_iff.2 fun p hp => hG.coupon_mem c p hp
  have step : ∀ c, ∃ (g : Space → Space) (q : Space) (r : ℝ), IsIsotopicToIdIn (𝓡 3) (W c) g ∧
      0 < r ∧ ∀ p ∈ S, g (G.coupon c p) = flatCoupon q r r p := fun c =>
    exists_isIsotopicToIdIn_flat (hs c)
      (fun p hp q hq h => congrArg Prod.snd (G.injOn_coupon (x₁ := (c, p)) hp (x₂ := (c, q)) hq h))
      (fun p hp => by
        have := G.immersed_coupon c p hp
        rwa [differential, mfderiv_eq_fderiv] at this)
      (hWo c) fun p hp => hKW c ⟨p, hp, rfl⟩
  choose g q r hg hr hgf using step
  have hcomb : ∀ s : Finset (Fin G.numCoupons), ∃ h : Space → Space,
      IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) h ∧ ∀ c, ∀ p ∈ S, h (G.coupon c p) ∈ W c ∧
        h (G.coupon c p) = if c ∈ s then flatCoupon (q c) (r c) (r c) p else G.coupon c p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, .id, fun c p hp => ⟨hKW c ⟨p, hp, rfl⟩, by simp⟩⟩
    | @insert a s ha ih =>
      obtain ⟨h, hh, hhe⟩ := ih
      refine ⟨g a ∘ h, ((hg a).mono (hWV a)).comp hh, fun c p hp => ?_⟩
      obtain ⟨hm, he⟩ := hhe c p hp
      by_cases hca : c = a
      · subst hca
        rw [if_neg ha] at he
        rw [comp_apply, he, if_pos (Finset.mem_insert_self _ _), hgf c p hp]
        exact ⟨hgf c p hp ▸ (hg c).mapsTo (hKW c ⟨p, hp, rfl⟩), rfl⟩
      · rw [comp_apply, (hg a).apply_of_notMem (disjoint_left.1 (hWd hca) hm)]
        exact ⟨hm, he.trans (by simp [hca])⟩
  obtain ⟨h, hh, hhe⟩ := hcomb Finset.univ
  exact ⟨moved G hh, δ, hG.relIsotopic_moved hh, hG.moved hh, fun c =>
    ⟨q c, r c, r c, hr c, hr c, fun p hp => (hhe c p hp).2.trans (if_pos (Finset.mem_univ _))⟩⟩

end Canon.Skein.RibbonTangle
