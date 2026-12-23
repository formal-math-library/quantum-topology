import Canon.Lemmas.Manifold.Sum
import Canon.Sutured.Models.BallCornerBand
import Canon.Sutured.Models.BallMeridian
import Canon.Sutured.Models.BallTwoSutures

/-!
# Horizontal discs with boundary in `R₋`

In the ball whose annulus lies above the equator the rim of the equatorial disc lies in `R₋`,
which is a disc.  In the ball with two parallel sutures the rims of the discs at the parameters
`± 1/4` lie in the annulus `R₋` between them.  The discs are thickened by narrow slices, so that
the two neighbourhoods are disjoint.

## Main definitions

* `Sutured.Test.highBall`: the ball with the high annulus.
* `Sutured.Test.narrowMap`, `Sutured.Test.levelsMap`: the neighbourhoods of one and of two discs.
* `Sutured.Test.levelCircle`: the parallel at a parameter.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The ball with the annulus between the parameters `1` and `2`. -/
def highBall : SuturedManifold (ClosedBall.orientation 3) := bandBall (one_lt_two : (1 : ℝ) < 2)

/-- A neighbourhood with a smooth left inverse has bijective differential. -/
theorem bijective_mfderiv_of_leftInverse {f : ClosedBall 2 × ℝ → ClosedBall 3}
    {g : ClosedBall 3 → EuclideanSpace ℝ (Fin 2) × ℝ} {p : ClosedBall 2 × ℝ}
    (hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p)
    (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) g (f p))
    (hgs : ∀ q, g (f q) = (q.1.val, q.2)) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p) := by
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1) (f p) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (f p) :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have hfst : (fun q => (g q).1) ∘ f = (ClosedBall.val : ClosedBall 2 → _) ∘ Prod.fst :=
    funext fun q => congrArg Prod.fst (hgs q)
  have hsnd : (fun q => (g q).2) ∘ f = Prod.snd := funext fun q => congrArg Prod.snd (hgs q)
  have e1 := mfderiv_comp p h1 hs
  have e2 := mfderiv_comp p h2 hs
  rw [hfst, mfderiv_comp p ((ClosedBall.contMDiff_val p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst, mfderiv_fst] at e1
  rw [hsnd, mfderiv_snd] at e2
  have hinj : Function.Injective L := by
    intro a a' h
    refine Prod.ext ((ClosedBall.bijective_mvfderiv_val p.1).1 ?_) ?_
    · exact (congrArg (fun T => T a) e1).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1) (f p)) h).trans
        (congrArg (fun T => T a') e1).symm)
    · exact (congrArg (fun T => T a) e2).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (f p)) h).trans
        (congrArg (fun T => T a') e2).symm)
  refine ⟨hinj, ?_⟩
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).1 hinj

/-- The slices at the parameters within a quarter of `c`, in the sense given by `σ`. -/
def narrowMap (σ : ℤˣ) (c : ℝ) (p : ClosedBall 2 × ℝ) : ClosedBall 3 :=
  slice (p.1, c + signVal σ * meridianWidth p.2)

theorem abs_meridianWidth_lt (s : ℝ) : |meridianWidth s| < 1 / 4 := by
  have h := abs_bandHeight_lt_one s
  rw [meridianWidth, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith

theorem contMDiff_narrowMap (σ : ℤˣ) (c : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (narrowMap σ c) :=
  contMDiff_slice.comp (contMDiff_fst.prodMk
    ((contDiff_const.add (contDiff_const.mul contDiff_meridianWidth)).comp_contMDiff contMDiff_snd))

theorem isOpenEmbedding_meridianWidth : Topology.IsOpenEmbedding meridianWidth := by
  have hmem : ∀ s, meridianWidth s ∈ {k : ℝ | k ^ 2 < 1 / 16} := sq_meridianWidth_lt
  let e : ℝ ≃ₜ {k : ℝ | k ^ 2 < 1 / 16} :=
    { toFun := fun s => ⟨meridianWidth s, hmem s⟩
      invFun := fun k => meridianTime k
      left_inv := meridianTime_meridianWidth
      right_inv := fun k => Subtype.ext (meridianWidth_meridianTime k.2)
      continuous_toFun := contDiff_meridianWidth.continuous.subtype_mk _
      continuous_invFun := continuous_iff_continuousAt.2 fun k =>
        (contDiffAt_meridianTime k.2).continuousAt.comp (f := fun k : {k : ℝ | k ^ 2 < 1 / 16} =>
          (k : ℝ)) continuous_subtype_val.continuousAt }
  exact (isOpen_lt (continuous_id.pow 2) continuous_const).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding

theorem isOpenEmbedding_narrowMap (σ : ℤˣ) (c : ℝ) :
    Topology.IsOpenEmbedding (narrowMap σ c) := by
  have hσ : signVal σ ≠ 0 := by rcases signVal_cases σ with h | h <;> rw [h] <;> norm_num
  exact isOpenEmbedding_slice.comp (Topology.IsOpenEmbedding.id.prodMap
    (((Homeomorph.mulLeft₀ (signVal σ) hσ).trans (Homeomorph.addLeft c)).isOpenEmbedding.comp
      isOpenEmbedding_meridianWidth))

theorem bijective_mfderiv_narrowMap (σ : ℤˣ) (c : ℝ) (p : ClosedBall 2 × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (narrowMap σ c) p) := by
  let A : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => (q.1, meridianTime (signVal σ * (q.2 - c)))
  have hs : ∀ q : ClosedBall 2 × ℝ,
      signVal σ * ((c + signVal σ * meridianWidth q.2) - c) = meridianWidth q.2 := fun q => by
    rw [add_sub_cancel_left, ← mul_assoc, signVal_mul_self, one_mul]
  have hA : ContDiffAt ℝ ∞ A (p.1.val, c + signVal σ * meridianWidth p.2) :=
    contDiffAt_fst.prodMk (ContDiffAt.comp (g := meridianTime)
      (f := fun q : EuclideanSpace ℝ (Fin 2) × ℝ => signVal σ * (q.2 - c)) _
      (contDiffAt_meridianTime (by
        show (signVal σ * ((c + signVal σ * meridianWidth p.2) - c)) ^ 2 < 1 / 16
        rw [hs p]; exact sq_meridianWidth_lt _))
      (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const)))
  have hbs : sliceBack (narrowMap σ c p).val = (p.1.val, c + signVal σ * meridianWidth p.2) :=
    sliceBack_slicePoint _
  refine bijective_mfderiv_of_leftInverse (g := fun q => A (sliceBack q.val))
    ((contMDiff_narrowMap σ c p).mdifferentiableAt (by simp)) ?_ fun q => ?_
  · exact (((show ContDiffAt ℝ ∞ (A ∘ sliceBack) (narrowMap σ c p).val from
      ContDiffAt.comp _ (hbs.symm ▸ hA) (contDiffAt_sliceBack (sq_slicePoint_two_lt _)))
        ).comp_contMDiffAt (ClosedBall.contMDiff_val (narrowMap σ c p))).mdifferentiableAt (by simp)
  · show A (sliceBack (narrowMap σ c q).val) = _
    rw [show sliceBack (narrowMap σ c q).val = (q.1.val, c + signVal σ * meridianWidth q.2) from
      sliceBack_slicePoint _]
    simp only [A, hs q, meridianTime_meridianWidth]

theorem narrowMap_mem_boundary_iff (σ : ℤˣ) (c : ℝ) (p : ClosedBall 2 × ℝ) :
    narrowMap σ c p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ p.1 ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [ClosedBall.boundary_eq, ClosedBall.boundary_eq]
  exact norm_slice_eq_one_iff _

theorem narrowMap_rimPoint (σ : ℤˣ) (c : ℝ) (w : Circle) (t : ℝ) :
    narrowMap σ c (rimPoint w, t) = band (w, c + signVal σ * meridianWidth t) := by
  rw [narrowMap, slice_rimPoint]

theorem meridianWidth_zero : meridianWidth 0 = 0 := by simp [meridianWidth, bandHeight]

theorem meridianWidth_pos {t : ℝ} (ht : 0 < t) : 0 < meridianWidth t :=
  div_pos (bandHeight_zero ▸ bandHeight_lt_iff.2 ht) four_pos

theorem meridianWidth_neg {t : ℝ} : meridianWidth (-t) = -meridianWidth t := by
  rw [meridianWidth, meridianWidth, bandHeight_neg, neg_div]

/-- The neighbourhoods of the discs at the parameters `1/4` and `-1/4`. -/
def levelsMap (σ σ' : ℤˣ) (p : (ClosedBall 2 ⊕ ClosedBall 2) × ℝ) : ClosedBall 3 :=
  Sum.elim (narrowMap σ (1 / 4)) (narrowMap σ' (-(1 / 4)))
    (Equiv.sumProdDistrib (ClosedBall 2) (ClosedBall 2) ℝ p)

theorem levelsMap_inl (σ σ' : ℤˣ) (x : ClosedBall 2) (t : ℝ) :
    levelsMap σ σ' (Sum.inl x, t) = narrowMap σ (1 / 4) (x, t) := rfl

theorem levelsMap_inr (σ σ' : ℤˣ) (x : ClosedBall 2) (t : ℝ) :
    levelsMap σ σ' (Sum.inr x, t) = narrowMap σ' (-(1 / 4)) (x, t) := rfl

theorem contMDiff_levelsMap (σ σ' : ℤˣ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (levelsMap σ σ') := by
  have h : levelsMap σ σ' = Sum.elim (narrowMap σ (1 / 4) ∘ Prod.swap)
      (narrowMap σ' (-(1 / 4)) ∘ Prod.swap) ∘
        Equiv.prodSumDistrib ℝ (ClosedBall 2) (ClosedBall 2) ∘ Prod.swap := by
    funext ⟨x, t⟩; rcases x with x | x <;> rfl
  rw [h]
  have hsw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.swap : ℝ × ClosedBall 2 → ClosedBall 2 × ℝ) := contMDiff_snd.prodMk contMDiff_fst
  exact (ContMDiff.sumElim ((contMDiff_narrowMap σ (1 / 4)).comp hsw)
    ((contMDiff_narrowMap σ' (-(1 / 4))).comp hsw)).comp
      ((Diffeomorph.contMDiff_prodSumDistrib (𝓡∂ 2) 𝓘(ℝ, ℝ) (ClosedBall 2) (ClosedBall 2) ℝ ∞).comp
        (contMDiff_snd.prodMk contMDiff_fst))

theorem isOpenEmbedding_levelsMap (σ σ' : ℤˣ) :
    Topology.IsOpenEmbedding (levelsMap σ σ') := by
  have h : Topology.IsOpenEmbedding
      (Sum.elim (narrowMap σ (1 / 4)) (narrowMap σ' (-(1 / 4)))) := by
    refine (isOpenEmbedding_narrowMap σ _).sumElim (isOpenEmbedding_narrowMap σ' _) ?_
    refine (isOpenEmbedding_narrowMap σ _).injective.sumElim
      (isOpenEmbedding_narrowMap σ' _).injective fun p q h => ?_
    have e := congrArg Prod.snd (isOpenEmbedding_slice.injective h)
    dsimp only at e
    have h1 := abs_lt.1 (abs_meridianWidth_lt p.2)
    have h2 := abs_lt.1 (abs_meridianWidth_lt q.2)
    rcases signVal_cases σ with h3 | h3 <;> rcases signVal_cases σ' with h4 | h4 <;>
      rw [h3, h4] at e <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact h.comp Homeomorph.sumProdDistrib.isOpenEmbedding

theorem bijective_mfderiv_levelsMap (σ σ' : ℤˣ) (p : (ClosedBall 2 ⊕ ClosedBall 2) × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (levelsMap σ σ') p) := by
  have key : ∀ (ι : ClosedBall 2 → ClosedBall 2 ⊕ ClosedBall 2) (σ₀ : ℤˣ) (c : ℝ),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι → (∀ q : ClosedBall 2 × ℝ,
        levelsMap σ σ' (ι q.1, q.2) = narrowMap σ₀ c q) → ∀ q : ClosedBall 2 × ℝ,
      Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (levelsMap σ σ') (ι q.1, q.2)) := by
    intro ι σ₀ c hι he q
    have hd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun x : ClosedBall 2 × ℝ => (ι x.1, x.2)) q :=
      (((hι.comp contMDiff_fst).prodMk contMDiff_snd) q).mdifferentiableAt (by simp)
    have e := mfderiv_comp q ((contMDiff_levelsMap σ σ' (ι q.1, q.2)).mdifferentiableAt (by simp))
      hd
    rw [show levelsMap σ σ' ∘ (fun x : ClosedBall 2 × ℝ => (ι x.1, x.2)) = narrowMap σ₀ c from
      funext he] at e
    have hsur : Function.Surjective
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (levelsMap σ σ') (ι q.1, q.2)) := fun w => by
      obtain ⟨a, ha⟩ := (bijective_mfderiv_narrowMap σ₀ c q).2 w
      exact ⟨_, (congrArg (fun L => L a) e).symm.trans ha⟩
    refine ⟨?_, hsur⟩
    let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (levelsMap σ σ') (ι q.1, q.2)).toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).2 hsur
  obtain ⟨x | x, t⟩ := p
  · exact key Sum.inl σ (1 / 4) ContMDiff.inl (fun _ => rfl) (x, t)
  · exact key Sum.inr σ' (-(1 / 4)) ContMDiff.inr (fun _ => rfl) (x, t)

theorem levelsMap_mem_boundary_iff (σ σ' : ℤˣ) (p : (ClosedBall 2 ⊕ ClosedBall 2) × ℝ) :
    levelsMap σ σ' p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔
      p.1 ∈ (𝓡∂ 2).boundary (ClosedBall 2 ⊕ ClosedBall 2) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  obtain ⟨x | x, t⟩ := p
  · rw [levelsMap_inl, narrowMap_mem_boundary_iff]; simp
  · rw [levelsMap_inr, narrowMap_mem_boundary_iff]; simp

/-- The parallel of the sphere at the parameter `s`. -/
def levelCircle (s : ℝ) : Set (ClosedBall 3) := band '' (univ ×ˢ {s})

theorem levelCircle_eq (s : ℝ) :
    levelCircle s = {q | ‖q.val‖ = 1 ∧ q.val 2 = bandHeight s} := by
  ext q
  constructor
  · rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = s)⟩, rfl⟩
    exact ⟨norm_bandPoint _, val_band_two _⟩
  · rintro ⟨hn, h⟩
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by
      have := abs_lt.1 (abs_bandHeight_lt_one s); rw [h]; nlinarith)
    rw [val_band_two] at h
    obtain rfl : t = s := strictMono_heightFun.injective h
    exact ⟨(z, t), ⟨trivial, rfl⟩, rfl⟩

theorem isPreconnected_levelCircle (s : ℝ) : IsPreconnected (levelCircle s) := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  exact (isPreconnected_univ.prod isPreconnected_singleton).image _
    band_isEmbedding.continuous.continuousOn

theorem nonempty_levelCircle_homeomorph (s : ℝ) : Nonempty (levelCircle s ≃ₜ Circle) := by
  rw [show levelCircle s = range fun z : Circle => band (z, s) by
    ext q; simp [levelCircle]]
  exact ⟨((band_isEmbedding.comp (isEmbedding_prodMkLeft s)).toHomeomorph).symm⟩

/-- The lower half of the sphere, without or with the equator, is connected. -/
theorem isPreconnected_lowerSphere :
    IsPreconnected {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 < 0} ∧
      IsPreconnected {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 ≤ 0} := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u => !₂[u 0, u 1, -Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2))]
  have hgc : Continuous g := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
      (continuous_pi fun i => ?_)
    have hc : ∀ i : Fin 2, Continuous fun u : EuclideanSpace ℝ (Fin 2) => u i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    fin_cases i
    exacts [hc 0, hc 1, (continuous_const.sub (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt.neg]
  have hsq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hball : ∀ (P : ℝ → Prop) (Z : ℝ → Prop), (∀ r, P r → r ≤ 1) →
      Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | P ‖u‖} →
      (∀ z, Z z → z ≤ 0) → (∀ r, 0 ≤ r → r ≤ 1 → (P r ↔ Z (-Real.sqrt (1 - r ^ 2)))) →
      IsPreconnected {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ Z (q.val 2)} := by
    intro P Z hP hconv hZ hPZ
    rw [← Topology.IsInducing.isPreconnected_image ClosedBall.isEmbedding_val.isInducing]
    rw [show ClosedBall.val '' {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ Z (q.val 2)} =
      g '' {u | P ‖u‖} from ?_]
    · exact hconv.isPreconnected.image _ hgc.continuousOn
    ext v
    constructor
    · rintro ⟨q, ⟨hn, hz⟩, rfl⟩
      have h1 := sum_sq_of_norm_eq_one hn
      have hr : ‖(!₂[q.val 0, q.val 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          q.val 0 ^ 2 + q.val 1 ^ 2 := (hsq _).trans (by simp)
      have hz' : -Real.sqrt (1 - (q.val 0 ^ 2 + q.val 1 ^ 2)) = q.val 2 := by
        rw [show 1 - (q.val 0 ^ 2 + q.val 1 ^ 2) = q.val 2 ^ 2 by linarith, Real.sqrt_sq_eq_abs,
          abs_of_nonpos (hZ _ hz), neg_neg]
      refine ⟨!₂[q.val 0, q.val 1], ?_, ?_⟩
      · refine (hPZ _ (norm_nonneg _) ?_).2 (by rw [hr, hz']; exact hz)
        exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by nlinarith)
      · ext i
        fin_cases i <;> simp [g, hz']
    · rintro ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hP _ hu)
      have hn : ‖g u‖ = 1 := norm_eq_one_of_sum_sq (by
        simp [g, Real.sq_sqrt (show 0 ≤ 1 - (u 0 ^ 2 + u 1 ^ 2) by rw [← hsq]; linarith)])
      refine ⟨ClosedBall.mk (g u) hn.le, ⟨hn, ?_⟩, rfl⟩
      have := (hPZ _ (norm_nonneg _) (hP _ hu)).1 hu
      rw [hsq] at this
      simpa [g] using this
  refine ⟨hball (· < 1) (· < 0) (fun r h => h.le) ?_ (fun z h => h.le) fun r h0 h1 => ?_,
    hball (· ≤ 1) (· ≤ 0) (fun r h => h) ?_ (fun z h => h) fun r h0 h1 => ?_⟩
  · rw [show {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ < 1} = Metric.ball 0 1 by
      ext u; simp]
    exact convex_ball _ _
  · rw [neg_lt_zero, Real.sqrt_pos, sub_pos, pow_lt_one_iff_of_nonneg h0 two_ne_zero]
  · rw [show {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ 1} = Metric.closedBall 0 1 by
      ext u; simp]
    exact convex_closedBall _ _
  · exact iff_of_true h1 (neg_nonpos.2 (Real.sqrt_nonneg _))

/-- The sphere is connected. -/
theorem isPreconnected_boundary_ball : IsPreconnected ((𝓡∂ 3).boundary (ClosedBall 3)) := by
  rw [ClosedBall.boundary_eq, show {p : ClosedBall 3 | ‖p.val‖ = 1} =
      ClosedBall.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 by ext; simp,
    ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
  · refine (isConnected_sphere ?_ (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  · intro v hv
    exact ⟨ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le, rfl⟩

theorem continuous_two : Continuous fun q : ClosedBall 3 => q.val 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
    ClosedBall.continuous_val

theorem rMinus_twoSutures_eq :
    twoSutures.rMinus = band '' ((univ : Set Circle) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  ext q
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by
      have := abs_lt.1 (abs_bandHeight_lt_one (1 / 2))
      nlinarith [abs_nonneg (q.val 2), sq_abs (q.val 2)])
    rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff] at h
    exact ⟨(z, t), ⟨trivial, h⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨norm_bandPoint _, ?_⟩
    rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff]
    exact ht

theorem mem_annuli_twoSutures (w : Circle) {σ : ℤˣ} :
    band (w, ((σ : ℤ) : ℝ) * (1 / 2)) ∈ twoSutures.annuli := by
  refine mem_iUnion.2 ⟨(if σ = 1 then 0 else 1 : Fin 2), (w ^ (σ : ℤ), -1), by simp, ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [twoSutures, sideCollar, sideOf, collarParam_neg_one]

/-- The component of `R` at a point of the middle annulus is the middle annulus. -/
theorem connectedComponentIn_middle {y : ClosedBall 3} (hy : y ∈ twoSutures.rMinus) :
    connectedComponentIn twoSutures.surfaceR y = twoSutures.rMinus := by
  refine subset_antisymm (fun q hq => ?_) ?_
  · rcases connectedComponentIn_subset _ _ hq with h | h
    · exfalso
      have hlt : bandHeight (1 / 2) < bandHeight 1 := bandHeight_lt_iff.2 (by norm_num)
      obtain ⟨r, hr, e⟩ := (isPreconnected_connectedComponentIn (F := twoSutures.surfaceR)
        (x := y)).intermediate_value (mem_connectedComponentIn (Or.inr hy)) hq
          continuous_abs_two.continuousOn (show bandHeight (3 / 4) ∈ Icc _ _ from
            ⟨hy.2.trans (bandHeight_le_iff.2 (by norm_num)),
              (bandHeight_le_iff.2 (by norm_num)).trans h.2⟩)
      rcases connectedComponentIn_subset _ _ hr with h' | h'
      · exact (bandHeight_lt_iff.2 (show (3 / 4 : ℝ) < 1 by norm_num)).not_ge (e ▸ h'.2)
      · exact (bandHeight_lt_iff.2 (show (1 / 2 : ℝ) < 3 / 4 by norm_num)).not_ge (e ▸ h'.2)
    · exact h
  · have : PreconnectedSpace Circle :=
      Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
    refine IsPreconnected.subset_connectedComponentIn ?_ hy (fun q hq => Or.inr hq)
    rw [rMinus_twoSutures_eq]
    exact (isPreconnected_univ.prod isPreconnected_Icc).image _
      band_isEmbedding.continuous.continuousOn

/-- The planes of the two discs meet `R` in the two parallels. -/
theorem levels_inter_surfaceR :
    {q : ClosedBall 3 | |q.val 2| = bandHeight (1 / 4)} ∩ twoSutures.surfaceR =
      levelCircle (1 / 4) ∪ levelCircle (-(1 / 4)) := by
  rw [levelCircle_eq, levelCircle_eq, bandHeight_neg]
  ext q
  have hpos := bandHeight_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  constructor
  · rintro ⟨h, hR⟩
    have hn : ‖q.val‖ = 1 := hR.elim And.left And.left
    rcases (abs_eq hpos).1 h with h | h
    exacts [Or.inl ⟨hn, h⟩, Or.inr ⟨hn, h⟩]
  · intro h
    have habs : |q.val 2| = bandHeight (1 / 4) := by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h, abs_of_nonneg hpos]
      · rw [h, abs_neg, abs_of_nonneg hpos]
    exact ⟨habs, Or.inr ⟨h.elim And.left And.left,
      habs.trans_le (bandHeight_le_iff.2 (by norm_num))⟩⟩

/-- Each of the two parallels is a component of their union. -/
theorem connectedComponentIn_levelCircle {s : ℝ} (hs : s = 1 / 4 ∨ s = -(1 / 4))
    {y : ClosedBall 3} (hy : y ∈ levelCircle s) :
    connectedComponentIn (levelCircle (1 / 4) ∪ levelCircle (-(1 / 4))) y = levelCircle s := by
  set Y := levelCircle (1 / 4) ∪ levelCircle (-(1 / 4))
  have hsub : levelCircle s ⊆ Y := by rcases hs with rfl | rfl <;> simp [Y]
  refine subset_antisymm (fun q hq => ?_)
    ((isPreconnected_levelCircle s).subset_connectedComponentIn hy hsub)
  by_contra hne
  have hpos : 0 < bandHeight (1 / 4) := bandHeight_zero ▸ bandHeight_lt_iff.2 (by norm_num)
  have hY := connectedComponentIn_subset _ _ hq
  rw [levelCircle_eq] at hy hne
  have hC := isPreconnected_connectedComponentIn (F := Y) (x := y)
  have hyY := mem_connectedComponentIn (F := Y) (hsub (levelCircle_eq s ▸ hy))
  obtain ⟨r, hr, e⟩ : ∃ r ∈ connectedComponentIn Y y, r.val 2 = 0 := by
    simp only [Y, levelCircle_eq, bandHeight_neg, mem_union, mem_ofPred_eq] at hY
    rcases hs with rfl | rfl
    · obtain ⟨hn, h⟩ := hY.resolve_left hne
      exact hC.intermediate_value hq hyY continuous_two.continuousOn
        ⟨by rw [h]; linarith, by rw [hy.2]; linarith⟩
    · have hy2 := hy.2
      rw [bandHeight_neg] at hy2
      simp only [mem_ofPred_eq, bandHeight_neg] at hne
      obtain ⟨hn, h⟩ := hY.resolve_right hne
      exact hC.intermediate_value hyY hq continuous_two.continuousOn
        ⟨by rw [hy2]; linarith, by rw [h]; linarith⟩
  have h := connectedComponentIn_subset _ _ hr
  simp only [Y, levelCircle_eq, bandHeight_neg, mem_union, mem_ofPred_eq, e] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

/-- Off one parallel of the middle annulus every piece reaches an edge. -/
theorem not_disjoint_middle_sdiff {s : ℝ} (hs : s = 1 / 4 ∨ s = -(1 / 4))
    {y : ClosedBall 3} (hy : y ∈ twoSutures.rMinus \ levelCircle s) :
    ¬ Disjoint (connectedComponentIn (twoSutures.rMinus \ levelCircle s) y) twoSutures.annuli := by
  rw [rMinus_twoSutures_eq] at hy ⊢
  obtain ⟨⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩, hne⟩ := hy
  have hts : t ≠ s := fun e => hne ⟨(w, t), ⟨trivial, e⟩, rfl⟩
  obtain ⟨σ, I, hI, ha, hb, hIs⟩ : ∃ (σ : ℤˣ) (I : Set ℝ), IsPreconnected I ∧ t ∈ I ∧
      ((σ : ℤ) : ℝ) * (1 / 2) ∈ I ∧ I ⊆ Icc (-(1 / 2)) (1 / 2) \ {s} := by
    rcases hts.lt_or_gt with h | h
    · refine ⟨-1, Icc (-(1 / 2)) t, isPreconnected_Icc, ⟨ht.1, le_rfl⟩, by
        norm_num; linarith [ht.1], fun u hu => ⟨⟨hu.1, hu.2.trans ht.2⟩, ?_⟩⟩
      exact (hu.2.trans_lt h).ne
    · refine ⟨1, Icc t (1 / 2), isPreconnected_Icc, ⟨le_rfl, ht.2⟩, by
        norm_num; linarith [ht.2], fun u hu => ⟨⟨ht.1.trans hu.1, hu.2⟩, ?_⟩⟩
      exact (h.trans_le hu.1).ne'
  refine not_disjoint_iff.2 ⟨band (w, ((σ : ℤ) : ℝ) * (1 / 2)), ?_, mem_annuli_twoSutures w⟩
  refine (hI.image (fun u : ℝ => band (w, u)) (band_isEmbedding.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
      ⟨t, ha, rfl⟩ ?_ ⟨_, hb, rfl⟩
  rintro - ⟨u, hu, rfl⟩
  refine ⟨⟨(w, u), ⟨trivial, (hIs hu).1⟩, rfl⟩, ?_⟩
  rintro ⟨⟨w', u'⟩, ⟨-, (rfl : u' = s)⟩, he⟩
  exact (hIs hu).2 (congrArg Prod.snd (band_injective he)).symm

/-- The annulus of the sphere between two parameters. -/
def levelAnnulus (s s' : ℝ) : C(Circle × unitInterval, ClosedBall 3) :=
  ⟨fun p => band (p.1, s + (s' - s) * (p.2 : ℝ)), band_isEmbedding.continuous.comp
    (continuous_fst.prodMk (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd))))⟩

theorem isEmbedding_levelAnnulus {s s' : ℝ} (h : s ≠ s') :
    Topology.IsEmbedding (levelAnnulus s s') :=
  band_isEmbedding.comp (Topology.IsEmbedding.id.prodMap
    ((((Homeomorph.mulLeft₀ (s' - s) (sub_ne_zero.2 h.symm)).trans
      (Homeomorph.addLeft s)).isEmbedding).comp Topology.IsEmbedding.subtypeVal))

theorem levelAnnulus_image_end (s s' : ℝ) (u : unitInterval) :
    levelAnnulus s s' '' {p | p.2 = u} = levelCircle (s + (s' - s) * (u : ℝ)) := by
  ext q
  constructor
  · rintro ⟨⟨z, v⟩, (rfl : v = u), rfl⟩
    exact ⟨(z, _), ⟨trivial, rfl⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = _)⟩, rfl⟩
    exact ⟨(z, u), rfl, rfl⟩

/-- An annulus of the sphere bounded by the two parallels lies between them. -/
theorem range_subset_between {e : C(Circle × unitInterval, ClosedBall 3)}
    (he : Topology.IsEmbedding e) (hR : range e ⊆ twoSutures.rMinus) {s s' : ℝ}
    (hss : (s = 1 / 4 ∧ s' = -(1 / 4)) ∨ (s = -(1 / 4) ∧ s' = 1 / 4))
    (h0 : e '' {p | p.2 = 0} = levelCircle s) (h1 : e '' {p | p.2 = 1} = levelCircle s') :
    ∀ q ∈ range e, |q.val 2| ≤ bandHeight (1 / 4) := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  have hh : 0 < bandHeight (1 / 4) := bandHeight_zero ▸ bandHeight_lt_iff.2 (by norm_num)
  set J := {p : Circle × unitInterval | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hJ : IsPreconnected J := by
    have : IsPreconnected {u : unitInterval | (u : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      rw [← Topology.IsInducing.isPreconnected_image Topology.IsEmbedding.subtypeVal.isInducing]
      convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
      ext u
      exact ⟨fun ⟨v, hv, hvu⟩ => hvu ▸ hv, fun h => ⟨⟨u, h.1.le, h.2.le⟩, h, rfl⟩⟩
    have hI := isPreconnected_univ (α := Circle).prod this
    convert hI using 1
    ext; simp [J]
  -- inside, the height is never that of a parallel
  have havoid : ∀ p ∈ J, |(e p).val 2| ≠ bandHeight (1 / 4) := by
    intro p hp he'
    have hmem : e p ∈ levelCircle s ∨ e p ∈ levelCircle s' := by
      have := levels_inter_surfaceR.subset ⟨he', Or.inr (hR (mem_range_self p))⟩
      rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
    rcases hmem with h | h
    · rw [← h0] at h
      obtain ⟨p', hp', e'⟩ := h
      rw [he.injective e'] at hp'
      simp [J, show p.2 = 0 from hp'] at hp
    · rw [← h1] at h
      obtain ⟨p', hp', e'⟩ := h
      rw [he.injective e'] at hp'
      simp [J, show p.2 = 1 from hp'] at hp
  have hce : Continuous fun p => (e p).val 2 := continuous_two.comp e.continuous
  have hcl : closure J = univ := by
    have : closure {u : unitInterval | (u : ℝ) ∈ Ioo (0 : ℝ) 1} = univ := by
      refine eq_univ_of_forall fun u => ?_
      rw [Topology.IsInducing.closure_eq_preimage_closure_image
        Topology.IsEmbedding.subtypeVal.isInducing]
      have : Subtype.val '' {u : unitInterval | (u : ℝ) ∈ Ioo (0 : ℝ) 1} = Ioo (0 : ℝ) 1 := by
        ext v
        exact ⟨fun ⟨w, hw, hwv⟩ => hwv ▸ hw, fun h => ⟨⟨v, h.1.le, h.2.le⟩, h, rfl⟩⟩
      rw [this, closure_Ioo zero_ne_one]
      exact u.2
    rw [show J = (univ : Set Circle) ×ˢ {u : unitInterval | (u : ℝ) ∈ Ioo (0 : ℝ) 1} by
      ext; simp [J], closure_prod_eq, this, closure_univ, univ_prod_univ]
  have hext : ∀ P : Set ℝ, IsClosed P → (∀ p ∈ J, (e p).val 2 ∈ P) → ∀ p, (e p).val 2 ∈ P :=
    fun P hP h p => closure_minimal h (hP.preimage hce) (hcl ▸ mem_univ p)
  -- hence it stays below it
  have hbelow : ∀ p ∈ J, |(e p).val 2| < bandHeight (1 / 4) := by
    intro p hp
    by_contra hge
    have hgt : bandHeight (1 / 4) < |(e p).val 2| :=
      lt_of_le_of_ne (not_lt.1 hge) (Ne.symm (havoid p hp))
    have hall : ∀ p' ∈ J, bandHeight (1 / 4) < |(e p').val 2| := by
      intro p' hp'
      by_contra h'
      obtain ⟨r, hr, e'⟩ := hJ.intermediate_value hp' hp hce.abs.continuousOn
        ⟨not_lt.1 h', hgt.le⟩
      exact havoid r hr e'
    have hsign : (∀ p' ∈ J, bandHeight (1 / 4) ≤ (e p').val 2) ∨
        (∀ p' ∈ J, (e p').val 2 ≤ -bandHeight (1 / 4)) := by
      rcases le_or_gt 0 ((e p).val 2) with hp0 | hp0
      · refine Or.inl fun p' hp' => ?_
        rcases le_abs'.1 (hall p' hp').le with h | h
        · exfalso
          obtain ⟨r, hr, e'⟩ := hJ.intermediate_value hp' hp hce.continuousOn
            (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, hp0⟩)
          have := hall r hr
          rw [show (e r).val 2 = 0 from e', abs_zero] at this; linarith
        · exact h
      · refine Or.inr fun p' hp' => ?_
        rcases le_abs'.1 (hall p' hp').le with h | h
        · exact h
        · exfalso
          obtain ⟨r, hr, e'⟩ := hJ.intermediate_value hp hp' hce.continuousOn
            (show (0 : ℝ) ∈ Icc _ _ from ⟨hp0.le, by linarith⟩)
          have := hall r hr
          rw [show (e r).val 2 = 0 from e', abs_zero] at this; linarith
    obtain ⟨⟨p₁, -, hp₁⟩, ⟨p₂, -, hp₂⟩⟩ :
        band ((1 : Circle), s) ∈ e '' {p | p.2 = 0} ∧ band ((1 : Circle), s') ∈ e '' {p | p.2 = 1} := by
      rw [h0, h1]; exact ⟨⟨(1, s), ⟨trivial, rfl⟩, rfl⟩, ⟨(1, s'), ⟨trivial, rfl⟩, rfl⟩⟩
    rcases hsign with h | h
    · have a := hext _ isClosed_Ici h p₁
      have b := hext _ isClosed_Ici h p₂
      rw [mem_Ici, hp₁, val_band_two, bandHeight_le_iff] at a
      rw [mem_Ici, hp₂, val_band_two, bandHeight_le_iff] at b
      rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · have a := hext _ isClosed_Iic h p₁
      have b := hext _ isClosed_Iic h p₂
      rw [mem_Iic, hp₁, val_band_two, ← bandHeight_neg, bandHeight_le_iff] at a
      rw [mem_Iic, hp₂, val_band_two, ← bandHeight_neg, bandHeight_le_iff] at b
      rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  rintro q ⟨p, rfl⟩
  exact hext {z | |z| ≤ bandHeight (1 / 4)} (isClosed_le continuous_abs continuous_const)
    (fun p hp => (hbelow p hp).le) p

theorem val_slice_height (x : ClosedBall 2) (c : ℝ) : (slice (x, c)).val 2 = bandHeight c := by
  rw [val_slice, slicePoint_apply_two, bandHeight]

theorem eq_rimPoint_of_slice_eq_band {x : ClosedBall 2} {c t : ℝ} {z : Circle}
    (h : slice (x, c) = band (z, t)) : x = rimPoint z :=
  congrArg Prod.fst (isOpenEmbedding_slice.injective (h.trans (slice_rimPoint z t).symm))

theorem narrowMap_zero (σ : ℤˣ) (c : ℝ) (x : ClosedBall 2) :
    narrowMap σ c (x, 0) = slice (x, c) := by
  simp [narrowMap, meridianWidth_zero]

/-- A point at the height of the parameter `c` is a point of the slice there. -/
theorem exists_slice_eq_of_height {q : ClosedBall 3} {c : ℝ} (h : q.val 2 = bandHeight c) :
    ∃ x : ClosedBall 2, slice (x, c) = q := by
  have hlt : q.val 2 ^ 2 < 1 := by
    have := abs_lt.1 (abs_bandHeight_lt_one c)
    rw [h]; nlinarith
  refine ⟨ClosedBall.mk (sliceBack q.val).1 (norm_sliceBack_le hlt q.norm_val_le),
    ClosedBall.ext ?_⟩
  have e : (sliceBack q.val).2 = c := by
    have h2 := slicePoint_apply_two (sliceBack q.val)
    rw [slicePoint_sliceBack hlt, h, bandHeight] at h2
    exact (strictMono_heightFun.injective h2).symm
  show slicePoint ((sliceBack q.val).1, c) = q.val
  rw [← e]
  exact slicePoint_sliceBack hlt

/-- The middle of the two neighbourhoods is where the height is that of the parameters `± 1/4`. -/
theorem levelsMap_image_zero (σ σ' : ℤˣ) :
    levelsMap σ σ' '' {p | p.2 = 0} = {q | |q.val 2| = bandHeight (1 / 4)} := by
  have hpos := bandHeight_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  ext q
  constructor
  · rintro ⟨⟨x | x, t⟩, (rfl : t = 0), rfl⟩
    · rw [levelsMap_inl, narrowMap_zero, mem_ofPred_eq, val_slice_height, abs_of_nonneg hpos]
    · rw [levelsMap_inr, narrowMap_zero, mem_ofPred_eq, val_slice_height, bandHeight_neg, abs_neg,
        abs_of_nonneg hpos]
  · intro h
    rcases (abs_eq hpos).1 h with h | h
    · obtain ⟨x, rfl⟩ := exists_slice_eq_of_height h
      exact ⟨(Sum.inl x, 0), rfl, by rw [levelsMap_inl, narrowMap_zero]⟩
    · obtain ⟨x, rfl⟩ := exists_slice_eq_of_height (c := -(1 / 4)) (by rw [h, bandHeight_neg])
      exact ⟨(Sum.inr x, 0), rfl, by rw [levelsMap_inr, narrowMap_zero]⟩

theorem eq_inl_of_mem_levelCircle {σ σ' : ℤˣ} {x : ClosedBall 2 ⊕ ClosedBall 2}
    (h : levelsMap σ σ' (x, 0) ∈ levelCircle (1 / 4)) : ∃ z, x = Sum.inl (rimPoint z) := by
  obtain ⟨⟨z, t⟩, ⟨-, (rfl : t = 1 / 4)⟩, e⟩ := h
  refine ⟨z, congrArg Prod.fst ((isOpenEmbedding_levelsMap σ σ').injective (a₁ := (x, 0))
    (a₂ := (Sum.inl (rimPoint z), 0)) ?_)⟩
  rw [← e, levelsMap_inl, narrowMap_zero, slice_rimPoint]

theorem eq_inr_of_mem_levelCircle {σ σ' : ℤˣ} {x : ClosedBall 2 ⊕ ClosedBall 2}
    (h : levelsMap σ σ' (x, 0) ∈ levelCircle (-(1 / 4))) :
    ∃ z, x = Sum.inr (rimPoint z) := by
  obtain ⟨⟨z, t⟩, ⟨-, (rfl : t = -(1 / 4))⟩, e⟩ := h
  refine ⟨z, congrArg Prod.fst ((isOpenEmbedding_levelsMap σ σ').injective (a₁ := (x, 0))
    (a₂ := (Sum.inr (rimPoint z), 0)) ?_)⟩
  rw [← e, levelsMap_inr, narrowMap_zero, slice_rimPoint]

/-! ### The disc `R₋` of the high ball -/

theorem band_mem_rMinus_high_iff (z : Circle) (s : ℝ) :
    band (z, s) ∈ highBall.rMinus ↔ s ≤ 1 := by
  show ‖(band (z, s)).val‖ = 1 ∧ (band (z, s)).val 2 ≤ bandHeight 1 ↔ _
  rw [and_iff_right (show ‖(band (z, s)).val‖ = 1 from norm_bandPoint _), val_band_two,
    bandHeight_le_iff]

theorem lowerSphere_subset_high :
    {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 ≤ 0} ⊆ highBall.surfaceR :=
  fun _ h => Or.inr ⟨h.1, h.2.trans (bandHeight_nonneg zero_le_one)⟩

/-- The component of `R` at the equator stays in `R₋`. -/
theorem connectedComponentIn_high_subset :
    connectedComponentIn highBall.surfaceR (band (1, 0)) ⊆ highBall.rMinus := by
  intro q hq
  rcases connectedComponentIn_subset _ _ hq with h | h
  · exfalso
    have hlt : bandHeight 1 < bandHeight (3 / 2) := bandHeight_lt_iff.2 (by norm_num)
    obtain ⟨r, hr, e⟩ := (isPreconnected_connectedComponentIn (F := highBall.surfaceR)
      (x := band (1, 0))).intermediate_value
        (mem_connectedComponentIn (lowerSphere_subset_high ⟨norm_bandPoint _, by
          rw [val_band_two, bandHeight_zero]⟩)) hq continuous_two.continuousOn
        (show bandHeight (3 / 2) ∈ Icc _ _ from
          ⟨by rw [val_band_two, bandHeight_le_iff]; norm_num,
            (bandHeight_le_iff.2 (by norm_num)).trans h.2⟩)
    rcases connectedComponentIn_subset _ _ hr with h' | h'
    · exact (bandHeight_lt_iff.2 (show (3 / 2 : ℝ) < 2 by norm_num)).not_ge (e ▸ h'.2)
    · exact hlt.not_ge (e ▸ h'.2)
  · exact h

theorem lowerSphere_subset_component :
    {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 ≤ 0} ⊆
      connectedComponentIn highBall.surfaceR (band (1, 0)) :=
  isPreconnected_lowerSphere.2.subset_connectedComponentIn
    ⟨norm_bandPoint _, by rw [val_band_two, bandHeight_zero]⟩ lowerSphere_subset_high

/-- The equatorial disc meets that component in the equator. -/
theorem high_trace :
    {q : ClosedBall 3 | q.val 2 = 0} ∩ connectedComponentIn highBall.surfaceR (band (1, 0)) =
      levelCircle 0 := by
  rw [levelCircle_eq, bandHeight_zero]
  ext q
  exact ⟨fun ⟨h, hV⟩ => ⟨(connectedComponentIn_high_subset hV).1, h⟩,
    fun ⟨hn, h⟩ => ⟨h, lowerSphere_subset_component ⟨hn, h.le⟩⟩⟩

/-- Off the equator a piece of that component reaches the annulus unless it lies below. -/
theorem neg_of_disjoint_annuli {q : ClosedBall 3}
    (hq : q ∈ connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0)
    (hd : Disjoint (connectedComponentIn
      (connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0) q) highBall.annuli) :
    q.val 2 < 0 := by
  obtain ⟨hn, h1⟩ := connectedComponentIn_high_subset hq.1
  by_contra hneg
  have hlt : q.val 2 ^ 2 < 1 := by
    have := abs_lt.1 (abs_bandHeight_lt_one 1)
    nlinarith
  obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn hlt
  rw [val_band_two, ← bandHeight_zero, not_lt, bandHeight_le_iff] at hneg
  rw [val_band_two, bandHeight_le_iff] at h1
  have ht : 0 < t := lt_of_le_of_ne hneg fun e => hq.2 ⟨(z, t), ⟨trivial, e.symm⟩, rfl⟩
  have hI : IsPreconnected ((fun u : ℝ => band (z, u)) '' Icc t 1) :=
    isPreconnected_Icc.image _ (band_isEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hV : (fun u : ℝ => band (z, u)) '' Icc t 1 ⊆
      connectedComponentIn highBall.surfaceR (band (1, 0)) := by
    rw [connectedComponentIn_eq hq.1]
    refine hI.subset_connectedComponentIn ⟨t, ⟨le_rfl, h1⟩, rfl⟩ ?_
    rintro - ⟨u, hu, rfl⟩
    exact Or.inr ((band_mem_rMinus_high_iff z u).2 hu.2)
  have hsub : (fun u : ℝ => band (z, u)) '' Icc t 1 ⊆
      connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0 := by
    refine fun r hr => ⟨hV hr, ?_⟩
    obtain ⟨u, hu, rfl⟩ := hr
    rintro ⟨⟨w, v⟩, ⟨-, (rfl : v = 0)⟩, e⟩
    exact (ht.trans_le hu.1).ne (congrArg Prod.snd (band_injective e))
  refine disjoint_left.1 hd
    (hI.subset_connectedComponentIn ⟨t, ⟨le_rfl, h1⟩, rfl⟩ hsub ⟨1, ⟨h1, le_rfl⟩, rfl⟩) ?_
  · rw [highBall, annuli_bandBall, mem_ofPred_eq, val_band_two]
    exact ⟨norm_bandPoint _, le_rfl, bandHeight_le_iff.2 one_lt_two.le⟩

theorem high_component_inter_annuli :
    (connectedComponentIn highBall.surfaceR (band (1, 0)) ∩ highBall.annuli).Nonempty := by
  refine ⟨band (1, 1), ?_, ?_⟩
  · have hI : IsPreconnected ((fun u : ℝ => band ((1 : Circle), u)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (band_isEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    refine hI.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rintro - ⟨u, hu, rfl⟩
    exact Or.inr ((band_mem_rMinus_high_iff 1 u).2 hu.2)
  · rw [highBall, annuli_bandBall, mem_ofPred_eq, val_band_two]
    exact ⟨norm_bandPoint _, le_rfl, bandHeight_le_iff.2 one_lt_two.le⟩

theorem band_neg_one_mem :
    band (1, -1) ∈ connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0 := by
  have h : (band ((1 : Circle), -1)).val 2 < 0 := by
    rw [val_band_two, ← bandHeight_zero, bandHeight_lt_iff]; norm_num
  refine ⟨lowerSphere_subset_component ⟨norm_bandPoint _, h.le⟩, ?_⟩
  rw [levelCircle_eq, bandHeight_zero]
  exact fun h' => h.ne h'.2

/-- The piece below the equator. -/
theorem neg_of_mem_lower {q : ClosedBall 3} (hq : q ∈ connectedComponentIn
      (connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0) (band (1, -1))) :
    q.val 2 < 0 := by
  by_contra hneg
  obtain ⟨r, hr, e⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn band_neg_one_mem) hq continuous_two.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [val_band_two, ← bandHeight_zero, bandHeight_le_iff]; norm_num, not_lt.1 hneg⟩)
  obtain ⟨hrV, hr0⟩ := connectedComponentIn_subset _ _ hr
  rw [levelCircle_eq, bandHeight_zero] at hr0
  exact hr0 ⟨(connectedComponentIn_high_subset hrV).1, e⟩

theorem disjoint_lower_annuli : Disjoint (connectedComponentIn
      (connectedComponentIn highBall.surfaceR (band (1, 0)) \ levelCircle 0) (band (1, -1)))
    highBall.annuli := disjoint_left.2 fun q hq hA => by
  rw [highBall, annuli_bandBall] at hA
  linarith [hA.2.1, neg_of_mem_lower hq, bandHeight_nonneg zero_le_one]

end Sutured.Test
