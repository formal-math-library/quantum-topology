import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Family
import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Parallel copies of horizontal loops

The copies of a horizontal loop at nearby heights are its parallel copies, as the loop is framed
vertically. So the skein which threads two polynomials along two such loops, moved by immersions
of space into an open piece, is the combination of the stacks of copies.

## Main results

* `Canon.Skein.LoopShape.exists_threadEach_pair`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.LoopShape

open Closure

/-- The copies of a loop at all heights within `3δ` of its own. -/
def heights (S : LoopShape) (δ : ℝ) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
  pt (S.fst (cn p.1) - S.snd (sn p.1)) (S.fst (cn p.1) + S.snd (sn p.1))
    (S.height + δ * Torus.squash (p.2 / δ))

lemma heights_mem (S : LoopShape) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    ∃ h, |h - S.height| < 3 * δ ∧ S.heights δ p ∈ (S.atHeight h).curve := by
  refine ⟨S.height + δ * Torus.squash (p.2 / δ), ?_, cn p.1, sn p.1,
    by linarith [sn_sq_add_cn_sq p.1], by simp [heights, atHeight],
    by simp [heights, atHeight], by simp [heights, atHeight]⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ, mul_comm 3]
  exact mul_lt_mul_of_pos_left (Torus.squash_abs_lt _) hδ

lemma contDiff_heights (S : LoopShape) (δ : ℝ) : ContDiff ℝ ∞ (S.heights δ) := by
  have := S.contDiff_fst
  have := S.contDiff_snd
  have := contDiff_cn
  have := contDiff_sn
  have := Torus.contDiff_squash
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [heights] <;> fun_prop

lemma fderiv_heights (S : LoopShape) {δ : ℝ} (hδ : 0 < δ) (p v : ℝ × ℝ) :
    fderiv ℝ (S.heights δ) p v 0 =
        deriv S.fst (cn p.1) * (-(2 * Real.pi * sn p.1)) * v.1 ∧
      fderiv ℝ (S.heights δ) p v 1 = deriv S.snd (sn p.1) * (2 * Real.pi * cn p.1) * v.1 ∧
      fderiv ℝ (S.heights δ) p v 2 = deriv Torus.squash (p.2 / δ) * v.2 := by
  have hd := ((S.contDiff_heights δ).differentiable (by simp) p).hasFDerivAt
  have hj : ∀ (j : Fin 3) (T : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun q => S.heights δ q j) T p → fderiv ℝ (S.heights δ) p v j = T v := fun j T h =>
    congrArg (fun U : ℝ × ℝ →L[ℝ] ℝ => U v)
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp p hd).unique h)
  refine ⟨?_, ?_, ?_⟩
  · refine (hj 0 _ (((S.contDiff_fst.differentiable (by simp) (cn p.1)).hasDerivAt.comp p.1
      (hasDerivAt_cn p.1)).comp_hasFDerivAt p hasFDerivAt_fst |>.congr_of_eventuallyEq
      (.of_forall fun q => by simp [heights]))).trans ?_
    simp
  · refine (hj 1 _ (((S.contDiff_snd.differentiable (by simp) (sn p.1)).hasDerivAt.comp p.1
      (hasDerivAt_sn p.1)).comp_hasFDerivAt p hasFDerivAt_fst |>.congr_of_eventuallyEq
      (.of_forall fun q => by simp [heights]))).trans ?_
    simp
  · refine (hj 2 _ ((((Torus.contDiff_squash.differentiable (by simp) (p.2 / δ)).hasDerivAt.comp p.2
      ((hasDerivAt_id p.2).div_const δ)).const_mul δ |>.const_add S.height).comp_hasFDerivAt p
      hasFDerivAt_snd |>.congr_of_eventuallyEq (.of_forall fun q => by
        simp [heights]))).trans ?_
    simp
    field_simp
    simp

/-- The copies at nearby heights form an embedded band. -/
lemma isSmoothBand_heights (S : LoopShape) {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothBand (𝓡 3) (S.heights δ) δ := by
  refine ⟨hδ, (S.contDiff_heights δ).contMDiff,
    fun s t => by simp [heights, sn_add_one, cn_add_one],
    fun t t' s s' hs hs' h => ?_, fun t s hs => ?_⟩
  · obtain ⟨hu, hw, hz⟩ := pt_eq_iff.1 h
    refine ⟨?_, exists_eq_add_int (S.strictMono_snd.injective (by linarith))
      (S.strictMono_fst.injective (by linarith))⟩
    have := Torus.squash_injective (mul_left_cancel₀ hδ.ne' (add_left_cancel hz))
    field_simp at this
    exact this
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero _).2 fun (v : ℝ × ℝ) hv => ?_
    obtain ⟨h0, h1, h2⟩ := S.fderiv_heights hδ (t, s) v
    have hv' : fderiv ℝ (S.heights δ) (t, s) v = 0 := hv
    rw [hv'] at h0 h1 h2
    simp only [PiLp.zero_apply] at h0 h1 h2
    have e2 : v.2 = 0 := (mul_eq_zero.1 h2.symm).resolve_left (Torus.deriv_squash_pos _).ne'
    refine Prod.ext ?_ e2
    by_contra hne
    have a := (mul_eq_zero.1 h0.symm).resolve_right hne
    have b := (mul_eq_zero.1 h1.symm).resolve_right hne
    have := sn_sq_add_cn_sq t
    simp [(S.deriv_fst_pos _).ne', (S.deriv_snd_pos _).ne', Real.pi_ne_zero] at a b
    rw [a, b] at this
    norm_num at this

/-- The longitudes of the band of nearby copies are the copies, framed vertically. -/
lemma bandLongitude_heights (S : LoopShape) {δ s : ℝ} (hs : |s| < δ) (t : ℝ) :
    bandLongitude (𝓡 3) (S.heights δ) s t = (S.atHeight (S.height + s)).band t := by
  have hδ : 0 < δ := (abs_nonneg s).trans_lt hs
  have hsd : |s / δ| < 1 := by rw [abs_div, abs_of_pos hδ, div_lt_one hδ]; exact hs
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · simp only [bandLongitude, heights, band, vband, lift, atHeight]
    rw [Torus.squash_eq_self hsd.le, mul_div_cancel₀ _ hδ.ne']
  · show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (S.heights δ) (t, s) ((0, 1) : ℝ × ℝ) =
      EuclideanSpace.single 2 1
    rw [mfderiv_eq_fderiv]
    obtain ⟨h0, h1, h2⟩ := S.fderiv_heights hδ (t, s) (0, 1)
    refine PiLp.ext fun j => ?_
    fin_cases j
    · exact h0.trans (by simp)
    · exact h1.trans (by simp)
    · exact h2.trans (by simp [Torus.deriv_squash_eq_one hsd])

/-- The height offsets of the copies in a stack. -/
def offset (δ : ℝ) (i : ℕ) : ℝ := δ / 2 ^ (i + 1)

lemma offset_injective {δ : ℝ} (hδ : 0 < δ) : Injective (offset δ) :=
  StrictAnti.injective fun i i' h => div_lt_div_of_pos_left hδ (by positivity)
    (pow_lt_pow_right₀ one_lt_two (by omega))

lemma abs_offset_lt {δ : ℝ} (hδ : 0 < δ) (i : ℕ) : |offset δ i| < δ := by
  rw [offset, abs_of_pos (by positivity)]
  exact div_lt_self hδ (one_lt_pow₀ one_lt_two (by omega))

private lemma sigma_fin_ext {n : Fin 2 → ℕ} {a b : Σ c, Fin (n c)} (h : a.1 = b.1)
    (h' : (a.2 : ℕ) = b.2) : a = b := by
  obtain ⟨c, i⟩ := a
  obtain ⟨c', i'⟩ := b
  obtain rfl : c = c' := h
  cases Fin.ext h'
  rfl

/-- Threading two polynomials along two loops moved into an open piece gives the combination of
the stacks of their copies. -/
theorem exists_threadEach_pair {R : Type*} [CommRing R] {A : Rˣ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (S : Fin 2 → LoopShape)
    {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ c, ContMDiff (𝓡 3) (𝓡 3) ∞ (f c)) (hfi : ∀ c, Injective (f c))
    (hfd : ∀ c x, Injective (mfderiv (𝓡 3) (𝓡 3) (f c) x)) {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ c h, |h - (S c).height| < 3 * δ → f c '' ((S c).atHeight h).curve ⊆ W)
    (hsep : ∀ c c', c ≠ c' → ∀ h h', |h - (S c).height| < 3 * δ → |h' - (S c').height| < 3 * δ →
      Disjoint (f c '' ((S c).atHeight h).curve) (f c' '' ((S c').atHeight h').curve)) :
    ∃ (b : Fin 2 → ℝ → TangentBundle (𝓡 3) W) (hb : IsFramedLinkBand b),
      (∀ c t, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) (b c t) =
        tangentMap (𝓡 3) (𝓡 3) (f c) ((S c).band t)) ∧
      ∀ (P : Fin 2 → Polynomial R) (L : (Fin 2 → ℕ) → FramedLink (𝓡 3) W),
        (∀ m ∈ Fintype.piFinset fun c => (P c).support,
          tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' (L m).support =
            ⋃ (c : Fin 2) (i : Fin (m c)), tangentMap (𝓡 3) (𝓡 3) (f c) '' (Closure.lift ''
              ((S c).atHeight ((S c).height + offset δ i)).curve)) →
        SkeinModule.threadEach ((standardOrientation 3).restrict W) A
            (⟨2, b, hb⟩ : FramedLink (𝓡 3) W) P =
          ∑ m ∈ Fintype.piFinset fun c => (P c).support,
            (∏ c, (P c).coeff (m c)) • SkeinModule.mk _ R A (L m) := by
  have hne : Nonempty W := by
    obtain ⟨h, hh, hp⟩ := (S 0).heights_mem hδ (0, 0)
    exact ⟨⟨_, hW 0 h hh (mem_image_of_mem _ hp)⟩⟩
  have hbij := ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W
  have himm : ∀ x : W, Injective (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) x) := fun x => (hbij x).1
  let e₀ : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun c => f c ∘ (S c).heights δ
  have he₀ : ∀ c, IsSmoothBand (𝓡 3) (e₀ c) δ := fun c =>
    ((S c).isSmoothBand_heights hδ).map (hf c) (hfi c) (hfd c)
  have hr : ∀ c, range (e₀ c) ⊆ range (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) := fun c => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨h, hh, hp⟩ := (S c).heights_mem hδ p
    exact ⟨⟨_, hW c h hh (mem_image_of_mem _ hp)⟩, rfl⟩
  choose e hes hec using fun c =>
    exists_lift_map contMDiff_subtype_val Subtype.val_injective hbij (he₀ c).smooth (hr c)
  have he : ∀ c, IsSmoothBand (𝓡 3) (e c) δ := fun c => by
    refine ⟨hδ, hes c, fun s t => Subtype.val_injective ?_, fun t t' s s' hs hs' h => ?_,
      fun t s hs => ?_⟩
    · have := (he₀ c).periodic s t
      rwa [← hec c] at this
    · exact (he₀ c).injective t t' s s' hs hs' (by rw [← hec c]; exact congrArg Subtype.val h)
    · have := (he₀ c).immersion t s hs
      rw [← hec c, mfderiv_comp (t, s) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hes c).mdifferentiableAt (by simp))] at this
      exact Injective.of_comp this
  have hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c' := by
    intro c c' t t' s s' _ _ heq
    by_contra hcc
    have h' : e₀ c (t, s) = e₀ c' (t', s') := by
      rw [← hec c, ← hec c']; exact congrArg Subtype.val heq
    obtain ⟨h, hh, hp⟩ := (S c).heights_mem hδ (t, s)
    obtain ⟨h₁, hh₁, hp₁⟩ := (S c').heights_mem hδ (t', s')
    exact disjoint_left.1 (hsep c c' hcc h h₁ hh hh₁) (mem_image_of_mem _ hp)
      ⟨_, hp₁, h'.symm⟩
  have hband : ∀ c s, |s| < δ → ∀ t,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3))
        (bandLongitude (𝓡 3) (e c) s t) =
      tangentMap (𝓡 3) (𝓡 3) (f c) (((S c).atHeight ((S c).height + s)).band t) := fun c s hs t => by
    rw [← bandLongitude_map (hes c) contMDiff_subtype_val, hec c,
      bandLongitude_map ((S c).contDiff_heights δ).contMDiff (hf c),
      (S c).bandLongitude_heights hs]
  have hb := isFramedLinkBand_bandLongitude he hd (κ := id) (x := fun _ : Fin 2 => (0 : ℝ))
    (fun i j h _ => h) (fun _ => by simpa using hδ)
  refine ⟨fun c t => bandLongitude (𝓡 3) (e c) 0 t, hb, fun c t => ?_, fun P L hL => ?_⟩
  · rw [hband c 0 (by simpa using hδ) t, add_zero]
    rfl
  · let K : FramedLink (𝓡 3) W := ⟨2, fun c t => bandLongitude (𝓡 3) (e c) 0 t, hb⟩
    let N : (Fin 2 → ℕ) → FramedLink (𝓡 3) W := fun m =>
      ⟨∑ c, m c, fun j t => bandLongitude (𝓡 3) (e (finSigmaFinEquiv.symm j).1)
          (offset δ (finSigmaFinEquiv.symm j).2) t,
        isFramedLinkBand_bandLongitude he hd (fun i j h h' => finSigmaFinEquiv.symm.injective
          (sigma_fin_ext h (offset_injective hδ h')))
          fun _ => abs_offset_lt hδ _⟩
    have hN : ∀ m : Fin 2 → ℕ, K.IsParallelCopies m (N m) := fun m =>
      ⟨e, δ, he, hd, fun _ _ => rfl, finSigmaFinEquiv.symm,
        fun j => offset δ (finSigmaFinEquiv.symm j).2, fun i j h h' =>
          finSigmaFinEquiv.symm.injective (sigma_fin_ext h (offset_injective hδ h')),
        fun _ => abs_offset_lt hδ _, fun _ _ => rfl⟩
    refine (SkeinModule.threadEach_eq_sum (K := K) P fun m _ => hN m).trans
      (Finset.sum_congr rfl fun m hm => congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq ?_)))
    refine (injective_tangentMap Subtype.val_injective himm).image_injective
      (((image_iUnion).trans ?_).trans (hL m hm).symm)
    refine Subset.antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun c => iUnion_subset
      fun i => ?_)
    · refine subset_iUnion_of_subset (finSigmaFinEquiv.symm j).1
        (subset_iUnion_of_subset (finSigmaFinEquiv.symm j).2 ?_)
      rw [← range_band, ← range_comp, ← range_comp]
      exact (congrArg range (funext fun t => hband _ _ (abs_offset_lt hδ _) t)).subset
    · refine subset_iUnion_of_subset (finSigmaFinEquiv ⟨c, i⟩) ?_
      rw [← range_band, ← range_comp, ← range_comp]
      refine (congrArg range (funext fun t => ?_)).subset
      simp only [comp_apply, N]
      rw [Equiv.symm_apply_apply]
      exact (hband c _ (abs_offset_lt hδ _) t).symm

end Canon.Skein.LoopShape
