import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairValue

/-!
# Stacks of meridians and longitudes of one hole

Nested meridians round a small middle square and longitudes above a compact part form stacks which
the operators of these loops add. Combined with the coefficients of a polynomial which has the
value `c` on the core and a meridian, their unions with a link off the hole are `c` times the link
in the skein module of space.

## Main results

* `Canon.BHMVPlanar.exists_pairStacks`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)
open Skein.LoopShape (offset)

variable {genera : List ℕ} {k : Fin genera.length} {j : Fin genera[k]}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The sum over the exponents of a polynomial as a sum below a bound for its degree. -/
lemma sum_coeff_mul_smul {V : Type*} [AddCommGroup V] [Module R V] {P : Polynomial R} {M : ℕ}
    (hP : P.natDegree < M) (f : ℕ → ℕ → V) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin 2 => P.support),
        (P.coeff (q 0) * P.coeff (q 1)) • f (q 0) (q 1) =
      ∑ x : Fin M, ∑ y : Fin M, (P.coeff x * P.coeff y) • f x y := by
  let G : ℕ × ℕ → V := fun q => (P.coeff q.1 * P.coeff q.2) • f q.1 q.2
  calc _ = ∑ q ∈ P.support ×ˢ P.support, G q := by
        refine Finset.sum_nbij' (fun q => (q 0, q 1)) (fun q => ![q.1, q.2]) (fun q hq => ?_)
          (fun q hq => ?_) (fun q _ => ?_) (fun q _ => rfl) fun q _ => rfl
        · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hq 0, Fintype.mem_piFinset.1 hq 1⟩
        · rw [Fintype.mem_piFinset, Fin.forall_fin_two]
          exact Finset.mem_product.1 hq
        · funext i
          fin_cases i <;> rfl
    _ = ∑ q ∈ Finset.range M ×ˢ Finset.range M, G q := by
        refine Finset.sum_subset ?_ fun q hq hq' => ?_
        · intro q hq
          simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
          exact ⟨(Polynomial.le_natDegree_of_mem_supp _ hq.1).trans_lt hP,
            (Polynomial.le_natDegree_of_mem_supp _ hq.2).trans_lt hP⟩
        · rw [Finset.mem_product, Polynomial.mem_support_iff, Polynomial.mem_support_iff,
            not_and_or, not_not, not_not] at hq'
          rcases hq' with h | h <;> simp [G, h]
    _ = _ := by
        rw [Finset.sum_product, Finset.sum_range]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_range fun y => G (x, y)

section

variable {S : LoopShape} {a ε δ h₀ h₁ hc : ℝ} {E : Set (EuclideanSpace ℝ (Fin 3))}
  (hS : IsCutShape k j S) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 16) (hδ : 0 < δ) (hδε : 3 * δ ≤ ε)
  (hlow : h₀ ≤ hc - 3 * δ) (hhigh : hc + 3 * δ ≤ h₁)
  (hslab : ∀ h ∈ Icc h₀ h₁, h - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1)
  (hcircE : ∀ h ∈ Icc h₀ h₁, (circleShape k j h).curve ⊆ E) (hE : EnclosesNear k j S a ε E)
  {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hKE : EnclosesNear k j S a ε K.image)
  (hKlow : ∀ x ∈ K.image, x ∈ nearHole k j → x 2 < h₀)

include hS hKE hE ha0 ha in
/-- Upright loops of half the size of a shape near the plane of a hole miss what is enclosed. -/
lemma notMem_of_upright {h : ℝ} (hh : |h - holeX k j| ≤ ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ turnAxes '' ((S.shrink (1 / 2) one_half_pos).atHeight h).curve) :
    p ∉ E ∧ p ∉ K.image := by
  obtain ⟨q, ⟨s, t, hst, q0, q1, q2⟩, rfl⟩ := hp
  simp only [LoopShape.atHeight, LoopShape.shrink] at q0 q1 q2
  have hsq : 2 * a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
  have key : ∀ {E}, EnclosesNear k j S a ε E → turnAxes q ∉ E := fun hE =>
    hE.notMem_of_blend hS ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hsq hsq
      (left_mem_Icc.2 zero_le_one) hst (by simpa [q2] using hh) (by simp [q0]) (by simp [q1])
  exact ⟨key hE, key hKE⟩

include hslab hKlow in
/-- Longitudes above the link miss it. -/
lemma disjoint_circle_image {h : ℝ} (hh : h ∈ Icc h₀ h₁) :
    Disjoint (circleShape k j h).curve K.image := disjoint_left.2 fun p hp hpK => by
  obtain ⟨s, t, hst, p0, -, p2⟩ := hp
  simp only [circleShape] at p0 p2
  refine (hKlow p hpK ⟨?_, p2 ▸ hslab h hh⟩).not_ge (p2 ▸ hh.1)
  rw [p0, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  exact mul_le_of_le_one_right (by norm_num) (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

include hS ha0 ha hδ hδε hlow hhigh hslab hcircE hE hKE hKlow in
/-- Stacks of parallel meridians and longitudes with the coefficients of a polynomial. -/
lemma exists_parallelStacks (hε : 0 < ε) (hε1 : ε ≤ 1) {P : Polynomial R} {c : R}
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) {M : ℕ}
    (hPM : P.natDegree < M) :
    ∃ X : ℕ → ℕ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (∀ n n', (X n n').support = ((⋃ i : Fin n, (meridianKind k j).support
          ((S.shrink (1 / 2) one_half_pos).atHeight (holeX k j + offset δ i))) ∪
        Skein.Closure.lift '' ⋃ i : Fin n', (circleShape k j (hc + offset δ i)).curve) ∪
          K.support) ∧
      ∑ x : Fin M, ∑ y : Fin M,
          (P.coeff x * P.coeff y) • SkeinModule.mk (standardOrientation 3) R A (X x y) =
        c • SkeinModule.mk (standardOrientation 3) R A K := by
  set S₀ := S.shrink (1 / 2) one_half_pos
  have hS₀h : S₀.height = holeX k j := hS.height_eq
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨(K.image)ᶜ, (FramedLink.isCompact_image K).isClosed.isOpen_compl⟩
  have hWK : Disjoint K.image (range (Subtype.val : W → EuclideanSpace ℝ (Fin 3))) := by
    rw [Subtype.range_coe]
    exact disjoint_compl_right
  have hmer : ∀ {h}, |h - holeX k j| ≤ ε → ∀ p ∈ turnAxes '' (S₀.atHeight h).curve,
      p ∉ E ∧ p ∉ K.image := fun hh p hp => notMem_of_upright hS ha0 ha hE hKE hh hp
  have hI3 : ∀ {h}, |h - hc| < 3 * δ → h ∈ Icc h₀ h₁ := fun hh => by
    obtain ⟨l, u⟩ := abs_lt.1 hh
    constructor <;> linarith
  obtain ⟨bd, hbd, hbd', hsum⟩ := LoopShape.exists_threadEach_pair (R := R) (A := A) (W := W)
    ![S₀, circleShape k j hc] (f := ![turnAxes, id])
    (fun c => by fin_cases c <;> [exact turnAxes.contDiff.contMDiff; exact contMDiff_id])
    (fun c => by fin_cases c <;> [exact turnAxes.injective; exact injective_id])
    (fun c x => by
      fin_cases c
      · exact (meridianKind k j).injective_mfderiv x
      · exact (longitudeKind k j).injective_mfderiv x) hδ
    (fun c h hh => by
      fin_cases c
      · exact fun p hp => (hmer (h := h) (by rw [← hS₀h]; exact hh.le.trans hδε) p hp).2
      · rintro _ ⟨p, hp, rfl⟩
        exact disjoint_left.1 (disjoint_circle_image hslab hKlow (hI3 hh)) hp)
    (fun c c' hcc h h' hh hh' => by
      have key : ∀ {h h'}, |h - S₀.height| < 3 * δ → |h' - hc| < 3 * δ →
          Disjoint (turnAxes '' (S₀.atHeight h).curve) (id '' (circleShape k j h').curve) :=
        fun {h h'} hh hh' => disjoint_left.2 fun p hp hp' => by
          rw [image_id] at hp'
          exact (hmer (by rw [← hS₀h]; exact hh.le.trans hδε) p hp).1 (hcircE _ (hI3 hh') hp')
      fin_cases c <;> fin_cases c'
      exacts [absurd rfl hcc, key hh hh', (key hh' hh).symm, absurd rfl hcc])
  -- the stacks of parallel loops
  have hoff : ∀ i : ℕ, |offset δ i| < δ := LoopShape.abs_offset_lt hδ
  have hcI : ∀ i : ℕ, hc + offset δ i ∈ Icc h₀ h₁ := fun i =>
    hI3 (by rw [add_sub_cancel_left]; linarith [hoff i, abs_nonneg (offset δ i)])
  have hPsep : ∀ n, LoopShape.IsSeparated fun i : Fin n =>
      S₀.atHeight (holeX k j + offset δ i) := fun n i i' hne => disjoint_left.2 <| by
    rintro p ⟨_, _, -, -, -, h2⟩ ⟨_, _, -, -, -, h2'⟩
    simp only [LoopShape.atHeight] at h2 h2'
    exact hne (Fin.ext (LoopShape.offset_injective hδ (by linarith)))
  have hCsep : ∀ n, LoopShape.IsSeparated fun i : Fin n =>
      circleShape k j (hc + offset δ i) := fun n i i' hne => disjoint_left.2 <| by
    rintro p ⟨_, _, -, -, -, h2⟩ ⟨_, _, -, -, -, h2'⟩
    simp only [circleShape] at h2 h2'
    exact hne (Fin.ext (LoopShape.offset_injective hδ (by linarith)))
  let par : ℕ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun n =>
    (LoopShape.link _ (hPsep n)).map (meridianKind k j).contMDiff (meridianKind k j).injective
      (meridianKind k j).injective_mfderiv
  let circ : ℕ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun n =>
    LoopShape.link _ (hCsep n)
  have hpar : ∀ n, (par n).support = ⋃ i : Fin n,
      (meridianKind k j).support (S₀.atHeight (holeX k j + offset δ i)) := fun n => by
    rw [FramedLink.support_map, LoopShape.support_link, image_iUnion, image_iUnion]
    rfl
  have hparmiss : ∀ n, ∀ p ∈ (par n).image, p ∉ E ∧ p ∉ K.image := fun n p hp => by
    rw [FramedLink.image, hpar, image_iUnion] at hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [LoopKind.proj_support] at hi
    refine hmer ?_ p hi
    rw [add_sub_cancel_left]
    linarith [hoff i, abs_nonneg (offset δ i)]
  have hpc : ∀ n n', Disjoint (par n).image (circ n').image := fun n n' =>
    disjoint_left.2 fun p hp hp' => (hparmiss n p hp).1 (by
      rw [LoopShape.image_link] at hp'
      exact iUnion_subset (fun i => hcircE _ (hcI _)) hp')
  have hdK : ∀ n n', Disjoint ((par n).union (circ n') (hpc n n')).image K.image := fun n n' => by
    rw [FramedLink.image_union, disjoint_union_left, LoopShape.image_link, disjoint_iUnion_left]
    exact ⟨disjoint_left.2 fun p hp => (hparmiss n p hp).2,
      fun i => disjoint_circle_image hslab hKlow (hcI _)⟩
  have hne : Nonempty W :=
    ⟨⟨_, (hmer (h := holeX k j) (by simp [hε.le]) _
      (mem_image_of_mem _ ((S₀.atHeight _).proj_band_mem_curve 0))).2⟩⟩
  choose N hN using fun n n' => FramedLink.exists_map_eq
    (contMDiff_subtype_val (n := ∞) (I := 𝓡 3) (U := W)) Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) ((par n).union (circ n') (hpc n n'))
    (by rw [Subtype.range_coe]; exact fun p hp => (hdK n n').notMem_of_mem_left hp)
  have hval := hsum (fun _ => P) (fun q => N (q 0) (q 1)) fun q _ => by
    rw [← FramedLink.support_map _ contMDiff_subtype_val Subtype.val_injective fun p =>
        (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W p).injective, hN,
      FramedLink.support_union, hpar, LoopShape.support_link, image_iUnion]
    ext v
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hS₀h, tangentMap_id, image_id]
    rfl
  have hb0 : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) ''
      (⟨2, bd, hbd⟩ : FramedLink (𝓡 3) W).support = (meridianKind k j).support S₀ ∪
        Skein.Closure.lift '' (circleShape k j hc).curve := by
    rw [FramedLink.support, image_iUnion]
    simp only [← range_comp, comp_def, hbd']
    rw [LoopKind.support, ← LoopShape.range_band, ← LoopShape.range_band, ← range_comp]
    ext v
    simp [Fin.exists_fin_two, meridianKind, comp_def, tangentMap_id]
  have hcm : hc ∈ Icc h₀ h₁ := ⟨by linarith, by linarith⟩
  obtain ⟨hF, hH⟩ := hE !₂[holeX k j, 5 / 4, hc]
    (hcircE hc hcm
      ⟨0, 1, by norm_num, by simp [circleShape], by simp [circleShape], by simp [circleShape]⟩)
    (by simp [hε.le]) (by norm_num) (by simpa using hslab hc hcm)
  have htwo := threadEach_cutPair_eq_smul (A := A) hS ha0 ha hε hε1
    (by simpa using hF) (Ioo_subset_Icc_self (by simpa using hH)) (h₀ := h₀) hcm.1 hKE hKlow
    (W := W) Subset.rfl hP hb0
  rw [hval] at htwo
  replace htwo := congrArg (SkeinModule.unionMap R A (contMDiff_subtype_val (n := ∞) (I := 𝓡 3)
    (U := W)) Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) W) K hWK) htwo
  simp only [map_sum, map_smul, SkeinModule.unionMap_mk] at htwo
  let X : ℕ → ℕ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun n n' =>
    ((par n).union (circ n') (hpc n n')).union K (hdK n n')
  have hX : ∀ n n' d, SkeinModule.mk (standardOrientation 3) R A
      (((N n n').map contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) W
          ).injective_mfderiv).union K d) = SkeinModule.mk _ R A (X n n') := fun n n' d =>
    SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq (by
      rw [FramedLink.support_union, FramedLink.support_union, hN]))
  have hK0 : SkeinModule.mk (standardOrientation 3) R A
      (((FramedLink.emptyLink (𝓡 3) W).map contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) W
          ).injective_mfderiv).union K (FramedLink.disjoint_image_map _ _ _ _ hWK)) =
      SkeinModule.mk _ R A K :=
    SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq (by
      rw [FramedLink.support_union, FramedLink.support_map]
      simp [FramedLink.support, FramedLink.emptyLink]))
  refine ⟨X, fun n n' => ?_, ?_⟩
  · rw [FramedLink.support_union, FramedLink.support_union, hpar, LoopShape.support_link]
  · simp only [hX, hK0, Fin.prod_univ_two] at htwo
    rw [← htwo]
    exact (sum_coeff_mul_smul hPM fun x y => SkeinModule.mk _ R A (X x y)).symm

include hS ha0 ha hδ hδε hlow hhigh hslab hcircE hE hKE hKlow in
/-- Beside longitudes and a link, nested meridians are isotopic to parallel ones. -/
lemma isIsotopic_nest {m n n' : ℕ} (hn : n ≤ m) (ham : a ≤ 7 / 10 / 2 ^ m)
    {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL : L.support = ((⋃ i : Fin n, (meridianKind k j).support (nest S m i)) ∪
      Skein.Closure.lift '' ⋃ i : Fin n', (circleShape k j (hc + offset δ i)).curve) ∪ K.support)
    (hL' : L'.support = ((⋃ i : Fin n, (meridianKind k j).support
        ((S.shrink (1 / 2) one_half_pos).atHeight (holeX k j + offset δ i))) ∪
      Skein.Closure.lift '' ⋃ i : Fin n', (circleShape k j (hc + offset δ i)).curve) ∪ K.support) :
    L.IsIsotopic L' := by
  set S₀ := S.shrink (1 / 2) one_half_pos
  have hoff : ∀ i : ℕ, |offset δ i| < δ := LoopShape.abs_offset_lt hδ
  have hcI : ∀ i : ℕ, hc + offset δ i ∈ Icc h₀ h₁ := fun i => by
    obtain ⟨l, u⟩ := abs_lt.1 (hoff i)
    constructor <;> linarith
  have hCsep : LoopShape.IsSeparated fun i : Fin n' =>
      circleShape k j (hc + offset δ i) := fun i i' hne => disjoint_left.2 <| by
    rintro p ⟨_, _, -, -, -, h2⟩ ⟨_, _, -, -, -, h2'⟩
    simp only [circleShape] at h2 h2'
    exact hne (Fin.ext (LoopShape.offset_injective hδ (by linarith)))
  have hcK : Disjoint (LoopShape.link _ hCsep).image K.image := by
    rw [LoopShape.image_link, disjoint_iUnion_left]
    exact fun i => disjoint_circle_image hslab hKlow (hcI _)
  have hnest : ∀ {i i' : Fin n}, i' < i →
      Disjoint (nest S m i).curve (nest S m i').curve := fun {i i'} h =>
    (disjoint_image_iff turnAxes.injective).1 ((meridianKind k j).disjoint
      (isCutShape_nest hS (by omega)) (encloses_nest_nest S m h))
  have hsep : ∀ s, LoopShape.IsSeparated fun i : Fin n =>
      (nest S m i).blend (S₀.atHeight (holeX k j + offset δ i)) s := fun s i i' hne => by
    rcases (Real.smoothTransition.nonneg s).eq_or_lt with h | h
    · have e : ∀ i : Fin n, ((nest S m i).blend (S₀.atHeight (holeX k j + offset δ i)) s) =
          nest S m i := fun i => by
        ext <;> simp [LoopShape.blend, ← h]
      dsimp only
      rw [e i, e i']
      rcases lt_or_gt_of_ne hne with h' | h'
      exacts [(hnest h').symm, hnest h']
    · refine disjoint_left.2 ?_
      rintro p ⟨_, _, -, -, -, h2⟩ ⟨_, _, -, -, -, h2'⟩
      simp only [LoopShape.blend, LoopShape.atHeight, nest, LoopShape.shrink, hS.height_eq]
        at h2 h2'
      exact hne (Fin.ext (LoopShape.offset_injective hδ (mul_left_cancel₀ h.ne'
        (by linarith))))
  have hΦ := (LoopShape.isSmoothFamily_blend hsep).map (meridianKind k j).contMDiff
    (meridianKind k j).injective (meridianKind k j).injective_mfderiv
  have hsupp : ∀ s, (hΦ.member s).support = ⋃ i : Fin n, (meridianKind k j).support
      ((nest S m i).blend (S₀.atHeight (holeX k j + offset δ i)) s) := fun s => by
    simp only [LoopKind.support, ← LoopShape.range_band, ← range_comp]
    rfl
  have hmiss : ∀ s, Disjoint (hΦ.member s).image
      ((LoopShape.link _ hCsep).union K hcK).image := fun s => disjoint_left.2 fun p hp hp' => by
    rw [FramedLink.image, hsupp, image_iUnion] at hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [LoopKind.proj_support] at hi
    obtain ⟨q, ⟨x, y, hxy, q0, q1, q2⟩, rfl⟩ := hi
    simp only [LoopShape.blend, LoopShape.atHeight, nest, S₀, LoopShape.shrink,
      hS.height_eq] at q0 q1 q2
    have hr : (2 : ℝ) ^ (i : ℕ) / 2 ^ m ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one (by positivity)).2 (pow_le_pow_right₀ one_le_two (by omega))⟩
    have hr2 : 2 * a ^ 2 ≤ ((2 : ℝ) ^ (i : ℕ) / 2 ^ m) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ham 2) zero_le_two).trans ?_
      rw [div_pow, div_pow (2 ^ (i : ℕ) : ℝ), ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := (i : ℕ))]
    have hsq : 2 * a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    have key : ∀ {E}, EnclosesNear k j S a ε E → turnAxes q ∉ E := fun hE =>
      hE.notMem_of_blend hS hr ⟨by norm_num, by norm_num⟩ hr2 hsq
        ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ hxy (by
          show |turnAxes q 0 - _| ≤ ε
          simp only [turnAxes_apply, Matrix.cons_val_zero, q2]
          have h1 := Real.smoothTransition.le_one s
          have h2 := Real.smoothTransition.nonneg s
          rw [show ∀ u c o : ℝ, (1 - u) * c + u * (c + o) - c = u * o from fun u c o => by ring,
            abs_mul, abs_of_nonneg h2]
          nlinarith [hoff i, abs_nonneg (offset δ i)]) (by simp [q0]) (by simp [q1])
    rw [FramedLink.image_union, LoopShape.image_link] at hp'
    exact hp'.elim (fun h => key hE (iUnion_subset (fun i => hcircE _ (hcI _)) h)) (key hKE)
  refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
    (.trans _ _ _ (hΦ.isIsotopic_union _ hmiss) (FramedLink.isIsotopic_of_support_eq ?_))
  · simp only [hL, FramedLink.support_union, hsupp, LoopShape.blend_zero, LoopShape.support_link,
      union_assoc]
  · simp only [hL', FramedLink.support_union, hsupp, LoopShape.blend_one, LoopShape.support_link,
      union_assoc]

end

variable (k j) (A)

/-- Stacks of meridians and longitudes of a hole beside a compact part: they may be added in
turn, and with the coefficients of a polynomial they give the value of the core and a meridian. -/
theorem exists_pairStacks {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hDU : D ⊆ standardHandlebodyUnion genera) (M : ℕ) :
    ∃ (U : ℕ → LoopShape) (V : (b : ℕ) → Fin b → LoopShape),
      (∀ i < M, IsCutShape k j (U i)) ∧
      (∀ i i', i' < i → Encloses k j (U i) (turnAxes '' (U i').curve)) ∧
      (∀ b i, (longitudeKind k j).Allowed (V b i) ∧ (longitudeKind k j).Avoids (V b i) D) ∧
      (∀ b i i', i' < i → (longitudeKind k j).Avoids (V b i) (V b i').curve) ∧
      (∀ i b, Encloses k j (U i) (D ∪ ⋃ i', (V b i').curve)) ∧
      ∀ (P : Polynomial R) (c : R), P.natDegree < M →
        SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
          (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) →
        ∀ K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          (∀ x ∈ K.image, x ∈ nearHole k j → x ∈ D) →
          ∀ L : Fin M → Fin M → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
            (∀ a b, (L a b).support = ((⋃ i : Fin a, (meridianKind k j).support (U i)) ∪
              ⋃ i, (longitudeKind k j).support (V b i)) ∪ K.support) →
            ∑ a : Fin M, ∑ b : Fin M,
                (P.coeff a * P.coeff b) • SkeinModule.mk (standardOrientation 3) R A (L a b) =
              c • SkeinModule.mk (standardOrientation 3) R A K := by
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hav⟩ := (longitudeKind k j).exists_avoids hD hDU
  set δ₁ : ℝ := (2 * (k : ℝ) + 1 - h₀) / 8 with hδ₁
  have hδ₁0 : 0 < δ₁ := by linarith [hh₀.2]
  set hc : ℝ := h₀ + 4 * δ₁ with hhc
  have hlev : ∀ h ∈ Icc h₀ (hc + 3 * δ₁), h - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := fun h hh =>
    ⟨by linarith [hh.1, hh₀.1], by linarith [hh.2, hh₀.2]⟩
  -- the circles round the hole above the compact part
  set cyl : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun p : ℂ × ℝ => !₂[holeX k j + 5 / 4 * p.1.re, 5 / 4 * p.1.im, p.2]) ''
      (Metric.sphere 0 1 ×ˢ Icc h₀ (hc + 3 * δ₁)) with hcyl
  have hcyl_mem : ∀ h ∈ Icc h₀ (hc + 3 * δ₁), (circleShape k j h).curve ⊆ cyl := by
    rintro h hh p ⟨s, t, hst, p0, p1, p2⟩
    refine ⟨(⟨s, t⟩, h), ⟨?_, hh⟩, PiLp.ext fun i => ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, hst, Real.sqrt_one]
    · simp only [circleShape] at p0 p1 p2
      fin_cases i <;> simp [p0, p1, p2]
  have hcylU : cyl ⊆ standardHandlebodyUnion genera := by
    rintro _ ⟨⟨z, h⟩, ⟨hz, hh⟩, rfl⟩
    refine (longitudeKind k j).image_subset (S := circleShape k j h) ⟨h, hlev h hh, rfl⟩
      ⟨_, ⟨z.re, z.im, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [mem_sphere_zero_iff_norm] at hz
      nlinarith [Complex.sq_norm z, Complex.normSq_apply z]
    all_goals simp [circleShape]
  have hcylc : IsCompact cyl := by
    refine ((isCompact_sphere _ _).prod isCompact_Icc).image ?_
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  set m : ℕ := M + 4
  set a : ℝ := 7 / 10 / 2 ^ m with ha
  have ha0 : 0 < a := by positivity
  have h16 : a ≤ 1 / 16 := by
    rw [ha, div_le_iff₀ (by positivity)]
    have := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 4 ≤ m by omega)
    linarith
  obtain ⟨S, ε, hS, hε, hε4, hin⟩ := exists_cutShape k j (hD.union hcylc)
    (union_subset hDU hcylU) ha0 (by linarith)
  set δ : ℝ := min δ₁ (ε / 8) with hδdef
  have hδ : 0 < δ := lt_min hδ₁0 (by linarith)
  have hδle : 3 * δ ≤ ε ∧ δ ≤ δ₁ :=
    ⟨by linarith [min_le_right δ₁ (ε / 8)], min_le_left _ _⟩
  have hcI : ∀ i : ℕ, hc + offset δ i ∈ Icc h₀ (hc + 3 * δ₁) := fun i => by
    obtain ⟨l, u⟩ := abs_lt.1 (LoopShape.abs_offset_lt hδ i)
    constructor <;> linarith
  refine ⟨fun i => nest S m i, fun b i => circleShape k j (hc + offset δ i.rev),
    fun i hi => isCutShape_nest hS (by omega), fun i i' h => encloses_nest_nest S m h,
    fun b i => ⟨⟨_, hlev _ (hcI _), rfl⟩, fun x hx hz => ?_⟩, fun b i i' h x hx _ => ?_,
    fun i b => encloses_nest hε.le fun x hx => hin x
      (union_subset_union_right D (iUnion_subset fun _ => hcyl_mem _ (hcI _)) hx),
    fun P c hPM hP K hKD L hL => ?_⟩
  · have := hav x hx hz
    simp only [circleShape] at this ⊢
    linarith [abs_lt.1 (LoopShape.abs_offset_lt hδ (i.rev : ℕ))]
  · obtain ⟨_, _, -, -, -, x2⟩ := hx
    simp only [circleShape] at x2 ⊢
    rw [x2, add_lt_add_iff_left]
    exact div_lt_div_of_pos_left hδ (by positivity) (pow_lt_pow_right₀ one_lt_two
      (Nat.succ_lt_succ (Fin.rev_lt_rev.2 h)))
  have hKE : EnclosesNear k j S a ε K.image := fun x hx h0 h1 h2 =>
    hin x (.inl (hKD x hx ⟨by linarith, h2⟩)) h0 h1 h2
  have hKlow : ∀ x ∈ K.image, x ∈ nearHole k j → x 2 < h₀ := fun x hx hn =>
    hav x (hKD x hx hn) hn.2
  have hE : EnclosesNear k j S a ε cyl := fun x hx => hin x (.inr hx)
  obtain ⟨X, hX, hsum⟩ := exists_parallelStacks hS ha0.le h16 hδ hδle.1 (h₀ := h₀)
    (h₁ := hc + 3 * δ₁) (hc := hc) (by linarith) (by linarith) hlev hcyl_mem hE hKE hKlow hε
    (by linarith) hP hPM
  rw [← hsum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg _
    (SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_nest hS ha0.le h16 hδ hδle.1 (h₀ := h₀)
      (h₁ := hc + 3 * δ₁) (hc := hc) (by linarith) (by linarith) hlev hcyl_mem hE hKE hKlow
      (m := m) (n := x) (n' := y) (by omega) ha.le ?_ (hX x y)))
  rw [hL, ← Fin.rev_surjective.iUnion_comp fun i : Fin y =>
    (circleShape k j (hc + offset δ i)).curve, image_iUnion]
  simp [LoopKind.support, longitudeKind, tangentMap_id]

end Canon.BHMVPlanar
