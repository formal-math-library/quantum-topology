import Canon.Other.Proofs.Lemmas.Analysis.PlaneShear
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Cut
import Canon.Other.Proofs.TQFT.Extended.TwoBordism

/-!
# Vertical composition of 2-bordisms

A surface is a vertical composite of `S : M ⟶ N` and `T : N ⟶ P` if it is `S` below and a translate
of `T` above an interval of heights over which both are the cylinder on `N`. Composites exist and
their class depends on the classes of `S` and `T` alone.

## Main definitions

* `TwoBordism.IsVertComp S T U`: `U` is a vertical composite of `S` and `T`.
* `TwoCell.vcomp`: vertical composition of 2-morphisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N P Q : MooreBordism X Y}

/-- The points of height less than `k`. -/
def belowHeight (k : ℝ) : Set SurfaceAmbient := {q | q.1 < k}

/-- The points of height more than `k`. -/
def aboveHeight (k : ℝ) : Set SurfaceAmbient := {q | k < q.1}

theorem isOpen_belowHeight (k : ℝ) : IsOpen (belowHeight k) :=
  isOpen_lt continuous_fst continuous_const

theorem isOpen_aboveHeight (k : ℝ) : IsOpen (aboveHeight k) :=
  isOpen_lt continuous_const continuous_fst

theorem iio_prod_univ_eq (k : ℝ) : Iio k ×ˢ (univ : Set (ℝ × BordismAmbient)) = belowHeight k := by
  ext q
  simp [belowHeight]

theorem ioi_prod_univ_eq (k : ℝ) : Ioi k ×ˢ (univ : Set (ℝ × BordismAmbient)) = aboveHeight k := by
  ext q
  simp [aboveHeight]

namespace TwoBordism

variable {S S' : TwoBordism M N} {T T' : TwoBordism N P} {U U' : TwoBordism M P}

theorem exists_below (S : TwoBordism M N) : ∃ a, SignedSubmanifold.AgreeOn (belowHeight a)
    S.toSubmanifold M.toSubmanifold.cylinder := by
  simpa only [iio_prod_univ_eq] using S.exists_bottom

theorem exists_above (S : TwoBordism M N) : ∃ b, SignedSubmanifold.AgreeOn (aboveHeight b)
    S.toSubmanifold N.toSubmanifold.cylinder := by
  simpa only [ioi_prod_univ_eq] using S.exists_top

theorem agreeOn_translate_below {M N : MooreBordism X Y} {S : TwoBordism M N} {a : ℝ}
    (h : SignedSubmanifold.AgreeOn (belowHeight a) S.toSubmanifold M.toSubmanifold.cylinder)
    (c : ℝ) : SignedSubmanifold.AgreeOn (belowHeight (a + c)) (S.toSubmanifold.translate c)
      M.toSubmanifold.cylinder := by
  have := (h.translate c).mono (U' := belowHeight (a + c)) fun q hq => by
    simp only [belowHeight, mem_ofPred_eq] at hq ⊢
    linarith
  rwa [SignedSubmanifold.hasSign_translate_cylinder] at this

theorem agreeOn_translate_above {M N : MooreBordism X Y} {S : TwoBordism M N} {b : ℝ}
    (h : SignedSubmanifold.AgreeOn (aboveHeight b) S.toSubmanifold N.toSubmanifold.cylinder)
    (c : ℝ) : SignedSubmanifold.AgreeOn (aboveHeight (b + c)) (S.toSubmanifold.translate c)
      N.toSubmanifold.cylinder := by
  have := (h.translate c).mono (U' := aboveHeight (b + c)) fun q hq => by
    simp only [aboveHeight, mem_ofPred_eq] at hq ⊢
    linarith
  rwa [SignedSubmanifold.hasSign_translate_cylinder] at this

theorem agreeOn_translate_sheet {W : Set (ℝ × BordismAmbient)} {Z : BordismPoints ε}
    {A : SignedSubmanifold ε 2 SurfaceAmbient}
    (h : SignedSubmanifold.AgreeOn (univ ×ˢ W) A Z.sheet) (c : ℝ) :
    SignedSubmanifold.AgreeOn (univ ×ˢ W) (A.translate c) Z.sheet := by
  have := (h.translate c).mono (U' := univ ×ˢ W) fun q hq => ⟨trivial, hq.2⟩
  rwa [BordismPoints.sheet, SignedSubmanifold.hasSign_translate_cylinder] at this

/-- `U` is a vertical composite of `S` and `T`: for some shift `c` and heights `k₁ < k₂`, `S` is
the cylinder on the middle bordism above `k₁`, the translate of `T` by `c` is that cylinder below
`k₂`, and `U` is `S` below `k₂` and that translate above `k₁`. -/
def IsVertComp (S : TwoBordism M N) (T : TwoBordism N P) (U : TwoBordism M P) : Prop :=
  ∃ c k₁ k₂, k₁ < k₂ ∧
    SignedSubmanifold.AgreeOn (aboveHeight k₁) S.toSubmanifold N.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (belowHeight k₂) (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (belowHeight k₂) U.toSubmanifold S.toSubmanifold ∧
    SignedSubmanifold.AgreeOn (aboveHeight k₁) U.toSubmanifold (T.toSubmanifold.translate c)

/-- Two 2-bordisms glued at given heights form a 2-bordism. -/
theorem exists_glue_heights (S : TwoBordism M N) (T : TwoBordism N P) {c k₁ k₂ : ℝ}
    (hk : k₁ < k₂)
    (hS : SignedSubmanifold.AgreeOn (aboveHeight k₁) S.toSubmanifold N.toSubmanifold.cylinder)
    (hT : SignedSubmanifold.AgreeOn (belowHeight k₂) (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder) :
    ∃ U : TwoBordism M P,
      SignedSubmanifold.AgreeOn (belowHeight k₂) U.toSubmanifold S.toSubmanifold ∧
      SignedSubmanifold.AgreeOn (aboveHeight k₁) U.toSubmanifold
        (T.toSubmanifold.translate c) := by
  set A := S.toSubmanifold
  set B := T.toSubmanifold.translate c
  have hAB : SignedSubmanifold.AgreeOn (belowHeight k₂ ∩ aboveHeight k₁) A B :=
    (hS.mono inter_subset_right).trans (hT.mono inter_subset_left).symm
  set W := SignedSubmanifold.glue A B (isOpen_belowHeight k₂) (isOpen_aboveHeight k₁) hAB
  have hWA : SignedSubmanifold.AgreeOn (belowHeight k₂) W A := fun q hq =>
    ⟨⟨fun h => h.elim And.left fun h => (hAB q ⟨hq, h.2⟩).1.2 h.1, fun h => Or.inl ⟨h, hq⟩⟩,
      fun v a => ⟨fun h => h.elim And.right fun h => ((hAB q ⟨hq, h.1⟩).2 v a).2 h.2,
        fun h => Or.inl ⟨hq, h⟩⟩⟩
  have hWB : SignedSubmanifold.AgreeOn (aboveHeight k₁) W B := fun q hq =>
    ⟨⟨fun h => h.elim (fun h => (hAB q ⟨h.2, hq⟩).1.1 h.1) And.left, fun h => Or.inr ⟨h, hq⟩⟩,
      fun v a => ⟨fun h => h.elim (fun h => ((hAB q ⟨h.1, hq⟩).2 v a).1 h.2) And.right,
        fun h => Or.inr ⟨hq, h⟩⟩⟩
  have hcases : ∀ q : SurfaceAmbient, q ∈ belowHeight k₂ ∨ q ∈ aboveHeight k₁ := fun q =>
    (lt_or_ge q.1 k₂).imp id fun h => show k₁ < q.1 from hk.trans_le h
  refine ⟨⟨W, fun K hK => ?_, ?_, ?_, ?_, ?_⟩, hWA, hWB⟩
  · obtain ⟨m, hm₁, hm₂⟩ := exists_between hk
    have hBc : IsCompact (B.carrier ∩ heightTime ⁻¹' K) := by
      have he : B.carrier ∩ heightTime ⁻¹' K = (fun q : SurfaceAmbient => (q.1 + c, q.2)) ''
          (T.toSubmanifold.carrier ∩
            heightTime ⁻¹' ((fun x : ℝ × ℝ => (x.1 - c, x.2)) '' K)) := by
        ext q
        constructor
        · rintro ⟨hq, hqK⟩
          exact ⟨(q.1 - c, q.2), ⟨(T.toSubmanifold.mem_translate c q).1 hq,
            _, hqK, rfl⟩, by simp⟩
        · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
          refine ⟨(T.toSubmanifold.mem_translate c _).2 (by simpa using hr), ?_⟩
          have : heightTime (r.1 + c, r.2) = x := by
            simp only [heightTime, Prod.ext_iff] at hxr ⊢
            exact ⟨by linarith [hxr.1], hxr.2.symm⟩
          rwa [mem_preimage, this]
      rw [he]
      exact (T.isCompact_inter _ (hK.image (by fun_prop))).image (by fun_prop)
    have he : W.carrier ∩ heightTime ⁻¹' K =
        (A.carrier ∩ heightTime ⁻¹' K ∩ {q | q.1 ≤ m}) ∪
          (B.carrier ∩ heightTime ⁻¹' K ∩ {q | m ≤ q.1}) := by
      ext q
      constructor
      · rintro ⟨hq, hqK⟩
        rcases le_or_gt q.1 m with h | h
        · exact Or.inl ⟨⟨(hWA q (h.trans_lt hm₂)).1.1 hq, hqK⟩, h⟩
        · exact Or.inr ⟨⟨(hWB q (hm₁.trans h)).1.1 hq, hqK⟩, h.le⟩
      · rintro (⟨⟨hq, hqK⟩, h⟩ | ⟨⟨hq, hqK⟩, h⟩)
        · exact ⟨(hWA q (lt_of_le_of_lt h hm₂)).1.2 hq, hqK⟩
        · exact ⟨(hWB q (lt_of_lt_of_le hm₁ h)).1.2 hq, hqK⟩
    rw [he]
    exact ((S.isCompact_inter K hK).inter_right (isClosed_le continuous_fst continuous_const)).union
      (hBc.inter_right (isClosed_le continuous_const continuous_fst))
  · obtain ⟨a, ha⟩ := S.exists_below
    exact ⟨min a k₂, iio_prod_univ_eq (min a k₂) ▸
      (hWA.mono fun q (hq : q.1 < min a k₂) => hq.trans_le (min_le_right _ _)).trans
        (ha.mono fun q (hq : q.1 < min a k₂) => hq.trans_le (min_le_left _ _))⟩
  · obtain ⟨b, hb⟩ := T.exists_above
    exact ⟨max (b + c) k₁, ioi_prod_univ_eq (max (b + c) k₁) ▸
      (hWB.mono fun q (hq : max (b + c) k₁ < q.1) => (le_max_right _ _).trans_lt hq).trans
        ((agreeOn_translate_above hb c).mono
          fun q (hq : max (b + c) k₁ < q.1) => (le_max_left _ _).trans_lt hq)⟩
  · obtain ⟨δ₁, hδ₁, h₁⟩ := S.exists_left
    obtain ⟨δ₂, hδ₂, h₂⟩ := T.exists_left
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
    rcases hcases q with h | h
    · exact (hWA.trans (.refl _ _)) q h |> fun e =>
        ⟨e.1.trans (h₁ q ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩).1,
          fun v a => (e.2 v a).trans
            ((h₁ q ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩).2 v a)⟩
    · have e' := agreeOn_translate_sheet h₂ c q
        ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_right _ _), trivial⟩
      exact ⟨(hWB q h).1.trans e'.1, fun v a => ((hWB q h).2 v a).trans (e'.2 v a)⟩
  · obtain ⟨R₁, h₁⟩ := S.exists_right
    obtain ⟨R₂, h₂⟩ := T.exists_right
    refine ⟨max R₁ R₂, fun q hq => ?_⟩
    rcases hcases q with h | h
    · have e' := h₁ q ⟨trivial, (le_max_left _ _).trans_lt (mem_Ioi.1 hq.2.1), trivial⟩
      exact ⟨(hWA q h).1.trans e'.1, fun v a => ((hWA q h).2 v a).trans (e'.2 v a)⟩
    · have e' := agreeOn_translate_sheet h₂ c q
        ⟨trivial, (le_max_right _ _).trans_lt (mem_Ioi.1 hq.2.1), trivial⟩
      exact ⟨(hWB q h).1.trans e'.1, fun v a => ((hWB q h).2 v a).trans (e'.2 v a)⟩

/-- Vertical composites exist, with an arbitrarily large shift. -/
theorem exists_isVertComp (S : TwoBordism M N) (T : TwoBordism N P) :
    ∃ U, IsVertComp S T U := by
  obtain ⟨b, hb⟩ := S.exists_above
  obtain ⟨a, ha⟩ := T.exists_below
  have hT := agreeOn_translate_below ha (b + 1 - a)
  rw [add_sub_cancel] at hT
  obtain ⟨U, h₁, h₂⟩ := exists_glue_heights S T (lt_add_one b) hb hT
  exact ⟨U, _, b, b + 1, lt_add_one b, hb, hT, h₁, h₂⟩

/-- A vertical composite is determined by its shift. -/
theorem eq_of_shift {c k₁ k₂ k₁' k₂' : ℝ} (hk : k₁ < k₂) (hk' : k₁' < k₂')
    (hS : SignedSubmanifold.AgreeOn (aboveHeight k₁) S.toSubmanifold N.toSubmanifold.cylinder)
    (hS' : SignedSubmanifold.AgreeOn (aboveHeight k₁') S.toSubmanifold N.toSubmanifold.cylinder)
    (hT : SignedSubmanifold.AgreeOn (belowHeight k₂) (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder)
    (hT' : SignedSubmanifold.AgreeOn (belowHeight k₂') (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder)
    {A A' : SignedSubmanifold ε 2 SurfaceAmbient}
    (h₁ : SignedSubmanifold.AgreeOn (belowHeight k₂) A S.toSubmanifold)
    (h₂ : SignedSubmanifold.AgreeOn (aboveHeight k₁) A (T.toSubmanifold.translate c))
    (h₁' : SignedSubmanifold.AgreeOn (belowHeight k₂') A' S.toSubmanifold)
    (h₂' : SignedSubmanifold.AgreeOn (aboveHeight k₁') A' (T.toSubmanifold.translate c)) :
    A = A' := by
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases lt_or_ge q.1 k₂ with h | h
  · rcases lt_or_ge q.1 k₂' with h' | h'
    · exact ((h₁.mono inter_subset_left).trans (h₁'.mono inter_subset_right).symm) q ⟨h, h'⟩
    · have hh : q ∈ (belowHeight k₂ ∩ aboveHeight k₁') := ⟨h, hk'.trans_le h'⟩
      exact (((h₁.mono inter_subset_left).trans (hS'.mono inter_subset_right)).trans
        ((hT.mono inter_subset_left).symm.trans (h₂'.mono inter_subset_right).symm)) q hh
  · rcases lt_or_ge q.1 k₂' with h' | h'
    · have hh : q ∈ (aboveHeight k₁ ∩ belowHeight k₂') := ⟨hk.trans_le h, h'⟩
      exact (((h₂.mono inter_subset_left).trans (hT'.mono inter_subset_right)).trans
        ((hS.mono inter_subset_left).symm.trans (h₁'.mono inter_subset_right).symm)) q hh
    · exact ((h₂.mono inter_subset_left).trans (h₂'.mono inter_subset_right).symm) q
        ⟨hk.trans_le h, hk'.trans_le h'⟩

/-- Composites of two shifts `c ≤ c + d` are equivalent, by a slide in height. -/
theorem isEquivalent_of_shift_add {c d k₁ k₂ k₁' k₂' : ℝ} (hd : 0 ≤ d) (hk : k₁ < k₂)
    (hk' : k₁' < k₂')
    (hS : SignedSubmanifold.AgreeOn (aboveHeight k₁) S.toSubmanifold N.toSubmanifold.cylinder)
    (hS' : SignedSubmanifold.AgreeOn (aboveHeight k₁') S.toSubmanifold N.toSubmanifold.cylinder)
    (hT : SignedSubmanifold.AgreeOn (belowHeight k₂) (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder)
    (hT' : SignedSubmanifold.AgreeOn (belowHeight k₂') (T.toSubmanifold.translate (c + d))
      N.toSubmanifold.cylinder)
    (h₁ : SignedSubmanifold.AgreeOn (belowHeight k₂) U.toSubmanifold S.toSubmanifold)
    (h₂ : SignedSubmanifold.AgreeOn (aboveHeight k₁) U.toSubmanifold (T.toSubmanifold.translate c))
    (h₁' : SignedSubmanifold.AgreeOn (belowHeight k₂') U'.toSubmanifold S.toSubmanifold)
    (h₂' : SignedSubmanifold.AgreeOn (aboveHeight k₁') U'.toSubmanifold
      (T.toSubmanifold.translate (c + d))) :
    IsEquivalent U U' := by
  obtain ⟨bT, hbT⟩ := T.exists_above
  obtain ⟨δ, hδ, hleft⟩ := T.exists_left
  obtain ⟨RT, hright⟩ := T.exists_right
  set B := max RT 1 + 1
  have hB : 1 < B := by linarith [le_max_right RT 1]
  have hBR : RT < B := by linarith [le_max_left RT 1]
  obtain ⟨χ, hχ, hχl, hχr, hχm, hχl', hχr', hχD⟩ :=
    exists_smoothProfile (L := 0) (L' := 0) (a := -B) (b := B) (D := d) (by linarith) hd hd
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => by
    rcases le_or_gt t (-B) with h | h
    · exact hχl' t h
    rcases le_or_gt B t with h' | h'
    · exact hχr' t h'
    · exact (hχm t ⟨h.le, h'.le⟩).symm ▸ hd
  set a := k₁ + (k₂ - k₁) / 3
  set w := (k₂ - k₁) / 3
  have hw : 0 < w := by simp only [w]; linarith
  set R := max (bT + c) (k₂ + d) + 1
  have hR₁ : bT + c < R := by linarith [le_max_left (bT + c) (k₂ + d)]
  have hR₂ : k₂ + d < R := by linarith [le_max_right (bT + c) (k₂ + d)]
  obtain ⟨θ₀, R', hθ₀, hθ₀', hfst, hfix, hlow, hmove, hhigh, hslope, hbd⟩ :=
    exists_planeSlide (a := fun _ => a) (w := w) (R := R) hχ contDiff_const hχ0 hχD hw
      fun _ => by simp only [a, w]; linarith
  set sw := Homeomorph.prodComm ℝ ℝ
  set θ := sw.trans (θ₀.trans sw)
  have hsw : ContDiff ℝ ∞ sw := contDiff_snd.prodMk contDiff_fst
  have hθ : ContDiff ℝ ∞ θ := hsw.comp (hθ₀.comp hsw)
  have hθ' : ContDiff ℝ ∞ θ.symm := hsw.comp (hθ₀'.comp hsw)
  have hθfix : ∀ x, θ₀ (x.2, x.1) = (x.2, x.1) → θ x = x := fun x hx => by
    simp [θ, sw, Prod.swap, hx]
  have hθsnd : ∀ x, (θ x).2 = x.2 := fun x => by simp [θ, sw, Prod.swap, hfst]
  have hθlow : ∀ x, x.1 ≤ a → θ x = x := fun x hx => hθfix x (hlow (x.2, x.1) hx)
  have hθbd : ∀ x, x.1 ≤ (θ x).1 ∧ (θ x).1 ≤ x.1 + χ x.2 := fun x => by
    simpa [θ, sw, Prod.swap] using hbd (x.2, x.1)
  have hθmove : ∀ x, a + w ≤ x.1 → x.1 ≤ R → θ x = (x.1 + χ x.2, x.2) := fun x h h' => by
    simp [θ, sw, Prod.swap, hmove (x.2, x.1) h h']
  have hsymm2 : ∀ x, (θ.symm x).2 = x.2 := fun x => by
    conv_rhs => rw [← θ.apply_symm_apply x, hθsnd]
  have hder : ∀ x, fderiv ℝ θ.symm x (1, 0) =
      ((fderiv ℝ θ₀.symm (x.2, x.1) (0, 1)).2, (fderiv ℝ θ₀.symm (x.2, x.1) (0, 1)).1) := by
    intro x
    have hs : ∀ y : ℝ × ℝ, HasFDerivAt sw
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
      fun y => hasFDerivAt_snd.prodMk hasFDerivAt_fst
    exact DFunLike.congr_fun ((hs _).comp x
      ((hθ₀'.differentiable (by simp) _).hasFDerivAt.comp x (hs x))).fderiv (1, 0)
  have hpos : ∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1 := fun x => by
    rw [hder]; exact hslope _
  have hdet : ∀ x, 0 < planeJacobianDet θ.symm x := fun x => by
    have h01 : (fderiv ℝ θ.symm x (0, 1)).2 = 1 ∧ (fderiv ℝ θ.symm x (1, 0)).2 = 0 := by
      have h1 := (hθ'.differentiable (by simp) x).hasFDerivAt.snd
      have h2 : HasFDerivAt (fun z => (θ.symm z).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simp only [hsymm2]
        exact hasFDerivAt_snd
      exact ⟨DFunLike.congr_fun (h1.unique h2) (0, 1), DFunLike.congr_fun (h1.unique h2) (1, 0)⟩
    simpa [planeJacobianDet, h01.1, h01.2] using hpos x
  set e := planeProd BordismAmbient θ
  have he : ContDiff ℝ ∞ e := contDiff_planeProd hθ
  have he' : ContDiff ℝ ∞ e.symm := contDiff_planeProd_symm hθ'
  have hesymm : ∀ q, e.symm q = ((θ.symm (q.1, q.2.1)).1, (q.2.1, q.2.2)) := fun q => by
    simp [e, planeProd_symm, planeProd_apply, hsymm2]
  have hback : ∀ q : SurfaceAmbient, (θ.symm (q.1, q.2.1)).1 ≤ q.1 ∧
      q.1 ≤ (θ.symm (q.1, q.2.1)).1 + χ q.2.1 := fun q => by
    simpa [hsymm2] using hθbd (θ.symm (q.1, q.2.1))
  have hlow' : ∀ q : SurfaceAmbient, q.1 ≤ a ∨ (θ.symm (q.1, q.2.1)).1 ≤ a → e.symm q = q := by
    intro q h
    have : θ.symm (q.1, q.2.1) = (q.1, q.2.1) := by
      rcases h with h | h
      · rw [θ.symm_apply_eq, hθlow _ h]
      · conv_rhs => rw [← θ.apply_symm_apply (q.1, q.2.1), hθlow _ h]
    simp [hesymm, this]
  set V := U.toSubmanifold.transport e he he'
  -- below `a` the slide does nothing
  have hV₁ : SignedSubmanifold.AgreeOn (belowHeight a) V S.toSubmanifold :=
    (SignedSubmanifold.agreeOn_transport_self he he' _ (isOpen_belowHeight a)
      fun q hq => hlow' q (Or.inl (le_of_lt hq))).trans
      (h₁.mono fun q hq => by simp only [belowHeight, mem_ofPred_eq, a] at hq ⊢; linarith)
  -- above `k₁` it moves the translate of `T` by `d`
  have hNcyl : N.toSubmanifold.cylinder.transport e he he' = N.toSubmanifold.cylinder :=
    SignedSubmanifold.transport_planeProd_cylinder _ hθ hθ' hθsnd hpos
  have hPcyl : P.toSubmanifold.cylinder.transport e he he' = P.toSubmanifold.cylinder :=
    SignedSubmanifold.transport_planeProd_cylinder _ hθ hθ' hθsnd hpos
  have hsheet : ∀ Z : BordismPoints ε, Z.sheet.transport e he he' = Z.sheet := fun Z =>
    SignedSubmanifold.transport_planeProd_sheet _ hθ hθ' hdet
  have hV₂ : (T.toSubmanifold.translate c).transport e he he' =
      T.toSubmanifold.translate (c + d) := by
    refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
    have hside : ∀ {W : Set (ℝ × BordismAmbient)} {Z : BordismPoints ε},
        (∀ r ∈ W, ∀ r' : ℝ × BordismAmbient, r'.1 = r.1 → r' ∈ W) →
        SignedSubmanifold.AgreeOn (univ ×ˢ W) T.toSubmanifold Z.sheet →
        SignedSubmanifold.AgreeOn (univ ×ˢ W) ((T.toSubmanifold.translate c).transport e he he')
          (T.toSubmanifold.translate (c + d)) := by
      intro W Z hW h
      have h1 := ((agreeOn_translate_sheet h c).transport e he he').mono (U' := univ ×ˢ W)
        fun r hr => ⟨trivial, hW _ hr.2 _ (by simp [hesymm])⟩
      rw [hsheet] at h1
      exact h1.trans (agreeOn_translate_sheet h (c + d)).symm
    rcases lt_or_ge q.2.1 δ with h | hqδ
    · exact hside (W := Iio δ ×ˢ univ) (fun r hr r' hr' => ⟨by simpa [hr'] using hr.1, trivial⟩)
        hleft q ⟨trivial, h, trivial⟩
    rcases lt_or_ge RT q.2.1 with h | hqR
    · exact hside (W := Ioi RT ×ˢ univ) (fun r hr r' hr' => ⟨by simpa [hr'] using hr.1, trivial⟩)
        hright q ⟨trivial, h, trivial⟩
    have hqB : q.2.1 ∈ Icc (-B) B := ⟨by linarith, by linarith⟩
    have hχq : χ q.2.1 = d := hχm _ hqB
    rcases lt_or_ge (bT + c + d) q.1 with h | hqtop
    · have hA := ((agreeOn_translate_above hbT c).transport e he he')
      rw [hPcyl] at hA
      refine ((hA.mono inter_subset_left).trans
        ((agreeOn_translate_above hbT (c + d)).mono inter_subset_right).symm) q ⟨?_, ?_⟩
      · show bT + c < (e.symm q).1
        rw [hesymm]
        linarith [(hback q).2]
      · show bT + (c + d) < q.1
        linarith
    rcases lt_or_ge q.1 (k₂ + d) with h | hqk
    · have hA := (hT.transport e he he')
      rw [hNcyl] at hA
      have hB' : SignedSubmanifold.AgreeOn (belowHeight (k₂ + d))
          (T.toSubmanifold.translate (c + d)) N.toSubmanifold.cylinder := by
        have := (hT.translate d).mono (U' := belowHeight (k₂ + d)) fun r hr => by
          simp only [belowHeight, mem_ofPred_eq] at hr ⊢
          linarith
        rwa [SignedSubmanifold.translate_translate,
          SignedSubmanifold.hasSign_translate_cylinder] at this
      refine ((hA.mono inter_subset_left).trans (hB'.mono inter_subset_right).symm) q ⟨?_, h⟩
      show (e.symm q).1 < k₂
      by_contra hc
      rw [hesymm] at hc
      have hp : k₂ ≤ (θ.symm (q.1, q.2.1)).1 := not_lt.1 hc
      rcases le_or_gt (θ.symm (q.1, q.2.1)).1 R with hp' | hp'
      · have := hθmove _ (by simp only [a, w]; linarith) hp'
        rw [θ.apply_symm_apply, hsymm2] at this
        have := congrArg Prod.fst this
        simp only [hχq] at this
        linarith
      · linarith [(hback q).1]
    · -- in the band between, the slide is the translation by `d`
      set O : Set SurfaceAmbient :=
        {r | a + w + d < r.1 ∧ r.1 < R + d ∧ -B < r.2.1 ∧ r.2.1 < B}
      have hO : IsOpen O := by
        have he : O = Ioo (a + w + d) (R + d) ×ˢ (Ioo (-B) B ×ˢ univ) := by
          ext r
          simp [O, and_assoc]
        exact he ▸ isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
      have hshift : ∀ r ∈ O, e.symm r = (r.1 - d, r.2) := by
        rintro r ⟨hr₁, hr₂, hr₃, hr₄⟩
        have hχr : χ r.2.1 = d := hχm _ ⟨hr₃.le, hr₄.le⟩
        have : θ.symm (r.1, r.2.1) = (r.1 - d, r.2.1) := by
          rw [θ.symm_apply_eq, hθmove _ (by simp only; linarith) (by simp only; linarith)]
          simp [hχr]
        simp [hesymm, this]
      have hA := SignedSubmanifold.agreeOn_transport_translate he he'
        (T.toSubmanifold.translate c) d hO hshift
      rw [SignedSubmanifold.translate_translate] at hA
      refine hA q ⟨?_, by linarith, by linarith, by linarith⟩
      simp only [a, w]
      linarith
  have hV₂' : SignedSubmanifold.AgreeOn (aboveHeight k₁) V
      (T.toSubmanifold.translate (c + d)) := by
    refine hV₂ ▸ (h₂.transport e he he').mono fun q hq => ?_
    show k₁ < (e.symm q).1
    by_contra hc
    rw [hesymm] at hc
    have hfixq := hlow' q (Or.inr (by simp only [a]; linarith [not_lt.1 hc]))
    rw [hesymm] at hfixq
    have := congrArg Prod.fst hfixq
    simp only [aboveHeight, mem_ofPred_eq] at hq
    simp only at this
    linarith
  have hT'' : SignedSubmanifold.AgreeOn (belowHeight a) (T.toSubmanifold.translate (c + d))
      N.toSubmanifold.cylinder := by
    have := (hT.translate d).mono (U' := belowHeight a) fun r hr => by
      simp only [belowHeight, mem_ofPred_eq, a] at hr ⊢
      linarith
    rwa [SignedSubmanifold.translate_translate,
      SignedSubmanifold.hasSign_translate_cylinder] at this
  have hVU : V = U'.toSubmanifold :=
    eq_of_shift (by simp only [a]; linarith) hk' hS hS' hT'' hT' hV₁ hV₂' h₁' h₂'
  refine ⟨max (B + 1) (max |a| |R'|), ?_⟩
  rw [← hVU]
  refine SignedSubmanifold.isDiffeomorphicRel_transport he he' _ fun q hq => ?_
  have hθq : θ (q.1, q.2.1) = (q.1, q.2.1) := by
    refine hθfix _ ?_
    rcases hq with h | h
    · rcases le_total 0 q.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact hhigh _ (by
          have := (le_abs_self R').trans ((le_max_right |a| |R'|).trans (le_max_right (B + 1) _))
          simp only; linarith)
      · rw [abs_of_nonpos h0] at h
        exact hlow _ (by
          have := (neg_le_abs a).trans ((le_max_left |a| |R'|).trans (le_max_right (B + 1) _))
          simp only; linarith)
    · refine hfix _ ?_
      rcases le_total 0 q.2.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact hχr _ (by simp only; linarith [le_max_left (B + 1) (max |a| |R'|)])
      · rw [abs_of_nonpos h0] at h
        exact hχl _ (by simp only; linarith [le_max_left (B + 1) (max |a| |R'|)])
  simp [e, planeProd_apply, hθq]

/-- Any two vertical composites of a pair are equivalent. -/
theorem IsVertComp.isEquivalent_of_same (h : IsVertComp S T U) (h' : IsVertComp S T U') :
    IsEquivalent U U' := by
  obtain ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩ := h
  obtain ⟨c', k₁', k₂', hk', hS', hT', h₁', h₂'⟩ := h'
  rcases le_total c c' with hc | hc
  · obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ c' = c + d := ⟨c' - c, by linarith, by ring⟩
    exact isEquivalent_of_shift_add hd hk hk' hS hS' hT hT' h₁ h₂ h₁' h₂'
  · obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ c = c' + d := ⟨c - c', by linarith, by ring⟩
    exact isEquivalent_equivalence.symm
      (isEquivalent_of_shift_add hd hk' hk hS' hS hT' hT h₁' h₂' h₁ h₂)

/-- Vertical composites of equivalent pairs are equivalent. -/
theorem IsVertComp.isEquivalent (h : IsVertComp S T U) (h' : IsVertComp S' T' U')
    (hS : IsEquivalent S S') (hT : IsEquivalent T T') : IsEquivalent U U' := by
  obtain ⟨R, hSS⟩ := hS
  obtain ⟨R', hTT⟩ := hT
  obtain ⟨b, hb⟩ := S.exists_above
  obtain ⟨b', hb'⟩ := S'.exists_above
  obtain ⟨a, ha⟩ := T.exists_below
  obtain ⟨a', ha'⟩ := T'.exists_below
  set k₁ := max (max b b') R
  set k₂ := k₁ + 1
  set c := k₂ + max (max (-a) (-a')) R'
  have hb₁ : b ≤ k₁ ∧ b' ≤ k₁ ∧ R ≤ k₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hc : k₂ ≤ a + c ∧ k₂ ≤ a' + c ∧ R' ≤ c - k₂ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_max_left (max (-a) (-a')) R', le_max_right (max (-a) (-a')) R',
        le_max_left (-a) (-a'), le_max_right (-a) (-a')]
  have hS₁ : SignedSubmanifold.AgreeOn (aboveHeight k₁) S.toSubmanifold
      N.toSubmanifold.cylinder := hb.mono fun q (hq : k₁ < q.1) => hb₁.1.trans_lt hq
  have hS₁' : SignedSubmanifold.AgreeOn (aboveHeight k₁) S'.toSubmanifold
      N.toSubmanifold.cylinder := hb'.mono fun q (hq : k₁ < q.1) => hb₁.2.1.trans_lt hq
  have hT₁ := (agreeOn_translate_below ha c).mono
    fun q (hq : q.1 < k₂) => hq.trans_le hc.1
  have hT₁' := (agreeOn_translate_below ha' c).mono
    fun q (hq : q.1 < k₂) => hq.trans_le hc.2.1
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue_heights S T (lt_add_one k₁) hS₁ hT₁
  obtain ⟨W', hW₁', hW₂'⟩ := exists_glue_heights S' T' (lt_add_one k₁) hS₁' hT₁'
  have e₁ : IsEquivalent U W :=
    h.isEquivalent_of_same ⟨c, k₁, k₂, lt_add_one k₁, hS₁, hT₁, hW₁, hW₂⟩
  have e₂ : IsEquivalent W' U' :=
    IsVertComp.isEquivalent_of_same ⟨c, k₁, k₂, lt_add_one k₁, hS₁', hT₁', hW₁', hW₂'⟩ h'
  refine isEquivalent_equivalence.trans e₁ (isEquivalent_equivalence.trans ?_ e₂)
  have hB := hTT.transport (e := (Homeomorph.addRight c).prodCongr (Homeomorph.refl _))
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have htr : ∀ A : SignedSubmanifold ε 2 SurfaceAmbient,
      A.transport ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _))
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd) = A.translate c := fun A =>
    SignedSubmanifold.eq_of_agreeOn_univ
      (SignedSubmanifold.agreeOn_transport_translate _ _ A c isOpen_univ
        fun q _ => by simp [sub_eq_add_neg, Prod.ext_iff, Homeomorph.addRight])
  rw [htr, htr] at hB
  refine ⟨max R (R' + |c|), SignedSubmanifold.IsDiffeomorphicRel.of_cut continuous_fst
    (lt_add_one k₁) hW₁ hW₁' hW₂ hW₂' (hSS.mono ?_) (hB.mono ?_)⟩
  · rintro q (hq | hq)
    · exact exterior_anti (le_max_left _ _) hq
    · exact Or.inl (hb₁.2.2.trans_lt ((hq : k₁ < q.1).trans_le (le_abs_self _)))
  · rintro q (hq | hq)
    · rcases hq with hq | hq
      · refine Or.inl ?_
        have hle := (le_max_right R (R' + |c|)).trans_lt hq
        have := abs_sub_abs_le_abs_sub q.1 c
        simp only [Homeomorph.prodCongr_symm, Homeomorph.addRight_symm, Homeomorph.refl_symm,
          Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.coe_addRight]
        rw [← sub_eq_add_neg]
        linarith
      · exact Or.inr (((le_add_of_nonneg_right (abs_nonneg c)).trans
          (le_max_right _ _)).trans_lt hq)
    · refine Or.inl ?_
      have hq' : q.1 < k₂ := hq
      simp only [Homeomorph.prodCongr_symm, Homeomorph.addRight_symm, Homeomorph.refl_symm,
        Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.coe_addRight]
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith [hc.2.2]

end TwoBordism

/-- Vertical composition of 2-morphisms: the class of a vertical composite of representatives.

-/
def TwoCell.vcomp (x : TwoCell M N) (y : TwoCell N P) : TwoCell M P :=
  TwoCell.mk (TwoBordism.exists_isVertComp x.exists_rep.choose y.exists_rep.choose).choose

/-- Vertical composition is computed by any composite of any representatives. -/
theorem TwoCell.vcomp_mk {S : TwoBordism M N} {T : TwoBordism N P} {U : TwoBordism M P}
    (h : S.IsVertComp T U) : (TwoCell.mk S).vcomp (TwoCell.mk T) = TwoCell.mk U :=
  TwoCell.mk_eq_mk_iff.2 (TwoBordism.IsVertComp.isEquivalent
    (TwoBordism.exists_isVertComp _ _).choose_spec h
    (TwoCell.mk_eq_mk_iff.1 (TwoCell.mk S).exists_rep.choose_spec)
    (TwoCell.mk_eq_mk_iff.1 (TwoCell.mk T).exists_rep.choose_spec))

end Canon
