import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateLinks
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Body
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Lift
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Pieces
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Probes and low links in the thickening

The upper drawings with meridians give links of the open thickening in the body of the probes.
Each lower drawing moves into any neighbourhood of the spine, and beside every probe it keeps its
class: it falls to the flat drawing and is squeezed to the spine, off the body all the time.
-/

noncomputable section

open Set Function Bundle Real
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c : ℝ}

/-- The drawings lie in the open thickening. -/
theorem proj_diagramSupport_subset_region (hc : Γ.IsNarrow c) {ν r : ℝ} (hν : |ν| ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (D : Γ.Diagram a) :
    TotalSpace.proj '' Γ.diagramSupport c ν r D ⊆ Γ.region := by
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz
  · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨-, hy, h0, hz'⟩ := Γ.strandPoint_spec hc hν hr x ht
    have hl := (Γ.endLeg_spec hc x).1
    have hH := pillowHeight_mem hc.pos hν hr hl 1
    have hw := Γ.width_pos
    refine .inr (mem_iUnion.2 ⟨x.1.1, _, ⟨h0.trans_lt (by norm_num), ?_, ?_⟩, rfl⟩) <;>
      refine lt_of_mul_lt_mul_left ?_ hw.le <;>
      rw [mul_one, ← abs_of_pos hw, ← abs_mul, abs_of_pos hw]
    · rw [hy, abs_abs]
      linarith [hc.le_width]
    · rw [hz', abs_of_nonneg hH.1]
      linarith [hc.le_width, hH.2]
  · obtain ⟨⟨v, i⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
    exact .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2
      ((Γ.pillowArc_row_inChannel hc hν hr v i _ ht rfl).1.trans_lt (by norm_num)), rfl⟩)

/-- The meridians lie in the open thickening. -/
theorem proj_meridianSupport_subset_region (hc : 0 < c) (hcw : 32 * c ≤ Γ.width)
    (m : Γ.Edge → ℕ) : TotalSpace.proj '' Γ.meridianSupport c m ⊆ Γ.region := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, t, -, rfl⟩ := mem_iUnion.1 hz
  exact .inr (mem_iUnion.2 ⟨x.1, _, Γ.meridianPoint_mem_openSlab hc hcw m x t, rfl⟩)

/-- The points of a probe lie in the body of the probes. -/
theorem proj_probeSupport (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ)
    (D : Γ.Diagram a) : TotalSpace.proj '' Γ.probeSupport c m D ⊆ Γ.probeBody c := by
  rw [probeSupport, image_union]
  exact union_subset (Γ.proj_diagramSupport_upper hc D) (Γ.proj_meridianSupport hc.pos hcw m)

/-- The pieces of a probe: those of the upper drawing, whatever the parameter, and the
meridians. -/
theorem exists_probeFamily (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ)
    (D : Γ.Diagram a) : ∃ (succ : Equiv.Perm (Γ.StrandEnd a ⊕ Σ e, Fin (m e)))
      (P : Γ.StrandEnd a ⊕ (Σ e, Fin (m e)) → ℝ × ℝ → TangentBundle I M),
      IsPieceFamily succ P ∧ (∀ s, ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1 = Γ.probeSupport c m D) ∧
      ∀ p, (∃ x : Γ.StrandEnd a, ∀ z, P p z = Γ.strandPiece c 1 1 x z.2) ∨
        (∃ x, ∀ z, P p z = Γ.arcPiece c 1 1 D x z.2) ∨
        ∃ x, ∀ z, P p z = Γ.meridianPiece c m x z.2 := by
  obtain ⟨succ, P, hP, hs, hcase⟩ := Γ.exists_pieceFamily (a := a) hc (abs_one (α := ℝ))
    (r := fun _ => 1) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) D
  refine ⟨succ.sumCongr 1, Sum.elim P fun x z => Γ.meridianPiece c m x z.2,
    hP.sum (Γ.isPieceFamily_meridian hc.pos hcw m) fun s p q σ hσ τ hτ h => ?_, fun s => ?_,
    fun p => ?_⟩
  · -- a meridian is nowhere in the drawing
    have hw := Γ.width_pos
    have hmem : Γ.meridianPoint c m q τ ∈ closedSlab :=
      have h := Γ.meridianPoint_mem_openSlab hc.pos hcw m q τ
      ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hlev : |Γ.meridianPoint c m q τ 0 - 3 / 4| ≤ 1 / 8 := by
      have h1 : ((q.2 : ℝ) + 1) / ((m q.1 : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (q.2 : ℝ) + 1 ≤ m q.1 := by exact_mod_cast q.2.isLt
        linarith
      have h2 : (0 : ℝ) < ((q.2 : ℝ) + 1) / ((m q.1 : ℝ) + 1) := by positivity
      simp [meridianPoint, meridianLevel, abs_le]
      constructor <;> linarith
    have hfar : 36 * c ^ 2 = Γ.sectionDist c (Γ.meridianPoint c m q τ) := by
      simp [sectionDist, meridianPoint]
      field_simp
      linear_combination (-(2304 : ℝ) * c ^ 2) * Real.sin_sq_add_cos_sq (2 * π * τ)
    rcases hcase p with hp | hp <;> simp only [hp] at h
    · obtain ⟨hsl, hy, -, hz⟩ :=
        Γ.strandPoint_spec hc (abs_one (α := ℝ)).le ⟨zero_le_one, le_rfl⟩ p (Ico_subset_Icc_self hσ)
      have h' : Γ.tube p.1.1 (Γ.strandPoint c 1 1 p σ) =
          Γ.tube q.1 (Γ.meridianPoint c m q τ) := h
      have he : p.1.1 = q.1 := by
        by_contra hne
        exact (Γ.disjoint_tube _ _ hne).le_bot ⟨⟨_, hsl, rfl⟩, _, hmem, h'.symm⟩
      rw [he] at h'
      rw [← (Γ.isPositiveEmbedding_tube q.1).1.injective h', sectionDist, hy, hz, sq_abs] at hfar
      have hl := (Γ.endLeg_spec hc p).1
      have hH := pillowHeight_mem hc.pos (abs_one (α := ℝ)).le
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hl 1
      nlinarith [hH.1, hH.2, sq_abs (Γ.endLeg c p).2, abs_nonneg (Γ.endLeg c p).2, hc.pos]
    · obtain ⟨-, -, -, -, -, -, hn⟩ := Γ.pillowArc_row_spec hc (abs_one (α := ℝ)).le
        ⟨zero_le_one, le_rfl⟩ (Γ.rowPlace p).1 (Γ.rowPlace p).2 _ (Ico_subset_Icc_self hσ) rfl rfl
      exact Γ.not_abs_sub_le_of_ball_eq_tube hn hmem h hlev
  · rw [Set.iUnion_sum]
    exact congrArg₂ (· ∪ ·) (hs s) rfl
  · rcases p with p | p
    · rcases hcase p with hp | hp
      exacts [.inl ⟨p, hp⟩, .inr (.inl ⟨_, hp⟩)]
    · exact .inr (.inr ⟨p, fun _ => rfl⟩)

/-- A probe is a link of the thickening, which varies at most at the rate of its pieces. -/
theorem exists_probeLink (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ)
    (D : Γ.Diagram a) : ∃ L : FramedLink I Γ.regionOpens,
      (pieceLink L).support = Γ.probeSupport c m D ∧
      ∀ (g : M → ℝ) (B : ℝ), 0 ≤ B → (∀ τ ∈ Ico (0 : ℝ) 1,
        (∀ x : Γ.StrandEnd a, |deriv (fun u => g (Γ.strandPiece c 1 1 x u).proj) τ| ≤ B) ∧
        (∀ x, |deriv (fun u => g (Γ.arcPiece c 1 1 D x u).proj) τ| ≤ B) ∧
        ∀ x, |deriv (fun u => g (Γ.meridianPiece c m x u).proj) τ| ≤ B) →
        (pieceLink L).variation g ≤ (Fintype.card (Γ.StrandEnd a) + ∑ e, m e : ℕ) * B := by
  obtain ⟨succ, P, hP, hs, hcase⟩ := Γ.exists_probeFamily hc hcw m D
  obtain ⟨L, hL, -, hvar⟩ := hP.exists_pieceLink (U := Γ.regionOpens) fun p s τ hτ => by
    have hmem : P p (s, τ) ∈ Γ.probeSupport c m D :=
      hs s ▸ mem_iUnion.2 ⟨p, τ, hτ, rfl⟩
    rcases hmem with h | h
    · exact Γ.proj_diagramSupport_subset_region hc (abs_one (α := ℝ)).le ⟨zero_le_one, le_rfl⟩ D
        (mem_image_of_mem _ h)
    · exact Γ.proj_meridianSupport_subset_region hc.pos hcw m (mem_image_of_mem _ h)
  refine ⟨L 0, (hL 0).trans (hs 0), fun g B hB0 hB =>
    (hvar 0 g B (fun p τ hτ => ?_) hB0).trans_eq ?_⟩
  · rcases hcase p with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp only [hx]
    exacts [(hB τ hτ).1 x, (hB τ hτ).2.1 x, (hB τ hτ).2.2 x]
  · simp [Nat.card_eq_fintype_card]

/-- A lower drawing moves into any neighbourhood of the spine off the body of the probes, and
beside every probe the class of the lower drawing is kept. -/
theorem exists_lowLink [T2Space M] (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {W : Set M}
    (hW : IsOpen W) (hsW : Γ.spine ⊆ W) (D : Γ.Diagram a) :
    ∃ b : FramedLink I Γ.regionOpens, (pieceLink b).image ⊆ W ∧
      Disjoint (pieceLink b).image (Γ.probeBody c) ∧
      ∀ (m : Γ.Edge → ℕ) {a' : Γ.Edge → ℕ} (D' : Γ.Diagram a') (l : FramedLink I Γ.regionOpens),
        (pieceLink l).support = Γ.probeSupport c m D' → ∀ hd : Disjoint l.image b.image,
          ∃ F : FramedLink I Γ.regionOpens,
            (pieceLink F).support = Γ.diagramSupport c (-1) 1 D ∪ Γ.diagramSupport c 1 1 D' ∪
              Γ.meridianSupport c m ∧
            (l.union b hd).IsIsotopic F := by
  set r : ℝ → ℝ := fun s => 1 - smoothTransition s with hr_def
  have hrs : ContDiff ℝ ∞ r := by fun_prop
  have hr : ∀ s, r s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [smoothTransition.le_one s], by linarith [smoothTransition.nonneg s]⟩
  have hr0 : r 0 = 1 ∧ r 1 = 0 := by
    simp [hr_def, smoothTransition.zero, smoothTransition.one]
  have hν : |(-1 : ℝ)| = 1 := by simp
  obtain ⟨succ, P, hP, hs, -⟩ := Γ.exists_pieceFamily (a := a) hc hν hrs hr D
  have hPin : ∀ p s, ∀ τ ∈ Icc (0 : ℝ) 1, (P p (s, τ)).proj ∈
      TotalSpace.proj '' Γ.diagramSupport c (-1) (r s) D :=
    fun p s τ hτ => mem_image_of_mem _ (hs s ▸ mem_iUnion.2 ⟨p, τ, hτ, rfl⟩)
  obtain ⟨low, hlow, -, -⟩ := hP.exists_pieceLink (U := Γ.regionOpens) fun p s τ hτ =>
    Γ.proj_diagramSupport_subset_region hc hν.le (hr s) D (hPin p s τ hτ)
  have hflat : (pieceLink (low 1)).image ⊆ Γ.lowFlatSet c (c / 2) := by
    rw [FramedLink.image, hlow, hs, hr0.2]
    exact (Γ.proj_diagramSupport_flat hc hν.le D).trans
      (flatSet_subset_lowFlatSet (by linarith [hc.pos]))
  obtain ⟨k, hk, hki, hkm, hk0, hkQ⟩ := Γ.exists_squeeze_low hc (η := c / 2) (by linarith [hc.pos])
    (by linarith [hc.pos, hc.le_width, Γ.width_pos]) (Γ.isCompact_probeBody c)
    (Γ.disjoint_probeBody_lowFlatSet hc le_rfl) hW hsW
  have hks : ∀ s, ContMDiff I I ∞ (k s) := fun s =>
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have hval : ∀ L : FramedLink I Γ.regionOpens, ∀ x ∈ L.image, (x : M) ∈ (pieceLink L).image :=
    fun L x hx => by rw [pieceLink, FramedLink.image_map]; exact mem_image_of_mem _ hx
  refine ⟨(low 1).map (hks 1) (hki 1) (hkm 1), ?_, ?_, fun m _ D' l hl hd => ?_⟩
  · rw [pieceLink, FramedLink.image_map, FramedLink.image_map]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hkQ x (hflat (hval _ x hx))).2
  · rw [pieceLink, FramedLink.image_map, FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hkQ x (hflat (hval _ x hx))).1 1
  have hlbody : ∀ x ∈ l.image, (x : M) ∈ Γ.probeBody c := fun x hx => by
    obtain ⟨z, hz, e⟩ := hval l x hx
    rw [hl] at hz
    exact e ▸ Γ.proj_probeSupport hc hcw m D' (mem_image_of_mem _ hz)
  -- fall to the flat drawing beside the probe
  obtain ⟨succ', P', hP', hs', -⟩ := Γ.exists_probeFamily hc hcw m D'
  have hsum := hP.sum hP' fun s p q σ hσ τ hτ h =>
    (Γ.proj_diagramSupport_lower hc (hr s) D).le_bot
      ⟨hPin p s σ (Ico_subset_Icc_self hσ), h ▸ Γ.proj_probeSupport hc hcw m D'
        (mem_image_of_mem _ (hs' s ▸ mem_iUnion.2 ⟨q, τ, Ico_subset_Icc_self hτ, rfl⟩))⟩
  obtain ⟨both, hboth, hbothIso, -⟩ := hsum.exists_pieceLink (U := Γ.regionOpens) fun p s τ hτ => by
    rcases p with p | p
    · exact Γ.proj_diagramSupport_subset_region hc hν.le (hr s) D (hPin p s τ hτ)
    · have hmem : P' p (s, τ) ∈ Γ.probeSupport c m D' := hs' s ▸ mem_iUnion.2 ⟨p, τ, hτ, rfl⟩
      rcases hmem with h | h
      · exact Γ.proj_diagramSupport_subset_region hc (abs_one (α := ℝ)).le ⟨zero_le_one, le_rfl⟩
          D' (mem_image_of_mem _ h)
      · exact Γ.proj_meridianSupport_subset_region hc.pos hcw m (mem_image_of_mem _ h)
  have hbs : ∀ s, (pieceLink (both s)).support =
      Γ.diagramSupport c (-1) (r s) D ∪ Γ.probeSupport c m D' := fun s => by
    rw [hboth, Set.iUnion_sum]
    exact congrArg₂ (· ∪ ·) (hs s) (hs' s)
  have hdl : Disjoint l.image (low 1).image := Set.disjoint_left.2 fun x hx hx' =>
    (Γ.disjoint_probeBody_lowFlatSet hc (le_refl (c / 2))).le_bot
      ⟨hlbody x hx, hflat (hval _ x hx')⟩
  refine ⟨both 0, by rw [hbs, hr0.1, probeSupport, union_assoc], ?_⟩
  -- squeeze beside the probe
  have hsq := l.isIsotopic_union_families (low 1) (g := fun _ => id) (g' := k) contMDiff_snd hk
    (fun _ => injective_id) hki (fun _ x => by rw [mfderiv_id]; exact fun _ _ h => h) hkm
    (fun s => by
      rw [image_id, Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      exact (hkQ y (hflat (hval _ y hy))).1 s (hlbody _ hx))
    (f₀ := id) (f₁ := id) rfl rfl hk0 rfl (hf₀ := contMDiff_id) (hi₀ := injective_id)
    (hd₀ := fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (hf₁ := contMDiff_id)
    (hi₁ := injective_id) (hd₁ := fun x => by rw [mfderiv_id]; exact fun _ _ h => h)
    (hf₀' := contMDiff_id) (hi₀' := injective_id)
    (hd₀' := fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (hf₁' := hks 1) (hi₁' := hki 1)
    (hd₁' := hkm 1)
    (by rw [FramedLink.image_map, FramedLink.image_map, image_id, image_id]; exact hdl)
    (by rw [FramedLink.image_map, image_id]; exact hd)
  refine .trans _ _ _ (.trans _ _ _ ?_ (.trans _ _ _ (.symm _ _ hsq) ?_))
    (.symm _ _ (hbothIso inferInstance))
  · exact FramedLink.isIsotopic_of_support_eq (by
      rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map,
        FramedLink.support_map, tangentMap_id, image_id])
  · refine FramedLink.isIsotopic_of_support_eq ?_
    have hv : Injective (tangentMap I I (Subtype.val : Γ.regionOpens → M)) :=
      injective_tangentMap Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold Γ.regionOpens)
    refine hv.image_injective ?_
    show _ = tangentMap I I (Subtype.val : Γ.regionOpens → M) '' (both 1).support
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map, tangentMap_id,
      image_id, image_id, image_union, ← FramedLink.support_map l contMDiff_subtype_val
        Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold Γ.regionOpens),
      ← FramedLink.support_map (low 1) contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold Γ.regionOpens),
      ← FramedLink.support_map (both 1) contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold Γ.regionOpens)]
    show (pieceLink l).support ∪ (pieceLink (low 1)).support = (pieceLink (both 1)).support
    rw [hl, hlow, hbs, hs, union_comm]

end Canon.Skein.GraphModel

end
