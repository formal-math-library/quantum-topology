import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabPicture
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Drawing

/-!
# An isotopy of the part of a diagram in a slab

A smooth family, or an isotopy, of a diagram lifts to every diagram that holds a copy of it in a
slab.

## Main results

* `Canon.SkeinDiagram.IsSlabCopy.exists_isPictureFamily`.
* `Canon.SkeinDiagram.IsSlabCopy.exists_isotopic`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Z' : SkeinObject V I S} {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A diagram moved in a slab by a family is a diagram between the same objects, with the pieces
of that time. -/
lemma exists_slabMember {T : SkeinDiagram X Y}
    {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
    {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
    {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ} {δ : ℝ} {U : SkeinDiagram X' Z'}
    (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
    (hn : IsHeightParametrised edge δ) (s : ℝ) :
    ∃ U₁ : SkeinDiagram X' Z', U₁.picture = slabPicture hf h hn s ∧
      U₁.graph.HasPieces U.graph (fun i t => slabBand hf U a b (Sum.inl i) (s, t))
        (fun i t => slabBand hf U a b (Sum.inr i) (s, t))
        fun c p => slabCoupon hf U a b c (s, p) := by
  let P₀ : RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
    ⟨U.graph.numLoops, U.graph.numEdges, U.graph.numCoupons, U.graph.loop, U.graph.edge,
      U.graph.coupon, U.graph.loopColour, U.graph.edgeColour, U.graph.label⟩
  refine ⟨⟨(isValid_slabPieces hf h hn s).toGraph, fun i b₀ e he => ?_,
    exists_collar_slabPieces hf h hn s⟩, rfl, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  change Fin U.graph.numEdges at i
  have hi : ((b₀ : ℕ) : ℝ) ∈ U.graph.domain (Sum.inr i) := arcEnd_mem_Icc b₀
  have hfree := (isValid_slabPieces hf h hn s).not_isAttached he
  obtain ⟨k, hk⟩ := (U.graph.not_isAttached_iff (P := P₀) (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) i b₀).1 fun ⟨x, hx⟩ =>
      hfree ⟨x, (slabBand_eq_slabCoupon_iff hf h hi x.1
        ((U.graph.label x.1).portPoint_mem x.2) s).2 hx⟩
  have hU := U.free_end i b₀ k hk
  have hout : (U.graph.curve (Sum.inr i) ((b₀ : ℕ) : ℝ)).2 ∉ Ioo a b := fun hm => by
    have hm1 : a < (U.graph.edge i ((b₀ : ℕ) : ℝ)).proj.2 := hm.1
    have hm2 : (U.graph.edge i ((b₀ : ℕ) : ℝ)).proj.2 < b := hm.2
    rcases hU with h' | h' <;> rw [h'] at hm1 hm2 <;> linarith [h.nonneg, h.le_one]
  rcases slabBand_cases hf h hi s with ⟨hm, -⟩ | ⟨-, hb⟩
  · exact absurd hm hout
  · show (slabBand hf U a b (Sum.inr i) (s, _)).proj.2 = 0 ∨
      (slabBand hf U a b (Sum.inr i) (s, _)).proj.2 = 1
    rw [hb]
    exact hU

omit [FiniteDimensional ℝ E] in
/-- A smooth family lifts to a diagram with a copy of its first member in a slab, fixed outside;
in the slab its pictures are those of the family at a change of time. -/
theorem IsSlabCopy.exists_isPictureFamily {T T₁ : SkeinDiagram X Y} {U : SkeinDiagram X' Z'}
    {P : ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)}
    (hP : IsPictureFamily X Y P) (h₀ : P 0 = T.picture) (h₁ : P 1 = T₁.picture)
    (h : IsSlabCopy U T a b) :
    ∃ (U₁ : SkeinDiagram X' Z')
      (R : ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)),
      IsPictureFamily X' Z' R ∧ R 0 = U.picture ∧ R 1 = U₁.picture ∧ IsSlabCopy U₁ T₁ a b ∧
      ∀ s, (R s).restrict {z | z.2 ∈ Icc a b} =
          (P (Real.smoothTransition s)).map (slabScale a b) ∧
        (R s).restrict {z | z.2 ∉ Ioo a b} = U.picture.restrict {z | z.2 ∉ Ioo a b} := by
  obtain ⟨T₀, loop₀, edge₀, coupon₀, hf₀, hP⟩ := hP
  obtain ⟨loop, edge, coupon, hf, δ, hn, hpic⟩ := hf₀.exists_normal
  have hm : ∀ s, (hf.member s).picture = P (Real.smoothTransition s) := fun s =>
    (hpic s).trans (hP _ _ (hf₀.hasPieces_member _))
  have hU : IsSlabCopy U (hf.member 0) a b :=
    ⟨h.nonneg, h.lt, h.le_one,
      by rw [h.picture_eq, hm, Real.smoothTransition.zero, h₀], h.below, h.above⟩
  choose W hW hWp using exists_slabMember hf hU hn
  have hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      slabCoupon hf U a b c (0, p) = U.graph.coupon c p := fun c p hp => by
    rcases slabCoupon_cases hf hU c with ⟨c₀, -, hU', hc⟩ | ⟨-, hc⟩
    · exact (hc (0, p)).trans (hU' p hp).symm
    · exact hc (0, p)
  have hfam : IsDiagramFamily U (fun i p => slabBand hf U a b (Sum.inl i) p)
      (fun i p => slabBand hf U a b (Sum.inr i) p) (fun c p => slabCoupon hf U a b c p) := by
    refine ⟨fun i => contMDiffOn_univ.1 ?_, fun i => contMDiffOn_slabBand hf hU hn (Sum.inr i),
      fun c => ?_, fun s => ⟨W s, hWp s⟩⟩
    · rw [← univ_prod_univ]
      exact contMDiffOn_slabBand hf hU hn (Sum.inl i)
    · rcases slabCoupon_cases hf hU c with ⟨c₀, -, -, hc⟩ | ⟨-, hc⟩
      · exact (contMDiff_slabScale.comp (hf.smooth_coupon c₀)).congr hc
      · exact ((U.graph.smooth_coupon c).comp contDiff_snd.contMDiff).congr hc
  have hout := restrict_compl_slabPieces hf hU hn 1
  rw [← hW 1] at hout
  have hsame : ∀ d ∈ (W 1).picture.ribbons, d.framed.proj.2 ∉ Ioo a b → d ∈ U.picture.ribbons :=
    fun d hd hh => by
      have hm : d ∈ ((W 1).picture.restrict {z | z.2 ∉ Ioo a b}).ribbons := ⟨hd, hh⟩
      rw [hout] at hm
      exact hm.1
  refine ⟨W 1, fun s => (W s).picture,
    ⟨U, _, _, _, hfam, fun s U' hU' => (hfam.picture_eq hU').trans (hfam.picture_eq (hWp s)).symm⟩,
    (hfam.picture_eq (hWp 0)).trans (hfam.picture_member_zero
      (fun i t => slabBand_zero hf hU (mem_univ t))
      (fun i t ht => slabBand_zero hf hU (show t ∈ U.graph.domain (Sum.inr i) from ht)) hc),
    rfl, ⟨h.nonneg, h.lt, h.le_one, ?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · rw [hW 1, restrict_slabPieces hf hU hn 1, hm, Real.smoothTransition.one, h₁]
  · obtain ⟨ε, hε, hX⟩ := h.below
    exact ⟨ε, hε, fun d hd hh =>
      hX d (hsame d hd fun hm => absurd hh.2 (not_le.2 hm.1)) hh⟩
  · obtain ⟨ε, hε, hY⟩ := h.above
    exact ⟨ε, hε, fun d hd hh =>
      hY d (hsame d hd fun hm => absurd hh.1 (not_le.2 hm.2)) hh⟩
  · show (W s).picture.restrict _ = _
    rw [hW s, restrict_slabPieces hf hU hn s, hm]
  · show (W s).picture.restrict _ = _
    rw [hW s, restrict_compl_slabPieces hf hU hn s]

omit [FiniteDimensional ℝ E] in
/-- A step of isotopy lifts to a diagram with a copy in a slab. -/
lemma IsSlabCopy.exists_isotopic_step {T T₁ : SkeinDiagram X Y} {U : SkeinDiagram X' Z'}
    (hstep : T.IsotopyStep T₁) (h : IsSlabCopy U T a b) :
    ∃ U₁ : SkeinDiagram X' Z', U.IsIsotopic U₁ ∧ IsSlabCopy U₁ T₁ a b ∧
      U₁.picture.restrict {z | z.2 ∉ Ioo a b} = U.picture.restrict {z | z.2 ∉ Ioo a b} := by
  obtain ⟨P, hP, h₀, h₁⟩ := hstep.exists_isPictureFamily
  obtain ⟨U₁, R, hR, hR₀, hR₁, hcopy, hr⟩ := h.exists_isPictureFamily hP h₀ h₁
  exact ⟨U₁, hR.isIsotopic hR₀.symm hR₁.symm, hcopy, hR₁ ▸ (hr 1).2⟩

omit [FiniteDimensional ℝ E] in
/-- An isotopy of a diagram lifts to every diagram with a copy of it in a slab, fixed outside. -/
theorem IsSlabCopy.exists_isotopic {T T₁ : SkeinDiagram X Y} {U : SkeinDiagram X' Z'}
    (hiso : T.IsIsotopic T₁) (h : IsSlabCopy U T a b) :
    ∃ U₁ : SkeinDiagram X' Z', U.IsIsotopic U₁ ∧ IsSlabCopy U₁ T₁ a b ∧
      U₁.picture.restrict {z | z.2 ∉ Ioo a b} = U.picture.restrict {z | z.2 ∉ Ioo a b} := by
  suffices key : (∀ U : SkeinDiagram X' Z', IsSlabCopy U T a b →
      ∃ U₁ : SkeinDiagram X' Z', U.IsIsotopic U₁ ∧ IsSlabCopy U₁ T₁ a b ∧
        U₁.picture.restrict {z | z.2 ∉ Ioo a b} = U.picture.restrict {z | z.2 ∉ Ioo a b}) ∧
      ∀ U : SkeinDiagram X' Z', IsSlabCopy U T₁ a b →
      ∃ U₁ : SkeinDiagram X' Z', U.IsIsotopic U₁ ∧ IsSlabCopy U₁ T a b ∧
        U₁.picture.restrict {z | z.2 ∉ Ioo a b} = U.picture.restrict {z | z.2 ∉ Ioo a b} from
    key.1 U h
  clear h U
  induction hiso with
  | rel T₂ T₃ hs =>
    exact ⟨fun U hU => hU.exists_isotopic_step hs, fun U hU => hU.exists_isotopic_step hs.symm⟩
  | refl T₂ =>
    exact ⟨fun U hU => ⟨U, .refl _, hU, rfl⟩, fun U hU => ⟨U, .refl _, hU, rfl⟩⟩
  | symm T₂ T₃ _ ih => exact ⟨ih.2, ih.1⟩
  | trans T₂ T₃ T₄ _ _ ih₁ ih₂ =>
    refine ⟨fun U hU => ?_, fun U hU => ?_⟩
    · obtain ⟨U₁, g₁, k₁, e₁⟩ := ih₁.1 U hU
      obtain ⟨U₂, g₂, k₂, e₂⟩ := ih₂.1 U₁ k₁
      exact ⟨U₂, g₁.trans _ _ _ g₂, k₂, e₂.trans e₁⟩
    · obtain ⟨U₁, g₁, k₁, e₁⟩ := ih₂.2 U hU
      obtain ⟨U₂, g₂, k₂, e₂⟩ := ih₁.2 U₁ k₁
      exact ⟨U₂, g₁.trans _ _ _ g₂, k₂, e₂.trans e₁⟩

end Canon.SkeinDiagram

end
