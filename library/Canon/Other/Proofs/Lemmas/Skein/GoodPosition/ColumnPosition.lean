import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.LevelInvariance
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SharedPoints
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Tangles of a relation at admissible levels

Tangles that agree outside a column are slid at once in slabs that miss the column: they stay
agreeing outside it, with the column and the signed ends unchanged, and all of them become
admissible at common levels.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {n m : ℕ} {b : ι → LevelBand F}

omit [T2Space F] in
/-- A tangle has a good slab system between any two vectors of levels. -/
lemma SlabSystem.exists_within [Finite ι] {γ : Strands F n m} (hT : IsTangle γ) {A B : ι → ℝ}
    (hAB : ∀ e, A e < B e) :
    ∃ S : SlabSystem b, ∀ e, (S.slab e).IsGood γ ∧
      (S.slab e).region ⊆ (b e).strip (A e) (B e) ∧ (S.slab e).centre ∈ Ioo (A e) (B e) := by
  choose r hr hrt using fun e => exists_isTransverseAt hT (b e)
    (isOpen_Ioo (a := A e) (b := B e)) (nonempty_Ioo.2 (hAB e))
  choose D hband hcentre hwidth hgood using fun e => exists_slab (U := (univ : Set ℝ))
    isOpen_univ (G := fun c (q : ℝ × ℝ) => γ c q.2) hT.contMDiffOn_family (fun _ _ => hT)
    (mem_univ (0 : ℝ)) (hrt e) (ε := min (r e - A e) (B e - r e))
    (lt_min (sub_pos.2 (hr e).1) (sub_pos.2 (hr e).2))
  refine ⟨⟨D, hband⟩, fun e => ⟨(hgood e).self_of_nhds, ?_, ?_⟩⟩
  · show (D e).band.strip _ _ ⊆ _
    rw [hband e]
    have h1 := (hwidth e).trans (min_le_left _ _)
    have h2 := (hwidth e).trans (min_le_right _ _)
    exact (b e).strip_mono (by linarith [hcentre e]) (by linarith [hcentre e])
  · show (D e).centre ∈ _
    rw [hcentre e]
    exact hr e

variable {κ : Type*} [Finite κ] {D : κ → Slab F}

omit [T2Space F] in
/-- The signed ends of a tangle do not move when it is slid. -/
lemma statedEnds_slideTangle (hD : Pairwise (Disjoint on fun k => (D k).region))
    (α : StatedTangle F) (hg : ∀ k, (D k).IsGood α.strands) {l : κ → ℝ}
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) :
    (slideTangle hD α.isTangle_strands hg l hl α.state).statedEnds = α.statedEnds := by
  refine congrArg range (funext fun p => Prod.ext ?_ rfl)
  have hb := α.isTangleBand.end_boundary p.1 p.2
  show (slideStrand D l (α.arc p.1) (endTime p.2)).proj = (α.arc p.1 (endTime p.2)).proj
  rw [slideStrand_of_notMem fun k hk => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((D k).band.isInteriorPoint ((D k).band.strip_subset_range _ _ hk)) hb]

variable (hb : Pairwise (Disjoint on fun e => (b e).range)) [Finite ι]
include hb

/-- Tangles that agree outside a column are moved by isotopy to ones that agree outside it and are
admissible at common levels between `A` and `B`, for strips there that miss the column. -/
theorem exists_admissible_position {A B : ι → ℝ} (hAB : ∀ e, A e < B e) {O : Set F}
    (hO : IsOpen O) (hABO : ∀ e, (b e).strip (A e) (B e) ⊆ O) {π : EuclideanSpace ℝ (Fin 3) → F}
    {box : Set (EuclideanSpace ℝ (Fin 3))} (hπO : ∀ p ∈ box, π p ∉ O) {c r : ℝ}
    {K : Set (FramedPoint F)} (hcol : IsColumn π box c r K) {E : Set ((F × ℝ) × ℤˣ)}
    {J : Type*} [Nonempty J] {α : J → StatedTangle F} {S : J → Set (EuclideanSpace ℝ (Fin 3))}
    {e : J → Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    (h : ∀ j, AgreesInColumn π box c r K E (S j) (e j) (α j)) :
    ∃ (K' : Set (FramedPoint F)) (lev : ι → ℝ) (β : J → StatedTangle F),
      (∀ i, lev i ∈ Ioo (A i) (B i)) ∧ IsColumn π box c r K' ∧
      (∀ x, IsHeightGap x c r K → IsHeightGap x c r K') ∧
      ∀ j, (α j).IsIsotopic (β j) ∧ AgreesInColumn π box c r K' E (S j) (e j) (β j) ∧
        IsAdmissible b lev (β j).strands := by
  set j₀ := Classical.arbitrary J
  obtain ⟨D, hD⟩ := SlabSystem.exists_within (b := b) (α j₀).isTangle_strands hAB
  have hgood₀ : ∀ i, (D.slab i).IsGood (α j₀).strands := fun i => (hD i).1
  have hDO : ∀ i, (D.slab i).region ⊆ O := fun i => (hD i).2.1.trans (hABO i)
  have hdis := D.disjoint_region hb
  have hpiece : ∀ j, ∀ q ∈ columnPiece π c r (S j ∩ box), q.proj.1 ∉ O := by
    rintro j _ ⟨p, hp, rfl⟩
    exact hπO p hp.2
  have hout : ∀ j, ∀ q : FramedPoint F, q.proj.1 ∈ O → (q ∈ (α j).support ↔ q ∈ K) :=
    fun j q hq => by
      rw [(h j).1]
      exact ⟨fun h' => h'.resolve_right fun hp => hpiece j q hp hq, .inl⟩
  have hsub : ∀ i j, ∀ d, ∀ t ∈ times d, ((α i).strands d t).proj.1 ∈ O →
      ∃ c, ∃ s ∈ times c, (α j).strands c s = (α i).strands d t := fun i j d t ht hq =>
    (α j).toTangle.mem_support_iff_strands.1 ((hout j _ hq).2 ((hout i _ hq).1
      ((α i).toTangle.mem_support_iff_strands.2 ⟨d, t, ht, rfl⟩)))
  have hgood : ∀ j i, (D.slab i).IsGood (α j).strands := fun j i =>
    (hgood₀ i).of_shared (α j₀).isTangle_strands (α j).isTangle_strands hO (hDO i) (hsub j j₀)
  set β : J → StatedTangle F := fun j =>
    slideTangle hdis (α j).isTangle_strands (hgood j) (fun _ => 1) one_fraction_mem (α j).state
  set R : Set (FramedPoint F) := {q | ∃ i, q.proj.1 ∈ (D.slab i).region}
  set K' := K \ R ∪ (β j₀).support ∩ R
  have hRO : ∀ q ∈ R, q.proj.1 ∈ O := fun q ⟨i, hi⟩ => hDO i hi
  have hslide : ∀ j d, ∀ t ∈ times d, (((α j).strands d t ∈ R ↔
      slideStrands D.slab (fun _ => 1) (α j).strands d t ∈ R) ∧
      ((α j).strands d t ∉ R → slideStrands D.slab (fun _ => 1) (α j).strands d t =
        (α j).strands d t)) := fun j d t ht =>
    ⟨exists_congr fun i => (slide_mem_region_iff hdis (hgood j) ht i).symm,
      fun hn => slideStrand_of_notMem (not_exists.1 hn)⟩
  have hmem : ∀ j q, q ∈ (β j).support ↔ ∃ d, ∃ t ∈ times d,
      slideStrands D.slab (fun _ => 1) (α j).strands d t = q := fun j q => by
    rw [(β j).toTangle.mem_support_iff_strands]
    simp only [β, slideTangle, StatedTangle.strands_ofStrands]
    rfl
  have hshare : ∀ i j, ∀ q ∈ R, q ∈ (β i).support → q ∈ (β j).support := fun i j q hq hqi => by
    obtain ⟨d, t, ht, rfl⟩ := (hmem i q).1 hqi
    obtain ⟨k, hk⟩ := (hslide i d t ht).1.2 hq
    obtain ⟨c', s, hs, e⟩ := slideStrands_eq_of_shared hdis (hgood j) (α j).isTangle_strands
      (α i).isTangle_strands hO hDO (hsub i j) (fun _ => (1 : ℝ)) ht hk
    exact (hmem j _).2 ⟨c', s, hs, e⟩
  have hsupp : ∀ j, (β j).support = K' ∪ columnPiece π c r (S j ∩ box) := fun j => by
    ext q
    by_cases hq : q ∈ R
    · simp only [K', mem_union, Set.mem_sdiff, hq, not_true_eq_false, and_false, false_or,
        mem_inter_iff, and_true]
      exact ⟨fun h' => .inl (hshare j j₀ q hq h'), fun h' => h'.elim (hshare j₀ j q hq)
        fun hp => absurd (hRO q hq) (hpiece j q hp)⟩
    · simp only [K', mem_union, Set.mem_sdiff, hq, not_false_eq_true, and_true, mem_inter_iff,
        and_false, or_false]
      rw [← mem_union, ← (h j).1, (α j).toTangle.mem_support_iff_strands, hmem]
      refine exists_congr fun d => exists_congr fun t => and_congr_right fun ht => ?_
      obtain ⟨h1, h2⟩ := hslide j d t ht
      exact ⟨fun e => (h2 fun hn => hq (e ▸ h1.1 hn)).symm.trans e,
        fun e => (h2 fun hn => hq (e ▸ hn)).trans e⟩
  refine ⟨K', D.levels, β, fun i => (hD i).2.2, ?_, fun x hx k hk hs => ?_, fun j =>
    ⟨isIsotopic_slideTangle hdis (α j) (hgood j) _ _, ⟨hsupp j, ?_⟩, ?_⟩⟩
  · refine ⟨hcol.1, hcol.2.1, hcol.2.2.1, disjoint_left.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    rcases hq with ⟨hqK, -⟩ | ⟨-, hqR⟩
    · exact disjoint_left.1 hcol.2.2.2 ⟨q, hqK, rfl⟩ ⟨p, hp, e⟩
    · exact hπO p hp (by
        rw [show π p = q.proj.1 from congrArg Prod.fst e]
        exact hRO q hqR)
  · rcases hk with ⟨hkK, -⟩ | ⟨-, i, hi⟩
    · exact hx k hkK hs
    · exact absurd (connectedComponentIn_subset _ _ hs)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((D.slab i).band.isInteriorPoint ((D.slab i).band.strip_subset_range _ _ hi)))
  · rw [statedEnds_slideTangle hdis (α j) (hgood j)]
    exact (h j).2
  · simp only [β, slideTangle, StatedTangle.strands_ofStrands]
    exact D.isAdmissible_slide hb (α j).isTangle_strands (hgood j) fun _ => rfl

omit hb [Finite ι] [T2Space F] in
/-- A model in a column only depends on the chart on the box. -/
lemma AgreesInColumn.congr_box {π π' : EuclideanSpace ℝ (Fin 3) → F}
    {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ} {K : Set (FramedPoint F)}
    {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α : StatedTangle F}
    (h : AgreesInColumn π box c r K E S e α) (hπ : EqOn π π' box) (he : ∀ q ∈ e, q.1 ∈ box) :
    AgreesInColumn π' box c r K E S e α := by
  refine ⟨h.1.trans (congrArg _ (image_congr fun p hp => ?_)),
    h.2.trans (congrArg _ (image_congr fun q hq => ?_))⟩
  · exact framedPoint_ext (Prod.ext (hπ hp.2) rfl) rfl
  · exact Prod.ext (Prod.ext (hπ (he q hq)) rfl) rfl

omit hb [Finite ι] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Being a column only depends on the chart on the box. -/
lemma IsColumn.congr_box {π π' : EuclideanSpace ℝ (Fin 3) → F}
    {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ} {K : Set (FramedPoint F)}
    (h : IsColumn π box c r K) (hπ : EqOn π π' box) : IsColumn π' box c r K := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [show column π' c r '' box = column π c r '' box from
    image_congr fun p hp => Prod.ext (hπ hp).symm rfl]
  exact h.2.2.2

/-- Tangles that agree outside a column whose closure misses the strips `|level| ≤ ε` are moved by
isotopy to ones that agree outside it and are admissible at the zero levels. -/
theorem exists_zero_position {ε : ι → ℝ} (hε : ∀ e, 0 < ε e) {O : Set F} (hO : IsOpen O)
    (hεO : ∀ e, (b e).strip (-ε e) (ε e) ⊆ O) {π : EuclideanSpace ℝ (Fin 3) → F}
    {box : Set (EuclideanSpace ℝ (Fin 3))} (hπO : ∀ p ∈ box, π p ∉ O) {c r : ℝ}
    {K : Set (FramedPoint F)} (hcol : IsColumn π box c r K) {E : Set ((F × ℝ) × ℤˣ)}
    {J : Type*} [Nonempty J] {α : J → StatedTangle F} {S : J → Set (EuclideanSpace ℝ (Fin 3))}
    {e : J → Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} (he : ∀ j, ∀ q ∈ e j, q.1 ∈ box)
    (h : ∀ j, AgreesInColumn π box c r K E (S j) (e j) (α j)) :
    ∃ (K' : Set (FramedPoint F)) (E' : Set ((F × ℝ) × ℤˣ)) (β : J → StatedTangle F),
      IsColumn π box c r K' ∧ (∀ x ∉ O, IsHeightGap x c r K → IsHeightGap x c r K') ∧
      ∀ j, (α j).IsIsotopic (β j) ∧ AgreesInColumn π box c r K' E' (S j) (e j) (β j) ∧
        IsAdmissible b (fun _ => 0) (β j).strands := by
  choose δ hδ hδε hshift using fun i => LevelShift.exists_shift_near (hε i)
  obtain ⟨K', lev, β, hlev, hcol', hgap, hβ⟩ := exists_admissible_position hb
    (A := fun i => -δ i) (B := δ) (fun i => by linarith [hδ i]) hO
    (fun i => ((b i).strip_mono (by linarith [hδε i]) (hδε i)).trans (hεO i)) hπO hcol h
  choose σ hσ hlo hup using fun i => hshift i (lev i) (abs_le.2 ⟨(hlev i).1.le, (hlev i).2.le⟩)
  set Φ := bandsDiffeomorph hb σ
  have hfix : ∀ x ∉ O, Φ x = x := fun x hx =>
    bandsMap_eq_self hb (fun i => (σ i).eq_self) fun i hi =>
      hx (hεO i ((b i).strip_mono (hlo i) (hup i) hi))
  have hπΦ : EqOn (Φ ∘ π) π box := fun p hp => hfix _ (hπO p hp)
  refine ⟨_, _, fun j => (β j).map Φ, (hcol'.map Φ).congr_box hπΦ, fun x hx hg => ?_, fun j =>
    ⟨.trans _ _ _ (hβ j).1 (isIsotopic_map hb σ (β j)), ((hβ j).2.1.map Φ).congr_box hπΦ (he j),
      ?_⟩⟩
  · have := (hgap x hg).map Φ
    rwa [hfix x hx] at this
  · simpa only [hσ] using isAdmissible_map hb σ (hβ j).2.2

end Canon.Skein

end
