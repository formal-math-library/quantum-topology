import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleMeridian
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.ArcWinding
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.ModelTangency
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.Models

/-!
# Windings along two links that differ in a zone

Two links of one local relation, one with one component more than the other, have equal signed
sums of windings for every function with a logarithm on the zone where they differ.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.LinkingForm

open FrameParity

/-- The signed sums of windings along two links agree for all functions with a logarithm on `Q`. -/
def Relates (Q : Set E3) (L L' : FramedLink (𝓡 3) E3) (s : Fin L.numComponents → ℤˣ)
    (t : Fin L'.numComponents → ℤˣ) : Prop :=
  ∀ {h Λ : E3 → ℂ} (k : Fin L.numComponents → ℤ) (l : Fin L'.numComponents → ℤ),
    ContinuousOn Λ Q → (∀ x ∈ Q, Complex.exp (Λ x) = h x) →
    (∀ i, HasLogShift (fun u => h (L.curve i u)) (k i)) →
    (∀ j, HasLogShift (fun u => h (L'.curve j u)) (l j)) →
    ∑ i, (s i : ℤ) * k i = ∑ j, (t j : ℤ) * l j

lemma Relates.symm {Q : Set E3} {L L' : FramedLink (𝓡 3) E3} {s : Fin L.numComponents → ℤˣ}
    {t : Fin L'.numComponents → ℤˣ} (h : Relates Q L L' s t) : Relates Q L' L t s :=
  fun k l hΛ he hk hl => (h l k hΛ he hl hk).symm

lemma isSimpleLoop_range {L : FramedLink (𝓡 3) E3} {i j : Fin L.numComponents}
    (h : range (L.curve i) = range (L.curve j)) : i = j := by
  by_contra hne
  exact (L.disjoint_range_curve hne).notMem_of_mem_left (mem_range_self 0) (h ▸ mem_range_self 0)

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)}
  {Q S S' : Set E3} {L L' : FramedLink (𝓡 3) E3} {α β α' β' : C(ℝ, E3)}

lemma image_diff_zone (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (hm : IsZoneModel Q S α β) :
    L.image \ φ '' Q = Bundle.TotalSpace.proj '' K ∪ φ '' axesOutside := by
  have hQ : φ '' Q ⊆ φ '' modelBox :=
    image_mono (hm.zone.2.1.trans (slab_subset_innerWindow.trans innerWindow_subset_modelBox))
  rw [image_of_agreesWith h, union_sdiff_distrib, (h.1.mono_right hQ).sdiff_eq_left, ← hm.diff,
    image_sdiff hφ.1.injective]

lemma image_arc_subset (h : AgreesWith φ K S L) (hφ : IsPositiveEmbedding o φ)
    (hS : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1) :
    φ '' (α '' Icc 0 1) ⊆ L.image ∧ φ '' (β '' Icc 0 1) ⊆ L.image := by
  have key : ∀ γ : C(ℝ, E3), γ '' Ioo 0 1 ⊆ S ∩ modelBox → φ '' (γ '' Icc 0 1) ⊆ L.image := by
    intro γ hγ
    rw [image_image, ← closure_Ioo (zero_ne_one (α := ℝ))]
    refine (image_closure_subset_closure_image (hφ.1.continuous.comp γ.continuous)).trans
      (closure_minimal ?_ (isClosed_image L))
    rintro _ ⟨u, hu, rfl⟩
    rw [image_of_agreesWith h]
    exact .inr ⟨_, hγ (mem_image_of_mem γ hu), rfl⟩
  exact ⟨key α (hS ▸ subset_union_left), key β (hS ▸ subset_union_right)⟩

lemma preimage_zone (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (hm : IsZoneModel Q S α β) {q : E3} (hq : q ∈ Q) (hL : φ q ∈ L.image) :
    q ∈ α '' Icc (1 / 8) (7 / 8) ∨ q ∈ β '' Icc (1 / 8) (7 / 8) := by
  have hbox := innerWindow_subset_modelBox (slab_subset_innerWindow (hm.zone.2.1 hq))
  rcases (hm.inter_modelBox ▸ ⟨mem_piece_of_mem hφ h hbox hL, hbox⟩ :
      q ∈ α '' Ioo 0 1 ∪ β '' Ioo 0 1) with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
  · exact .inl ⟨u, (hm.mem_left u).1 hq, rfl⟩
  · exact .inr ⟨u, (hm.mem_right u).1 hq, rfl⟩

/-- The components through a zone are those of the two arcs, and each of two such components
crosses it in one piece. -/
lemma exists_zone_components (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (hm : IsZoneModel Q S α β) :
    ∃ io iu, (∀ i, (range (L.curve i) ∩ φ '' Q).Nonempty ↔ i = io ∨ i = iu) ∧
      ¬ range (L.curve io) ⊆ φ '' Q ∧ ¬ range (L.curve iu) ⊆ φ '' Q ∧
      (io ≠ iu → IsConnected (range (L.curve io) ∩ φ '' Q) ∧
        IsConnected (range (L.curve iu) ∩ φ '' Q)) := by
  obtain ⟨hα, hβ⟩ := image_arc_subset h hφ hm.inter_modelBox
  have hc : ∀ γ : C(ℝ, E3), IsPreconnected (φ '' (γ '' Icc 0 1)) := fun γ =>
    (isPreconnected_Icc.image γ γ.continuous.continuousOn).image φ hφ.1.continuous.continuousOn
  obtain ⟨io, hio⟩ := exists_component L (((nonempty_Icc.2 zero_le_one).image α).image φ) (hc α) hα
  obtain ⟨iu, hiu⟩ := exists_component L (((nonempty_Icc.2 zero_le_one).image β).image φ) (hc β) hβ
  have h8 : Icc (1 / 8 : ℝ) (7 / 8) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 8 : ℝ) (7 / 8) := by norm_num
  have h0 : (0 : ℝ) ∉ Icc (1 / 8 : ℝ) (7 / 8) := by norm_num
  refine ⟨io, iu, fun i => ⟨?_, ?_⟩, fun hsub => ?_, fun hsub => ?_, fun hne => ⟨?_, ?_⟩⟩
  · rintro ⟨_, hx, q, hq, rfl⟩
    by_contra hno
    push Not at hno
    rcases preimage_zone hφ h hm hq (L.image_eq_iUnion ▸ mem_iUnion.2 ⟨i, hx⟩) with hq' | hq'
    · exact (L.disjoint_range_curve hno.1).notMem_of_mem_left hx
        (hio (mem_image_of_mem φ (image_mono h8 hq')))
    · exact (L.disjoint_range_curve hno.2).notMem_of_mem_left hx
        (hiu (mem_image_of_mem φ (image_mono h8 hq')))
  · rintro (rfl | rfl)
    · exact ⟨_, hio (mem_image_of_mem φ (mem_image_of_mem α (h8 hhalf))),
        mem_image_of_mem φ ((hm.mem_left _).2 hhalf)⟩
    · exact ⟨_, hiu (mem_image_of_mem φ (mem_image_of_mem β (h8 hhalf))),
        mem_image_of_mem φ ((hm.mem_right _).2 hhalf)⟩
  · obtain ⟨q, hq, e⟩ := hsub (hio (mem_image_of_mem φ (mem_image_of_mem α
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1))))
    exact h0 ((hm.mem_left 0).1 (hφ.1.injective e ▸ hq))
  · obtain ⟨q, hq, e⟩ := hsub (hiu (mem_image_of_mem φ (mem_image_of_mem β
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1))))
    exact h0 ((hm.mem_right 0).1 (hφ.1.injective e ▸ hq))
  all_goals
    have hpiece : ∀ {γ : C(ℝ, E3)}, (∀ u, γ u ∈ Q ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)) →
        IsConnected (φ '' (γ '' Icc (1 / 8) (7 / 8))) := fun {γ} _ =>
      ((isConnected_Icc (by norm_num)).image γ γ.continuous.continuousOn).image φ
        hφ.1.continuous.continuousOn
  · convert hpiece hm.mem_left using 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hx, q, hq, rfl⟩
      refine (preimage_zone hφ h hm hq (L.image_eq_iUnion ▸ mem_iUnion.2 ⟨io, hx⟩)).elim
        (mem_image_of_mem φ) fun hq' => ?_
      exact absurd (hiu (mem_image_of_mem φ (image_mono h8 hq')))
        ((L.disjoint_range_curve hne).notMem_of_mem_left hx)
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨hio (mem_image_of_mem φ (mem_image_of_mem α (h8 hu))),
        mem_image_of_mem φ ((hm.mem_left u).2 hu)⟩
  · convert hpiece hm.mem_right using 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hx, q, hq, rfl⟩
      refine (preimage_zone hφ h hm hq (L.image_eq_iUnion ▸ mem_iUnion.2 ⟨iu, hx⟩)).symm.elim
        (mem_image_of_mem φ) fun hq' => ?_
      exact absurd (hio (mem_image_of_mem φ (image_mono h8 hq')))
        ((L.disjoint_range_curve hne.symm).notMem_of_mem_left hx)
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨hiu (mem_image_of_mem φ (mem_image_of_mem β (h8 hu))),
        mem_image_of_mem φ ((hm.mem_right u).2 hu)⟩

/-- Components missing the zone are shared, up to their directions. -/
lemma exists_common_component (himg : L.image \ φ '' Q = L'.image \ φ '' Q)
    {i : Fin L.numComponents} (hi : ¬ (range (L.curve i) ∩ φ '' Q).Nonempty) :
    ∃ j, range (L'.curve j) = range (L.curve i) := by
  have hsub : range (L.curve i) ⊆ L'.image \ φ '' Q := fun x hx =>
    himg ▸ ⟨L.image_eq_iUnion ▸ mem_iUnion.2 ⟨i, hx⟩, fun hq => hi ⟨x, hx, hq⟩⟩
  obtain ⟨j, hj⟩ := exists_component L' (range_nonempty _)
    (isConnected_range (contDiff_curve L i).continuous).isPreconnected
    (hsub.trans sdiff_subset)
  exact ⟨j, ((range_eq_and_loopValue_eq (ρ := (1 : FundamentalGroup E3 0 →* Unit))
    (τ := fun _ => ()) ⟨fun _ _ => rfl, fun _ => rfl⟩ hj).1).symm⟩

/-- If one link has a component more than the other, their signed sums of windings agree. -/
theorem exists_relates (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (h' : AgreesWith φ K S' L') (hm : IsZoneModel Q S α β) (hm' : IsZoneModel Q S' α' β')
    (hn : L.numComponents = L'.numComponents + 1) :
    ∃ s t, Relates (φ '' Q) L L' s t := by
  classical
  have himg : L.image \ φ '' Q = L'.image \ φ '' Q := by
    rw [image_diff_zone hφ h hm, image_diff_zone hφ h' hm']
  obtain ⟨io, iu, hmeet, hout₁, hout₂, hconn⟩ := exists_zone_components hφ h hm
  obtain ⟨jo, ju, hmeet', -, -, -⟩ := exists_zone_components hφ h' hm'
  -- the shared components
  choose e he using fun i : {i // ¬ (i = io ∨ i = iu)} =>
    exists_common_component himg (mt (hmeet i.1).1 i.2)
  have hemap : ∀ i, ¬ (e i = jo ∨ e i = ju) := fun i hj => i.2 ((hmeet i.1).1 (by
    rw [← he i]; exact (hmeet' (e i)).2 hj))
  let E : {i // ¬ (i = io ∨ i = iu)} ≃ {j // ¬ (j = jo ∨ j = ju)} := Equiv.ofBijective
    (fun i => ⟨e i, hemap i⟩) ⟨fun a b hab => Subtype.ext (isSimpleLoop_range (by
      rw [← he a, ← he b, show e a = e b from congrArg Subtype.val hab])), fun j => by
      obtain ⟨i, hi⟩ := exists_common_component himg.symm (mt (hmeet' j.1).1 j.2)
      have hno : ¬ (i = io ∨ i = iu) := fun hi' => j.2 ((hmeet' j.1).1 (by
        rw [← hi]; exact (hmeet i).2 hi'))
      exact ⟨⟨i, hno⟩, Subtype.ext (isSimpleLoop_range ((he ⟨i, hno⟩).trans hi))⟩⟩
  have hcount : L.numComponents + ({jo, ju} : Finset _).card =
      L'.numComponents + ({io, iu} : Finset _).card := by
    have c₁ := Fintype.card_congr E
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at c₁
    simp only [Fintype.card_fin] at c₁
    have e₁ : Fintype.card {i // i = io ∨ i = iu} = ({io, iu} : Finset _).card := by
      rw [Fintype.card_subtype]; congr 1; ext; simp
    have e₂ : Fintype.card {j // j = jo ∨ j = ju} = ({jo, ju} : Finset _).card := by
      rw [Fintype.card_subtype]; congr 1; ext; simp
    have b₁ := Finset.card_le_univ ({io, iu} : Finset _)
    have b₂ := Finset.card_le_univ ({jo, ju} : Finset _)
    rw [e₁, e₂] at c₁
    simp only [Fintype.card_fin] at b₁ b₂
    omega
  have hne : io ≠ iu := fun he' => by
    subst he'
    have := Finset.card_pos.2 (⟨jo, by simp⟩ : ({jo, ju} : Finset _).Nonempty)
    simp at hcount
    omega
  obtain rfl : jo = ju := by
    by_contra hne'
    rw [Finset.card_pair hne, Finset.card_pair hne'] at hcount
    omega
  -- the band sum and the directions of the shared components
  have hout : range (L'.curve jo) \ φ '' Q =
      (range (L.curve io) ∪ range (L.curve iu)) \ φ '' Q := by
    ext x
    constructor
    · rintro ⟨hx, hxQ⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (L.image_eq_iUnion ▸
        (himg.symm ▸ ⟨L'.image_eq_iUnion ▸ mem_iUnion.2 ⟨jo, hx⟩, hxQ⟩ :
          x ∈ L.image \ φ '' Q).1)
      refine ⟨?_, hxQ⟩
      by_contra hno
      have hi : ¬ (i = io ∨ i = iu) := fun hi => hno (hi.imp (fun e' => by rwa [e'] at hxi) fun e' => by rwa [e'] at hxi)
      exact (L'.disjoint_range_curve fun e' => hemap ⟨i, hi⟩ (.inl e')).notMem_of_mem_left
        ((he ⟨i, hi⟩).symm ▸ hxi) hx
    · rintro ⟨hx, hxQ⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.1 (L'.image_eq_iUnion ▸ (himg ▸ ⟨L.image_eq_iUnion ▸
        (hx.elim (fun hx => mem_iUnion.2 ⟨io, hx⟩) fun hx => mem_iUnion.2 ⟨iu, hx⟩), hxQ⟩ :
          x ∈ L'.image \ φ '' Q).1)
      refine ⟨?_, hxQ⟩
      rcases eq_or_ne j jo with rfl | hj
      · exact hxj
      obtain ⟨⟨i, hi⟩, hij⟩ := E.surjective ⟨j, fun h' => hj (h'.elim id id)⟩
      have hxi : x ∈ range (L.curve i) := by
        rw [← he ⟨i, hi⟩, show e ⟨i, hi⟩ = j from congrArg Subtype.val hij]; exact hxj
      push Not at hi
      rcases hx with hx | hx
      · exact absurd hx ((L.disjoint_range_curve hi.1).notMem_of_mem_left hxi)
      · exact absurd hx ((L.disjoint_range_curve hi.2).notMem_of_mem_left hxi)
  obtain ⟨s₁, s₂, hs⟩ := exists_eq_add_of_bandSum (isSimpleLoop_curve L io)
    (isSimpleLoop_curve L iu) (isSimpleLoop_curve L' jo)
    (hm.zone.2.2.image hφ.1.continuous).isClosed (L.disjoint_range_curve hne) (hconn hne).1
    (hconn hne).2 hout₁ hout₂ hout
  choose u d hu husm hd hshift using fun i : {i // ¬ (i = io ∨ i = iu)} =>
    L.exists_reparam i.1 (e i) (he i).ge
  let δ : {i // ¬ (i = io ∨ i = iu)} → ℤˣ := fun i => if d i = 1 then 1 else -1
  let s : Fin L.numComponents → ℤˣ := fun i =>
    if hi : i = io ∨ i = iu then (if i = io then s₁ else s₂) else δ ⟨i, hi⟩
  refine ⟨s, fun _ => 1, fun {h Λ} k l hΛ heΛ hk hl => ?_⟩
  have hband := hs hΛ heΛ (hk io) (hk iu) (hl jo)
  have hcommon : ∀ i : {i // ¬ (i = io ∨ i = iu)}, k i.1 = (δ i : ℤ) * l (e i) := fun i => by
    have hσ : ∀ t, u i (t + 1) = u i t + ((δ i : ℤ) : ℝ) := fun t => by
      rw [hshift i t]
      rcases hd i with ⟨h1, -⟩ | ⟨h1, -⟩ <;> norm_num [δ, h1]
    exact (hk i.1).unique (((hl (e i)).comp_lift (husm i).continuous hσ).congr fun t => by
      rw [hu i t])
  have split₁ := Fintype.sum_subtype_add_sum_subtype (fun i => i = io ∨ i = iu)
    fun i => (s i : ℤ) * k i
  have split₂ := Fintype.sum_subtype_add_sum_subtype (fun j => j = jo ∨ j = jo) l
  have two : ∑ i : {i // i = io ∨ i = iu}, (s i.1 : ℤ) * k i.1 =
      (s io : ℤ) * k io + (s iu : ℤ) * k iu := by
    rw [← Finset.sum_subtype {io, iu} (by simp) (fun i => (s i : ℤ) * k i), Finset.sum_pair hne]
  have one : ∑ j : {j // j = jo ∨ j = jo}, l j.1 = l jo := by
    rw [← Finset.sum_subtype {jo} (by simp) l, Finset.sum_singleton]
  have rest : ∑ i : {i // ¬ (i = io ∨ i = iu)}, (s i.1 : ℤ) * k i.1 =
      ∑ j : {j // ¬ (j = jo ∨ j = jo)}, l j.1 := Fintype.sum_equiv E _ _ fun i => by
    rw [hcommon i, show s i.1 = δ i from dif_neg i.2, ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
    rfl
  simp only [Units.val_one, one_mul]
  rw [← split₁, ← split₂, two, one, rest, hband,
    show s io = s₁ by simp [s], show s iu = s₂ by simp [s, hne.symm]]

end Canon.Skein.LinkingForm

end
