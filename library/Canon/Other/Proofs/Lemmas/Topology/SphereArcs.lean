import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Canon.Other.Proofs.Lemmas.Topology.Plane.ArcStraightening

/-!
# Arcs across the regions of a closed set of the sphere

An arc of the two-sphere that meets a closed set only in its two ends lies in one region of the
set and cuts it into at most two, each with the whole arc in its closure. The region stays
connected if the ends lie in separated parts of the set, and it splits if a connected part of the
set joins them.

## Main results

* `Canon.Sphere2.mem_connectedComponentIn_compl_union`: Janiszewski's first theorem on the sphere.
* `Canon.Sphere2.isPreconnected_compl_arc`: an arc does not separate the sphere.
* `Canon.Sphere2.exists_chord_sides`: the two sides of a chord.
* `Canon.Sphere2.IsChord.joined_of_separated`: a chord between separated parts separates nothing.
* `Canon.Sphere2.IsChord.sides_ne`: a chord with joined ends separates its two sides.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon.Sphere2

/-- An open set of the sphere that contains a point contains one different from two given
points. -/
theorem exists_mem_ne {U : Set Sphere2} (hU : IsOpen U) {a : Sphere2} (ha : a ∈ U)
    (b c : Sphere2) : ∃ v ∈ U, v ≠ b ∧ v ≠ c := by
  by_contra! hne
  set e := complexChart (-a) with he
  have has : a ∈ e.source := by
    rw [he, complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ a
  have hfin : (e '' (U ∩ e.source)).Finite :=
    Set.Finite.subset (Set.toFinite {e b, e c}) <| by
      rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
      by_cases hxb : x = b
      · exact Or.inl (by rw [hxb])
      · exact Or.inr (by rw [hne x hx hxb]; rfl)
  exact infinite_of_mem_nhds (e a)
    ((e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right).mem_nhds
      (mem_image_of_mem e ⟨ha, has⟩)) hfin

/-- **Janiszewski's first theorem** on the sphere: closed sets with connected intersection, neither
of which separates two points, do not separate them together. -/
theorem mem_connectedComponentIn_compl_union {A B : Set Sphere2} (hA : IsClosed A)
    (hB : IsClosed B) (hI : IsPreconnected (A ∩ B)) {a b : Sphere2}
    (ha : a ∈ connectedComponentIn Aᶜ b) (ha' : a ∈ connectedComponentIn Bᶜ b) :
    a ∈ connectedComponentIn (A ∪ B)ᶜ b := by
  have hbA : b ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨a, ha⟩
  have hbB : b ∈ Bᶜ := connectedComponentIn_nonempty_iff.1 ⟨a, ha'⟩
  have hb : b ∈ (A ∪ B)ᶜ := by rw [compl_union]; exact ⟨hbA, hbB⟩
  obtain ⟨v, hv, hva, hvb⟩ := exists_mem_ne (hA.union hB).isOpen_compl hb a b
  set φ := complexChart v with hφ
  have hs : ∀ {C : Set Sphere2}, v ∉ C → C ⊆ φ.source := fun hC x hx => by
    rw [hφ, complexChart_source]; exact fun h => hC ((mem_singleton_iff.1 h) ▸ hx)
  have hvA : v ∉ A := fun h => hv (Or.inl h)
  have hvB : v ∉ B := fun h => hv (Or.inr h)
  have hmove : ∀ {C : Set Sphere2}, IsClosed C → v ∉ C → a ∈ connectedComponentIn Cᶜ b →
      φ a ∈ connectedComponentIn (φ '' C)ᶜ (φ b) := fun {C} hC hvC h => by
    have hbC : b ∈ Cᶜ := connectedComponentIn_nonempty_iff.1 ⟨a, h⟩
    have hpre := isPreconnected_diff_singleton hC.isOpen_compl.connectedComponentIn
      (isPreconnected_connectedComponentIn (x := b)) v
    rw [compl_image_complexChart hvC]
    refine (hpre.image φ (φ.continuousOn.mono fun x hx => ?_)).subset_connectedComponentIn
      (mem_image_of_mem φ ⟨mem_connectedComponentIn hbC, hvb.symm⟩)
      (image_mono (sdiff_le_sdiff_right (connectedComponentIn_subset _ _)))
      (mem_image_of_mem φ ⟨h, hva.symm⟩)
    rw [hφ, complexChart_source]; exact hx.2
  have hc : ∀ {C : Set Sphere2}, IsClosed C → v ∉ C → IsCompact (φ '' C) := fun hC hvC =>
    hC.isCompact.image_of_continuousOn (φ.continuousOn.mono (hs hvC))
  have hplane := Canon.mem_connectedComponentIn_compl_union (hc hA hvA) (hc hB hvB)
    (by rw [← φ.injOn.image_inter (hs hvA) (hs hvB)]
        exact hI.image _ (φ.continuousOn.mono (inter_subset_left.trans (hs hvA))))
    (hmove hA hvA ha) (hmove hB hvB ha')
  rw [← image_union, compl_image_complexChart hv] at hplane
  have hsub : φ.symm '' connectedComponentIn (φ '' ((A ∪ B)ᶜ \ {v})) (φ b) ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ hz
    rw [φ.left_inv (by rw [hφ, complexChart_source]; exact hx.2)]
    exact hx.1
  have hsa : a ∈ φ.source := by rw [hφ, complexChart_source]; exact hva.symm
  have hsb : b ∈ φ.source := by rw [hφ, complexChart_source]; exact hvb.symm
  exact ((isPreconnected_connectedComponentIn).image _ (φ.continuousOn_symm.mono
    (by rw [hφ, complexChart_target]; exact subset_univ _))).subset_connectedComponentIn
      ⟨φ b, mem_connectedComponentIn
        (mem_image_of_mem φ (show b ∈ (A ∪ B)ᶜ \ {v} from ⟨hb, hvb.symm⟩)), φ.left_inv hsb⟩ hsub
      ⟨φ a, hplane, φ.left_inv hsa⟩

/-- The part of a connected open set near its complement, if that is connected, is joined off a
closed subset of the set. -/
theorem exists_isPreconnected_inter_of_isPreconnected_compl {R C : Set Sphere2} (hR : IsOpen R)
    (hRp : IsPreconnected R) (hRc : IsPreconnected Rᶜ) (hC : IsClosed C) (hCR : C ⊆ R) :
    ∃ W, IsOpen W ∧ Rᶜ ⊆ W ∧ Disjoint W C ∧ IsPreconnected (W ∩ R) := by
  rcases Rᶜ.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · exact ⟨∅, isOpen_empty, he.le, empty_disjoint C, by simpa using isPreconnected_empty⟩
  set W := connectedComponentIn Cᶜ v with hW
  refine ⟨W, hC.isOpen_compl.connectedComponentIn,
    hRc.subset_connectedComponentIn hv (compl_subset_compl.2 hCR),
    disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx,
    isPreconnected_of_forall_pair fun a ha b hb => ?_⟩
  have hb' : b ∈ (Rᶜ ∪ C)ᶜ := fun h =>
    h.elim (· hb.2) (connectedComponentIn_subset _ _ hb.1)
  refine ⟨connectedComponentIn (Rᶜ ∪ C)ᶜ b, fun x hx => ?_, ?_, mem_connectedComponentIn hb',
    isPreconnected_connectedComponentIn⟩
  · refine ⟨?_, not_not.1 fun h => connectedComponentIn_subset _ _ hx (Or.inl h)⟩
    rw [hW, connectedComponentIn_eq hb.1]
    exact connectedComponentIn_mono b (compl_subset_compl.2 subset_union_right) hx
  · refine mem_connectedComponentIn_compl_union hR.isClosed_compl hC
      (by rw [show Rᶜ ∩ C = ∅ from subset_empty_iff.1 fun x hx => hx.1 (hCR hx.2)]
          exact isPreconnected_empty) ?_ ?_
    · rw [compl_compl]
      exact hRp.subset_connectedComponentIn hb.2 subset_rfl ha.2
    · rw [← connectedComponentIn_eq hb.1]
      exact ha.1

variable {c : ℝ → Sphere2}

/-- An arc does not fill the sphere. -/
theorem exists_notMem_arc (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    ∃ v, v ∉ c '' Icc 0 1 := by
  by_contra! hall
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpre := (isPreconnected_diff_singleton isOpen_univ isPreconnected_univ (c (1 / 2))).image _
    ((continuousOn_invFunOn isCompact_Icc hc hi).mono fun x _ => hall x)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 →
      t ∈ invFunOn c (Icc 0 1) '' (univ \ {c (1 / 2)}) := fun t ht hne =>
    ⟨c t, ⟨trivial, fun h => hne (hi ht hm h)⟩, hi.leftInvOn_invFunOn ht⟩
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := hpre.Icc_subset (hmem 0 ⟨le_rfl, zero_le_one⟩ (by norm_num))
    (hmem 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)) hm
  exact hx (by rw [mem_singleton_iff, ← hx', invFunOn_eq (hall x)])

/-- An arc does not separate the sphere. -/
theorem isPreconnected_compl_arc (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    IsPreconnected (c '' Icc 0 1)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set L := c '' Icc 0 1
  have hL : IsClosed L := (isCompact_Icc.image_of_continuousOn hc).isClosed
  obtain ⟨v, hv, hva, hvb⟩ := exists_mem_ne hL.isOpen_compl hb a b
  set φ := complexChart v with hφ
  have hs : L ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact fun h => hv ((mem_singleton_iff.1 h) ▸ hx)
  have hpre := Canon.isPreconnected_compl_image_Icc (c := φ ∘ c)
    ((φ.continuousOn.mono hs).comp hc (mapsTo_image _ _))
    ((φ.injOn.mono hs).comp hi (mapsTo_image _ _))
  rw [image_comp, compl_image_complexChart hv] at hpre
  refine ⟨φ.symm '' (φ '' (Lᶜ \ {v})), ?_, ⟨φ a, ⟨a, ⟨ha, hva.symm⟩, rfl⟩, φ.left_inv ?_⟩,
    ⟨φ b, ⟨b, ⟨hb, hvb.symm⟩, rfl⟩, φ.left_inv ?_⟩, hpre.image _ (φ.continuousOn_symm.mono ?_)⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [φ.left_inv (by rw [hφ, complexChart_source]; exact hx.2)]
    exact hx.1
  · rw [hφ, complexChart_source]; exact hva.symm
  · rw [hφ, complexChart_source]; exact hvb.symm
  · rw [hφ, complexChart_target]; exact subset_univ _

/-- A chord of a closed set: an arc that meets it only in its two ends. -/
structure IsChord (X : Set Sphere2) (c : ℝ → Sphere2) : Prop where
  isClosed : IsClosed X
  continuousOn : ContinuousOn c (Icc 0 1)
  injOn : InjOn c (Icc 0 1)
  left_mem : c 0 ∈ X
  right_mem : c 1 ∈ X
  notMem : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∉ X

variable {X : Set Sphere2}

theorem IsChord.isClosed_image (h : IsChord X c) : IsClosed (c '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn h.continuousOn).isClosed

theorem IsChord.isClosed_union (h : IsChord X c) : IsClosed (X ∪ c '' Icc 0 1) :=
  h.isClosed.union h.isClosed_image

/-- The region that holds a chord. -/
def chordRegion (X : Set Sphere2) (c : ℝ → Sphere2) : Set Sphere2 :=
  connectedComponentIn Xᶜ (c (1 / 2))

theorem IsChord.apply_mem_chordRegion (h : IsChord X c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    c t ∈ chordRegion X c :=
  (isPreconnected_Ioo.image _ (h.continuousOn.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
    (mem_image_of_mem c (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
    (fun _ ⟨s, hs, e⟩ => e ▸ h.notMem s hs) (mem_image_of_mem c ht)

/-- Round an inner point of a chord the complement has two halves, each with the nearby points of
the chord in its closure. -/
theorem IsChord.exists_halves (h : IsChord X c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (P Q : Set Sphere2) (δ : ℝ), 0 < δ ∧ IsPreconnected P ∧ IsPreconnected Q ∧ P.Nonempty ∧
      P ⊆ chordRegion X c \ c '' Icc 0 1 ∧ Q ⊆ chordRegion X c \ c '' Icc 0 1 ∧
      (∀ s ∈ Ioo (t - δ) (t + δ), c s ∈ closure P ∧ c s ∈ closure Q) ∧
      P ∪ Q ∪ c '' Icc 0 1 ∈ 𝓝 (c t) := by
  obtain ⟨v, hv⟩ := exists_notMem_arc h.continuousOn h.injOn
  set φ := complexChart v with hφ
  set L := c '' Icc 0 1 with hLdef
  have hs : L ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact fun e => hv ((mem_singleton_iff.1 e) ▸ hx)
  obtain ⟨p, q, hp, hpt, htq, hq⟩ : ∃ p q, 0 < p ∧ p < t ∧ t < q ∧ q < 1 :=
    ⟨t / 2, (1 + t) / 2, by linarith [ht.1], by linarith [ht.1], by linarith [ht.2],
      by linarith [ht.2]⟩
  obtain ⟨k, hk⟩ := exists_homeomorph_subarc (c := φ ∘ c)
    ((φ.continuousOn.mono hs).comp h.continuousOn (mapsTo_image _ _))
    ((φ.injOn.mono hs).comp h.injOn (mapsTo_image _ _)) hp (hpt.trans htq) hq
  set x₀ : ℝ := (2 * t - p - q) / (q - p) with hx₀def
  have hqp : 0 < q - p := by linarith
  have hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [hx₀def, lt_div_iff₀ hqp]; linarith, by rw [hx₀def, div_lt_iff₀ hqp]; linarith⟩
  have hpar : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → φ.symm (k x) = c (((1 - x) * p + (1 + x) * q) / 2) :=
    fun x hx => by
      rw [hk x hx]
      exact φ.left_inv (hs (mem_image_of_mem c
        ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩))
  have htpar : ((1 - x₀) * p + (1 + x₀) * q) / 2 = t := by
    rw [hx₀def]; field_simp; ring
  set g : ℂ → Sphere2 := fun z => φ.symm (k z) with hg
  have hgc : Continuous g := φ.continuousOn_symm.comp_continuous k.continuous fun z => by
    rw [hφ, complexChart_target]; trivial
  have hgi : Injective g := fun a b e => k.injective
    (φ.symm.injOn (by rw [φ.symm_source, hφ, complexChart_target]; trivial)
      (by rw [φ.symm_source, hφ, complexChart_target]; trivial) e)
  have hgo : IsOpenMap g := fun W hW => by
    have e : g '' W = φ.symm '' (k '' W) := (image_image φ.symm k W).symm
    rw [e]
    exact φ.isOpen_image_symm_of_subset_target (k.isOpenMap W hW)
      (by rw [hφ, complexChart_target]; exact subset_univ _)
  -- the set to be avoided: the given set and the rest of the chord
  set F := X ∪ c '' (Icc 0 p ∪ Icc q 1)
  have hI : Icc (0 : ℝ) p ∪ Icc q 1 ⊆ Icc 0 1 :=
    union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
  have hF : IsClosed F := h.isClosed.union
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (h.continuousOn.mono hI)).isClosed
  have hx₀F : g x₀ ∉ F := by
    show φ.symm (k x₀) ∉ F
    rw [hpar x₀ (Ioo_subset_Icc_self hx₀), htpar]
    rintro (hm | ⟨s, hs', e⟩)
    · exact h.notMem t ht hm
    · obtain rfl := h.injOn (hI hs') (Ioo_subset_Icc_self ht) e
      rcases hs' with hs' | hs'
      · linarith [hs'.2]
      · linarith [hs'.1]
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
    ((hF.isOpen_compl.preimage hgc).mem_nhds hx₀F)
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show (x₀ : ℂ).re ∈ Ioo (-1 : ℝ) 1 from hx₀))
  have hline : ∀ z ∈ ball (x₀ : ℂ) r, g z ∈ L ↔ z.im = 0 := fun z hz => by
    constructor
    · rintro ⟨s, hs', e⟩
      have hspq : s ∈ Icc p q := by
        by_contra hne
        refine (hrF hz).1 (Or.inr ⟨s, ?_, e⟩)
        rcases le_or_gt p s with h1 | h1
        · exact Or.inr ⟨(not_le.1 fun h2 => hne ⟨h1, h2⟩).le, hs'.2⟩
        · exact Or.inl ⟨hs'.1, h1.le⟩
      have hx : (2 * s - p - q) / (q - p) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by rw [le_div_iff₀ hqp]; linarith [hspq.1], by rw [div_le_iff₀ hqp]; linarith [hspq.2]⟩
      have e' : g ((2 * s - p - q) / (q - p) : ℝ) = g z := by
        show φ.symm (k _) = _
        rw [hpar _ hx, ← e]
        congr 1; field_simp; ring
      rw [← hgi e', Complex.ofReal_im]
    · intro him
      have ez : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hre : z.re ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hrF hz).2
      rw [ez]
      show φ.symm (k z.re) ∈ L
      rw [hpar _ hre]
      exact ⟨_, ⟨by nlinarith [hre.1, hre.2], by nlinarith [hre.1, hre.2]⟩, rfl⟩
  have hhalf : ∀ σ : ℝ, σ ≠ 0 →
      g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) ⊆ chordRegion X c \ L := by
    rintro σ hσ _ ⟨z, ⟨hz, hzσ⟩, rfl⟩
    refine ⟨?_, fun hm => by simp [(hline z hz).1 hm] at hzσ⟩
    have hball : g '' ball (x₀ : ℂ) r ⊆ Xᶜ := fun x ⟨w, hw, e⟩ hx => (hrF hw).1 (e ▸ Or.inl hx)
    have hct : g x₀ = c t := by
      show φ.symm (k x₀) = _
      rw [hpar x₀ (Ioo_subset_Icc_self hx₀), htpar]
    have := ((convex_ball _ _).isPreconnected.image g hgc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem g (mem_ball_self hr)) hball (mem_image_of_mem g hz)
    rw [hct, ← connectedComponentIn_eq (h.apply_mem_chordRegion ht)] at this
    exact this
  have hconv : ∀ σ : ℝ, IsPreconnected (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) := fun σ =>
    ((convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : ℂ => σ * z.im)
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ 0)).isPreconnected
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ s ∈ Ioo (t - δ) (t + δ),
      ((2 * s - p - q) / (q - p) : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
        (((2 * s - p - q) / (q - p) : ℝ) : ℂ) ∈ ball (x₀ : ℂ) r := by
    have hcont : ContinuousAt (fun s : ℝ => (2 * s - p - q) / (q - p)) t := by fun_prop
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      (Filter.inter_mem (Icc_mem_nhds hx₀.1 hx₀.2)
        ((isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds
          (show ((x₀ : ℝ) : ℂ) ∈ ball (x₀ : ℂ) r from mem_ball_self hr))))
    exact ⟨δ, hδ, fun s hs => hδ' (Real.ball_eq_Ioo t δ ▸ hs)⟩
  refine ⟨g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (1 : ℝ) * z.im}),
    g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (-1 : ℝ) * z.im}), δ, hδ,
    (hconv 1).image g hgc.continuousOn, (hconv (-1)).image g hgc.continuousOn,
    ⟨_, mem_image_of_mem g (show (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∈
        ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (1 : ℝ) * z.im} from
      ⟨by simp [dist_eq_norm, abs_of_pos hr]; linarith, by simp; linarith⟩)⟩,
    hhalf 1 one_ne_zero, hhalf (-1) (by norm_num), fun s hs => ?_, ?_⟩
  · obtain ⟨hs1, hs2⟩ := hδr s hs
    have e : g (((2 * s - p - q) / (q - p) : ℝ) : ℂ) = c s := by
      show φ.symm (k _) = _
      rw [hpar _ hs1]
      congr 1; field_simp; ring
    have key : ∀ σ : ℝ, σ ≠ 0 → (((2 * s - p - q) / (q - p) : ℝ) : ℂ) ∈
        closure (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) := fun σ hσ => by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.1 isOpen_ball _ hs2
      set m := min (ε / 2) (η / 2)
      have hm : 0 < m := lt_min (by positivity) (by positivity)
      set w : ℂ := (((2 * s - p - q) / (q - p) : ℝ) : ℂ) + ((σ / |σ| * m : ℝ) : ℂ) * Complex.I
      have hd : dist w (((2 * s - p - q) / (q - p) : ℝ) : ℂ) = m := by
        simp [w, dist_eq_norm, abs_abs, div_self (abs_ne_zero.2 hσ), abs_of_pos hm]
      refine ⟨w, ⟨hη' (mem_ball.2 (by rw [hd]; linarith [min_le_right (ε / 2) (η / 2)])), ?_⟩, ?_⟩
      · simp only [mem_ofPred_eq, w, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        rw [show σ * (σ / |σ| * m) = σ * σ / |σ| * m by ring]
        have := mul_self_pos.2 hσ
        positivity
      · rw [dist_comm, hd]; linarith [min_le_left (ε / 2) (η / 2)]
    rw [← e]
    exact ⟨image_closure_subset_closure_image hgc (mem_image_of_mem g (key 1 one_ne_zero)),
      image_closure_subset_closure_image hgc (mem_image_of_mem g (key (-1) (by norm_num)))⟩
  · have hct : g x₀ = c t := by
      show φ.symm (k x₀) = _
      rw [hpar x₀ (Ioo_subset_Icc_self hx₀), htpar]
    refine Filter.mem_of_superset (hct ▸ (hgo _ isOpen_ball).mem_nhds
      (mem_image_of_mem g (mem_ball_self hr))) ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨z, ⟨hz, by simp [hi]⟩, rfl⟩)
    · exact Or.inr ((hline z hz).2 hi)
    · exact Or.inl (Or.inl ⟨z, ⟨hz, by simp [hi]⟩, rfl⟩)

/-- Every piece of the region of a chord off it has the whole chord in its closure. -/
theorem IsChord.apply_mem_closure (h : IsChord X c) {x : Sphere2}
    (hx : x ∈ chordRegion X c \ c '' Icc 0 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    c t ∈ closure (connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ x) := by
  set L := c '' Icc 0 1
  set U := connectedComponentIn (X ∪ L)ᶜ x
  have hx' : x ∈ (X ∪ L)ᶜ := fun h' =>
    h'.elim (fun hX => connectedComponentIn_subset _ _ hx.1 hX) hx.2
  have hUR : U ⊆ chordRegion X c := by
    rw [chordRegion, connectedComponentIn_eq hx.1]
    exact connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left)
  set T := {s | s ∈ Ioo (0 : ℝ) 1 ∧ c s ∈ closure U}
  obtain ⟨s, hs⟩ : T.Nonempty := by
    by_contra hT
    have hsub : chordRegion X c ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        h.isClosed_union.isOpen_compl.connectedComponentIn
        ⟨x, hx.1, mem_connectedComponentIn hx'⟩ fun y ⟨hy, hyR⟩ => ?_
      refine closure_connectedComponentIn_inter_subset_of_isOpen h.isClosed_union.isOpen_compl x
        ⟨hy, fun h' => ?_⟩
      rcases h' with h' | ⟨s, hs, rfl⟩
      · exact connectedComponentIn_subset _ _ hyR h'
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · exact connectedComponentIn_subset _ _ hyR h.left_mem
        rcases eq_or_lt_of_le hs.2 with rfl | h1
        · exact connectedComponentIn_subset _ _ hyR h.right_mem
        exact hT ⟨s, ⟨h0, h1⟩, hy⟩
    exact connectedComponentIn_subset _ _ (hsub (h.apply_mem_chordRegion
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)))
      (Or.inr ⟨1 / 2, by norm_num, rfl⟩)
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ closure U →
      ∃ δ > 0, ∀ s' ∈ Ioo (s - δ) (s + δ), c s' ∈ closure U := fun s hs hsU => by
    obtain ⟨P, Q, δ, hδ, hP, hQ, -, hPR, hQR, hcl, hN⟩ := h.exists_halves hs
    obtain ⟨y, hyN, hyU⟩ := mem_closure_iff_nhds.1 hsU _ hN
    have hoff : ∀ {S : Set Sphere2}, S ⊆ chordRegion X c \ L → S ⊆ (X ∪ L)ᶜ := fun hS z hz h' =>
      h'.elim (fun hX => connectedComponentIn_subset _ _ (hS hz).1 hX) (hS hz).2
    rcases hyN with (hyP | hyQ) | hyL
    · refine ⟨δ, hδ, fun s' hs' => closure_mono ?_ (hcl s' hs').1⟩
      show P ⊆ connectedComponentIn (X ∪ L)ᶜ x
      rw [connectedComponentIn_eq hyU]
      exact hP.subset_connectedComponentIn hyP (hoff hPR)
    · refine ⟨δ, hδ, fun s' hs' => closure_mono ?_ (hcl s' hs').2⟩
      show Q ⊆ connectedComponentIn (X ∪ L)ᶜ x
      rw [connectedComponentIn_eq hyU]
      exact hQ.subset_connectedComponentIn hyQ (hoff hQR)
    · exact absurd (connectedComponentIn_subset _ _ hyU) fun h' => h' (Or.inr hyL)
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨δ, hδ, hd⟩ := key s hs.1 hs.2
    filter_upwards [Ioo_mem_nhds hs.1.1 hs.1.2,
      Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)] with s' h1 h2
    exact ⟨h1, hd s' h2⟩
  have hall : Ioo (0 : ℝ) 1 ⊆ T := isPreconnected_Ioo.subset_of_closure_inter_subset hTo
    ⟨s, hs.1, hs⟩ fun (s : ℝ) ⟨hsT, hs'⟩ => ⟨hs', by
      have hw : ContinuousWithinAt c T s :=
        ((h.continuousOn s (Ioo_subset_Icc_self hs')).mono fun z hz => Ioo_subset_Icc_self hz.1)
      exact closure_minimal (s := c '' T) (fun w ⟨z, hz, e⟩ => e ▸ hz.2) isClosed_closure
        (hw.mem_closure_image hsT)⟩
  exact (hall ht).2

/-- A chord cuts its region into at most two parts: two points of them cover all others. -/
theorem exists_chord_sides (h : IsChord X c) :
    ∃ a ∈ chordRegion X c \ c '' Icc 0 1, ∃ b ∈ chordRegion X c \ c '' Icc 0 1,
      chordRegion X c \ c '' Icc 0 1 =
        connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ a ∪
          connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b := by
  set L := c '' Icc 0 1
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨P, Q, δ, hδ, hP, hQ, ⟨a, ha⟩, hPR, hQR, hcl, hN⟩ := h.exists_halves hm
  obtain ⟨b, hb⟩ : Q.Nonempty := closure_nonempty_iff.1
    ⟨_, (hcl (1 / 2) ⟨by linarith, by linarith⟩).2⟩
  have hoff : ∀ {S : Set Sphere2}, S ⊆ chordRegion X c \ L → S ⊆ (X ∪ L)ᶜ := fun hS z hz h' =>
    h'.elim (fun hX => connectedComponentIn_subset _ _ (hS hz).1 hX) (hS hz).2
  refine ⟨a, hPR ha, b, hQR hb, Subset.antisymm (fun x hx => ?_) ?_⟩
  · have hx' : x ∈ (X ∪ L)ᶜ := fun h' =>
      h'.elim (fun hX => connectedComponentIn_subset _ _ hx.1 hX) hx.2
    obtain ⟨y, hyN, hyU⟩ := mem_closure_iff_nhds.1 (h.apply_mem_closure hx hm) _ hN
    rcases hyN with (hyP | hyQ) | hyL
    · refine Or.inl ?_
      rw [connectedComponentIn_eq (hP.subset_connectedComponentIn ha (hoff hPR) hyP),
        ← connectedComponentIn_eq hyU]
      exact mem_connectedComponentIn hx'
    · refine Or.inr ?_
      rw [connectedComponentIn_eq (hQ.subset_connectedComponentIn hb (hoff hQR) hyQ),
        ← connectedComponentIn_eq hyU]
      exact mem_connectedComponentIn hx'
    · exact absurd (connectedComponentIn_subset _ _ hyU) fun h' => h' (Or.inr hyL)
  · have key : ∀ z ∈ chordRegion X c \ L,
        connectedComponentIn (X ∪ L)ᶜ z ⊆ chordRegion X c \ L := fun z hz y hy =>
      ⟨by
        rw [chordRegion, connectedComponentIn_eq hz.1]
        exact connectedComponentIn_mono z (compl_subset_compl.2 subset_union_left) hy,
        fun hyL => connectedComponentIn_subset _ _ hy (Or.inr hyL)⟩
    exact union_subset (key a (hPR ha)) (key b (hQR hb))

/-- A chord between two separated parts of a closed set separates nothing. -/
theorem IsChord.joined_of_separated (h : IsChord X c) {U W : Set Sphere2} (hU : IsClosed U)
    (hW : IsClosed W) (hUW : Disjoint U W) (hX : X = U ∪ W) (h0 : c 0 ∈ U) (h1 : c 1 ∈ W)
    {a b : Sphere2} (hab : a ∈ connectedComponentIn Xᶜ b) (ha : a ∉ c '' Icc 0 1)
    (hb : b ∉ c '' Icc 0 1) : a ∈ connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b := by
  set L := c '' Icc 0 1
  have hend : ∀ {Z : Set Sphere2}, Z ⊆ X → ∀ x ∈ Z ∩ L, x = c 0 ∨ x = c 1 := by
    rintro Z hZ x ⟨hxZ, s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h0'
    · exact Or.inl rfl
    rcases eq_or_lt_of_le hs.2 with rfl | h1'
    · exact Or.inr rfl
    exact absurd (hZ hxZ) (h.notMem s ⟨h0', h1'⟩)
  have hUX : U ⊆ X := hX ▸ subset_union_left
  have hWX : W ⊆ X := hX ▸ subset_union_right
  have hUL : (U ∩ L).Subsingleton := fun x hx y hy => by
    have key : ∀ z ∈ U ∩ L, z = c 0 := fun z hz => (hend hUX z hz).resolve_right
      fun e => hUW.ne_of_mem hz.1 h1 e
    rw [key x hx, key y hy]
  have hWL : (W ∩ L).Subsingleton := fun x hx y hy => by
    have key : ∀ z ∈ W ∩ L, z = c 1 := fun z hz => (hend hWX z hz).resolve_left
      fun e => hUW.ne_of_mem h0 hz.1 e.symm
    rw [key x hx, key y hy]
  have hL : a ∈ connectedComponentIn Lᶜ b :=
    (isPreconnected_compl_arc h.continuousOn h.injOn).subset_connectedComponentIn hb subset_rfl ha
  have h₁ := mem_connectedComponentIn_compl_union hU h.isClosed_image hUL.isPreconnected
    (connectedComponentIn_mono b (compl_subset_compl.2 hUX) hab) hL
  have h₂ := mem_connectedComponentIn_compl_union hW (hU.union h.isClosed_image)
    (by rw [inter_union_distrib_left, inter_comm W U, disjoint_iff_inter_eq_empty.1 hUW, empty_union]
        exact hWL.isPreconnected)
    (connectedComponentIn_mono b (compl_subset_compl.2 hWX) hab) h₁
  rwa [show W ∪ (U ∪ L) = X ∪ L by rw [hX, union_comm U W, union_assoc]] at h₂

/-- A chord whose ends are joined inside the set separates its two sides, already from that part
of the set alone. -/
theorem IsChord.sides_ne (h : IsChord X c) {K : Set Sphere2} (hKc : IsClosed K)
    (hK : IsPreconnected K) (hKX : K ⊆ X) (h0 : c 0 ∈ K) (h1 : c 1 ∈ K) {a b : Sphere2}
    (ha : a ∈ chordRegion X c \ c '' Icc 0 1)
    (hab : chordRegion X c \ c '' Icc 0 1 =
      connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ a ∪
        connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b) :
    connectedComponentIn (K ∪ c '' Icc 0 1)ᶜ a ≠ connectedComponentIn (K ∪ c '' Icc 0 1)ᶜ b := by
  intro he
  set L := c '' Icc 0 1
  -- the region of the chord off the part that joins its ends
  have h' : IsChord K c := ⟨hKc, h.continuousOn, h.injOn, h0, h1,
    fun t ht hm => h.notMem t ht (hKX hm)⟩
  set R' := chordRegion K c
  have hB : IsPreconnected R'ᶜ :=
    isPreconnected_compl_connectedComponentIn_compl hK ⟨_, h0⟩ _
  have hI : L ∩ R'ᶜ = {c 0} ∪ {c 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩, hsR⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0'
      · exact Or.inl rfl
      rcases eq_or_lt_of_le hs.2 with rfl | h1'
      · exact Or.inr rfl
      exact absurd (h'.apply_mem_chordRegion ⟨h0', h1'⟩) hsR
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, by simp, rfl⟩, fun hx => connectedComponentIn_subset _ _ hx h'.left_mem⟩
      · exact ⟨⟨1, by simp, rfl⟩, fun hx => connectedComponentIn_subset _ _ hx h'.right_mem⟩
  have e : (L ∪ R'ᶜ)ᶜ = R' \ L := by
    ext x; simp [and_comm]
  have hRo : IsClosed R'ᶜ := hKc.isOpen_compl.connectedComponentIn.isClosed_compl
  have hsub : chordRegion X c ⊆ R' := connectedComponentIn_mono _ (compl_subset_compl.2 hKX)
  refine not_isPreconnected_compl_union h.isClosed_image hRo isClosed_singleton isClosed_singleton
    hI ?_ (mem_singleton _) (mem_singleton _)
    ((isPreconnected_Icc).image _ h.continuousOn) hB (v := a) ?_ ?_
  · rw [disjoint_singleton]
    exact fun e => zero_ne_one (h.injOn (by simp) (by simp) e)
  · rintro (hL' | hR')
    exacts [ha.2 hL', hR' (hsub ha.1)]
  rw [e]
  -- every part of the larger region meets the smaller one
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨P, Q, δ, -, -, -, -, hPR, hQR, -, hN⟩ := h.exists_halves hm
  have hW : R' \ L = connectedComponentIn (K ∪ L)ᶜ a := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨?_, fun hyL => ?_⟩
    · obtain ⟨z, hzN, hzU⟩ := mem_closure_iff_nhds.1 (h'.apply_mem_closure hy hm) _ hN
      have hz : z ∈ chordRegion X c \ L := by
        rcases hzN with (hz | hz) | hz
        exacts [hPR hz, hQR hz, absurd (Or.inr hz) (connectedComponentIn_subset _ _ hzU)]
      have hy' : y ∈ (K ∪ L)ᶜ := fun h'' =>
        h''.elim (fun hX => connectedComponentIn_subset _ _ hy.1 hX) hy.2
      have hza : z ∈ connectedComponentIn (K ∪ L)ᶜ a := by
        rw [hab] at hz
        have hmono : ∀ w, connectedComponentIn (X ∪ L)ᶜ w ⊆ connectedComponentIn (K ∪ L)ᶜ w :=
          fun w => connectedComponentIn_mono w (compl_subset_compl.2
            (union_subset_union_left _ hKX))
        rcases hz with hz | hz
        exacts [hmono a hz, he ▸ hmono b hz]
      rw [connectedComponentIn_eq hza, ← connectedComponentIn_eq hzU]
      exact mem_connectedComponentIn hy'
    · show y ∈ connectedComponentIn Kᶜ (c (1 / 2))
      rw [connectedComponentIn_eq (hsub ha.1)]
      exact connectedComponentIn_mono a (compl_subset_compl.2 subset_union_left) hy
    · exact connectedComponentIn_subset _ _ hy (Or.inr hyL)
  rw [hW]
  exact isPreconnected_connectedComponentIn

end Canon.Sphere2

end
