import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.Straightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.DiscImage

/-!
# The cells of finitely many arcs in a Jordan domain

Finitely many arcs across a Jordan domain, any two with finitely many common points inside, cut
it into finitely many Jordan domains, the components of the complement, whose boundaries lie on
the arcs and on the boundary of the domain.

## Main definitions

* `Canon.IsJordanCells`: an open set is the disjoint union of finitely many Jordan domains.

## Main results

* `Canon.IsJordanDomain.exists_halves`: a crosscut cuts a Jordan domain in two.
* `Canon.exists_crosscutCells`: the cells of the arcs.
* `Canon.finite_components_diff_crosscuts`: they are the components of the complement.
-/

noncomputable section

open Set Metric Function Bornology
open scoped Topology

namespace Canon

/-- The interior of an embedded closed disc is the image of the open disc. -/
lemma IsDiscEmbedding.interior_image_closedBall {f : ℂ → ℂ} (hf : IsDiscEmbedding f) :
    interior (f '' closedBall 0 1) = f '' ball 0 1 := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (image_mono ball_subset_closedBall) hf.isOpen_image_ball)
  set g := invFunOn f (closedBall 0 1)
  have hgm : ∀ {y}, y ∈ interior (f '' closedBall 0 1) → g y ∈ closedBall 0 1 ∧ f (g y) = y :=
    fun {y} hy => ⟨invFunOn_mem (interior_subset hy : y ∈ f '' closedBall 0 1),
      invFunOn_eq (interior_subset hy : y ∈ f '' closedBall 0 1)⟩
  have ho : IsOpen (g '' interior (f '' closedBall 0 1)) :=
    isOpen_image_of_continuousOn_injOn isOpen_interior
      ((continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn hf.injOn).mono
        interior_subset)
      fun a ha b hb e => by rw [← (hgm ha).2, ← (hgm hb).2, e]
  have hsub : g '' interior (f '' closedBall 0 1) ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal (image_subset_iff.2 fun y hy => (hgm hy).1) ho
  exact ⟨g x, hsub (mem_image_of_mem g hx), (hgm hx).2⟩

/-- A Jordan domain is the interior of its closure. -/
theorem IsJordanDomain.interior_closure {U : Set ℂ} (hU : IsJordanDomain U) :
    interior (closure U) = U := by
  obtain ⟨F, hc, hi, -, -, hb, -, hcl⟩ := hU.exists_conformal_closedBall
  rw [← hcl, IsDiscEmbedding.interior_image_closedBall ⟨hc, hi⟩, hb]

/-- An embedded convex body of the plane has a Jordan domain inside. -/
lemma isJordanDomain_image_interior_of_injOn {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {G : ℂ → ℂ} (hG : ContinuousOn G K) (hGi : InjOn G K) :
    IsJordanDomain (G '' interior K) := by
  obtain ⟨h, hi, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hKi hKc.isBounded
  rw [hKc.isClosed.closure_eq] at hcl
  have hm : MapsTo h.symm (closedBall 0 1) K := fun z hz => by
    rw [← hcl] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rwa [h.symm_apply_apply]
  have hf : IsDiscEmbedding (G ∘ h.symm) :=
    ⟨hG.comp h.symm.continuous.continuousOn hm, hGi.comp h.symm.injective.injOn hm⟩
  have hb : (G ∘ h.symm) '' ball 0 1 = G '' interior K := by
    rw [image_comp, ← hi, image_image h.symm]
    simp
  exact hb ▸ hf.isJordanDomain

/-- **A crosscut cuts a Jordan domain in two** Jordan domains. -/
theorem IsJordanDomain.exists_halves {U : Set ℂ} (hU : IsJordanDomain U) {e : ℝ → ℂ}
    (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) (h₀ : e 0 ∈ frontier U)
    (h₁ : e 1 ∈ frontier U) (hm : MapsTo e (Ioo 0 1) U) :
    ∃ P N, IsJordanDomain P ∧ IsJordanDomain N ∧ Disjoint P N ∧ P ∪ N = U \ e '' Ioo 0 1 := by
  obtain ⟨F, hFc, hFi, -, -, hFb, hFs, hFcl⟩ := hU.exists_conformal_closedBall
  set g := invFunOn F (closedBall 0 1)
  have hecl : MapsTo e (Icc 0 1) (F '' closedBall 0 1) := fun t ht => by
    rw [hFcl]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [frontier_subset_closure h₀, frontier_subset_closure h₁, subset_closure (hm ht')]
  have hFg : ∀ t ∈ Icc (0 : ℝ) 1, F (g (e t)) = e t := fun t ht => invFunOn_eq (hecl ht)
  have hgm : ∀ t ∈ Icc (0 : ℝ) 1, g (e t) ∈ closedBall 0 1 := fun t ht => invFunOn_mem (hecl ht)
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ frontier U → ‖g (e t)‖ = 1 := fun t ht h => by
    rw [← hFs] at h
    obtain ⟨w, hw, hwe⟩ := h
    rw [hFi (hgm t ht) (sphere_subset_closedBall hw) ((hFg t ht).trans hwe.symm)]
    exact mem_sphere_zero_iff_norm.1 hw
  have hcut : IsCrosscut (g ∘ e) := by
    refine ⟨(continuousOn_invFunOn (isCompact_closedBall _ _) hFc hFi).comp hc hecl,
      fun s hs t ht h => hi hs ht ?_, hend 0 (left_mem_Icc.2 zero_le_one) h₀,
      hend 1 (right_mem_Icc.2 zero_le_one) h₁, fun t ht => ?_⟩
    · rw [← hFg s hs, ← hFg t ht, show g (e s) = g (e t) from h]
    · have ht' := Ioo_subset_Icc_self ht
      obtain ⟨w, hw, hwe⟩ := hFb.symm ▸ hm ht
      change ‖g (e t)‖ < 1
      rw [hFi (hgm t ht') (ball_subset_closedBall hw) ((hFg t ht').trans hwe.symm)]
      exact mem_ball_zero_iff.1 hw
  obtain ⟨G, hGc, hGi, hGim, hGs, hGe⟩ := hcut.exists_straighten
  set u := (g ∘ e) 0
  set v := (g ∘ e) 1
  have huv : u ≠ v := hcut.ne
  set J := F ∘ G
  have hGm : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz => hGim ▸ mem_image_of_mem G hz
  have hJc : ContinuousOn J (closedBall 0 1) := hFc.comp hGc hGm
  have hJi : InjOn J (closedBall 0 1) := hFi.comp hGi hGm
  have hJcl : J '' closedBall 0 1 = closure U := by rw [image_comp, hGim, hFcl]
  have hJb : J '' ball 0 1 = U := by
    rw [← hU.interior_closure, ← hJcl, IsDiscEmbedding.interior_image_closedBall ⟨hJc, hJi⟩]
  have hJe : ∀ t ∈ Icc (0 : ℝ) 1, J ((1 - t) • u + t • v) = e t := fun t ht => by
    change F (G _) = e t
    rw [hGe t ht]
    exact hFg t ht
  have hJopen : J '' openSegment ℝ u v = e '' Ioo 0 1 := by
    rw [openSegment_eq_image, image_image]
    exact image_congr fun t ht => hJe t (Ioo_subset_Icc_self ht)
  have hsub : ∀ a b : ℂ, chordHalfDisc a b ⊆ closedBall 0 1 := fun _ _ => inter_subset_left
  have half : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b →
      IsJordanDomain (J '' interior (chordHalfDisc a b)) :=
    fun a b ha hb hab => isJordanDomain_image_interior_of_injOn (convex_chordHalfDisc a b)
      (isCompact_chordHalfDisc a b)
      (interior_chordHalfDisc hab ▸ nonempty_openHalfDisc ha hb hab)
      (hJc.mono (hsub a b)) (hJi.mono (hsub a b))
  have hP := half u v hcut.norm_zero hcut.norm_one huv
  have hN := half v u hcut.norm_one hcut.norm_zero huv.symm
  have hswap : ∀ z, sideLine v u z = -sideLine u v z := sideLine_swap u v
  refine ⟨_, _, hP, hN, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hz', e⟩
    rw [hJi (hsub _ _ (interior_subset hz')) (hsub _ _ (interior_subset hz)) e] at hz'
    rw [interior_chordHalfDisc huv] at hz
    rw [interior_chordHalfDisc huv.symm] at hz'
    have h1 : 0 < sideLine u v z := hz.2
    have h2 : 0 < sideLine v u z := hz'.2
    rw [hswap] at h2
    linarith
  · have hopen : openSegment ℝ u v ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2
      ((mem_openSegment_iff_sideLine hcut.norm_zero hcut.norm_one huv).1 hz).1
    rw [← image_union, ← hJopen, ← hJb,
      ← (hJi.mono ball_subset_closedBall).image_sdiff_subset hopen]
    congr 1
    ext z
    rw [interior_chordHalfDisc huv, interior_chordHalfDisc huv.symm, Set.mem_sdiff,
      mem_openSegment_iff_sideLine hcut.norm_zero hcut.norm_one huv]
    simp only [mem_union, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, hswap, Left.neg_pos_iff]
    rw [← and_or_left]
    refine and_congr_right fun hz => ?_
    rw [or_comm, ← ne_iff_lt_or_gt]
    exact ⟨fun h h' => h h'.2, fun h h' => h ⟨hz, h'⟩⟩

/-- The set `O` is the disjoint union of the finitely many Jordan domains in `C`. -/
structure IsJordanCells (O : Set ℂ) (C : Set (Set ℂ)) : Prop where
  finite : C.Finite
  isJordanDomain : ∀ U ∈ C, IsJordanDomain U
  pairwiseDisjoint : C.PairwiseDisjoint id
  sUnion_eq : ⋃₀ C = O

variable {O : Set ℂ} {C : Set (Set ℂ)} {U : Set ℂ}

lemma IsJordanCells.subset (h : IsJordanCells O C) (hU : U ∈ C) : U ⊆ O :=
  h.sUnion_eq ▸ subset_sUnion_of_mem hU

/-- A point of a cell is in the closure of no other cell. -/
lemma IsJordanCells.eq_of_mem_closure (h : IsJordanCells O C) (hU : U ∈ C) {V : Set ℂ}
    (hV : V ∈ C) {x : ℂ} (hx : x ∈ U) (hxV : x ∈ closure V) : V = U := by
  by_contra hne
  exact disjoint_left.1
    (((h.pairwiseDisjoint hU hV (Ne.symm hne)).closure_right (h.isJordanDomain U hU).isOpen))
    hx hxV

/-- The boundary of a cell lies off the whole set. -/
lemma IsJordanCells.frontier_subset (h : IsJordanCells O C) (hU : U ∈ C) :
    frontier U ⊆ Oᶜ := fun x hx hxO => by
  obtain ⟨V, hV, hxV⟩ := h.sUnion_eq.symm ▸ hxO
  obtain rfl := h.eq_of_mem_closure hV hU hxV (frontier_subset_closure hx)
  rw [(h.isJordanDomain U hU).isOpen.frontier_eq] at hx
  exact hx.2 hxV

/-- A preconnected subset of the whole set lies in one cell. -/
lemma IsJordanCells.exists_subset (h : IsJordanCells O C) {s : Set ℂ} (hs : IsPreconnected s)
    (hne : s.Nonempty) (hsO : s ⊆ O) : ∃ U ∈ C, s ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hU, hxU⟩ := h.sUnion_eq.symm ▸ hsO hx
  refine ⟨U, hU, hs.subset_left_of_subset_union (v := ⋃₀ (C \ {U}))
    (h.isJordanDomain U hU).isOpen (isOpen_sUnion fun V hV => (h.isJordanDomain V hV.1).isOpen)
    (disjoint_sUnion_right.2 fun V hV => h.pairwiseDisjoint hU hV.1 (Ne.symm hV.2))
    (fun y hy => ?_) ⟨x, hx, hxU⟩⟩
  obtain ⟨V, hV, hyV⟩ := h.sUnion_eq.symm ▸ hsO hy
  rcases eq_or_ne V U with rfl | hne
  exacts [.inl hyV, .inr ⟨V, ⟨hV, hne⟩, hyV⟩]

/-- The cells are the components of the whole set. -/
lemma IsJordanCells.connectedComponentIn_eq (h : IsJordanCells O C) (hU : U ∈ C) {x : ℂ}
    (hx : x ∈ U) : connectedComponentIn O x = U := by
  refine Subset.antisymm ?_
    ((h.isJordanDomain U hU).isConnected.isPreconnected.subset_connectedComponentIn
    hx (h.subset hU))
  obtain ⟨V, hV, hsub⟩ := h.exists_subset isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn (h.subset hU hx)⟩ (connectedComponentIn_subset O x)
  obtain rfl := h.eq_of_mem_closure hU hV hx
    (subset_closure (hsub (mem_connectedComponentIn (h.subset hU hx))))
  exact hsub

/-- Cutting along one crosscut of the cell it runs in. -/
lemma IsJordanCells.exists_insert (h : IsJordanCells O C) {e : ℝ → ℂ}
    (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) (h₀ : e 0 ∉ O) (h₁ : e 1 ∉ O)
    (hm : MapsTo e (Ioo 0 1) O) :
    ∃ C', IsJordanCells (O \ e '' Ioo 0 1) C' := by
  obtain ⟨U, hU, hsub⟩ := h.exists_subset (isPreconnected_Ioo.image e (hc.mono Ioo_subset_Icc_self))
    ((nonempty_Ioo.2 zero_lt_one).image e) (image_subset_iff.2 hm)
  have hUo := (h.isJordanDomain U hU).isOpen
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, e t ∉ O → e t ∈ frontier U := fun t ht hn => by
    rw [hUo.frontier_eq]
    refine ⟨closure_mono hsub (((hc t ht).mono Ioo_subset_Icc_self).mem_closure_image ?_),
      fun h' => hn (h.subset hU h')⟩
    rwa [closure_Ioo (zero_ne_one' ℝ)]
  obtain ⟨P, N, hP, hN, hPN, hun⟩ := (h.isJordanDomain U hU).exists_halves hc hi
    (hend 0 (left_mem_Icc.2 zero_le_one) h₀) (hend 1 (right_mem_Icc.2 zero_le_one) h₁)
    (image_subset_iff.1 hsub)
  have hPU : P ⊆ U := subset_union_left.trans (hun.le.trans sdiff_subset)
  have hNU : N ⊆ U := subset_union_right.trans (hun.le.trans sdiff_subset)
  have hoff : ∀ W ∈ C \ {U}, ∀ x ∈ U, x ∉ closure W := fun W hW x hx hxW =>
    hW.2 (h.eq_of_mem_closure hU hW.1 hx hxW)
  refine ⟨insert P (insert N (C \ {U})), ((h.finite.sdiff).insert N).insert P, ?_, ?_, ?_⟩
  · rintro W (rfl | rfl | hW)
    exacts [hP, hN, h.isJordanDomain W hW.1]
  · have hd : ∀ {X}, X ⊆ U → ∀ W ∈ C \ {U}, Disjoint X W := fun hXU W hW =>
      disjoint_left.2 fun x hx hxW => hoff W hW x (hXU hx) (subset_closure hxW)
    refine ((h.pairwiseDisjoint.subset sdiff_subset).insert fun W hW _ => hd hNU W hW).insert ?_
    rintro W (rfl | hW) -
    exacts [hPN, hd hPU W hW]
  · rw [sUnion_insert, sUnion_insert, ← union_assoc, hun, ← h.sUnion_eq]
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_sUnion, mem_singleton_iff]
    constructor
    · rintro (⟨hx, hxe⟩ | ⟨W, ⟨hW, hWU⟩, hxW⟩)
      · exact ⟨⟨U, hU, hx⟩, hxe⟩
      · exact ⟨⟨W, hW, hxW⟩, fun hxe => hoff W ⟨hW, hWU⟩ x (hsub hxe) (subset_closure hxW)⟩
    · rintro ⟨⟨W, hW, hxW⟩, hxe⟩
      by_cases hWU : W = U
      · exact .inl ⟨hWU ▸ hxW, hxe⟩
      · exact .inr ⟨W, ⟨hW, hWU⟩, hxW⟩

/-- Cutting along an arc which leaves the whole set at finitely many times. -/
lemma IsJordanCells.exists_diff_arc (h : IsJordanCells O C) {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (ha : γ a ∉ O) (hb : γ b ∉ O)
    (hfin : {t ∈ Ioo a b | γ t ∉ O}.Finite) :
    ∃ C', IsJordanCells (O \ γ '' Ioo a b) C' := by
  classical
  induction hn : hfin.toFinset.card using Nat.strong_induction_on generalizing O C a b with
  | _ n ih =>
    rcases eq_empty_or_nonempty {t ∈ Ioo a b | γ t ∉ O} with hz | ⟨t, ht⟩
    · set r : ℝ → ℝ := fun s => a + s * (b - a)
      have hrI : r '' Icc 0 1 = Icc a b := by
        have : r = (fun s => a + s) ∘ fun s => s * (b - a) := rfl
        rw [this, image_comp, image_mul_right_Icc zero_le_one (by linarith),
          image_const_add_Icc]
        simp
      have hrO : r '' Ioo 0 1 = Ioo a b := by
        have : r = (fun s => a + s) ∘ fun s => s * (b - a) := rfl
        rw [this, image_comp, image_mul_right_Ioo 0 1 (by linarith), image_const_add_Ioo]
        simp
      have hrm : MapsTo r (Icc 0 1) (Icc a b) := mapsTo_iff_image_subset.2 hrI.le
      have hri : InjOn r (Icc 0 1) := fun s _ u _ e =>
        mul_right_cancel₀ (by linarith : b - a ≠ 0) (add_left_cancel (e : a + _ = a + _))
      obtain ⟨C', hC'⟩ := h.exists_insert (e := γ ∘ r)
        (hc.comp (by fun_prop) hrm) (hi.comp hri hrm) (by simpa [r] using ha)
        (by simpa [r] using hb) fun s hs => by
          by_contra hn'
          exact (eq_empty_iff_forall_notMem.1 hz _ ⟨hrO ▸ mem_image_of_mem r hs, hn'⟩)
      rw [image_comp, hrO] at hC'
      exact ⟨C', hC'⟩
    · obtain ⟨⟨hat, htb⟩, htO⟩ := id ht
      have hs₁ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb.le
      have hs₂ : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat.le
      have hlt : ∀ {S : Set ℝ} (hS : S.Finite), S ⊆ {s ∈ Ioo a b | γ s ∉ O} \ {t} →
          hS.toFinset.card < n := fun hS hsub => by
        rw [← hn]
        refine Finset.card_lt_card (Finite.toFinset_ssubset_toFinset.2
          ⟨hsub.trans sdiff_subset, fun hsup => ?_⟩)
        exact (hsub (hsup ht)).2 rfl
      have hsub₁ : {s ∈ Ioo a t | γ s ∉ O} ⊆ {s ∈ Ioo a b | γ s ∉ O} \ {t} := fun s hs =>
        ⟨⟨⟨hs.1.1, hs.1.2.trans htb⟩, hs.2⟩, hs.1.2.ne⟩
      have hfin₁ := hfin.subset (hsub₁.trans sdiff_subset)
      obtain ⟨C₁, hC₁⟩ :=
        ih _ (hlt hfin₁ hsub₁) h hat (hc.mono hs₁) (hi.mono hs₁) ha htO hfin₁ rfl
      have hout : ∀ {s}, s ∈ Icc t b → γ s ∉ γ '' Ioo a t := by
        rintro s hs ⟨u, hu, e⟩
        rw [hi (hs₁ (Ioo_subset_Icc_self hu)) (hs₂ hs) e] at hu
        exact absurd hs.1 (not_le.2 hu.2)
      have hsub₂ : {s ∈ Ioo t b | γ s ∉ O \ γ '' Ioo a t} ⊆ {s ∈ Ioo a b | γ s ∉ O} \ {t} :=
        fun s hs => ⟨⟨⟨hat.trans hs.1.1, hs.1.2⟩, fun hsO =>
          hs.2 ⟨hsO, hout (Ioo_subset_Icc_self hs.1)⟩⟩, hs.1.1.ne'⟩
      have hfin₂ := hfin.subset (hsub₂.trans sdiff_subset)
      obtain ⟨C₂, hC₂⟩ := ih _ (hlt hfin₂ hsub₂) hC₁ htb (hc.mono hs₂) (hi.mono hs₂)
        (fun h' => htO h'.1) (fun h' => hb h'.1) hfin₂ rfl
      refine ⟨C₂, ?_⟩
      convert hC₂ using 1
      rw [← Ioc_union_Ioo_eq_Ioo hat.le htb, ← Ioo_union_right hat, image_union, image_union,
        image_singleton]
      ext x
      simp only [Set.mem_sdiff, mem_union, mem_singleton_iff, not_or]
      exact ⟨fun ⟨a, ⟨b, _⟩, c⟩ => ⟨⟨a, b⟩, c⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, ⟨b, fun e => htO (e ▸ a)⟩, c⟩⟩

/-- **The cells of finitely many arcs**: arcs across a Jordan domain, any two with finitely many
common inner points, cut it into finitely many Jordan domains. -/
theorem exists_crosscutCells {ι : Type*} [Finite ι] {D : Set ℂ} (hD : IsJordanDomain D)
    (γ : ι → ℝ → ℂ) (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hi : ∀ i, InjOn (γ i) (Icc 0 1))
    (h₀ : ∀ i, γ i 0 ∈ frontier D) (h₁ : ∀ i, γ i 1 ∈ frontier D)
    (hm : ∀ i, MapsTo (γ i) (Ioo 0 1) D)
    (hfin : Pairwise fun i j => (γ i '' Ioo 0 1 ∩ γ j '' Ioo 0 1).Finite) :
    ∃ C, IsJordanCells (D \ ⋃ i, γ i '' Ioo 0 1) C := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ C, IsJordanCells (D \ ⋃ i ∈ s, γ i '' Ioo 0 1) C by
    simpa using h Finset.univ
  have hout : ∀ i (t : ℝ), t = 0 ∨ t = 1 → γ i t ∉ D := by
    intro i t ht hD'
    have hF := hD.isOpen.frontier_eq
    rcases ht with rfl | rfl
    exacts [(hF.subset (h₀ i)).2 hD', (hF.subset (h₁ i)).2 hD']
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨{D}, finite_singleton D, fun U hU => hU ▸ hD, pairwiseDisjoint_singleton D id, by simp⟩
  | insert i s his ih =>
    obtain ⟨C, hC⟩ := ih
    have hfin' : {t ∈ Ioo (0 : ℝ) 1 | γ i t ∉ D \ ⋃ j ∈ s, γ j '' Ioo 0 1}.Finite := by
      refine Finite.of_finite_image (f := γ i) (Finite.subset (s.finite_toSet.biUnion
        fun j (hj : j ∈ s) => hfin (ne_of_mem_of_not_mem hj his).symm) ?_)
        ((hi i).mono fun t ht => Ioo_subset_Icc_self ht.1)
      rintro _ ⟨t, ⟨ht, hn⟩, rfl⟩
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (by_contra fun h => hn ⟨hm i ht, h⟩)
      exact mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ ht, hx⟩
    obtain ⟨C', hC'⟩ := hC.exists_diff_arc zero_lt_one (hc i) (hi i)
      (fun h => hout i 0 (.inl rfl) h.1) (fun h => hout i 1 (.inr rfl) h.1) hfin'
    exact ⟨C', by rwa [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]⟩

/-- The components of the complement of the arcs are finitely many, and each is the open disc of
an embedded closed disc whose circle lies on the arcs and on the boundary of the domain. -/
theorem finite_components_diff_crosscuts {ι : Type*} [Finite ι] {D : Set ℂ} (hD : IsJordanDomain D)
    (γ : ι → ℝ → ℂ) (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hi : ∀ i, InjOn (γ i) (Icc 0 1))
    (h₀ : ∀ i, γ i 0 ∈ frontier D) (h₁ : ∀ i, γ i 1 ∈ frontier D)
    (hm : ∀ i, MapsTo (γ i) (Ioo 0 1) D)
    (hfin : Pairwise fun i j => (γ i '' Ioo 0 1 ∩ γ j '' Ioo 0 1).Finite) :
    (connectedComponentIn (D \ ⋃ i, γ i '' Ioo 0 1) '' (D \ ⋃ i, γ i '' Ioo 0 1)).Finite ∧
      ∀ x ∈ D \ ⋃ i, γ i '' Ioo 0 1, ∃ g : ℂ → ℂ, IsDiscEmbedding g ∧
        g '' ball 0 1 = connectedComponentIn (D \ ⋃ i, γ i '' Ioo 0 1) x ∧
        g '' sphere 0 1 ⊆ frontier D ∪ ⋃ i, γ i '' Icc 0 1 := by
  obtain ⟨C, hC⟩ := exists_crosscutCells hD γ hc hi h₀ h₁ hm hfin
  have hcell : ∀ x ∈ D \ ⋃ i, γ i '' Ioo 0 1,
      ∃ U ∈ C, connectedComponentIn (D \ ⋃ i, γ i '' Ioo 0 1) x = U := fun x hx => by
    obtain ⟨U, hU, hxU⟩ := hC.sUnion_eq.symm.subset hx
    exact ⟨U, hU, hC.connectedComponentIn_eq hU hxU⟩
  refine ⟨hC.finite.subset ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hU, e⟩ := hcell x hx
    exact e ▸ hU
  obtain ⟨U, hU, e⟩ := hcell x hx
  obtain ⟨g, hgc, hgi, -, -, hgb, hgs, -⟩ := (hC.isJordanDomain U hU).exists_conformal_closedBall
  refine ⟨g, ⟨hgc, hgi⟩, hgb.trans e.symm, hgs.le.trans fun y hy => ?_⟩
  by_cases hyD : y ∈ D
  · obtain ⟨i, hyi⟩ := mem_iUnion.1 (by_contra fun h => hC.frontier_subset hU hy ⟨hyD, h⟩)
    exact .inr (mem_iUnion.2 ⟨i, image_mono Ioo_subset_Icc_self hyi⟩)
  · rw [hD.isOpen.frontier_eq]
    exact .inl ⟨closure_mono ((hC.subset hU).trans sdiff_subset) (frontier_subset_closure hy), hyD⟩

end Canon

end
