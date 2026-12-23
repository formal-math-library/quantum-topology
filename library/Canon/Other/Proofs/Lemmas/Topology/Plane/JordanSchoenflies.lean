import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Canon.Other.Proofs.Lemmas.Topology.Plane.SimplyConnected

/-!
# The Jordan–Schoenflies theorem

A Jordan curve in the plane is the frontier of a bounded domain with connected complement, and the
closure of that domain is the image of an embedded closed disc whose boundary circle goes onto the
curve. No tameness of the curve is assumed.
-/

noncomputable section

open Complex Set Filter Metric Bornology Function
open scoped Topology Real

namespace Canon

variable {γ : Circle → ℂ}

lemma not_injective_of_continuous_circle {v : Circle → ℝ} (hv : Continuous v) : ¬ Injective v := by
  intro hi
  set w : ℝ → ℝ := fun t ↦ v (Circle.exp t) with hw
  have hwc : Continuous w := hv.comp (by fun_prop)
  have hπ := Real.pi_pos
  have hinj : InjOn w (Ico 0 (2 * π)) := fun s hs t ht h ↦
    Circle.exp_injOn_Ico (by simp) hs ht (hi h)
  have hend : w (2 * π) = w 0 := by simp [hw]
  have hne : w 0 ≠ w π := fun h ↦ hπ.ne (hinj ⟨le_rfl, by linarith⟩ ⟨hπ.le, by linarith⟩ h)
  set y := (w 0 + w π) / 2 with hy
  have hyne : ∀ t, t = 0 ∨ t = π ∨ t = 2 * π → w t ≠ y := by
    rintro t (rfl | rfl | rfl) <;> intro h
    · exact hne (by linarith)
    · exact hne (by linarith)
    · exact hne (by linarith)
  have hy1 : y ∈ uIcc (w 0) (w π) := by
    rcases le_total (w 0) (w π) with h | h
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  have hy2 : y ∈ uIcc (w π) (w (2 * π)) := by rw [hend, uIcc_comm]; exact hy1
  obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc hwc.continuousOn hy1
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hwc.continuousOn hy2
  rw [uIcc_of_le hπ.le] at hs
  rw [uIcc_of_le (by linarith)] at ht
  have hsπ : s < π := hs.2.lt_of_ne fun h ↦ hyne s (Or.inr (Or.inl h)) hsy
  have ht2 : t < 2 * π := ht.2.lt_of_ne fun h ↦ hyne t (Or.inr (Or.inr h)) hty
  have := hinj ⟨hs.1, by linarith⟩ ⟨by linarith [ht.1], ht2⟩ (hsy.trans hty.symm)
  linarith [ht.1]

/-- A Jordan curve disconnects the plane. -/
lemma not_isPreconnected_compl_range (hγ : Continuous γ) (hinj : Injective γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  set e : ℝ → ℂ := fun t ↦ γ (Circle.exp t) with he
  have hec : Continuous e := hγ.comp (by fun_prop)
  have hπ := Real.pi_pos
  set A := e '' Icc 0 π with hA
  set B := e '' Icc (-π) 0 with hB
  have hper : e (-π) = e π := by
    simp only [he]; rw [← Circle.exp_add_two_pi (-π), show -π + 2 * π = π by ring]
  have hI : A ∩ B = {e 0} ∪ {e π} := by
    refine subset_antisymm ?_ (union_subset (singleton_subset_iff.2 ?_) (singleton_subset_iff.2 ?_))
    · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      rcases ht.1.eq_or_lt with h | h
      · right; rw [mem_singleton_iff, ← hts, ← h, hper]
      have hkey : t = s := Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith)
        ⟨h, by linarith [ht.2]⟩
        ⟨by linarith [hs.1], hs.2⟩ (hinj hts)
      left; rw [mem_singleton_iff, show s = 0 by linarith [hs.1, ht.2, hkey]]
    · exact ⟨⟨0, ⟨le_rfl, hπ.le⟩, rfl⟩, 0, ⟨by linarith, le_rfl⟩, rfl⟩
    · exact ⟨⟨π, ⟨hπ.le, le_rfl⟩, rfl⟩, -π, ⟨le_rfl, by linarith⟩, hper⟩
  have hC : range γ = A ∪ B := by
    refine subset_antisymm ?_ (union_subset (image_subset_iff.2 fun t _ ↦ mem_range_self _)
      (image_subset_iff.2 fun t _ ↦ mem_range_self _))
    rintro _ ⟨u, rfl⟩
    have hu : e (arg (u : ℂ)) = γ u := by simp [he, Circle.exp_arg]
    rcases le_total 0 (arg (u : ℂ)) with h | h
    · exact Or.inl ⟨_, ⟨h, arg_le_pi _⟩, hu⟩
    · exact Or.inr ⟨_, ⟨(neg_pi_lt_arg _).le, h⟩, hu⟩
  have hne : e 0 ≠ e π := fun h ↦
    hπ.ne (Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith) ⟨by linarith, hπ.le⟩
      ⟨by linarith, le_rfl⟩ (hinj h))
  rw [hC]
  exact not_isPreconnected_compl_union (isCompact_Icc.image hec) (isCompact_Icc.image hec)
    isClosed_singleton isClosed_singleton hI (disjoint_singleton.2 hne) rfl rfl
    (isPreconnected_Icc.image _ hec.continuousOn) Subset.rfl ⟨0, ⟨le_rfl, hπ.le⟩, rfl⟩
    ⟨π, ⟨hπ.le, le_rfl⟩, rfl⟩
    (isPreconnected_Icc.image _ hec.continuousOn) Subset.rfl ⟨0, ⟨by linarith, le_rfl⟩, rfl⟩
    ⟨-π, ⟨le_rfl, by linarith⟩, hper⟩

/-- A component of the complement of a Jordan curve has connected complement. -/
lemma isPreconnected_compl_connectedComponentIn_compl_range (hγ : Continuous γ) (a : ℂ) :
    IsPreconnected (connectedComponentIn (range γ)ᶜ a)ᶜ := by
  set C := range γ with hC
  have hopen : IsOpen Cᶜ := (isCompact_range hγ).isClosed.isOpen_compl
  set Ω := connectedComponentIn Cᶜ a
  refine isPreconnected_of_forall (γ 1) fun x hx ↦ ?_
  have hCΩ : C ⊆ Ωᶜ := fun y hy h ↦ connectedComponentIn_subset _ _ h hy
  have hCp : IsPreconnected C := isPreconnected_range hγ
  by_cases hxC : x ∈ C
  · exact ⟨C, hCΩ, mem_range_self 1, hxC, hCp⟩
  set O := connectedComponentIn Cᶜ x
  have hxO : x ∈ O := mem_connectedComponentIn hxC
  obtain ⟨y, hy⟩ : (frontier O).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨x, hxO⟩, fun h ↦ ?_⟩
    exact connectedComponentIn_subset Cᶜ x (h ▸ mem_univ (γ 1) : γ 1 ∈ O) (mem_range_self 1)
  have hyC : y ∈ C := not_notMem.1 (frontier_connectedComponentIn_subset_compl hopen x hy)
  refine ⟨C ∪ closure O, union_subset hCΩ fun z hz hzΩ ↦ ?_, Or.inl (mem_range_self 1),
    Or.inr (subset_closure hxO),
    hCp.union y hyC (frontier_subset_closure hy) isPreconnected_connectedComponentIn.closure⟩
  have hzO : z ∈ O := closure_connectedComponentIn_inter_subset hopen x
    ⟨hz, connectedComponentIn_subset _ _ hzΩ⟩
  refine hx ?_
  rw [show Ω = O from (connectedComponentIn_eq hzΩ).trans (connectedComponentIn_eq hzO).symm]
  exact hxO

/-- Some component of the complement of a Jordan curve is bounded; its complement is connected. -/
lemma exists_jordanDomain (hγ : Continuous γ) (hinj : Injective γ) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ IsConnected Ω ∧ IsBounded Ω ∧ Disjoint Ω (range γ) ∧
      frontier Ω ⊆ range γ ∧ IsPreconnected Ωᶜ := by
  set C := range γ with hC
  have hCc : IsCompact C := isCompact_range hγ
  have hopen : IsOpen Cᶜ := hCc.isClosed.isOpen_compl
  obtain ⟨a, ha, hbd⟩ : ∃ a ∈ Cᶜ, IsBounded (connectedComponentIn Cᶜ a) := by
    by_contra! h
    refine not_isPreconnected_compl_range hγ hinj ?_
    rcases Cᶜ.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · exact he ▸ isPreconnected_empty
    · convert isPreconnected_connectedComponentIn (F := Cᶜ) (x := a)
      refine subset_antisymm (fun x hx ↦ ?_) (connectedComponentIn_subset _ _)
      rw [connectedComponentIn_eq_of_not_isBounded hCc.isBounded (h a ha) (h x hx)]
      exact mem_connectedComponentIn hx
  exact ⟨connectedComponentIn Cᶜ a, hopen.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 ha, hbd,
    disjoint_left.2 fun x hx hxC ↦ connectedComponentIn_subset _ _ hx hxC,
    (frontier_connectedComponentIn_subset_compl hopen a).trans (compl_compl C).le,
    isPreconnected_compl_connectedComponentIn_compl_range hγ a⟩

/-- **Jordan–Schoenflies theorem**, with the domain given: a bounded component of the complement of
a Jordan curve is the interior of an embedded closed disc with boundary the curve. -/
theorem exists_jordan_disc_of_isBounded (hγ : Continuous γ) (hinj : Injective γ) {a : ℂ}
    (ha : a ∉ range γ) (hΩb : IsBounded (connectedComponentIn (range γ)ᶜ a)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ F '' ball 0 1 = connectedComponentIn (range γ)ᶜ a ∧
      frontier (F '' ball 0 1) = range γ := by
  set Ω := connectedComponentIn (range γ)ᶜ a
  have hopen : IsOpen (range γ)ᶜ := (isCompact_range hγ).isClosed.isOpen_compl
  have hΩo : IsOpen Ω := hopen.connectedComponentIn
  have hΩc : IsConnected Ω := isConnected_connectedComponentIn_iff.2 ha
  have hdisj : Disjoint Ω (range γ) :=
    disjoint_left.2 fun x hx hxC ↦ connectedComponentIn_subset _ _ hx hxC
  have hfr : frontier Ω ⊆ range γ :=
    (frontier_connectedComponentIn_subset_compl hopen a).trans (compl_compl _).le
  have hΩcc := isPreconnected_compl_connectedComponentIn_compl_range hγ a
  obtain ⟨f, g, hf, hm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hΩo hΩc hΩb
    fun h hh h0 ↦ hasLogOn_of_isPreconnected_compl hΩo hΩb hΩcc hh.continuousOn h0
  obtain ⟨F, hFc, hFi, hFeq, hFS⟩ := exists_continuousOn_closedBall_extension hΩo
    hΩc.isPreconnected hfr hdisj hγ hinj hΩb hf hm hg.continuousOn hgm hinv
  have himage : F '' ball 0 1 = Ω := by
    rw [hFeq.image_eq]
    exact hm.image_subset.antisymm fun x hx ↦ ⟨g x, hgm hx, hinv.2 hx⟩
  let e := (hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  set h : Circle → Circle := fun u ↦ e.symm ⟨F u, hFS (hcirc u)⟩ with hh
  have hhc : Continuous h := e.symm.continuous.comp
    ((hFc.comp_continuous continuous_subtype_val fun u ↦
      sphere_subset_closedBall (hcirc u)).subtype_mk _)
  have hhi : Injective h := fun u v huv ↦ Subtype.ext (hFi (sphere_subset_closedBall (hcirc u))
    (sphere_subset_closedBall (hcirc v)) (congrArg Subtype.val (e.symm.injective huv)))
  have hsphere : F '' sphere 0 1 = range γ := by
    refine hFS.image_subset.antisymm ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle hhc hhi v
    refine ⟨u, hcirc u, ?_⟩
    have := congrArg (fun w ↦ (e w : ℂ)) hu
    simp only [hh, e.apply_symm_apply] at this
    exact this.trans rfl
  refine ⟨F, hFc, hFi, hsphere, himage, ?_⟩
  rw [himage]
  refine hfr.antisymm ?_
  rw [hΩo.frontier_eq, ← hsphere]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨?_, fun h' ↦ disjoint_left.1 hdisj h' (hFS hz)⟩
  rw [← himage]
  refine ContinuousWithinAt.mem_closure_image
    ((hFc z (sphere_subset_closedBall hz)).mono ball_subset_closedBall) ?_
  rw [closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall hz

/-- **Jordan–Schoenflies theorem**: a Jordan curve in the plane bounds an embedded closed disc,
whose interior is a bounded domain with connected complement and with frontier the curve. -/
theorem exists_jordan_disc (hγ : Continuous γ) (hinj : Injective γ) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ IsOpen (F '' ball 0 1) ∧ IsBounded (F '' ball 0 1) ∧
      IsPreconnected (F '' ball 0 1)ᶜ ∧ frontier (F '' ball 0 1) = range γ := by
  obtain ⟨Ω, hΩo, ⟨⟨a, ha⟩, hΩc⟩, hΩb, hdisj, hfr, hΩcc⟩ := exists_jordanDomain hγ hinj
  have haC : a ∉ range γ := disjoint_left.1 hdisj ha
  have hΩ : connectedComponentIn (range γ)ᶜ a = Ω := by
    refine ((hΩc.subset_connectedComponentIn ha (disjoint_left.1 hdisj)).antisymm'
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union hΩo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun y hy ↦ or_iff_not_imp_left.2 fun hyΩ h ↦ connectedComponentIn_subset _ _ hy
          (hfr (hΩo.frontier_eq ▸ ⟨h, hyΩ⟩))) ⟨a, mem_connectedComponentIn haC, ha⟩))
  obtain ⟨F, hFc, hFi, hFS, himage, hfr'⟩ :=
    exists_jordan_disc_of_isBounded hγ hinj haC (hΩ.symm ▸ hΩb)
  rw [hΩ] at himage
  exact ⟨F, hFc, hFi, hFS, himage ▸ hΩo, himage ▸ hΩb, himage ▸ hΩcc, hfr'⟩

lemma closure_subset_of_frontier_subset {Ω Ω' : Set ℂ} (hΩb : IsBounded Ω)
    (hΩc : IsPreconnected Ωᶜ) (hΩo' : IsOpen Ω') (hΩb' : IsBounded Ω')
    (hfr : frontier Ω' ⊆ Ω) : closure Ω' ⊆ Ω := by
  rw [← compl_subset_compl]
  obtain ⟨x, hx⟩ : (Ω ∪ closure Ω')ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h ↦ NormedSpace.unbounded_univ ℝ ℂ
      (h ▸ hΩb.union hΩb'.closure)
  rw [compl_union] at hx
  refine hΩc.subset_left_of_subset_union (v := Ω') isClosed_closure.isOpen_compl hΩo'
    (disjoint_compl_left.mono_right subset_closure) (fun y hy ↦ ?_) ⟨x, hx⟩
  by_contra h
  rw [mem_union, mem_compl_iff, not_or, not_not] at h
  exact hy (hfr (hΩo'.frontier_eq ▸ h))

/-- Translates of a Jordan domain whose curves are disjoint have disjoint closures. -/
theorem disjoint_closure_add {Ω : Set ℂ} {v : ℂ} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    (hΩc : IsPreconnected Ω) (hΩcc : IsPreconnected Ωᶜ) (hfr : IsConnected (frontier Ω))
    (hv : v ≠ 0) (hd : ∀ x ∈ frontier Ω, x + v ∉ frontier Ω) :
    ∀ x ∈ closure Ω, x + v ∉ closure Ω := by
  set C := frontier Ω with hC
  have hsplit : ∀ y, y ∈ closure Ω ↔ y ∈ Ω ∨ y ∈ C := fun y ↦ by
    rw [hC, hΩo.frontier_eq, Set.mem_sdiff]
    exact ⟨fun h ↦ (em (y ∈ Ω)).imp_right fun h' ↦ ⟨h, h'⟩,
      fun h ↦ h.elim (fun h ↦ subset_closure h) And.left⟩
  have key : ∀ w : ℂ, w ≠ 0 → (∀ x ∈ C, x + w ∉ C) → ∀ x ∈ C, x + w ∉ Ω := by
    intro w hw hdw x hx hxw
    have hall : (fun y ↦ y + w) '' C ⊆ Ω :=
      (hfr.isPreconnected.image _ (by fun_prop)).subset_left_of_subset_union
        (v := (closure Ω)ᶜ) hΩo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (by
          rintro _ ⟨y, hy, rfl⟩
          by_contra h
          rw [mem_union, mem_compl_iff, not_or, not_not, hsplit] at h
          exact h.2.elim h.1 (hdw y hy))
        ⟨x + w, mem_image_of_mem _ hx, hxw⟩
    have hsub : ∀ y ∈ closure Ω, y + w ∈ Ω := by
      have := closure_subset_of_frontier_subset hΩb hΩcc (Ω' := Homeomorph.addRight w '' Ω)
        ((Homeomorph.addRight w).isOpenMap _ hΩo)
        ((Metric.isBounded_iff_subset_closedBall (w : ℂ)).2 (by
          obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
          refine ⟨R, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          simpa [dist_eq_norm] using hR hy))
        (by rw [← Homeomorph.image_frontier]; exact hall)
      rw [← Homeomorph.image_closure] at this
      exact fun y hy ↦ this ⟨y, hy, rfl⟩
    have hiter : ∀ n : ℕ, x + n • w ∈ closure Ω := fun n ↦ by
      induction n with
      | zero => simpa using frontier_subset_closure hx
      | succ n ih => rw [succ_nsmul, ← add_assoc]; exact subset_closure (hsub _ ih)
    obtain ⟨R, hR⟩ := hΩb.closure.subset_closedBall x
    obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖w‖)
    have h1 := mem_closedBall.1 (hR (hiter n))
    rw [dist_eq_norm, add_sub_cancel_left, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h1
    rw [div_lt_iff₀ (norm_pos_iff.2 hw)] at hn
    linarith
  have hneg : ∀ x ∈ C, x + -v ∉ C := fun x hx h ↦
    hd _ h (by simpa using hx)
  intro x hx hxv
  rw [hsplit] at hx hxv
  rcases hx, hxv with ⟨hx | hx, hxv | hxv⟩
  · -- a translate of the domain that meets it contains no point of its frontier
    have hΩsub : (fun y ↦ y + v) '' Ω ⊆ Ω :=
      (hΩc.image _ (by fun_prop)).subset_left_of_subset_union
        (v := (closure Ω)ᶜ) hΩo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (by
          rintro _ ⟨y, hy, rfl⟩
          by_contra h
          rw [mem_union, mem_compl_iff, not_or, not_not, hsplit] at h
          exact h.2.elim h.1 fun hC' ↦ key (-v) (neg_ne_zero.2 hv) hneg _ hC' (by simpa using hy))
        ⟨x + v, mem_image_of_mem _ hx, hxv⟩
    obtain ⟨c, hc⟩ := hfr.nonempty
    have h1 : c + v ∈ closure Ω := by
      refine closure_mono hΩsub ?_
      exact image_closure_subset_closure_image (by fun_prop)
        (mem_image_of_mem _ (frontier_subset_closure hc))
    exact ((hsplit _).1 h1).elim (key v hv hd c hc) (hd c hc)
  · exact key (-v) (neg_ne_zero.2 hv) hneg _ hxv (by simpa using hx)
  · exact key v hv hd x hx hxv
  · exact hd x hx hxv

end Canon

end
