/-
The collapse of a second derived complex onto a derived neighbourhood.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Canon.Lemmas.HandleCalculus.Collapse.Toggle
import Canon.Lemmas.HandleCalculus.Collapse.Union
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells

/-!
# Derived collapses

Let `M` collapse onto `L` and let every face of `M` with all vertices in a set `U` be in `L`.
Then the derived complex of `M` collapses onto the chains of faces of `L` together with the
chains all of whose faces meet `U`.  For the empty set this is the derived collapse; used again
on the derived complexes, with the vertices of that of `L`, it gives the collapse of the second
derived complex onto the neighbourhood of `L`, the union of dual cells.

* `HandleCalculus.derivedKept`: what is left of the derived complex.
* `HandleCalculus.reflTransGen_derivedKept`: the collapse.
* `HandleCalculus.exists_full_collapse`: the collapse onto a subcomplex of all faces on some vertices.
* `HandleCalculus.exists_collapse_dualCells`: the collapse onto the dual cells of the vertices.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex
open Canon.Ends

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The faces of the derived complex of `M` whose chains lie in `L` or consist of faces that
meet `U`. -/
def derivedKept (M L : SimplicialComplex ℝ E) (c : Finset E → E) (hc : IsCentreMap M c)
    (U : Set E) : SimplicialComplex ℝ E :=
  restrictFaces (derived M c hc)
    (fun x => (∀ s ∈ M.faces, c s ∈ x → s ∈ L.faces) ∨
      ∀ s ∈ M.faces, c s ∈ x → ∃ y ∈ s, y ∈ U)
    fun _ _ hts h => h.imp (fun h s hs hx => h s hs (hts hx)) fun h s hs hx => h s hs (hts hx)

omit [DecidableEq E] in
/-- Centres of a complex are centres of its subcomplexes. -/
theorem isCentreMap_of_subset {M L : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap M c) (h : L.faces ⊆ M.faces) : IsCentreMap L c :=
  fun s hs => hc s (h hs)

/-- A face is among those of a chain exactly when its centre is among theirs. -/
theorem centre_mem_image_iff {M : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap M c) {C : Finset (Finset E)} (hC : IsFaceChain M C) {s : Finset E}
    (hs : s ∈ M.faces) : c s ∈ C.image c ↔ s ∈ C := by
  refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem c h⟩
  obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 h
  exact hc.injOn (hC.1 t ht) hs hts ▸ ht

/-- The chains of what is left. -/
theorem mem_derivedKept {M L : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap M c) {U : Set E} {x : Finset E} :
    x ∈ (derivedKept M L c hc U).faces ↔ ∃ C, IsFaceChain M C ∧ C.Nonempty ∧ C.image c = x ∧
      ((∀ s ∈ C, s ∈ L.faces) ∨ ∀ s ∈ C, ∃ y ∈ s, y ∈ U) := by
  constructor
  · rintro ⟨⟨C, hC, hne, rfl⟩, h⟩
    exact ⟨C, hC, hne, rfl, h.imp
      (fun h s hs => h s (hC.1 s hs) (Finset.mem_image_of_mem c hs))
      fun h s hs => h s (hC.1 s hs) (Finset.mem_image_of_mem c hs)⟩
  · rintro ⟨C, hC, hne, rfl, h⟩
    exact ⟨⟨C, hC, hne, rfl⟩, h.imp
      (fun h s hs hx => h s ((centre_mem_image_iff hc hC hs).1 hx))
      fun h s hs hx => h s ((centre_mem_image_iff hc hC hs).1 hx)⟩

/-- The derived complex of an elementary collapse. -/
theorem reflTransGen_derivedKept_step {M M₁ : SimplicialComplex ℝ E}
    (h : IsElementaryCollapse M M₁) (hM : M.faces.Finite) {c : Finset E → E}
    (hc : IsCentreMap M c) {U : Set E} (hU : ∀ s ∈ M.faces, ↑s ⊆ U → s ∈ M₁.faces) :
    Relation.ReflTransGen IsElementaryCollapse (derived M c hc) (derivedKept M M₁ c hc U) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hM₁⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, σ \ τ = {a} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hτσ, hcard, Nat.add_sub_cancel_left])
  have haσ : a ∈ σ := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).1
  have haτ : a ∉ τ := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).2
  have hστ : ∀ x ∈ σ, x = a ∨ x ∈ τ := fun x hx => by
    by_cases hxt : x ∈ τ
    · exact Or.inr hxt
    · exact Or.inl (Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hx, hxt⟩))
  have hnot : ∀ s ∈ M.faces, s ∉ M₁.faces → s = σ ∨ s = τ := fun s hs h => by
    rw [hM₁] at h
    by_contra h'
    exact h ⟨hs, h'⟩
  obtain ⟨b, hbτ, hbU⟩ : ∃ b ∈ τ, b ∉ U := not_subset.1 fun hsub => by
    have := hU τ hτ hsub
    rw [hM₁] at this
    exact this.2 (Or.inr rfl)
  -- the rule on chains
  let u : Finset E := insert a (σ.filter (· ∈ U))
  let m : Finset (Finset E) → Finset E := fun C => (C.filter (a ∉ ·)).sup id
  let Exc : Finset (Finset E) → Prop := fun C => ∀ s ∈ C, (∀ x ∈ s, x ∉ U) → s = {a}
  let R : Finset (Finset E) → Finset E := fun C =>
    u.filter fun x => ∀ r ∈ C, ¬ r ⊆ u → x ∈ r
  let e : Finset (Finset E) → Finset E := fun C => if Exc C then R C else insert a (m C)
  let ℓ : Finset (Finset E) → ℕ := fun C =>
    if Exc C then σ.card - (R C).card else σ.card + 1 + (m C).card
  let Good : Finset (Finset E) → Prop := fun C =>
    IsFaceChain M C ∧ (σ ∈ C ∨ τ ∈ C) ∧ ∃ s ∈ C, ∀ x ∈ s, x ∉ U
  have hsubσ : ∀ C, Good C → ∀ s ∈ C, s ⊆ σ := by
    rintro C ⟨hC, h, -⟩ s hs
    rcases h with h | h <;> rcases hC.2 s hs _ h with h' | h'
    · exact h'
    · rcases hfree s (hC.1 s hs) (hτσ.trans h') with rfl | rfl
      exacts [hτσ, subset_rfl]
    · exact h'.trans hτσ
    · rcases hfree s (hC.1 s hs) h' with rfl | rfl
      exacts [hτσ, subset_rfl]
  have huσ : u ⊆ σ := Finset.insert_subset haσ (Finset.filter_subset _ _)
  have hσu : ¬ σ ⊆ u := fun h => by
    rcases Finset.mem_insert.1 (h (hτσ hbτ)) with h' | h'
    · exact haτ (h' ▸ hbτ)
    · exact hbU (Finset.mem_filter.1 h').2
  have hRsub : ∀ C, R C ⊆ u := fun C => Finset.filter_subset _ _
  have hm : ∀ C, Good C → a ∉ m C ∧ m C ⊆ σ ∧ ((m C).Nonempty → m C ∈ C) ∧
      ∀ s ∈ C, (a ∉ s → s ⊆ m C) ∧ (a ∈ s → m C ⊆ s) := by
    intro C hC
    have hle : ∀ s ∈ C, a ∉ s → s ⊆ m C := fun s hs has =>
      Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hs, has⟩)
    have hge : ∀ s ∈ C, a ∈ s → m C ⊆ s := fun s hs has => Finset.sup_le fun r hr => by
      obtain ⟨hr, har⟩ := Finset.mem_filter.1 hr
      exact (hC.1.2 r hr s hs).resolve_right fun h => har (h has)
    rcases (C.filter (a ∉ ·)).eq_empty_or_nonempty with h | h
    · have : m C = ∅ := by simp [m, h]
      exact ⟨by simp [this], by simp [this], fun h' => absurd this h'.ne_empty,
        fun s hs => ⟨hle s hs, hge s hs⟩⟩
    · obtain ⟨t, ht, htop⟩ := (hC.1.mono (Finset.filter_subset _ _)).exists_top h
      have : m C = t := le_antisymm (Finset.sup_le htop) (Finset.le_sup (f := id) ht)
      obtain ⟨ht, hat⟩ := Finset.mem_filter.1 ht
      exact ⟨this ▸ hat, this ▸ hsubσ C hC t ht, fun _ => this ▸ ht,
        fun s hs => ⟨hle s hs, hge s hs⟩⟩
  have hexc : ∀ C, Good C → Exc C →
      ({a} : Finset E) ∈ C ∧ a ∉ U ∧ (∀ s ∈ C, a ∈ s) ∧ σ ∈ C ∧ (∃ x ∈ R C, x ∈ U) ∧
        ∀ s ∈ C, (s ⊆ u → s ⊆ R C) ∧ (¬ s ⊆ u → R C ⊆ s) := by
    intro C hC hE
    obtain ⟨s₀, hs₀, hmiss⟩ := hC.2.2
    obtain rfl := hE s₀ hs₀ hmiss
    have hall : ∀ s ∈ C, a ∈ s := fun s hs => by
      rcases hC.1.2 s hs _ hs₀ with h | h
      · obtain ⟨y, hy⟩ := M.nonempty_of_mem_faces (hC.1.1 s hs)
        exact Finset.mem_singleton.1 (h hy) ▸ hy
      · exact h (Finset.mem_singleton_self a)
    have hσC : σ ∈ C := hC.2.1.resolve_right fun h => haτ (hall τ h)
    refine ⟨hs₀, hmiss a (Finset.mem_singleton_self a), hall, hσC, ?_,
      fun s hs => ⟨fun h x hx => ?_, fun h x hx => ?_⟩⟩
    · -- the least member outside `u` meets `U`
      obtain ⟨r, hr, hmin⟩ := (C.filter fun r => ¬ r ⊆ u).exists_min_image Finset.card
        ⟨σ, Finset.mem_filter.2 ⟨hσC, hσu⟩⟩
      obtain ⟨hrC, hru⟩ := Finset.mem_filter.1 hr
      have : ¬ ∀ x ∈ r, x ∉ U := fun hm' => hru (by
        rw [hE r hrC hm', Finset.singleton_subset_iff]; exact Finset.mem_insert_self _ _)
      push Not at this
      obtain ⟨x, hx, hxU⟩ := this
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hsubσ C hC r hrC hx, hxU⟩), fun r' hr' hr'u => ?_⟩, hxU⟩
      rcases hC.1.2 r hrC r' hr' with h' | h'
      · exact h' hx
      · exact Finset.eq_of_subset_of_card_le h' (hmin r' (Finset.mem_filter.2 ⟨hr', hr'u⟩)) ▸ hx
    · refine Finset.mem_filter.2 ⟨h hx, fun r hr hru => ?_⟩
      exact ((hC.1.2 s hs r hr).resolve_right fun h' => hru (h'.trans h)) hx
    · exact (Finset.mem_filter.1 hx).2 s hs h
  -- the two moves
  have hface : ∀ C, Good C → e C ∈ M.faces ∧ ∀ s ∈ C, s ⊆ e C ∨ e C ⊆ s := by
    intro C hC
    by_cases hE : Exc C
    · obtain ⟨-, -, hall, -, -, hR⟩ := hexc C hC hE
      simp only [e, if_pos hE]
      refine ⟨M.down_closed hσ ((hRsub C).trans huσ)
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, fun r hr _ => hall r hr⟩⟩,
        fun s hs => ?_⟩
      by_cases hsu : s ⊆ u
      exacts [Or.inl ((hR s hs).1 hsu), Or.inr ((hR s hs).2 hsu)]
    · obtain ⟨-, hmσ, -, hs'⟩ := hm C hC
      simp only [e, if_neg hE]
      refine ⟨M.down_closed hσ (Finset.insert_subset haσ hmσ) (Finset.insert_nonempty _ _),
        fun s hs => ?_⟩
      by_cases has : a ∈ s
      · exact Or.inr (Finset.insert_subset has ((hs' s hs).2 has))
      · exact Or.inl (((hs' s hs).1 has).trans (Finset.subset_insert _ _))
  have hsame : ∀ C D, Good C → Good D → (Exc D ↔ Exc C) → (Exc C → R D = R C) →
      (¬ Exc C → m D = m C) → e D = e C ∧ ℓ D = ℓ C := by
    intro C D hC hD hiff hR hm'
    by_cases hE : Exc C
    · simp [e, ℓ, hE, hiff.2 hE, hR hE]
    · simp [e, ℓ, hE, (not_congr hiff).2 hE, hm' hE]
  have hins : ∀ C, Good C →
      Good (insert (e C) C) ∧ e (insert (e C) C) = e C ∧ ℓ (insert (e C) C) = ℓ C := by
    intro C hC
    obtain ⟨hef, hcomp⟩ := hface C hC
    have hG : Good (insert (e C) C) := by
      refine ⟨⟨(Finset.forall_mem_insert _ _ _).2 ⟨hef, hC.1.1⟩, fun s hs t ht => ?_⟩,
        hC.2.1.imp (Finset.mem_insert_of_mem) Finset.mem_insert_of_mem,
        hC.2.2.imp fun s h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩⟩
      rcases Finset.mem_insert.1 hs with rfl | hs <;> rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [Or.inl subset_rfl, (hcomp t ht).symm, hcomp s hs, hC.1.2 s hs t ht]
    refine ⟨hG, hsame C _ hC hG ⟨fun h s hs => h s (Finset.mem_insert_of_mem hs),
      fun h s hs hmiss => ?_⟩ (fun hE => ?_) fun hE => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · obtain ⟨-, -, -, -, ⟨x, hx, hxU⟩, -⟩ := hexc C hC h
        simp only [e, if_pos h] at hmiss
        exact absurd hxU (hmiss x hx)
      · exact h s hs hmiss
    · refine Finset.filter_congr fun x _ => ?_
      rw [Finset.forall_mem_insert]
      exact and_iff_right_of_imp fun _ h' => absurd (show e C ⊆ u by
        simp only [e, if_pos hE]; exact hRsub C) h'
    · simp [m, Finset.filter_insert, e, hE]
  have hdel : ∀ C, Good C → e C ∈ C →
      Good (C.erase (e C)) ∧ e (C.erase (e C)) = e C ∧ ℓ (C.erase (e C)) = ℓ C := by
    intro C hC heC
    by_cases hE : Exc C
    · obtain ⟨haC, haU, -, hσC, ⟨x, hx, hxU⟩, -⟩ := hexc C hC hE
      have he : e C = R C := by simp [e, hE]
      have hne : e C ≠ {a} := fun h => haU (Finset.mem_singleton.1 (h ▸ he ▸ hx) ▸ hxU)
      have hG : Good (C.erase (e C)) := ⟨hC.1.mono (Finset.erase_subset _ _),
        Or.inl (Finset.mem_erase.2 ⟨fun h => hσu (h ▸ he ▸ hRsub C), hσC⟩),
        {a}, Finset.mem_erase.2 ⟨hne.symm, haC⟩, by simpa using haU⟩
      refine ⟨hG, hsame C _ hC hG ⟨fun _ => hE, fun _ s hs => hE s (Finset.mem_of_mem_erase hs)⟩
        (fun _ => ?_) fun h => absurd hE h⟩
      refine Finset.filter_congr fun x _ =>
        ⟨fun h r hr hru => h r (Finset.mem_erase.2 ⟨fun h' => hru ?_, hr⟩) hru,
          fun h r hr => h r (Finset.mem_of_mem_erase hr)⟩
      rw [h', he]
      exact hRsub C
    · obtain ⟨ham, hmσ, hmC, hs'⟩ := hm C hC
      have he : e C = insert a (m C) := by simp [e, hE]
      have hkeep : ∀ s ∈ C, a ∉ s → s ∈ C.erase (e C) := fun s hs has =>
        Finset.mem_erase.2 ⟨fun h => has (h ▸ he ▸ Finset.mem_insert_self _ _), hs⟩
      obtain ⟨s, hs, hmiss, hsa⟩ : ∃ s ∈ C.erase (e C), (∀ x ∈ s, x ∉ U) ∧ s ≠ {a} := by
        obtain ⟨s, hs, hmiss, hsa⟩ : ∃ s ∈ C, (∀ x ∈ s, x ∉ U) ∧ s ≠ {a} := by
          simpa [Exc] using hE
        by_cases hse : s = e C
        · rcases (m C).eq_empty_or_nonempty with h | h
          · exact absurd (by rw [hse, he, h]; rfl) hsa
          · exact ⟨m C, hkeep _ (hmC h) ham,
              fun x hx => hmiss x (hse ▸ he ▸ Finset.mem_insert_of_mem hx),
              fun h' => ham (h' ▸ Finset.mem_singleton_self a)⟩
        · exact ⟨s, Finset.mem_erase.2 ⟨hse, hs⟩, hmiss, hsa⟩
      have htop : σ ∈ C.erase (e C) ∨ τ ∈ C.erase (e C) := by
        rcases hC.2.1 with h | h
        · by_cases hσe : σ = e C
          · have hmτ : m C = τ := by
              have := congrArg (fun w : Finset E => w.erase a) (hσe.trans he)
              simp only [Finset.erase_insert ham] at this
              refine this.symm.trans (Finset.ext fun x => ?_)
              rw [Finset.mem_erase]
              exact ⟨fun ⟨hxa, hx⟩ => (hστ x hx).resolve_left hxa,
                fun hx => ⟨fun h => haτ (h ▸ hx), hτσ hx⟩⟩
            have hne' : (m C).Nonempty := hmτ ▸ M.nonempty_of_mem_faces hτ
            exact Or.inr (hkeep τ (hmτ ▸ hmC hne') haτ)
          · exact Or.inl (Finset.mem_erase.2 ⟨hσe, h⟩)
        · exact Or.inr (hkeep τ h haτ)
      have hG : Good (C.erase (e C)) :=
        ⟨hC.1.mono (Finset.erase_subset _ _), htop, s, hs, hmiss⟩
      refine ⟨hG, hsame C _ hC hG ⟨fun h => absurd (h s hs hmiss) hsa, fun h => absurd h hE⟩
        (fun h => absurd h hE) fun _ => ?_⟩
      simp only [m]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [he]
  have hmono : ∀ C D, Good C → Good D → C ⊆ D → ℓ C ≤ ℓ D ∧ (ℓ C = ℓ D → e C = e D) := by
    intro C D hC hD hCD
    have hR : R D ⊆ R C := Finset.monotone_filter_right u fun x _ h r hr => h r (hCD hr)
    have hmm : m C ⊆ m D := Finset.sup_mono (Finset.filter_subset_filter _ hCD)
    have hRσ : (R C).card ≤ σ.card := Finset.card_le_card ((hRsub C).trans huσ)
    have hRD := Finset.card_le_card hR
    have hmD := Finset.card_le_card hmm
    by_cases hE : Exc D
    · have hEC : Exc C := fun s hs => hE s (hCD hs)
      simp only [ℓ, e, if_pos hE, if_pos hEC]
      refine ⟨by omega, fun h => ?_⟩
      exact (Finset.eq_of_subset_of_card_le hR (by omega)).symm
    · by_cases hEC : Exc C
      · simp only [ℓ, e, if_neg hE, if_pos hEC]
        exact ⟨by omega, fun h => absurd h (by omega)⟩
      · simp only [ℓ, e, if_neg hE, if_neg hEC]
        refine ⟨by omega, fun h => ?_⟩
        rw [Finset.eq_of_subset_of_card_le hmm (by omega)]
  -- the faces
  let ch : Finset E → Finset (Finset E) := fun x => hM.toFinset.filter (c · ∈ x)
  have hch : ∀ C, IsFaceChain M C → ch (C.image c) = C := fun C hC => by
    ext s
    simp only [ch, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => (centre_mem_image_iff hc hC h.1).1 h.2,
      fun h => ⟨hC.1 s h, Finset.mem_image_of_mem c h⟩⟩
  have hout : ∀ C, IsFaceChain M C → C.Nonempty →
      (C.image c ∉ (derivedKept M M₁ c hc U).faces ↔ Good C) := by
    intro C hC hne
    constructor
    · intro h
      have h' : ¬ ((∀ s ∈ C, s ∈ M₁.faces) ∨ ∀ s ∈ C, ∃ y ∈ s, y ∈ U) := fun h' =>
        h ((mem_derivedKept hc).2 ⟨C, hC, hne, rfl, h'⟩)
      push Not at h'
      obtain ⟨⟨s, hs, hs₁⟩, t, ht, htU⟩ := h'
      refine ⟨hC, ?_, t, ht, htU⟩
      rcases hnot s (hC.1 s hs) hs₁ with rfl | rfl
      exacts [Or.inl hs, Or.inr hs]
    · intro hG h
      obtain ⟨D, hD, -, hDC, hkept⟩ := (mem_derivedKept hc).1 h
      obtain rfl : D = C := by rw [← hch C hC, ← hch D hD, hDC]
      obtain ⟨-, htop, t, ht, htU⟩ := hG
      rcases hkept with h | h
      · rcases htop with h' | h'
        · have := h _ h'
          rw [hM₁] at this
          exact this.2 (Or.inl rfl)
        · have := h _ h'
          rw [hM₁] at this
          exact this.2 (Or.inr rfl)
      · obtain ⟨y, hy, hyU⟩ := h t ht
        exact htU y hy hyU
  refine reflTransGen_collapse_of_toggle _ _ (finite_derived hM) (fun x hx => hx.1)
    (fun x => c (e (ch x))) (fun x => ℓ (ch x)) ?_ ?_ ?_
  · rintro x ⟨C, hC, hne, rfl⟩ hx
    have hG := (hout C hC hne).1 hx
    obtain ⟨hG', he, hℓ⟩ := hins C hG
    rw [hch C hC, ← Finset.image_insert, hch _ hG'.1, he, hℓ]
    exact ⟨⟨_, hG'.1, Finset.insert_nonempty _ _, rfl⟩, rfl, rfl⟩
  · rintro x ⟨C, hC, hne, rfl⟩ hx hmem
    have hG := (hout C hC hne).1 hx
    rw [hch C hC] at hmem ⊢
    have heC : e C ∈ C := (centre_mem_image_iff hc hC (hface C hG).1).1 hmem
    obtain ⟨hG', he, hℓ⟩ := hdel C hG heC
    obtain ⟨s, hs, -⟩ := hG'.2.2
    have himage : (C.image c).erase (c (e C)) = (C.erase (e C)).image c := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hy, s, hs, rfl⟩
        exact ⟨s, ⟨fun h => hy (h ▸ rfl), hs⟩, rfl⟩
      · rintro ⟨s, ⟨hse, hs⟩, rfl⟩
        exact ⟨fun h => hse (hc.injOn (hC.1 s hs) (hC.1 _ heC) h), s, hs, rfl⟩
    rw [himage, hch _ hG'.1, he, hℓ]
    exact ⟨⟨_, hG'.1, ⟨s, hs⟩, rfl⟩, (hout _ hG'.1 ⟨s, hs⟩).2 hG', rfl, rfl⟩
  · rintro x ⟨C, hC, hne, rfl⟩ y ⟨D, hD, hne', rfl⟩ hx hy hxy
    rw [hch C hC, hch D hD]
    obtain ⟨hle, heq⟩ := hmono C D ((hout C hC hne).1 hx) ((hout D hD hne').1 hy)
      fun s hs => (centre_mem_image_iff hc hD (hC.1 s hs)).1 (hxy (Finset.mem_image_of_mem c hs))
    exact ⟨hle, fun h => congrArg c (heq h)⟩

/-- **The derived collapse.** If `M` collapses onto `L` and `L` has every face of `M` with all
vertices in `U`, the derived complex of `M` collapses onto what is kept for `L` and `U`. -/
theorem reflTransGen_derivedKept {M L : SimplicialComplex ℝ E}
    (hcol : Relation.ReflTransGen IsElementaryCollapse M L) (hM : M.faces.Finite)
    {c : Finset E → E} (hc : IsCentreMap M c) {U : Set E}
    (hU : ∀ s ∈ M.faces, ↑s ⊆ U → s ∈ L.faces) :
    Relation.ReflTransGen IsElementaryCollapse (derived M c hc) (derivedKept M L c hc U) := by
  induction hcol using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [show derivedKept L L c hc U = derived L c hc from SimplicialComplex.ext (Set.ext fun x =>
      ⟨fun hx => hx.1, fun hx => ⟨hx, Or.inl fun s hs _ => hs⟩⟩)]
  | @head M M₁ hstep hrest ih =>
    have hsub₁ : M₁.faces ⊆ M.faces :=
      faces_subset_of_reflTransGen (Relation.ReflTransGen.single hstep)
    have hL₁ : L.faces ⊆ M₁.faces := faces_subset_of_reflTransGen hrest
    have hc₁ := isCentreMap_of_subset hc hsub₁
    have h₂ := ih (hM.subset hsub₁) hc₁ fun s hs h => hU s (hsub₁ hs) h
    refine (reflTransGen_derivedKept_step hstep hM hc fun s hs h => hL₁ (hU s hs h)).trans
      (reflTransGen_union (B := derivedKept M L c hc U) h₂ _ (Set.ext fun x => ?_) ?_ ?_)
    · constructor
      · intro hx
        obtain ⟨C, hC, hne, rfl, h | h⟩ := (mem_derivedKept hc).1 hx
        · exact Or.inl ⟨C, ⟨h, hC.2⟩, hne, rfl⟩
        · exact Or.inr ((mem_derivedKept hc).2 ⟨C, hC, hne, rfl, Or.inr h⟩)
      · rintro (⟨C, hC, hne, rfl⟩ | hx)
        · exact (mem_derivedKept hc).2
            ⟨C, ⟨fun s hs => hsub₁ (hC.1 s hs), hC.2⟩, hne, rfl, Or.inl hC.1⟩
        · obtain ⟨C, hC, hne, rfl, h⟩ := (mem_derivedKept hc).1 hx
          exact (mem_derivedKept hc).2
            ⟨C, hC, hne, rfl, h.imp (fun h s hs => hL₁ (h s hs)) id⟩
    · rintro x ⟨hx, hx'⟩
      exact ⟨hx, hx'.2.imp (fun h s hs => h s (hsub₁ hs)) fun h s hs => h s (hsub₁ hs)⟩
    · intro x hx
      obtain ⟨C, hC, hne, rfl, h⟩ := (mem_derivedKept hc₁).1 hx
      exact (mem_derivedKept hc).2 ⟨C, ⟨fun s hs => hsub₁ (hC.1 s hs), hC.2⟩, hne, rfl, h⟩

/-- A collapse onto a subcomplex becomes, on the derived complex, a collapse onto the subcomplex
of all faces with vertices in a set. -/
theorem exists_full_collapse {S L : SimplicialComplex ℝ E} (hS : S.faces.Finite)
    (hcol : Relation.ReflTransGen IsElementaryCollapse S L) :
    ∃ (T TV : SimplicialComplex ℝ E) (V : Set E),
      T.faces.Finite ∧ T.space = S.space ∧ Relation.ReflTransGen IsElementaryCollapse T TV ∧
      TV.space = L.space ∧ (∀ s, s ∈ TV.faces ↔ s ∈ T.faces ∧ ↑s ⊆ V) ∧
      (∀ s ∈ TV.faces, ∃ t ∈ L.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) := by
  classical
  let c₀ : Finset E → E := fun s => ∑ v ∈ s, (s.card : ℝ)⁻¹ • v
  have hc₀ : ∀ K : SimplicialComplex ℝ E, IsCentreMap K c₀ := fun K s hs =>
    ⟨fun _ => (s.card : ℝ)⁻¹,
      fun _ _ => inv_pos.2 (by exact_mod_cast (K.nonempty_of_mem_faces hs).card_pos),
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀
        (by exact_mod_cast (K.nonempty_of_mem_faces hs).card_pos.ne')], rfl⟩
  have hc := hc₀ S
  have hLS := faces_subset_of_reflTransGen hcol
  have h₁ := reflTransGen_derivedKept hcol hS hc (U := ∅) fun s hs h => by
    obtain ⟨x, hx⟩ := S.nonempty_of_mem_faces hs
    exact (h hx).elim
  have hTV : (derivedKept S L c₀ hc ∅).faces = (derived L c₀ (hc₀ L)).faces := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨C, hC, hne, rfl, h | h⟩ := (mem_derivedKept hc).1 hx
      · exact ⟨C, ⟨h, hC.2⟩, hne, rfl⟩
      · obtain ⟨t, ht⟩ := hne
        obtain ⟨z, -, hz⟩ := h t ht
        exact hz.elim
    · rintro ⟨C, hC, hne, rfl⟩
      exact (mem_derivedKept hc).2
        ⟨C, ⟨fun s hs => hLS (hC.1 s hs), hC.2⟩, hne, rfl, Or.inl hC.1⟩
  refine ⟨derived S c₀ hc, _, c₀ '' L.faces, finite_derived hS,
    (isSubdivision_derived hc).space_eq, h₁, ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun x hx => ?_⟩
  · rw [SimplicialComplex.ext hTV]
    exact (isSubdivision_derived _).space_eq
  · refine ⟨hx.1, ?_⟩
    rw [hTV] at hx
    obtain ⟨C, hC, -, rfl⟩ := hx
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    exact mem_image_of_mem c₀ (hC.1 s hs)
  · rintro ⟨⟨C, hC, hne, rfl⟩, h⟩
    refine (mem_derivedKept hc).2 ⟨C, hC, hne, rfl, Or.inl fun s hs => ?_⟩
    obtain ⟨t, ht, hts⟩ := h (Finset.mem_image_of_mem c₀ hs)
    exact hc.injOn (hLS ht) (hC.1 s hs) hts ▸ ht
  · rw [hTV] at hx
    obtain ⟨C, hC, hne, rfl⟩ := hx
    obtain ⟨t, ht, hle⟩ := hC.exists_top hne
    refine ⟨t, hC.1 t ht, fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
      (Canon.openFace_subset_convexHull s (hc₀ L s (hC.1 s hs)))

/-- What is kept for a subcomplex whose faces meet `U` fills the cells dual to the vertices in
`U`. -/
theorem space_derivedKept_eq_iUnion_dualCell {M L : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap M c) {U : Set E} (hLU : ∀ s ∈ L.faces, ∃ y ∈ s, y ∈ U) :
    (derivedKept M L c hc U).space =
      ⋃ v ∈ {v | v ∈ U ∧ ({v} : Finset E) ∈ M.faces}, dualCell M c {v} := by
  ext y
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq, mem_dualCell]
  constructor
  · intro hy
    obtain ⟨x, hx, hyx⟩ := mem_space_iff.1 hy
    obtain ⟨C, hC, hne, rfl, h⟩ := (mem_derivedKept hc).1 hx
    obtain ⟨r₀, hr₀, hmin⟩ := C.exists_min_image Finset.card hne
    have hle : ∀ r ∈ C, r₀ ⊆ r := fun r hr => (hC.2 r₀ hr₀ r hr).elim id fun h' =>
      (Finset.eq_of_subset_of_card_le h' (hmin r hr)).ge
    obtain ⟨v, hv, hvU⟩ := h.elim (fun h => hLU r₀ (h r₀ hr₀)) fun h => h r₀ hr₀
    exact ⟨v, ⟨hvU, M.down_closed (hC.1 r₀ hr₀)
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩, C, hC, hne,
      fun r hr => Finset.singleton_subset_iff.2 (hle r hr hv), hyx⟩
  · rintro ⟨v, ⟨hv, -⟩, C, hC, hne, hCv, hy⟩
    exact mem_space_iff.2 ⟨_, (mem_derivedKept hc).2 ⟨C, hC, hne, rfl,
      Or.inr fun r hr => ⟨v, Finset.singleton_subset_iff.1 (hCv r hr), hv⟩⟩, hy⟩

/-- A triangulation that collapses onto the subcomplex of all faces with vertices in `V` has a
space that collapses onto the cells dual to the vertices in `V`. -/
theorem polyhedronCollapses_dualCells {T TV : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (hcol : Relation.ReflTransGen IsElementaryCollapse T TV) {V : Set E}
    (hV : ∀ s, s ∈ TV.faces ↔ s ∈ T.faces ∧ ↑s ⊆ V) {c : Finset E → E} (hc : IsCentreMap T c) :
    PolyhedronCollapses T.space
      (⋃ v ∈ {v | v ∈ V ∧ ({v} : Finset E) ∈ T.faces}, dualCell T c {v}) :=
  ⟨derived T c hc, derivedKept T TV c hc V, finite_derived hT,
    (isSubdivision_derived hc).space_eq,
    space_derivedKept_eq_iUnion_dualCell hc fun s hs => by
      obtain ⟨y, hy⟩ := TV.nonempty_of_mem_faces hs
      exact ⟨y, hy, ((hV s).1 hs).2 hy⟩,
    reflTransGen_derivedKept hcol hT hc fun s hs h => (hV s).2 ⟨hs, h⟩⟩

/-- **The collapse onto the dual cells.** If `S` collapses onto `L`, whose faces have at most three
vertices, the space of `S` collapses onto the union of the cells dual to the vertices in a set `V`
of a subdivision `T`, in which every face with vertices in `V` has at most three. -/
theorem exists_collapse_dualCells {S L : SimplicialComplex ℝ E} (hS : S.faces.Finite)
    (hcol : Relation.ReflTransGen IsElementaryCollapse S L) (hL : ∀ s ∈ L.faces, s.card ≤ 3) :
    ∃ (T : SimplicialComplex ℝ E) (V : Set E) (c : Finset E → E),
      T.faces.Finite ∧ T.space = S.space ∧ IsCentreMap T c ∧
      (∀ r ∈ T.faces, ↑r ⊆ V → r.card ≤ 3) ∧
      (L.faces.Nonempty → ∃ v ∈ V, ({v} : Finset E) ∈ T.faces) ∧
      PolyhedronCollapses S.space
        (⋃ v ∈ {v | v ∈ V ∧ ({v} : Finset E) ∈ T.faces}, dualCell T c {v}) := by
  classical
  obtain ⟨T, TV, V, hT, hTS, hcolT, hsp, hV, href⟩ := exists_full_collapse hS hcol
  let c : Finset E → E := fun s => ∑ v ∈ s, (s.card : ℝ)⁻¹ • v
  have hc : IsCentreMap T c := fun s hs =>
    ⟨fun _ => (s.card : ℝ)⁻¹,
      fun _ _ => inv_pos.2 (by exact_mod_cast (T.nonempty_of_mem_faces hs).card_pos),
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀
        (by exact_mod_cast (T.nonempty_of_mem_faces hs).card_pos.ne')], rfl⟩
  refine ⟨T, V, c, hT, hTS, hc, fun r hr h => ?_, fun ⟨l, hl⟩ => ?_,
    hTS ▸ polyhedronCollapses_dualCells hT hcolT hV hc⟩
  · obtain ⟨t, ht, hrt⟩ := href r ((hV r).2 ⟨hr, h⟩)
    exact ((T.indep hr).card_le_card_of_subset_affineSpan
      (hrt.trans (convexHull_subset_affineSpan _))).trans (hL t ht)
  · obtain ⟨y, hy⟩ := L.nonempty_of_mem_faces hl
    obtain ⟨s, hs, -⟩ := mem_space_iff.1
      (hsp.symm ▸ L.convexHull_subset_space hl (subset_convexHull ℝ _ hy) : y ∈ TV.space)
    obtain ⟨v, hv⟩ := TV.nonempty_of_mem_faces hs
    exact ⟨v, ((hV s).1 hs).2 hv, T.down_closed ((hV s).1 hs).1
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩

end HandleCalculus
