import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Colour

/-!
# Connected parts of chord diagrams

A diagram is, up to order, a juxtaposition of connected diagrams. For a crossingless diagram
without turns the colours of the parts add up to its colour, and the skein of its colour is a unit
multiple of the product of the skeins of the parts.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

/-- What is left of a diagram outside one of its parts that is a diagram is a diagram. -/
lemma IsState.of_append_left {disc : β × Bool → ℕ} {k r : List (Port β × Port β)}
    (h : IsState disc (k ++ r)) (hk : IsState disc k) : IsState disc r := by
  have hnd := h.nodup
  rw [ends_append] at hnd
  refine ⟨hnd.of_append_right, fun p hp => ?_, fun c hc => h.disc_eq c (List.mem_append_right k hc)⟩
  have hmem := h.partner_mem p (by simp [hp])
  rw [ends_append, List.mem_append] at hmem
  refine hmem.resolve_left fun hk' => ?_
  have hpk := hk.partner_mem _ hk'
  rw [show partner (partner p) = p by simp [partner]] at hpk
  exact List.disjoint_of_nodup_append hnd hpk hp

open Classical in
/-- A diagram is, up to order, a juxtaposition of connected diagrams. -/
theorem IsState.exists_isConnected_parts {disc : β × Bool → ℕ} {l : List (Port β × Port β)}
    (h : IsState disc l) : ∃ L : List (List (Port β × Port β)),
      (∀ k ∈ L, IsState disc k ∧ IsConnected disc k) ∧ L.flatten.Perm l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  rcases eq_or_ne l [] with rfl | hl
  · exact ⟨[], by simp, by simp⟩
  obtain ⟨k, hk, hmin⟩ := (l.sublists.toFinset.filter fun k => k ≠ [] ∧ IsState disc k)
    |>.exists_min_image List.length ⟨l, by simp [hl, h]⟩
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_sublists] at hk hmin
  obtain ⟨hkl, hk0, hks⟩ := hk
  obtain ⟨r, hr⟩ : ∃ r, (k ++ r).Perm l := hkl.exists_perm_append.imp fun _ h => h.symm
  obtain ⟨L, hL, hLp⟩ := ih r.length (by
      have := hr.length_eq
      have := List.length_pos_iff.2 hk0
      simp only [List.length_append] at *
      omega) ((h.perm hr.symm).of_append_left hks) rfl
  refine ⟨k :: L, List.forall_mem_cons.2 ⟨⟨hks, hk0, fun k' hsub hk' => ?_⟩, hL⟩, ?_⟩
  · refine or_iff_not_imp_left.2 fun hne => hsub.eq_of_length_le ?_
    exact hmin k' ⟨hsub.trans hkl, hne, hk'⟩
  · rw [List.flatten_cons]
    exact (hLp.append_left k).trans hr

variable [Fintype β]

/-- The colour of a juxtaposition of several diagrams. -/
lemma colour_flatten (pos : β × Bool → ℕ) (L : List (List (Port β × Port β))) :
    colour pos L.flatten = (L.map (colour pos)).sum := by
  induction L with
  | nil => simp [colour_nil]
  | cons k L ih => rw [List.flatten_cons, colour_append, ih, List.map_cons, List.sum_cons]

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

omit [Fintype β] in
/-- The skein of a juxtaposition of several diagrams is a unit multiple of their product. -/
theorem unitMultiple_val_flatten {L : List (List (Port β × Port β))}
    (hL : ∀ k ∈ L, IsState C.disc k) (h : IsState C.disc L.flatten) :
    UnitMultiple R (C.val L.flatten) (L.map C.val).prod := by
  induction L with
  | nil => exact ⟨1, by simp [C.val_nil]⟩
  | cons k L ih =>
    have hk := hL k (by simp)
    rw [List.flatten_cons] at h
    obtain ⟨u, hu⟩ := ih (fun m hm => hL m (by simp [hm])) (h.of_append_left hk)
    obtain ⟨v, hv⟩ := C.val_append k L.flatten hk (h.of_append_left hk) h
    refine ⟨v * u, ?_⟩
    rw [List.flatten_cons, List.map_cons, List.prod_cons, hv, hu, mul_smul_comm, smul_smul,
      Units.val_mul]

/-- A crossingless diagram without turns splits into connected ones, whose colours add up to its
colour and whose skeins multiply, up to a unit, to the skein of its colour. -/
theorem exists_connected_parts {l : List (Port β × Port β)} (hl : IsState C.disc l)
    (hc : IsCrossingless C.pos l) (ht : ¬HasTurn l) :
    ∃ L : List (List (Port β × Port β)),
      (∀ k ∈ L, IsState C.disc k ∧ IsCrossingless C.pos k ∧ ¬HasTurn k ∧ IsConnected C.disc k) ∧
      colour C.pos l = (L.map (colour C.pos)).sum ∧
      UnitMultiple R (C.colourVal (colour C.pos l)) (L.map C.val).prod := by
  obtain ⟨L, hL, hp⟩ := hl.exists_isConnected_parts
  have hmem : ∀ {k}, k ∈ L → ∀ c ∈ k, c ∈ l := fun {k} hk c hck =>
    hp.mem_iff.1 (List.mem_flatten.2 ⟨k, hk, hck⟩)
  have hs : IsState C.disc L.flatten := hl.perm hp.symm
  have hsc : IsCrossingless C.pos L.flatten := fun x hx y hy =>
    hc x (hp.mem_iff.1 hx) y (hp.mem_iff.1 hy)
  have hst : ¬HasTurn L.flatten := fun ⟨c, hcm, e⟩ => ht ⟨c, hp.mem_iff.1 hcm, e⟩
  refine ⟨L, fun k hk => ⟨(hL k hk).1, fun x hx y hy => hc x (hmem hk x hx) y (hmem hk y hy),
    fun ⟨c, hcm, e⟩ => ht ⟨c, hmem hk c hcm, e⟩, (hL k hk).2⟩, ?_, ?_⟩
  · rw [← colour_flatten, colour_perm _ hp]
  · rw [← colour_perm _ hp]
    obtain ⟨u, hu⟩ := C.unitMultiple_val_flatten (fun k hk => (hL k hk).1) hs
    obtain ⟨v, hv⟩ := C.unitMultiple_colourVal hs hsc hst
    refine ⟨v⁻¹ * u, ?_⟩
    rw [Units.val_mul, ← smul_smul, ← hu, hv, smul_smul, Units.inv_mul, one_smul]

end Rules

end Canon.ChordCalculus
