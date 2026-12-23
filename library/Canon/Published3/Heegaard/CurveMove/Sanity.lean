import Canon.Published3.Heegaard.CurveMove
import Canon.Published3.Heegaard.RegionDistance
import Canon.Lemmas.Links3.Heegaard.CurveDiagrams

/-!
# Tests for finger moves and handleslides

Each move is determined by the arcs that it uses: two diagrams that arise by the same move are the
same up to the names of their darts. A finger move makes two crossings on each arc crossed, the tip
of the finger is a bigon and the rest of its inside consists of squares; a handleslide makes one
crossing for each crossing of the circle slid over, with squares between this circle and its copy.
The circles that are pushed or slid remain single circles.

The examples are diagrams of the three-sphere and of `L(2, 1)` on surfaces of genus one and two.
-/

namespace Published3.Heegaard

namespace CurveMoveTest

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type*} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {β : Set E} {W : Set F}
  {M' : CombinatorialMapB D' V' E' F'} {β' : Set E'} {W' : Set F'} {ι : D → D'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {β'' : Set E''} {W'' : Set F''} {ι'' : D → D''}

/-! ### Circles and regions of a diagram -/

/-- Both ends of an arc belong to it. -/
theorem edge_flip (d : D) : M.edge (M.flip d) = M.edge d :=
  ((M.edge_eq_iff _ _).2 (Or.inr rfl)).symm

/-- Going straight on leads to an arc of the same family. -/
theorem edge_straightOn_mem_iff (hM : IsCurveDiagram M β) (d : D) :
    M.edge (straightOn M d) ∈ β ↔ M.edge d ∈ β := by
  show M.edge (M.rot (M.rot (M.flip d))) ∈ β ↔ _
  rw [(hM _).2.2, (hM _).2.2, edge_flip, not_not]

/-- All arcs of a circle belong to the same family. -/
theorem edge_mem_iff_of_sameCycle (hM : IsCurveDiagram M β) {d e : D}
    (h : (straightOn M).SameCycle d e) : M.edge e ∈ β ↔ M.edge d ∈ β := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, edge_straightOn_mem_iff hM, ih]

/-- No circle runs along an arc in both directions. -/
theorem not_sameCycle_flip (hM : IsCurveDiagram M β) (d : D) :
    ¬ (straightOn M).SameCycle d (M.flip d) := by
  have hconj : ∀ e, straightOn M (M.flip (straightOn M e)) = M.flip e := fun e => by
    show M.rot (M.rot (M.flip (M.flip (M.rot (M.rot (M.flip e)))))) = _
    rw [M.flip_flip, (hM _).2.1]
  have hpow : ∀ (j : ℕ) e, (straightOn M ^ j) (M.flip ((straightOn M ^ j) e)) = M.flip e := by
    intro j
    induction j with
    | zero => exact fun e => rfl
    | succ j ih =>
      intro e
      have h1 : (straightOn M ^ (j + 1)) e = straightOn M ((straightOn M ^ j) e) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, pow_succ, Equiv.Perm.mul_apply, hconj, ih]
  intro h
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · refine M.flip_ne ((straightOn M ^ j) d) ((straightOn M ^ j).injective ?_)
    rw [hpow, ← hk, two_mul, pow_add, Equiv.Perm.mul_apply]
  · have h1 : M.flip ((straightOn M ^ j) d) = straightOn M ((straightOn M ^ j) d) := by
      refine (straightOn M ^ j).injective ?_
      rw [hpow, ← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_add]
      congr 2
      omega
    exact (hM (M.flip ((straightOn M ^ j) d))).1 h1.symm

/-- The side of a region that follows on a given one, in the walk with the region on the left. -/
theorem face_next (d : D) : M.face (M.rot⁻¹ (M.flip d)) = M.face d :=
  ((M.face_eq_iff _ _).2 ⟨1, rfl⟩).symm

/-- A walk around a region meets all its sides. -/
theorem mem_of_face_eq {l : List D} {d : D} (hd : d ∈ l) (h : ∀ e ∈ l, M.rot⁻¹ (M.flip e) ∈ l)
    {e : D} (he : M.face e = M.face d) : e ∈ l := by
  obtain ⟨k, -, rfl⟩ := ((M.face_eq_iff _ _).1 he.symm).exists_pow_eq'
  clear he
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [pow_succ']
    exact h _ ih

/-- The darts met in a walk around a region count its sides. -/
theorem sideCount_eq_length {l : List D} (hl : l.Nodup) {d : D} (hd : d ∈ l)
    (h : ∀ e ∈ l, M.face e = M.face d) (h' : ∀ e ∈ l, M.rot⁻¹ (M.flip e) ∈ l) :
    sideCount M (M.face d) = l.length := by
  classical
  have key : ∀ e, M.face e = M.face d ↔ e ∈ l.toFinset := fun e => by
    rw [List.mem_toFinset]
    exact ⟨mem_of_face_eq hd h', h e⟩
  rw [sideCount, Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup hl]

/-- A region around which a walk closes up after two sides is a bigon. -/
theorem sideCount_eq_two {d e : D} (h1 : M.rot⁻¹ (M.flip d) = e) (h2 : M.rot⁻¹ (M.flip e) = d)
    (h : [d, e].Nodup) : sideCount M (M.face d) = 2 := by
  refine sideCount_eq_length h List.mem_cons_self ?_ ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]
  · rw [← h1, face_next]
  · exact ⟨Or.inr h1, Or.inl h2⟩

/-- A region around which a walk closes up after four sides is a square. -/
theorem sideCount_eq_four {d₁ d₂ d₃ d₄ : D} (h1 : M.rot⁻¹ (M.flip d₁) = d₂)
    (h2 : M.rot⁻¹ (M.flip d₂) = d₃) (h3 : M.rot⁻¹ (M.flip d₃) = d₄)
    (h4 : M.rot⁻¹ (M.flip d₄) = d₁) (h : [d₁, d₂, d₃, d₄].Nodup) :
    sideCount M (M.face d₁) = 4 := by
  refine sideCount_eq_length h List.mem_cons_self ?_ ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]
  · rw [← h3, face_next, ← h2, face_next, ← h1, face_next]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h1, h2, h3, h4]
    simp

/-- The old diagram is made by two families of circles, since the new one is. -/
theorem isCurveDiagram_of_isKeptBy (h : IsKeptBy M β M' β' ι) (hι : Function.Injective ι) :
    IsCurveDiagram M β := by
  intro d
  refine ⟨fun hd => (h.1 (ι d)).1 ?_, hι ?_, ?_⟩
  · rw [h.2.1, h.2.1, hd]
  · simpa only [h.2.1] using (h.1 (ι d)).2.1
  · rw [← h.2.2, ← h.2.2, ← h.2.1, (h.1 (ι d)).2.2]

/-- Two diagrams that are made of an old one and of new crossings named in the same way have the
same darts in the same order around their crossings. -/
theorem exists_equiv_of_bijective {J : Type*} {z : J → D'} {z'' : J → D''}
    (hk : IsKeptBy M β M' β' ι) (hk' : IsKeptBy M β M'' β'' ι'')
    (h : Function.Bijective (Sum.elim ι fun p : J × Fin 4 => M'.rot^[p.2] (z p.1)))
    (h' : Function.Bijective (Sum.elim ι'' fun p : J × Fin 4 => M''.rot^[p.2] (z'' p.1))) :
    ∃ e : D' ≃ D'', (∀ d, e (ι d) = ι'' d) ∧ (∀ j, e (z j) = z'' j) ∧
      ∀ d, e (M'.rot d) = M''.rot (e d) := by
  obtain ⟨e, he⟩ : ∃ e : D' ≃ D'', ∀ s,
      e (Sum.elim ι (fun p : J × Fin 4 => M'.rot^[p.2] (z p.1)) s) =
        Sum.elim ι'' (fun p : J × Fin 4 => M''.rot^[p.2] (z'' p.1)) s :=
    ⟨(Equiv.ofBijective _ h).symm.trans (Equiv.ofBijective _ h'), fun s =>
      congrArg (Equiv.ofBijective _ h') ((Equiv.ofBijective _ h).symm_apply_apply s)⟩
  refine ⟨e, fun d => he (Sum.inl d), fun j => he (Sum.inr (j, 0)), fun d => ?_⟩
  obtain ⟨s, rfl⟩ := h.2 d
  rw [he]
  rcases s with d | ⟨j, k⟩
  · exact (congrArg e (hk.2.1 d)).trans ((he (Sum.inl _)).trans (hk'.2.1 d).symm)
  · fin_cases k
    · exact he (Sum.inr (j, 1))
    · exact he (Sum.inr (j, 2))
    · exact he (Sum.inr (j, 3))
    · exact (congrArg e (hk.1 (z j)).2.1).trans
        ((he (Sum.inr (j, 0))).trans (hk'.1 (z'' j)).2.1.symm)

/-! ### Finger moves -/

section Finger

variable {n : ℕ} {t : D} {a : Fin (n + 1) → D} {x y : Fin (n + 1) → D'}

/-- A finger is pushed in a diagram that is made by two families of circles. -/
theorem isCurveDiagram_of_isFingerMove (h : IsFingerMove M β W M' β' W' ι t a x y) :
    IsCurveDiagram M β :=
  isCurveDiagram_of_isKeptBy h.isKeptBy fun _ _ hd => Sum.inl_injective (h.bijective.1 hd)

/-- On each arc crossed a finger move makes two crossings, with four darts each. -/
theorem card_of_isFingerMove (h : IsFingerMove M β W M' β' W' ι t a x y) :
    Nat.card D' = Nat.card D + 8 * (n + 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ h.bijective), Nat.card_sum, Nat.card_prod,
    Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin]
  ring

/-- The darts at the new crossings are different. -/
theorem nodup_map_newDart (h : IsFingerMove M β W M' β' W' ι t a x y)
    {l : List ((Fin (n + 1) ⊕ Fin (n + 1)) × Fin 4)} (hl : l.Nodup) :
    (l.map fun p => M'.rot^[p.2] (Sum.elim x y p.1)).Nodup :=
  hl.map fun _ _ hpq => Sum.inr_injective (h.bijective.1 hpq)

/-- The tip of the finger is a bigon. -/
theorem sideCount_tip (h : IsFingerMove M β W M' β' W' ι t a x y) :
    sideCount M' (M'.face (x (Fin.last n))) = 2 := by
  refine sideCount_eq_two (e := M'.rot (y (Fin.last n))) ?_ ?_
    (nodup_map_newDart h (l := [(Sum.inl (Fin.last n), 0), (Sum.inr (Fin.last n), 1)]) (by simp))
  · rw [Equiv.Perm.inv_eq_iff_eq, ← (h.flip_crossed _).2.1, M'.flip_flip]
  · rw [Equiv.Perm.inv_eq_iff_eq, ← h.flip_tip, M'.flip_flip]

/-- Between two arcs crossed one after the other the finger is a square. -/
theorem sideCount_inside (h : IsFingerMove M β W M' β' W' ι t a x y) (i : Fin n) :
    sideCount M' (M'.face (x i.castSucc)) = 4 := by
  have hrot : ∀ d, M'.rot⁻¹ d = M'.rot (M'.rot (M'.rot d)) := fun d => by
    rw [Equiv.Perm.inv_eq_iff_eq, (h.isKeptBy.1 d).2.1]
  refine sideCount_eq_four (d₂ := M'.rot (y i.castSucc)) (d₃ := M'.rot (M'.rot (y i.succ)))
    (d₄ := M'.rot (M'.rot (M'.rot (x i.succ)))) ?_ ?_ ?_ ?_ ?_
  · rw [Equiv.Perm.inv_eq_iff_eq, ← (h.flip_crossed _).2.1, M'.flip_flip]
  · rw [(h.flip_side i).2, hrot, hrot, (h.isKeptBy.1 _).2.1]
  · rw [(h.flip_crossed _).2.1, hrot]
  · rw [← hrot, ← (h.flip_side i).1, M'.flip_flip, Equiv.Perm.inv_eq_iff_eq]
  · exact nodup_map_newDart h (l := [(Sum.inl i.castSucc, 0), (Sum.inr i.castSucc, 1),
      (Sum.inr i.succ, 2), (Sum.inl i.succ, 3)]) (by simp)

/-- No arc is crossed twice. -/
theorem edge_injective_of_isFingerMove (h : IsFingerMove M β W M' β' W' ι t a x y) :
    Function.Injective fun i => M.edge (a i) := by
  intro i j hij
  rcases (M.edge_eq_iff _ _).1 hij with ha | ha
  · exact h.face_injective (congrArg M.face ha.symm)
  · have h1 : y j = M'.rot (M'.rot (x i)) := by
      rw [← (h.flip_crossed j).1, ha, ← (h.flip_crossed i).2.2, M'.flip_flip]
    exact absurd (nodup_map_newDart h (l := [(Sum.inr j, 0), (Sum.inl i, 2)]) (by simp))
      fun hn => (List.nodup_cons.1 hn).1 (List.mem_singleton.2 h1)

/-- The pushed circle is still one circle: it runs along its old arcs, out along the finger and back
again. -/
theorem sameCycle_finger_iff (h : IsFingerMove M β W M' β' W' ι t a x y) (d' : D') :
    (straightOn M').SameCycle (ι t) d' ↔ (∃ d, (straightOn M).SameCycle t d ∧ ι d = d') ∨
      ∃ i, M'.rot (x i) = d' ∨ M'.rot⁻¹ (y i) = d' := by
  have hM := isCurveDiagram_of_isFingerMove h
  have hrot : ∀ d, M'.rot⁻¹ d = M'.rot (M'.rot (M'.rot d)) := fun d => by
    rw [Equiv.Perm.inv_eq_iff_eq, (h.isKeptBy.1 d).2.1]
  have hstart : straightOn M' (ι t) = M'.rot (x 0) := by
    show M'.rot (M'.rot (M'.flip (ι t))) = _
    rw [h.flip_pushed.1, hrot, (h.isKeptBy.1 _).2.1]
  have hout : ∀ i : Fin n, straightOn M' (M'.rot (x i.castSucc)) = M'.rot (x i.succ) := fun i => by
    show M'.rot (M'.rot (M'.flip _)) = _
    rw [(h.flip_side i).1, hrot, (h.isKeptBy.1 _).2.1]
  have htip : straightOn M' (M'.rot (x (Fin.last n))) = M'.rot⁻¹ (y (Fin.last n)) := by
    show M'.rot (M'.rot (M'.flip _)) = _
    rw [h.flip_tip, hrot]
  have hback : ∀ i : Fin n, straightOn M' (M'.rot⁻¹ (y i.succ)) = M'.rot⁻¹ (y i.castSucc) :=
    fun i => by
      show M'.rot (M'.rot (M'.flip _)) = _
      rw [← (h.flip_side i).2, M'.flip_flip, hrot]
  have hend : straightOn M' (M'.rot⁻¹ (y 0)) = ι (straightOn M t) := by
    show M'.rot (M'.rot (M'.flip _)) = ι (M.rot (M.rot (M.flip t)))
    rw [← h.flip_pushed.2, M'.flip_flip, h.isKeptBy.2.1, h.isKeptBy.2.1]
  have hold : ∀ d, (straightOn M).SameCycle t d → d ≠ t →
      straightOn M' (ι d) = ι (straightOn M d) := by
    intro d hd hne
    have hβ := (edge_mem_iff_of_sameCycle hM hd).2 h.edge_mem.1
    show M'.rot (M'.rot (M'.flip _)) = ι (M.rot (M.rot (M.flip d)))
    rw [h.flip_apply d, h.isKeptBy.2.1, h.isKeptBy.2.1]
    · intro he
      rcases (M.edge_eq_iff _ _).1 he with rfl | rfl
      · exact hne rfl
      · exact not_sameCycle_flip hM d hd.symm
    · intro i he
      exact h.edge_mem.2 i (he ▸ hβ)
  constructor
  · intro hd
    obtain ⟨k, -, rfl⟩ := hd.exists_pow_eq'
    clear hd
    induction k with
    | zero => exact Or.inl ⟨t, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with ⟨d, hd, he⟩ | ⟨i, he | he⟩
      · rw [← he]
        by_cases hdt : d = t
        · rw [hdt, hstart]
          exact Or.inr ⟨0, Or.inl rfl⟩
        · rw [hold d hd hdt]
          exact Or.inl ⟨_, Equiv.Perm.sameCycle_apply_right.2 hd, rfl⟩
      · rw [← he]
        induction i using Fin.lastCases with
        | last => exact Or.inr ⟨_, Or.inr htip.symm⟩
        | cast i => exact Or.inr ⟨_, Or.inl (hout i).symm⟩
      · rw [← he]
        induction i using Fin.cases with
        | zero =>
          exact Or.inl ⟨_, Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _),
            hend.symm⟩
        | succ i => exact Or.inr ⟨_, Or.inr (hback i).symm⟩
  · have h1 : ∀ i, (straightOn M').SameCycle (ι t) (M'.rot (x i)) := fun i => by
      induction i using Fin.induction with
      | zero => exact hstart ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      | succ i ih => exact hout i ▸ Equiv.Perm.sameCycle_apply_right.2 ih
    have h2 : ∀ i, (straightOn M').SameCycle (ι t) (M'.rot⁻¹ (y i)) := fun i => by
      induction i using Fin.reverseInduction with
      | last => exact htip ▸ Equiv.Perm.sameCycle_apply_right.2 (h1 _)
      | cast i ih => exact hback i ▸ Equiv.Perm.sameCycle_apply_right.2 ih
    rintro (⟨d, hd, rfl⟩ | ⟨i, rfl | rfl⟩)
    · obtain ⟨k, -, rfl⟩ := hd.exists_pow_eq'
      clear hd
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hdt : (straightOn M ^ k) t = t
        · rw [hdt, ← hend]
          exact Equiv.Perm.sameCycle_apply_right.2 (h2 0)
        · rw [← hold _ (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)) hdt]
          exact Equiv.Perm.sameCycle_apply_right.2 ih
    · exact h1 i
    · exact h2 i

/-- The arcs that are pushed and crossed determine the diagram after the finger move, up to the
names of its darts. -/
theorem exists_equiv_of_isFingerMove (h : IsFingerMove M β W M' β' W' ι t a x y)
    {x'' y'' : Fin (n + 1) → D''} (h' : IsFingerMove M β W M'' β'' W'' ι'' t a x'' y'') :
    ∃ e : D' ≃ D'', (∀ d, e (ι d) = ι'' d) ∧ (∀ d, e (M'.rot d) = M''.rot (e d)) ∧
      ∀ d, e (M'.flip d) = M''.flip (e d) := by
  obtain ⟨e, hι, hz, hrot⟩ := exists_equiv_of_bijective h.isKeptBy h'.isKeptBy h.bijective
    h'.bijective
  refine ⟨e, hι, hrot, ?_⟩
  have hx : ∀ i, e (x i) = x'' i := fun i => hz (Sum.inl i)
  have hy : ∀ i, e (y i) = y'' i := fun i => hz (Sum.inr i)
  have hinv : ∀ d, e (M'.rot⁻¹ d) = M''.rot⁻¹ (e d) := fun d => by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← hrot]
    exact congrArg e (M'.rot.apply_symm_apply d).symm
  -- it is enough to check one of the two ends of each arc
  have key : ∀ {d f}, M'.flip d = f → M''.flip (e d) = e f →
      e (M'.flip d) = M''.flip (e d) ∧ e (M'.flip f) = M''.flip (e f) := by
    rintro d _ rfl h2
    exact ⟨h2.symm, by rw [M'.flip_flip, ← h2, M''.flip_flip]⟩
  have hcross := fun i => key (h.flip_crossed i).1 (by rw [hι, hy, (h'.flip_crossed i).1])
  have hmid := fun i => key (h.flip_crossed i).2.1
    (by rw [hrot, hrot, hx, hy, (h'.flip_crossed i).2.1])
  have hbeyond := fun i => key (h.flip_crossed i).2.2
    (by rw [hrot, hrot, hx, hι, (h'.flip_crossed i).2.2])
  have hstart := key h.flip_pushed.1 (by rw [hι, hinv, hx, h'.flip_pushed.1])
  have hend := key h.flip_pushed.2 (by rw [hι, hinv, hy, h'.flip_pushed.2])
  have hout := fun i => key (h.flip_side i).1 (by rw [hrot, hinv, hx, hx, (h'.flip_side i).1])
  have hback := fun i => key (h.flip_side i).2 (by rw [hrot, hinv, hy, hy, (h'.flip_side i).2])
  have htip := key h.flip_tip (by rw [hrot, hrot, hx, hy, h'.flip_tip])
  have hrot3 : ∀ d, M'.rot (M'.rot (M'.rot d)) = M'.rot⁻¹ d := fun d => by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, (h.isKeptBy.1 d).2.1]
  intro d
  obtain ⟨s, rfl⟩ := h.bijective.2 d
  rcases s with d | ⟨i | i, k⟩
  · show e (M'.flip (ι d)) = M''.flip (e (ι d))
    by_cases ht : M.edge d = M.edge t
    · rcases (M.edge_eq_iff _ _).1 ht.symm with rfl | rfl
      exacts [hstart.1, hend.1]
    by_cases ha : ∃ i, M.edge d = M.edge (a i)
    · obtain ⟨i, ha⟩ := ha
      rcases (M.edge_eq_iff _ _).1 ha.symm with rfl | rfl
      exacts [(hcross i).1, (hbeyond i).2]
    · push Not at ha
      rw [h.flip_apply d ht ha, hι, hι, h'.flip_apply d ht ha]
  · fin_cases k
    · exact (hmid i).2
    · induction i using Fin.lastCases with
      | last => exact htip.1
      | cast i => exact (hout i).1
    · exact (hbeyond i).1
    · show e (M'.flip (M'.rot (M'.rot (M'.rot (x i))))) =
        M''.flip (e (M'.rot (M'.rot (M'.rot (x i)))))
      rw [hrot3]
      induction i using Fin.cases with
      | zero => exact hstart.2
      | succ i => exact (hout i).2
  · fin_cases k
    · exact (hcross i).2
    · induction i using Fin.lastCases with
      | last => exact htip.2
      | cast i => exact (hback i).1
    · exact (hmid i).1
    · show e (M'.flip (M'.rot (M'.rot (M'.rot (y i))))) =
        M''.flip (e (M'.rot (M'.rot (M'.rot (y i)))))
      rw [hrot3]
      induction i using Fin.cases with
      | zero => exact hend.2
      | succ i => exact (hback i).2

end Finger

/-! ### Handleslides -/

section Handleslide

variable {t u : D} {z : CircleDart M u → D'}

/-- A circle is slid in a diagram that is made by two families of circles. -/
theorem isCurveDiagram_of_isHandleslide (h : IsHandleslide M β W M' β' W' ι t u z) :
    IsCurveDiagram M β :=
  isCurveDiagram_of_isKeptBy h.isKeptBy fun _ _ hd => Sum.inl_injective (h.bijective.1 hd)

/-- A handleslide makes one new crossing for each crossing of the circle slid over. -/
theorem card_of_isHandleslide (h : IsHandleslide M β W M' β' W' ι t u z) :
    Nat.card D' = Nat.card D + 4 * Nat.card (CircleDart M u) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ h.bijective), Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm]

/-- The arcs of upper circles other than the arc slid are kept. -/
theorem flip_of_isHandleslide (h : IsHandleslide M β W M' β' W' ι t u z) {d : D}
    (hd : M.edge d ∈ β) (hdt : M.edge d ≠ M.edge t) : M'.flip (ι d) = ι (M.flip d) := by
  refine h.flip_apply d hdt fun c hc => ?_
  have hM := isCurveDiagram_of_isHandleslide h
  rw [hc, (hM _).2.2, edge_mem_iff_of_sameCycle hM c.2] at hd
  exact hd h.edge_mem.2

/-- The circle slid over is kept. -/
theorem flip_circleDart (h : IsHandleslide M β W M' β' W' ι t u z) (c : CircleDart M u) :
    M'.flip (ι c) = ι (M.flip c) := by
  have hM := isCurveDiagram_of_isHandleslide h
  refine flip_of_isHandleslide h ((edge_mem_iff_of_sameCycle hM c.2).2 h.edge_mem.2)
    fun hc => ?_
  rcases (M.edge_eq_iff _ _).1 hc with ht | ht
  · exact h.not_sameCycle.1 (ht ▸ c.2)
  · exact h.not_sameCycle.2 (by rw [ht, M.flip_flip]; exact c.2)

/-- The new circle is one circle: it runs along the old arcs of the circle slid and once along the
copy of the circle slid over. -/
theorem sameCycle_handleslide_iff (h : IsHandleslide M β W M' β' W' ι t u z) (d' : D') :
    (straightOn M').SameCycle (ι t) d' ↔
      (∃ d, (straightOn M).SameCycle t d ∧ ι d = d') ∨ ∃ c, z c = d' := by
  have hM := isCurveDiagram_of_isHandleslide h
  have hnext : ∀ c : CircleDart M u, (straightOn M).SameCycle u (straightOn M c) := fun c =>
    Equiv.Perm.sameCycle_apply_right.2 c.2
  have hu : (straightOn M).SameCycle u u := Equiv.Perm.SameCycle.refl _ _
  have hstart : straightOn M' (ι t) = z ⟨_, hnext ⟨u, hu⟩⟩ := by
    show M'.rot (M'.rot (M'.flip _)) = _
    rw [h.flip_into ⟨_, hnext ⟨u, hu⟩⟩ rfl, (h.isKeptBy.1 _).2.1]
  have hcopy : ∀ c : CircleDart M u, (c : D) ≠ u → straightOn M' (z c) = z ⟨_, hnext c⟩ :=
    fun c hc => by
      show M'.rot (M'.rot (M'.flip _)) = _
      rw [h.flip_copy c ⟨_, hnext c⟩ hc rfl, (h.isKeptBy.1 _).2.1]
  have hend : straightOn M' (z ⟨u, hu⟩) = ι (straightOn M t) := by
    show M'.rot (M'.rot (M'.flip _)) = ι (M.rot (M.rot (M.flip t)))
    rw [h.flip_back ⟨u, hu⟩ rfl, h.isKeptBy.2.1, h.isKeptBy.2.1]
  have hold : ∀ d, (straightOn M).SameCycle t d → d ≠ t →
      straightOn M' (ι d) = ι (straightOn M d) := by
    intro d hd hne
    show M'.rot (M'.rot (M'.flip _)) = ι (M.rot (M.rot (M.flip d)))
    rw [flip_of_isHandleslide h ((edge_mem_iff_of_sameCycle hM hd).2 h.edge_mem.1),
      h.isKeptBy.2.1, h.isKeptBy.2.1]
    intro he
    rcases (M.edge_eq_iff _ _).1 he with rfl | rfl
    · exact hne rfl
    · exact not_sameCycle_flip hM d hd.symm
  constructor
  · intro hd
    obtain ⟨k, -, rfl⟩ := hd.exists_pow_eq'
    clear hd
    induction k with
    | zero => exact Or.inl ⟨t, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with ⟨d, hd, he⟩ | ⟨c, he⟩
      · rw [← he]
        by_cases hdt : d = t
        · rw [hdt, hstart]
          exact Or.inr ⟨_, rfl⟩
        · rw [hold d hd hdt]
          exact Or.inl ⟨_, Equiv.Perm.sameCycle_apply_right.2 hd, rfl⟩
      · rw [← he]
        by_cases hc : (c : D) = u
        · obtain rfl : c = ⟨u, hu⟩ := Subtype.ext hc
          exact Or.inl ⟨_, Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _),
            hend.symm⟩
        · exact Or.inr ⟨_, (hcopy c hc).symm⟩
  · have h1 : ∀ c, (straightOn M').SameCycle (ι t) (z c) := by
      have h2 : ∀ (k : ℕ) (hk : (straightOn M).SameCycle u ((straightOn M ^ k) (straightOn M u))),
          (straightOn M').SameCycle (ι t) (z ⟨_, hk⟩) := by
        intro k
        induction k with
        | zero => exact fun _ => hstart ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
        | succ k ih =>
          intro hk
          have hw : (straightOn M).SameCycle u ((straightOn M ^ k) (straightOn M u)) :=
            Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.sameCycle_apply_right.2 hu)
          have hz : (⟨_, hk⟩ : CircleDart M u) = ⟨_, hnext ⟨_, hw⟩⟩ :=
            Subtype.ext (show (straightOn M ^ (k + 1)) (straightOn M u) = _ by
              rw [pow_succ', Equiv.Perm.mul_apply])
          rw [hz]
          by_cases hwu : (straightOn M ^ k) (straightOn M u) = u
          · have hz' : (⟨_, hnext ⟨_, hw⟩⟩ : CircleDart M u) = ⟨_, hnext ⟨u, hu⟩⟩ :=
              Subtype.ext (congrArg (straightOn M) hwu)
            rw [hz', ← hstart]
            exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
          · rw [← hcopy ⟨_, hw⟩ hwu]
            exact Equiv.Perm.sameCycle_apply_right.2 (ih hw)
      rintro ⟨c, hc⟩
      obtain ⟨k, -, rfl⟩ := (Equiv.Perm.sameCycle_apply_left.2 hc).exists_pow_eq'
      exact h2 k hc
    rintro (⟨d, hd, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨k, -, rfl⟩ := hd.exists_pow_eq'
      clear hd
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hdt : (straightOn M ^ k) t = t
        · rw [hdt, ← hend]
          exact Equiv.Perm.sameCycle_apply_right.2 (h1 _)
        · rw [← hold _ (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)) hdt]
          exact Equiv.Perm.sameCycle_apply_right.2 ih
    · exact h1 c

/-- The walk around the region between an arc of the circle slid over and its copy. -/
theorem walk_strip (h : IsHandleslide M β W M' β' W' ι t u z) {c c₁ : CircleDart M u}
    (hc : (c : D) ≠ u) (hc₁ : (c₁ : D) = straightOn M c) :
    M'.rot⁻¹ (M'.flip (ι c)) = ι (M.rot c₁) ∧
      M'.rot⁻¹ (M'.flip (ι (M.rot c₁))) = M'.rot (M'.rot (z c₁)) ∧
      M'.rot⁻¹ (M'.flip (M'.rot (M'.rot (z c₁)))) = M'.rot (M'.rot (M'.rot (z c))) ∧
      M'.rot⁻¹ (M'.flip (M'.rot (M'.rot (M'.rot (z c))))) = ι c := by
  have hrot : ∀ d, M'.rot⁻¹ d = M'.rot (M'.rot (M'.rot d)) := fun d => by
    rw [Equiv.Perm.inv_eq_iff_eq, (h.isKeptBy.1 d).2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.inv_eq_iff_eq, h.isKeptBy.2.1, hc₁, flip_circleDart h]
    exact congrArg ι (isCurveDiagram_of_isHandleslide h _).2.1.symm
  · rw [h.flip_left, hrot, hrot, (h.isKeptBy.1 _).2.1]
  · rw [← h.flip_copy c c₁ hc hc₁, M'.flip_flip, hrot]
  · rw [← hrot, ← h.flip_left, M'.flip_flip, Equiv.Perm.inv_eq_iff_eq, h.isKeptBy.2.1]

/-- The lower arcs that end on the circle slid over are not on this circle. -/
theorem ne_rot_circleDart (h : IsHandleslide M β W M' β' W' ι t u z) {d : D} (hd : M.edge d ∈ β)
    (c : CircleDart M u) : d ≠ M.rot c := by
  have hM := isCurveDiagram_of_isHandleslide h
  rintro rfl
  rw [(hM _).2.2] at hd
  exact hd ((edge_mem_iff_of_sameCycle hM c.2).2 h.edge_mem.2)

/-- Between an arc of the circle slid over and its copy there is a square, except where the copy is
cut open. -/
theorem sideCount_strip (h : IsHandleslide M β W M' β' W' ι t u z) (c : CircleDart M u)
    (hc : (c : D) ≠ u) : sideCount M' (M'.face (ι c)) = 4 := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : CircleDart M u, (c₁ : D) = straightOn M c :=
    ⟨⟨_, Equiv.Perm.sameCycle_apply_right.2 c.2⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := walk_strip h hc hc₁
  have hne := ne_rot_circleDart h ((edge_mem_iff_of_sameCycle (isCurveDiagram_of_isHandleslide h)
    c.2).2 h.edge_mem.2) c₁
  exact sideCount_eq_four h1 h2 h3 h4 (List.Nodup.map h.bijective.1
    (l := [Sum.inl (c : D), Sum.inl (M.rot c₁), Sum.inr (c₁, 2), Sum.inr (c, 3)])
    (by simpa using hne))

/-- There is no basepoint between the circle slid over and its copy. -/
theorem face_strip_notMem (h : IsHandleslide M β W M' β' W' ι t u z) (c : CircleDart M u)
    (hc : (c : D) ≠ u) : M'.face (ι c) ∉ W' := by
  intro hW
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : CircleDart M u, (c₁ : D) = straightOn M c :=
    ⟨⟨_, Equiv.Perm.sameCycle_apply_right.2 c.2⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := walk_strip h hc hc₁
  -- the four sides of the square are none of the darts that a basepoint has on its boundary
  have key : ∀ s, M'.face (Sum.elim ι (fun p : CircleDart M u × Fin 4 => M'.rot^[p.2] (z p.1)) s) =
      M'.face (ι c) →
        s ∈ [Sum.inl (c : D), Sum.inl (M.rot c₁), Sum.inr (c₁, 2), Sum.inr (c, 3)] := by
    intro s hs
    have hmem := mem_of_face_eq (l := [ι c, ι (M.rot c₁), M'.rot (M'.rot (z c₁)),
      M'.rot (M'.rot (M'.rot (z c)))]) List.mem_cons_self (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        rw [h1, h2, h3, h4]
        simp) hs
    exact (List.mem_map_of_injective h.bijective.1
      (l := [Sum.inl (c : D), Sum.inl (M.rot c₁), Sum.inr (c₁, 2), Sum.inr (c, 3)])).1 hmem
  obtain ⟨w, hw⟩ := h.basepoint
  obtain ⟨f, hf⟩ := w.surjective ⟨_, hW⟩
  rcases hw f with ⟨c', -, he⟩ | ⟨d, hd, hdu, -, he⟩
  · have := key (Sum.inr (c', 0)) (he.trans (congrArg Subtype.val hf))
    simp at this
  · have := key (Sum.inl d) (he.trans (congrArg Subtype.val hf))
    simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact hdu c.2
    · exact ne_rot_circleDart h hd c₁ rfl

/-- Where the copy is cut open, the strip is joined by the band with the region on the other side of
the arc slid. -/
theorem face_band (h : IsHandleslide M β W M' β' W' ι t u z) :
    M'.face (ι u) = M'.face (ι (M.flip t)) := by
  have h1 : M'.rot⁻¹ (M'.flip (ι (M.flip t))) = M'.rot⁻¹ (z ⟨u, .refl _ _⟩) := by
    rw [← h.flip_back ⟨u, .refl _ _⟩ rfl, M'.flip_flip]
  have h2 : M'.rot⁻¹ (M'.flip (M'.rot⁻¹ (z ⟨u, .refl _ _⟩))) = ι u := by
    rw [← h.flip_left, M'.flip_flip, Equiv.Perm.inv_eq_iff_eq, h.isKeptBy.2.1]
  rw [← h2, face_next, ← h1, face_next]

/-- The arc slid and the arc slid over determine the diagram after the handleslide, up to the names
of its darts. -/
theorem exists_equiv_of_isHandleslide (h : IsHandleslide M β W M' β' W' ι t u z)
    {z'' : CircleDart M u → D''} (h' : IsHandleslide M β W M'' β'' W'' ι'' t u z'') :
    ∃ e : D' ≃ D'', (∀ d, e (ι d) = ι'' d) ∧ (∀ d, e (M'.rot d) = M''.rot (e d)) ∧
      ∀ d, e (M'.flip d) = M''.flip (e d) := by
  obtain ⟨e, hι, hz, hrot⟩ := exists_equiv_of_bijective h.isKeptBy h'.isKeptBy h.bijective
    h'.bijective
  refine ⟨e, hι, hrot, ?_⟩
  have hinv : ∀ d, e (M'.rot⁻¹ d) = M''.rot⁻¹ (e d) := fun d => by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← hrot]
    exact congrArg e (M'.rot.apply_symm_apply d).symm
  -- it is enough to check one of the two ends of each arc
  have key : ∀ {d f}, M'.flip d = f → M''.flip (e d) = e f →
      e (M'.flip d) = M''.flip (e d) ∧ e (M'.flip f) = M''.flip (e f) := by
    rintro d _ rfl h2
    exact ⟨h2.symm, by rw [M'.flip_flip, ← h2, M''.flip_flip]⟩
  have hleft := fun c => key (h.flip_left c) (by rw [hι, hinv, hz, h'.flip_left])
  have hbeyond := fun c hc => key (h.flip_beyond c hc) (by rw [hrot, hι, hz, h'.flip_beyond c hc])
  have hbetween := fun c c' hc => key (h.flip_between c c' hc)
    (by rw [hrot, hrot, hz, hz, h'.flip_between c c' hc])
  have hcopy := fun c c' hc hc' => key (h.flip_copy c c' hc hc')
    (by rw [hrot, hrot, hz, hz, h'.flip_copy c c' hc hc'])
  have hinto := fun c hc => key (h.flip_into c hc) (by rw [hι, hrot, hrot, hz, h'.flip_into c hc])
  have hback := fun c hc => key (h.flip_back c hc) (by rw [hι, hz, h'.flip_back c hc])
  have hrot3 : ∀ d, M'.rot (M'.rot (M'.rot d)) = M'.rot⁻¹ d := fun d => by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, (h.isKeptBy.1 d).2.1]
  intro d
  obtain ⟨s, rfl⟩ := h.bijective.2 d
  rcases s with d | ⟨c, k⟩
  · show e (M'.flip (ι d)) = M''.flip (e (ι d))
    by_cases ht : M.edge d = M.edge t
    · rcases (M.edge_eq_iff _ _).1 ht.symm with rfl | rfl
      · exact (hinto ⟨_, Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)⟩ rfl).1
      · exact (hback ⟨u, .refl _ _⟩ rfl).2
    by_cases hc : ∃ c : CircleDart M u, M.edge d = M.edge (M.rot c)
    · obtain ⟨c, hc⟩ := hc
      rcases (M.edge_eq_iff _ _).1 hc.symm with rfl | rfl
      · exact (hleft c).1
      · by_cases hc' : ∃ c' : CircleDart M u, M.flip (M.rot c) = M.rot c'
        · obtain ⟨c', hc'⟩ := hc'
          rw [hc']
          exact (hleft c').1
        · push Not at hc'
          exact (hbeyond c hc').2
    · push Not at hc
      rw [h.flip_apply d ht hc, hι, hι, h'.flip_apply d ht hc]
  · fin_cases k
    · by_cases hc : (c : D) = u
      · exact (hback c hc).1
      · exact (hcopy c ⟨_, Equiv.Perm.sameCycle_apply_right.2 c.2⟩ hc rfl).1
    · by_cases hc' : ∃ c' : CircleDart M u, M.flip (M.rot c) = M.rot c'
      · obtain ⟨c', hc'⟩ := hc'
        exact (hbetween c c' hc').1
      · push Not at hc'
        exact (hbeyond c hc').1
    · obtain ⟨c₀, hc₀⟩ : ∃ c₀ : CircleDart M u, (c : D) = straightOn M c₀ :=
        ⟨⟨(straightOn M).symm c, Equiv.Perm.sameCycle_apply_right.1
          (((straightOn M).apply_symm_apply (c : D)).symm ▸ c.2)⟩,
          ((straightOn M).apply_symm_apply _).symm⟩
      by_cases hu : (c₀ : D) = u
      · exact (hinto c (hc₀.trans (congrArg _ hu))).2
      · exact (hcopy c₀ c hu hc₀).2
    · show e (M'.flip (M'.rot (M'.rot (M'.rot (z c))))) =
        M''.flip (e (M'.rot (M'.rot (M'.rot (z c)))))
      rw [hrot3]
      exact (hleft c).2

end Handleslide

/-! ### Examples of finger moves -/

/-- Pushing the longitude of the torus over the meridian gives the diagram with three crossings. The
single region of the old diagram is split, and the basepoint may be in the octagon. -/
theorem isFingerMove_threeCrossings :
    IsFingerMove standardDiagram {1} {0} threeCrossings {1, 3, 5} {0} (Fin.castLE (by omega)) 1
      ![0] ![4] ![8] where
  isKeptBy := by unfold IsKeptBy IsCurveDiagram; decide +kernel
  edge_mem := by decide
  face_zero := by decide
  face_succ := by decide
  face_injective := by decide
  bijective := by decide +kernel
  flip_apply := by decide
  flip_crossed := by decide
  flip_pushed := by decide
  flip_side := by decide
  flip_tip := by decide
  basepoint := ⟨Equiv.ofUnique _ _, by decide⟩

/-- The basepoint cannot be in the tip of the finger. -/
theorem not_isFingerMove_threeCrossings :
    ¬ IsFingerMove standardDiagram {1} {0} threeCrossings {1, 3, 5} {2} (Fin.castLE (by omega)) 1
      ![0] ![4] ![8] := by
  intro h
  obtain ⟨w, hw⟩ := h.basepoint
  obtain ⟨d, -, hd⟩ := hw ⟨0, rfl⟩
  rw [(w ⟨0, rfl⟩).2] at hd
  revert hd
  revert d
  decide

/-- The tip of the finger belongs to the upper circle. -/
theorem not_isFingerMove_of_notMem_tip :
    ¬ IsFingerMove standardDiagram {1} {0} threeCrossings {1, 3} {0} (Fin.castLE (by omega)) 1
      ![0] ![4] ![8] := by
  intro h
  exact absurd (h.isKeptBy.1 4).2.2 (by decide)

/-- With the two families exchanged the same change of the diagram pushes a lower circle, and is not
a finger move of an upper one. -/
theorem not_isFingerMove_lower :
    ¬ IsFingerMove standardDiagram {0} {0} threeCrossings {0, 2, 4} {0} (Fin.castLE (by omega)) 1
      ![0] ![4] ![8] :=
  fun h => absurd h.edge_mem.1 (by decide)

/-- A finger move keeps the order of the darts around the old crossing. -/
theorem not_isFingerMove_reversedCrossing :
    ¬ IsFingerMove standardDiagram {1} {0} reversedCrossing {1, 3, 5} {0} (Fin.castLE (by omega)) 1
      ![0] ![4] ![8] :=
  fun h => absurd (h.isKeptBy.2.1 0) (by decide)

/-- In the diagram of `L(2, 1)` a finger of the upper circle runs through both squares: out of the
one, across the other one, where it passes the basepoint, and back into the first. -/
theorem isFingerMove_lensFinger :
    IsFingerMove lensDiagram {1, 3} {0} lensFinger {1, 3, 6, 8, 9, 11} {0} (Fin.castLE (by omega)) 1
      ![4, 0] ![8, 16] ![12, 20] where
  isKeptBy := by unfold IsKeptBy IsCurveDiagram; decide +kernel
  edge_mem := by decide
  face_zero := by decide
  face_succ := by decide
  face_injective := by decide
  bijective := by decide +kernel
  flip_apply := by decide
  flip_crossed := by decide
  flip_pushed := by decide
  flip_side := by decide
  flip_tip := by decide
  basepoint := ⟨Equiv.ofUnique _ _, by decide⟩

/-- The first arc crossed lies on the boundary of the region into which the arc is pushed. -/
theorem not_isFingerMove_lensJump :
    ¬ IsFingerMove lensDiagram {1, 3} {0} lensJump {1, 3, 5, 7} {0} (Fin.castLE (by omega)) 1
      ![0] ![8] ![12] :=
  fun h => absurd h.face_zero (by decide)

/-! ### An example of a handleslide -/

/-- In the diagram of the three-sphere on the surface of genus two the second upper circle is slid
over the first one. -/
theorem isHandleslide_genusTwoSlide :
    IsHandleslide genusTwo {1, 2, 5, 7} {0} genusTwoSlide {1, 3, 6, 9, 10, 11, 12} {0}
      (Fin.castLE (by omega)) 13 1 fun c => copyDart c where
  isKeptBy := by unfold IsKeptBy IsCurveDiagram; decide +kernel
  edge_mem := by decide
  not_sameCycle := by decide +kernel
  face_eq := by decide
  bijective := by decide +kernel
  flip_apply := by decide +kernel
  flip_left := by decide +kernel
  flip_beyond := by decide +kernel
  flip_between := by decide +kernel
  flip_copy := by decide +kernel
  flip_into := by decide +kernel
  flip_back := by decide +kernel
  basepoint := ⟨Equiv.ofUnique _ _, by decide +kernel⟩

/-- The arcs of the copy belong to the upper circles. -/
theorem not_isHandleslide_of_notMem_copy :
    ¬ IsHandleslide genusTwo {1, 2, 5, 7} {0} genusTwoSlide {1, 3, 6, 9, 10, 11} {0}
      (Fin.castLE (by omega)) 13 1 fun c => copyDart c := by
  intro h
  exact absurd (h.isKeptBy.1 20).2.2 (by decide)

/-- With the two families exchanged a lower circle is slid, and this is not a handleslide of an
upper one. -/
theorem not_isHandleslide_lower :
    ¬ IsHandleslide genusTwo {0, 3, 4, 6} ∅ genusTwoSlide {0, 2, 4, 5, 7, 8, 13} ∅
      (Fin.castLE (by omega)) 13 1 fun c => copyDart c :=
  fun h => absurd h.edge_mem.1 (by decide)

/-- In the examples the moves keep the surface. -/
theorem hasGenus_examples :
    (threeCrossings.HasGenus 1 ∧ lensDiagram.HasGenus 1 ∧ lensFinger.HasGenus 1) ∧
      genusTwo.HasGenus 2 ∧ genusTwoSlide.HasGenus 2 :=
  ⟨⟨hasGenus_threeCrossings, hasGenus_lensDiagram, hasGenus_lensFinger⟩, hasGenus_genusTwo,
    hasGenus_genusTwoSlide⟩

end CurveMoveTest

end Published3.Heegaard
