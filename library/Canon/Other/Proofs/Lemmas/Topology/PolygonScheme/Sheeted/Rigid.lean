import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Merge
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Runs

/-!
# Rigidity of sheeted schemes

A sheeted scheme whose marked sides have the keys of those of a model is isomorphic to the model,
each marked side going to its own. In the first sheet and without gates the marked sides follow
one another as in the model and the runs of chords between them take the places of the chords, so
the scheme is the model with its chords cut up.

## Main results

* `Canon.PolygonScheme.exists_iso_of_hasKeysOf`
-/

noncomputable section

open Set Function

namespace Canon

namespace PolygonScheme

variable {ι α β B G K : Type*} [Group G] {P : PolygonScheme ι α G}
  {T : PolygonScheme Unit β G} {C : KeySpace G K} {L : Set G} {D : Sheeting α B G K}
  {D' : Sheeting β B G K}

private theorem exists_piece (hT : T.IsSheeted C L D') (hM : T.IsModel C D') : Nonempty B := by
  have h2 := hT.two_le ()
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega :
    0 < (T.word ()).length))
  obtain ⟨b, hb⟩ := exists_next (P := T) ⟨(), ha⟩
  rcases hM.isChord_or_mem_range hT (hb.occurs.1) with hc | ⟨x, -⟩
  · exact ⟨(hM.mem_range_of_next hT hb hc).choose⟩
  · exact ⟨x⟩

/-- A marked side that is not turned round is followed by the one that follows it in the model. -/
private theorem next_piece (hP : P.IsSheeted C L D) (h1 : ∀ a, D.sheet a = 1)
    (hT : T.IsSheeted C L D') (hM : T.IsModel C D') {ε : B → Bool} (hk : HasKeysOf D D' ε)
    {x y y' : B} (hx : ε x = false) {r : List (α × Bool)} {r' : List (β × Bool)}
    (h : (D.piece x :: r ++ [D.piece y]).IsChain P.Next) (hr : ∀ b ∈ r, P.IsChord D b)
    (h' : (D'.piece x :: r' ++ [D'.piece y']).IsChain T.Next) (hr' : ∀ b ∈ r', T.IsChord D' b) :
    y = y' ∧ ε y = false ∧ (r' = [] ↔ r = []) ∧
      C.col (D.fin (D.piece x)) = C.col (D'.fin (D'.piece x)) := by
  obtain ⟨a₁, -, a₃, a₄⟩ := hP.colours_along_run h1 r _ _ h hr
  obtain ⟨b₁, -, b₃, b₄⟩ := hT.colours_along_run hM.sheet_eq_one r' _ _ h' hr'
  have hfx : D.fin (D.piece x) = D'.fin (D'.piece x) := by simpa [hx] using hk.fin x
  rw [hfx] at a₁ a₃ a₄
  have hmark : C.mark (D.start (D.piece y)) = C.mark (D'.fin (D'.piece x)) :=
    KeySpace.mark_eq_iff.2 ⟨a₁, fun e => a₃ (by
      by_contra hne; exact a₄ hne (a₁ ▸ e))⟩
  have hmark' : C.mark (D'.start (D'.piece y')) = C.mark (D'.fin (D'.piece x)) :=
    KeySpace.mark_eq_iff.2 ⟨b₁, fun e => b₃ (by
      by_contra hne; exact b₄ hne (b₁ ▸ e))⟩
  have hey : ε y = false := by
    by_contra hne
    rw [Bool.not_eq_false] at hne
    rw [show D.start (D.piece y) = D'.fin (D'.piece y) by simpa [hne] using hk.start y] at hmark
    rw [hM.mark_fin_injective hT hmark, hx] at hne
    exact Bool.false_ne_true hne
  have hsy : D.start (D.piece y) = D'.start (D'.piece y) := by simpa [hey] using hk.start y
  have hy : y = y' := hM.mark_start_injective hT ((hsy ▸ hmark).trans hmark'.symm)
  refine ⟨hy, hey, ?_, congrArg C.col hfx⟩
  constructor
  · intro h₀
    by_contra hne
    obtain ⟨⟨⟩, hi⟩ : T.Next (D'.piece x) (D'.piece y') := by simpa [h₀] using h'
    exact a₄ hne (hM.col_eq_one _ _ hi ⟨x, rfl⟩ ⟨y', rfl⟩)
  · intro h₀
    by_contra hne
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h'
    refine hT.start_ne_piece y c ?_ (hr' c List.mem_cons_self) ?_
    · rw [← hsy, a₁]; exact b₄ (List.cons_ne_nil _ _)
    · rw [← hT.fin_eq_start hM.sheet_eq_one h'.1, ← hsy, a₃ h₀]

/-- All marked sides are in one polygon, none turned round, when one is not turned. -/
private theorem exists_forall_mem (hP : P.IsSheeted C L D) (h1 : ∀ a, D.sheet a = 1)
    (hno : ∀ a, ¬ P.IsGate D a) (hT : T.IsSheeted C L D') (hM : T.IsModel C D') {ε : B → Bool}
    (hk : HasKeysOf D D' ε) {x₀ : B} (hx₀ : ε x₀ = false) :
    ∃ i, ∀ x, ε x = false ∧ D.piece x ∈ P.word i := by
  obtain ⟨i, hi⟩ := hP.occurs_piece x₀
  refine ⟨i, ?_⟩
  let A : Set B := {x | ε x = false ∧ D.piece x ∈ P.word i}
  let S : Set (β × Bool) := {a | (∃ x ∈ A, a = D'.piece x) ∨
    (T.IsChord D' a ∧ ∃ x ∈ A, T.Next (D'.piece x) a)}
  have hcl : ∀ a b, T.Next a b → a ∈ S → b ∈ S := by
    intro a b hab ha
    rcases ha with ⟨x, hx, rfl⟩ | ⟨hac, x, hx, hxa⟩
    · rcases hM.isChord_or_mem_range hT hab.occurs.2 with hb | ⟨y', rfl⟩
      · exact Or.inr ⟨hb, x, hx, hab⟩
      · obtain ⟨r, y, hr, hrc⟩ := hP.exists_run hno x
        obtain ⟨rfl, hey, hr0, -⟩ := next_piece (r' := []) hP h1 hT hM hk hx.1 hr hrc
          (by simpa using hab) (by simp)
        obtain rfl := hr0.1 rfl
        exact Or.inl ⟨y, ⟨hey, hP.mem_of_next (by simpa using hr) hx.2⟩, rfl⟩
    · obtain ⟨y', rfl⟩ := hM.mem_range_of_next hT hab hac
      obtain ⟨r, y, hr, hrc⟩ := hP.exists_run hno x
      obtain ⟨rfl, hey, -, -⟩ := next_piece (y' := y') (r' := [a]) hP h1 hT hM hk hx.1 hr hrc
        (by simp [hxa, hab]) (by simpa using hac)
      refine Or.inl ⟨y, ⟨hey, ?_⟩, rfl⟩
      suffices H : ∀ (r : List (α × Bool)) (u v : α × Bool), (u :: r ++ [v]).IsChain P.Next →
          u ∈ P.word i → v ∈ P.word i from H r _ _ hr hx.2
      intro r
      induction r with
      | nil => exact fun u v h hu => hP.mem_of_next (by simpa using h) hu
      | cons c r ih =>
        intro u v h hu
        rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
        exact ih c v h.2 (hP.mem_of_next h.1 hu)
  intro x
  obtain ⟨⟨⟩, hx⟩ := hT.occurs_piece x
  by_contra hnot
  classical
  have hin : D'.piece x₀ ∈ T.word () := (hT.occurs_piece x₀).choose_spec
  have hout : D'.piece x ∉ S := by
    rintro (⟨z, hz, e⟩ | ⟨hc, -⟩)
    · exact hnot (hT.piece_injective e ▸ hz)
    · exact hT.notMem_range_of_isChord hc ⟨x, rfl⟩
  obtain ⟨p, q, hr, hp, hq, hσ, -, hlast⟩ := exists_isRotated_run (fun a => decide (a ∈ S)) hx hin
    (by simp [hout, show D'.piece x₀ ∈ S from Or.inl ⟨x₀, ⟨hx₀, hi⟩, rfl⟩])
  have h₁ : T.Next (q.getLast hq) (p.head hp) := ⟨(), (perm_zip_rotate_one hr).mem_iff.2
    ((mem_zip_rotate_one_append hp hq).2 (Or.inr (Or.inr (Or.inr rfl))))⟩
  have h₂ : p.head hp ∉ S := by simpa [hout] using hσ _ (List.head_mem hp)
  exact h₂ (hcl _ _ h₁ (by simpa [hout] using hlast))

/-- The scheme in the first sheet with its marked sides as in the model is the model with the
chords cut up. -/
private theorem exists_iso_of_forward (hP : P.IsSheeted C L D)
    (h1 : ∀ a, D.sheet a = 1) (hno : ∀ a, ¬ P.IsGate D a) (hT : T.IsSheeted C L D')
    (hM : T.IsModel C D') {ε : B → Bool} (hk : HasKeysOf D D' ε) {x₀ : B} (hx₀ : ε x₀ = false) :
    (∀ x, ε x = false) ∧ ∃ E : Iso P T, CarriesPieces E D.piece D'.piece 1 := by
  classical
  obtain ⟨i₀, hall⟩ := exists_forall_mem hP h1 hno hT hM hk hx₀
  refine ⟨fun x => (hall x).1, ?_⟩
  choose run nx hrun hrunc using fun x => hP.exists_run hno x
  -- the sides of the model as lists of sides
  let g : β × Bool → List (α × Bool) := fun a =>
    if h : ∃ x, a = D'.piece x then [D.piece h.choose]
    else if h' : ∃ x, T.Next (D'.piece x) a then run h'.choose else []
  have hgp : ∀ x, g (D'.piece x) = [D.piece x] := fun x => by
    have h : ∃ y, D'.piece x = D'.piece y := ⟨x, rfl⟩
    simp only [g, dif_pos h]
    rw [← hT.piece_injective h.choose_spec]
  have hgc : ∀ x k, T.IsChord D' k → T.Next (D'.piece x) k → g k = run x := fun x k hk hxk => by
    have h : ¬ ∃ y, k = D'.piece y := fun ⟨y, hy⟩ => hT.notMem_range_of_isChord hk ⟨y, hy.symm⟩
    have h' : ∃ y, T.Next (D'.piece y) k := ⟨x, hxk⟩
    simp only [g, dif_neg h, dif_pos h']
    rw [hT.piece_injective (hT.next_left_unique h'.choose_spec hxk)]
  have hchord : ∀ x k, T.IsChord D' k → T.Next (D'.piece x) k →
      run x ≠ [] ∧ ∀ b ∈ run x, P.weight b = T.weight k := by
    intro x k hk' hxk
    obtain ⟨z, hkz⟩ := exists_next hxk.occurs.2
    obtain ⟨y', rfl⟩ := hM.mem_range_of_next hT hkz hk'
    obtain ⟨-, -, h0, hcol⟩ := next_piece (y' := y') (r' := [k]) hP h1 hT hM hk
      (hall x).1 (hrun x) (hrunc x)
      (by simp [hxk, hkz]) (by simpa using hk')
    refine ⟨fun e => List.cons_ne_nil k [] (h0.2 e), fun b hb => ?_⟩
    rw [(hP.colours_along_run h1 _ _ _ (hrun x) (hrunc x)).2.1 b hb, hcol,
      hT.fin_eq_start hM.sheet_eq_one hxk, (hT.weight_chord hM.sheet_eq_one hk').1]
  have hgne : ∀ a ∈ T.word (), g a ≠ [] := fun a ha => by
    rcases hM.isChord_or_mem_range hT ⟨(), ha⟩ with hc | ⟨x, rfl⟩
    · obtain ⟨z, hz⟩ := exists_next' (P := T) ⟨(), ha⟩
      obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hz hc
      rw [hgc x a hc hz]
      exact (hchord x a hc hz).1
    · simp [hgp]
  have hginner : ∀ a ∈ T.word (), (g a).IsChain P.Next := fun a ha => by
    rcases hM.isChord_or_mem_range hT ⟨(), ha⟩ with hc | ⟨x, rfl⟩
    · obtain ⟨z, hz⟩ := exists_next' (P := T) ⟨(), ha⟩
      obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hz hc
      rw [hgc x a hc hz]
      have := hrun x
      rw [List.cons_append] at this
      exact (List.isChain_append.1 this.tail).1
    · simp [hgp]
  have hlink : ∀ a b, T.Next a b → ∀ u ∈ (g a).getLast?, ∀ v ∈ (g b).head?, P.Next u v := by
    intro a b hab u hu v hv
    rcases hM.isChord_or_mem_range hT hab.occurs.1 with ha | ⟨x, rfl⟩
    · obtain ⟨y', rfl⟩ := hM.mem_range_of_next hT hab ha
      obtain ⟨z, hz⟩ := exists_next' hab.occurs.1
      obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hz ha
      obtain ⟨hy, -, -, -⟩ := next_piece (y' := y') (r' := [a]) hP h1 hT hM hk
        (hall x).1 (hrun x) (hrunc x)
        (by simp [hz, hab]) (by simpa using ha)
      rw [hgc x a ha hz] at hu
      rw [hgp, ← hy] at hv
      obtain rfl : v = D.piece (nx x) := by simpa [eq_comm] using hv
      have := hrun x
      rw [List.cons_append] at this
      exact (List.isChain_append.1 this.tail).2.2 u hu _ (by simp)
    · obtain rfl : u = D.piece x := by simpa [hgp, eq_comm] using hu
      have := hrun x
      rw [List.cons_append] at this
      refine (List.isChain_cons.1 this).1 v ?_
      rcases hM.isChord_or_mem_range hT hab.occurs.2 with hb | ⟨y', rfl⟩
      · rw [hgc x b hb hab] at hv
        simp [List.head?_append, Option.mem_def.1 hv]
      · obtain ⟨hy, -, h0, -⟩ := next_piece (r' := []) hP h1 hT hM hk (hall x).1 (hrun x)
          (hrunc x) (by simpa using hab) (by simp)
        simpa [h0.1 rfl, hgp, hy] using hv
  -- the two words
  obtain ⟨t, ht⟩ : ∃ t, T.word () ~r D'.piece x₀ :: t := by
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (hT.occurs_piece x₀).choose_spec
    exact ⟨l₂ ++ l₁, by rw [show T.word () = l₁ ++ D'.piece x₀ :: l₂ from h]
                        exact List.isRotated_append⟩
  obtain ⟨rest, hrest⟩ : ∃ rest, P.word i₀ ~r D.piece x₀ :: rest := by
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (hall x₀).2
    exact ⟨l₂ ++ l₁, by rw [h]; exact List.isRotated_append⟩
  have htchain : (D'.piece x₀ :: t ++ [D'.piece x₀]).IsChain T.Next :=
    isChain_cons_append_self fun z hz => ⟨(), (perm_zip_rotate_one ht).mem_iff.2 hz⟩
  have htmem : ∀ a ∈ D'.piece x₀ :: t ++ [D'.piece x₀], a ∈ T.word () := fun a ha =>
    ht.perm.mem_iff.2 (by simp at ha ⊢; tauto)
  have hL : (D.piece x₀ :: t.flatMap g ++ [D.piece x₀]).IsChain P.Next := by
    rw [show D.piece x₀ :: t.flatMap g ++ [D.piece x₀] =
      ((D'.piece x₀ :: t ++ [D'.piece x₀]).map g).flatten by
        simp [List.flatMap, hgp, List.flatten_append]]
    rw [List.isChain_flatten (fun h => by
      obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      exact hgne a (htmem a ha) e)]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      exact hginner a (htmem a ha)
    · rw [List.isChain_map]
      exact htchain.imp fun a b hab => hlink a b hab
  have hnotin : ∀ a ∈ t.flatMap g, ¬ a = D.piece x₀ := by
    intro a ha e
    obtain ⟨c, hc, hca⟩ := List.mem_flatMap.1 ha
    have hnd : (D'.piece x₀ :: t).Nodup := ht.perm.nodup_iff.1 (hT.nodup ())
    rcases hM.isChord_or_mem_range hT ⟨(), htmem c (by simp [hc])⟩ with hcc | ⟨x, rfl⟩
    · obtain ⟨z, hz⟩ := exists_next' (P := T) ⟨(), htmem c (by simp [hc])⟩
      obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hz hcc
      rw [hgc x c hcc hz] at hca
      exact hP.notMem_range_of_isChord (hrunc x a hca) ⟨x₀, e.symm⟩
    · simp only [hgp, List.mem_singleton] at hca
      exact (List.nodup_cons.1 hnd).1 (hP.piece_injective (hca.symm.trans e) ▸ hc)
  obtain ⟨rfl, -⟩ := eq_of_isChain_of_stop (R := P.Next)
    (fun _ _ _ => hP.next_right_unique)
    (Stop := fun a => a = D.piece x₀)
    (isChain_cons_append_self fun z hz => ⟨i₀, (perm_zip_rotate_one hrest).mem_iff.2 hz⟩) hL
    (fun a ha e => (List.nodup_cons.1 (hrest.perm.nodup_iff.1 (hP.nodup i₀))).1 (e ▸ ha)) hnotin
    rfl rfl
  have hword : P.word i₀ ~r (T.word ()).flatMap g := by
    refine hrest.trans ?_
    obtain ⟨n, hn⟩ := ht
    rw [show D.piece x₀ :: t.flatMap g = (D'.piece x₀ :: t).flatMap g by simp [hgp], ← hn,
      List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    conv_rhs => rw [← List.take_append_drop (n % (T.word ()).length) (T.word ()),
      List.flatMap_append]
    exact List.isRotated_append
  have hgflip : ∀ k, T.IsChord D' k → g (flipSide k) = (g k).reverse.map flipSide := by
    intro k hk'
    obtain ⟨u, hu⟩ := exists_next' hk'.1
    obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hu hk'
    obtain ⟨u', hu'⟩ := exists_next' hk'.2.1
    obtain ⟨x', rfl⟩ := hM.mem_range_of_next' hT hu' hk'.flip
    rw [hgc x' _ hk'.flip hu', hgc x k hk' hu]
    obtain ⟨z, w, hch, hcol⟩ :=
      hP.exists_reverse_run h1 hno (hrun x) (hrunc x) (hchord x k hk' hu).1
    have hfin : ∀ x, D.fin (D.piece x) = D'.fin (D'.piece x) := fun x => by
      simpa [(hall x).1] using hk.fin x
    have ex : C.col (D'.fin (D'.piece z)) = C.col (D'.fin (D'.piece x')) := by
      rw [← hfin, hcol, hfin, hT.fin_eq_start hM.sheet_eq_one hu,
        hT.fin_eq_start hM.sheet_eq_one hu', (hT.weight_chord hM.sheet_eq_one hk').1,
        (hT.weight_chord hM.sheet_eq_one hk'.flip).1, weight_flipSide]
    obtain rfl : z = x' := hM.mark_fin_injective hT (KeySpace.mark_eq_iff.2 ⟨ex, fun e => by
      rw [ex, hT.fin_eq_start hM.sheet_eq_one hu',
        (hT.weight_chord hM.sheet_eq_one hk'.flip).1] at e
      exact absurd e (hT.weight_chord hM.sheet_eq_one hk'.flip).2.2⟩)
    refine (eq_of_isChain_of_stop (R := P.Next) (fun _ _ _ => hP.next_right_unique)
      (Stop := fun a => a ∈ range D.piece) (hrun z) hch
      (fun a ha => hP.notMem_range_of_isChord (hrunc z a ha)) (fun a ha => ?_) ⟨_, rfl⟩
      ⟨_, rfl⟩).1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hP.notMem_range_of_isChord (hrunc x b (List.mem_reverse.1 hb)).flip
  have hmemw : ∀ a ∈ T.word (), ∀ b ∈ g a, b ∈ P.word i₀ := fun a ha b hb =>
    hword.perm.mem_iff.2 (List.mem_flatMap.2 ⟨a, ha, hb⟩)
  -- one polygon
  have huniv : ({i₀} : Set ι) = univ := hP.connected _ (singleton_nonempty _)
      fun i j a hi ha hb => by
    obtain rfl : i = i₀ := hi
    obtain ⟨c, hc, hac⟩ := List.mem_flatMap.1 (hword.perm.mem_iff.1 ha)
    rcases hM.isChord_or_mem_range hT ⟨(), hc⟩ with hcc | ⟨x, rfl⟩
    · obtain ⟨⟨⟩, hfc⟩ := hcc.2.1
      exact hP.eq_of_mem j i _ hb (hmemw _ hfc _ (by
        rw [hgflip c hcc]
        exact List.mem_map_of_mem (List.mem_reverse.2 hac)))
    · simp only [hgp, List.mem_singleton] at hac
      exact absurd ⟨j, hac ▸ hb⟩ (hP.not_occurs_flip_piece x)
  let e : ι ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => i₀
      left_inv := fun i => ((huniv.ge (mem_univ i)) : i = i₀).symm
      right_inv := fun _ => rfl }
  -- labels of both, and the subdivision
  let τ : α × Bool → (α ⊕ β) × Bool := fun a => (.inl a.1, a.2)
  have hτi : Injective τ := fun a b h => Prod.ext (Sum.inl_injective (congrArg Prod.fst h))
    (congrArg Prod.snd h :)
  let F : β × Bool → List ((α ⊕ β) × Bool) := fun a =>
    if a ∈ T.word () then (g a).map τ
    else if flipSide a ∈ T.word () then ((g (flipSide a)).reverse.map flipSide).map τ
    else [(.inr a.1, a.2)]
  let shift : α ⊕ β → G := Sum.elim (fun y => if h : ∃ x, (D.piece x).1 = y then
      if (D.piece h.choose).2 then T.weight (D'.piece h.choose)
      else (T.weight (D'.piece h.choose))⁻¹
    else P.shift y) T.shift
  let Tp : PolygonScheme Unit (α ⊕ β) G := ⟨fun _ => (T.word ()).flatMap F, shift⟩
  have hTp : Tp.word () = ((T.word ()).flatMap g).map τ := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun a ha => if_pos ha
  have hw_piece : ∀ x, Tp.weight (τ (D.piece x)) = T.weight (D'.piece x) := fun x => by
    have h : ∃ y, (D.piece y).1 = (D.piece x).1 := ⟨x, rfl⟩
    have e : h.choose = x := by
      by_contra hne
      have h2 : D.piece h.choose = flipSide (D.piece x) := by
        refine Prod.ext h.choose_spec (Bool.eq_not.2 fun e => hne ?_)
        exact hP.piece_injective (Prod.ext h.choose_spec e)
      exact hP.not_occurs_flip_piece x (h2 ▸ hP.occurs_piece _)
    simp only [weight, Tp, τ, shift, Sum.elim_inl, dif_pos h, e]
    cases (D.piece x).2 <;> simp
  have hlabel : ∀ a, P.IsChord D a → ∀ x, (D.piece x).1 ≠ a.1 := fun a ha x e => by
    refine hP.not_occurs_flip_piece x ?_
    obtain ⟨y, s⟩ := a
    rcases Decidable.em ((D.piece x).2 = s) with hs | hs
    · rw [show D.piece x = (y, s) from Prod.ext e hs]
      exact ha.2.1
    · rw [show flipSide (D.piece x) = (y, s) from Prod.ext e (by
        cases h : (D.piece x).2 <;> cases s <;> simp_all [flipSide])]
      exact ha.1
  have hw_chord : ∀ a, P.IsChord D a → Tp.weight (τ a) = P.weight a := fun a ha => by
    simp [weight, Tp, τ, shift, fun x => hlabel a ha x]
  obtain ⟨n, hn⟩ := hword
  obtain ⟨E₁, hE₁⟩ := exists_iso_of_sides (P := P) (Q := Tp) e τ (fun _ => rfl) hτi (fun _ => 1)
    (fun _ => n) (fun _ => id)
    (fun i => List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le two_pos (hP.two_le i)))
    (fun i => by
      obtain rfl : i = i₀ := huniv.ge (mem_univ i)
      rw [hn]; exact hTp)
    (fun _ => ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun i j k l a hi hj => by
      rw [one_mul, mul_one]
      refine hw_chord a
        ((hP.isChord_or_mem_range hno ⟨i, List.mem_of_getElem? hi⟩).resolve_right ?_)
      rintro ⟨x, rfl⟩
      exact hP.not_occurs_flip_piece x ⟨j, List.mem_of_getElem? hj⟩)
  have hg_nodup : ((T.word ()).flatMap g).Nodup :=
    (show P.word i₀ ~r _ from ⟨n, hn⟩).perm.nodup_iff.1 (hP.nodup i₀)
  have hnot2 : ∀ a ∈ T.word (), flipSide a ∈ T.word () → T.IsChord D' a := fun a ha hb =>
    (hM.isChord_or_mem_range hT ⟨(), ha⟩).resolve_right fun ⟨x, hx⟩ =>
      hT.not_occurs_flip_piece x ⟨(), hx ▸ hb⟩
  have honly : ∀ a ∈ T.word (), ∀ a', a' ∈ T.word () → ∀ b ∈ g a, b ∈ g a' → a = a' := by
    intro a ha a' ha' b hb hb'
    by_contra hne
    have hd := (List.nodup_flatMap.1 hg_nodup).2
    have : Std.Symm (List.Disjoint on g) := ⟨fun _ _ h => h.symm⟩
    exact hd.forall ha ha' hne hb hb'
  have hpieceFlip : ∀ a, a ∉ T.word () → flipSide a ∈ T.word () →
      ∃ x, flipSide a = D'.piece x := fun a ha hb => by
    rcases hM.isChord_or_mem_range hT ⟨(), hb⟩ with hc | ⟨x, hx⟩
    · obtain ⟨⟨⟩, h⟩ := hc.2.1
      rw [flipSide_flipSide] at h
      exact absurd h ha
    · exact ⟨x, hx.symm⟩
  have hFflip : ∀ a, F (flipSide a) = (F a).reverse.map flipSide := by
    have hmt : ∀ l : List (α × Bool),
        (l.map τ).reverse.map flipSide = (l.reverse.map flipSide).map τ := fun l => by
      rw [← List.map_reverse, List.map_map, List.map_map]; rfl
    intro a
    by_cases ha : a ∈ T.word () <;> by_cases hb : flipSide a ∈ T.word ()
    · simp only [F, if_pos ha, if_pos hb]
      rw [hgflip a (hnot2 a ha hb), hmt]
    · simp only [F, if_pos ha, if_neg hb, flipSide_flipSide, hmt]
    · simp only [F, if_neg ha, if_pos hb, hmt]
      simp [Function.comp_def]
    · simp only [F, if_neg ha, if_neg hb, flipSide_flipSide]
      rfl
  have hFcases : ∀ a b, b ∈ F a → (∃ c ∈ g a, b = τ c ∧ a ∈ T.word ()) ∨
      (∃ x, b = τ (flipSide (D.piece x)) ∧ flipSide a = D'.piece x) ∨
        (b = (.inr a.1, a.2)) := by
    intro a b hb
    by_cases ha : a ∈ T.word ()
    · simp only [F, if_pos ha, List.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact Or.inl ⟨c, hc, rfl, ha⟩
    · by_cases hb' : flipSide a ∈ T.word ()
      · obtain ⟨x, hx⟩ := hpieceFlip a ha hb'
        simp only [F, if_neg ha, if_pos hb'] at hb
        rw [hx, hgp] at hb
        exact Or.inr (Or.inl ⟨x, by simpa using hb, hx⟩)
      · exact Or.inr (Or.inr (by simpa [F, ha, hb'] using hb))
  obtain ⟨E₂, hE₂⟩ := exists_iso_subdivide (P := T) (Q := Tp) F
    (fun a => by
      by_cases ha : a ∈ T.word ()
      · simpa [F, ha] using hgne a ha
      · by_cases hb : flipSide a ∈ T.word ()
        · simpa [F, ha, hb] using hgne _ hb
        · simp [F, ha, hb])
    hFflip
    (fun a => by
      have hnd : ∀ c ∈ T.word (), ((g c).map τ).Nodup := fun c hc =>
        ((List.nodup_flatMap.1 hg_nodup).1 c hc).map hτi
      by_cases ha : a ∈ T.word ()
      · simpa only [F, if_pos ha] using hnd a ha
      · by_cases hb : flipSide a ∈ T.word ()
        · obtain ⟨x, hx⟩ := hpieceFlip a ha hb
          simp only [F, if_neg ha, if_pos hb]
          simp [hx, hgp]
        · simp [F, ha, hb])
    (fun a a' b hb hb' => by
      rcases hFcases a b hb with ⟨c, hc, rfl, ha⟩ | ⟨x, rfl, hx⟩ | rfl <;>
        rcases hFcases a' _ hb' with ⟨c', hc', e', ha'⟩ | ⟨x', e', hx'⟩ | e'
      · exact honly a ha a' ha' c hc (hτi e' ▸ hc')
      · exact absurd ⟨i₀, hτi e' ▸ hmemw a ha c hc⟩ (hP.not_occurs_flip_piece x')
      · exact absurd (congrArg Prod.fst e') Sum.inl_ne_inr
      · exact absurd ⟨i₀, (hτi e') ▸ hmemw a' ha' c' hc'⟩ (hP.not_occurs_flip_piece x)
      · obtain rfl := hP.piece_injective (by simpa using congrArg flipSide (hτi e'))
        simpa using congrArg flipSide (hx.trans hx'.symm)
      · exact absurd (congrArg Prod.fst e') Sum.inl_ne_inr
      · exact absurd (congrArg Prod.fst e') Sum.inr_ne_inl
      · exact absurd (congrArg Prod.fst e') Sum.inr_ne_inl
      · exact Prod.ext (Sum.inr_injective (congrArg Prod.fst e')) (congrArg Prod.snd e' :))
    (fun _ => List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le two_pos (hT.two_le ())))
    (fun _ => rfl)
    (fun a b hb => by
      rcases hFcases a b hb with ⟨c, hc, rfl, ha⟩ | ⟨x, rfl, hx⟩ | rfl
      · rcases hM.isChord_or_mem_range hT ⟨(), ha⟩ with hac | ⟨x, rfl⟩
        · obtain ⟨u, hu⟩ := exists_next' (P := T) ⟨(), ha⟩
          obtain ⟨x, rfl⟩ := hM.mem_range_of_next' hT hu hac
          rw [hgc x a hac hu] at hc
          rw [hw_chord c (hrunc x c hc)]
          exact (hchord x a hac hu).2 c hc
        · simp only [hgp, List.mem_singleton] at hc
          rw [hc, hw_piece]
      · rw [show τ (flipSide (D.piece x)) = flipSide (τ (D.piece x)) from rfl, weight_flipSide,
          hw_piece, ← weight_flipSide, ← hx, flipSide_flipSide]
      · simp [weight, Tp, shift])
  refine ⟨E₁.trans E₂.symm, fun x i k hxk => ?_⟩
  obtain ⟨k₁, hk₁, c₁⟩ := hE₁ i k _ hxk
  obtain ⟨⟨⟩, hmT⟩ := hT.occurs_piece x
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hmT
  have hFx : F (D'.piece x) = [τ (D.piece x)] := by simp [F, hmT, hgp]
  obtain ⟨k₂, hk₂, c₂⟩ := hE₂ () l _ hl 0 (τ (D.piece x)) (by simp [hFx])
  have hnd : (Tp.word ()).Nodup := hTp ▸ hg_nodup.map hτi
  obtain rfl : k₂ = k₁ :=
    (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk₂).1 hnd).1 (hk₂.trans hk₁.symm)
  refine ⟨(), l, hl, fun s hs => ?_⟩
  change E₂.toHomeomorph.symm (E₁.toHomeomorph _) = _
  rw [c₁ s hs]
  refine E₂.toHomeomorph.symm_apply_eq.2 ?_
  have := c₂ s hs
  simp [hFx] at this ⊢
  exact this.symm

/-- The keys at the two ends of the sides exchanged, as when the polygons are turned round. -/
private def swapEnds (D : Sheeting β B G K) : Sheeting β B G K :=
  ⟨D.piece, D.sheet, D.fin, D.start⟩

/-- A model turned round is a model. -/
private theorem IsModel.reverse (hT : T.IsSheeted C L D') (hM : T.IsModel C D')
    {T' : PolygonScheme Unit β G} (hw : T'.word () = (T.word ()).reverse)
    (hs : T'.shift = T.shift) :
    T'.IsSheeted C L (swapEnds D') ∧ T'.IsModel C (swapEnds D') := by
  have h1 := hM.sheet_eq_one
  have hm : ∀ a, a ∈ T'.word () ↔ a ∈ T.word () := fun a => by rw [hw]; exact List.mem_reverse
  have ho : ∀ a, T'.Occurs a ↔ T.Occurs a := fun a => exists_congr fun _ => hm a
  have hweight : T'.weight = T.weight := funext fun a => by simp [weight, hs]
  have hW : ∀ a, T'.relWeight (swapEnds D') a = T.relWeight D' a := fun a => by
    simp [relWeight, hweight, swapEnds]
  have hc : ∀ a, T'.IsChord (swapEnds D') a ↔ T.IsChord D' a := fun a => by
    simp only [IsChord, ho, hW]
  have hg : ∀ a, T'.IsGate (swapEnds D') a ↔ T.IsGate D' a := fun a => by
    simp only [IsGate, ho, hW]
  have hnext : ∀ {i a b}, (a, b) ∈ (T'.word i).zip ((T'.word i).rotate 1) →
      (b, a) ∈ (T.word ()).zip ((T.word ()).rotate 1) := fun {i a b} h => by
    obtain ⟨⟩ := i
    rw [hw] at h
    exact mem_zip_rotate_one_of_reverse h
  have hnojump : ∀ a, ¬ T'.IsJump (swapEnds D') a := fun a ⟨_, _, _, h⟩ =>
    h ((h1 _).trans (h1 _).symm)
  refine ⟨?_, ?_⟩
  · exact
      { one_notMem := hT.one_notMem
        inv_mem := hT.inv_mem
        two_le := fun ⟨⟩ => by simpa [hw] using hT.two_le ()
        nodup := fun ⟨⟩ => by simpa [hw] using hT.nodup ()
        eq_of_mem := fun _ _ _ _ _ => rfl
        piece_injective := hT.piece_injective
        occurs_piece := fun x => (ho _).2 (hT.occurs_piece x)
        not_occurs_flip_piece := fun x h => hT.not_occurs_flip_piece x ((ho _).1 h)
        occurs_flip := fun a ha hn => (ho _).2 (hT.occurs_flip a ((ho _).1 ha) hn)
        step := fun i a b h => Or.inl ⟨(h1 _).trans (h1 _).symm,
          (hT.fin_eq_start h1 ⟨(), hnext h⟩).symm⟩
        gate := fun a ha => absurd ((hg a).1 ha) (hM.not_isGate a)
        chord := fun a ha => by
          obtain ⟨e₁, e₂, e₃, -⟩ := hT.chord a ((hc a).1 ha)
          rw [hW]
          exact ⟨e₁, e₃, e₂, hT.fin_flipSide ((hc a).1 ha)⟩
        start_injOn := fun a ha b hb e => by
          have ha' := (hc a).1 ha
          have hb' := (hc b).1 hb
          have := hT.start_injOn ha'.flip hb'.flip
            ((hT.chord a ha').2.2.2.trans ((congrArg C.cross e).trans (hT.chord b hb').2.2.2.symm))
          simpa using congrArg flipSide this
        fin_injOn := fun a ha => absurd ha (hnojump a)
        start_ne_fin := fun a a' _ ha' => absurd ha' (hnojump a')
        start_ne_piece := fun x a hx ha e => by
          obtain ⟨z, hz⟩ := exists_next ((hc a).1 ha).1
          obtain ⟨y, rfl⟩ := hM.mem_range_of_next hT hz ((hc a).1 ha)
          obtain ⟨k, hk⟩ := exists_next (hT.occurs_piece x)
          change D'.fin a = D'.fin (D'.piece x) at e
          rw [hT.fin_eq_start h1 hz, hT.fin_eq_start h1 hk] at e
          rcases hM.isChord_or_mem_range hT hk.occurs.2 with hkc | hkp
          · refine hT.start_ne_piece y k ?_ hkc e.symm
            rw [e, (hT.weight_chord h1 hkc).1]
            exact (hT.weight_chord h1 hkc).2.2
          · obtain ⟨⟨⟩, hi⟩ := hk
            exact hx (hM.col_eq_one _ _ hi ⟨x, rfl⟩ hkp)
        fin_ne_piece := fun x a _ ha => absurd ha (hnojump a)
        connected := fun S hS _ => eq_univ_of_forall fun ⟨⟩ => hS.choose_spec }
  · exact
      { sheet_eq_one := h1
        not_isGate := fun a ha => hM.not_isGate a ((hg a).1 ha)
        injOn_weight := fun a ha b hb => by
          rw [hweight]; exact hM.injOn_weight ((hc a).1 ha) ((hc b).1 hb)
        start_piece_injective := fun x y e => hM.mark_fin_injective hT (congrArg C.mark e)
        col_eq_one := fun a b h ha hb => by
          change C.col (D'.start a) = 1
          rw [← hT.fin_eq_start h1 ⟨(), hnext h⟩]
          exact hM.col_eq_one _ _ (hnext h) hb ha
        separated := fun a b h ha hb =>
          hM.separated b a (hnext h) ((hc b).1 hb) ((hc a).1 ha) }

universe u

/-- A sheeted scheme with the keys of a model is isomorphic to it, each marked side going to its
own, turned round where the keys say so. -/
theorem exists_iso_of_hasKeysOf {B G K β : Type*} [Group G] {C : KeySpace G K} {L : Set G}
    (N : G → ℕ) (hN : ∀ g, ∀ c ∈ L, ∀ c' ∈ L, N (g * c) ≤ N g → N (g * c') ≤ N g → c = c')
    {ι α : Type u} [Finite ι] [Finite α] {Q : PolygonScheme ι α G} {D : Sheeting α B G K}
    {T : PolygonScheme Unit β G} {D' : Sheeting β B G K}
    (hQ : Q.IsSheeted C L D) (hloop : Q.IsLoopFree D) (hT : T.IsSheeted C L D')
    (hM : T.IsModel C D') (ε : B → Bool) (hk : HasKeysOf D D' ε) :
    ∃ E : Iso Q T, ∀ x i k, Q.IsSide i k (D.piece x) → ∃ l, T.IsSide () l (D'.piece x) ∧
      E.Carries i k () l (D.sheet (D.piece x)) fun s => if ε x then 1 - s else s := by
  obtain ⟨ι', α', _, _, Q', D₁, hQ', h1, hno, hkeys, E₀, hE₀⟩ :=
    exists_iso_noGate N hN Q D hQ hloop
  have hk' : HasKeysOf D₁ D' ε :=
    ⟨fun x => (hkeys x).1.trans (hk.start x), fun x => (hkeys x).2.trans (hk.fin x)⟩
  by_cases h : ∃ x, ε x = false
  · obtain ⟨x₀, hx₀⟩ := h
    obtain ⟨hall, E, hE⟩ := exists_iso_of_forward hQ' h1 hno hT hM hk' hx₀
    refine ⟨E₀.trans E, fun x i k hxk => ?_⟩
    obtain ⟨⟨⟩, l, hl, c⟩ := (hE₀.trans hE) x i k hxk
    exact ⟨l, hl, by simpa [hall x, funext_iff, Function.id_def] using c⟩
  · have htrue : ∀ x, ε x = true := fun x => by
      simpa using fun hx => h ⟨x, hx⟩
    let T' : PolygonScheme Unit β G := ⟨fun _ => (T.word ()).reverse, T.shift⟩
    obtain ⟨hT', hM'⟩ := hM.reverse hT (T' := T') rfl rfl
    obtain ⟨x₀⟩ := exists_piece hT hM
    have hk'' : HasKeysOf D₁ (swapEnds D') fun _ => false :=
      ⟨fun x => by simpa [htrue x, swapEnds] using hk'.start x,
        fun x => by simpa [htrue x, swapEnds] using hk'.fin x⟩
    obtain ⟨-, E, hE⟩ := exists_iso_of_forward hQ' h1 hno hT' hM' hk'' (x₀ := x₀) rfl
    obtain ⟨R, hR⟩ := exists_iso_reverse (P := T') (Q := T) (fun _ => by simp [T'])
      (fun a => by simp [weight, T'])
    refine ⟨(E₀.trans E).trans R, fun x i k hxk => ?_⟩
    obtain ⟨⟨⟩, l, hl, c⟩ := (hE₀.trans hE) x i k hxk
    have hlt := (List.getElem?_eq_some_iff.1 hl).1
    refine ⟨(T'.word ()).length - 1 - l, ?_, ?_⟩
    · change (T.word ())[_]? = some (D'.piece x)
      have e : (T.word ()).reverse[l]? = some (D'.piece x) := hl
      have hlt' : l < (T.word ()).length := by simpa [T'] using hlt
      rw [List.getElem?_reverse hlt'] at e
      simpa [T'] using e
    · simpa [htrue x, Function.comp_def] using c.trans (hR () l hlt) (mapsTo_id _)

end PolygonScheme

end Canon
