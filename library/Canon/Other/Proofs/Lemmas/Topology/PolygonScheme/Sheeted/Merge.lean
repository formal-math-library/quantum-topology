import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Cut
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Merging the polygons of a sheeted scheme along its gates

When each polygon lies in one sheet, a change of sheets puts all in the first sheet. As there is
no reduced closed walk through gates, some polygon has one gate only, and it merges with its
neighbour; in the end no gate is left.

## Main definitions

* `Canon.PolygonScheme.IsForest`

## Main results

* `Canon.PolygonScheme.exists_iso_noGate`
-/

open Set Function

namespace Canon

universe u

namespace PolygonScheme

variable {ι α B G K : Type*} [Group G] {P : PolygonScheme ι α G} {C : KeySpace G K} {L : Set G}
  {D : Sheeting α B G K}

/-- Every set of gates has a polygon with exactly one of its sides. -/
def IsForest (P : PolygonScheme ι α G) (D : Sheeting α B G K) : Prop :=
  ∀ S : Set α, S.Nonempty → (∀ y ∈ S, P.IsGate D (y, true)) →
    ∃ i, ∃ a ∈ P.word i, a.1 ∈ S ∧ ∀ a' ∈ P.word i, a'.1 ∈ S → a' = a

theorem IsGate.of_fst_eq {a b : α × Bool} (h : P.IsGate D a) (e : b.1 = a.1) : P.IsGate D b := by
  obtain rfl | rfl : b = a ∨ b = flipSide a := by
    obtain ⟨y, s⟩ := a
    obtain ⟨z, t⟩ := b
    obtain rfl : z = y := e
    cases s <;> cases t <;> simp [flipSide]
  exacts [h, h.flip]

/-- With each polygon in one sheet, gates without closed walks form a forest. -/
theorem IsLoopFree.isForest [Finite α] (hloop : P.IsLoopFree D) (h : ι → G)
    (hh : ∀ i, ∀ a ∈ P.word i, D.sheet a = h i) : P.IsForest D := by
  intro S hS hgate
  by_contra hne
  simp only [not_exists, not_and, not_forall] at hne
  let X := {a : α × Bool // a.1 ∈ S}
  have hX : ∀ x : X, P.IsGate D x.1 := fun x => (hgate _ x.2).of_fst_eq rfl
  have hnext : ∀ x : X, ∃ y : X, D.sheet (flipSide x.1) = D.sheet y.1 ∧ y.1 ≠ flipSide x.1 := by
    intro x
    obtain ⟨j, hj⟩ := (hX x).2.1
    obtain ⟨a', ha', haS, hne'⟩ := hne j (flipSide x.1) hj x.2
    exact ⟨⟨a', haS⟩, by rw [hh j _ hj, hh j _ ha'], hne'⟩
  choose f hf using hnext
  obtain ⟨y₀, hy₀⟩ := hS
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => f^[m] ⟨(y₀, true), hy₀⟩
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  set x := f^[m] ⟨(y₀, true), hy₀⟩ with hx
  have hper : f^[n - m] x = x := by
    rw [hx, ← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  let l : List (α × Bool) := List.ofFn fun t : Fin (n - m) => (f^[t] x).1
  have hl : l ≠ [] := by simp [l]; omega
  refine hloop l hl (fun a ha => ?_) ?_ ?_
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    exact hX _
  · rw [List.isChain_iff_getElem]
    intro t ht
    simp only [l, List.getElem_ofFn, iterate_succ_apply']
    exact hf _
  · simp only [l, List.getLast_ofFn, List.head_ofFn]
    rw [(hf _).1, ← iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      hper]
    rfl

/-- A polygon with one gate merges with its neighbour. -/
private theorem exists_merge {ι α : Type u} [Finite α] {P : PolygonScheme ι α G}
    {D : Sheeting α B G K} (hP : P.IsSheeted C L D) (h1 : ∀ a, D.sheet a = 1)
    (hF : P.IsForest D) {e : α × Bool} {iL iM : ι} (he : e ∈ P.word iL)
    (he' : flipSide e ∈ P.word iM) (hg : P.IsGate D e)
    (hleaf : ∀ a ∈ P.word iL, P.IsGate D a → a = e) :
    ∃ (Q : PolygonScheme {i // i ≠ iL} {y // y ≠ e.1} G)
      (D' : Sheeting {y // y ≠ e.1} B G K),
      Q.IsSheeted C L D' ∧ Q.IsForest D' ∧ (∀ a, D'.sheet a = 1) ∧
      (∀ b, D'.start (D'.piece b) = D.start (D.piece b) ∧
        D'.fin (D'.piece b) = D.fin (D.piece b)) ∧
      ∃ E : Iso P Q, CarriesPieces E D.piece D'.piece 1 := by
  classical
  have hLM : iM ≠ iL := by
    rintro rfl
    simpa [flipSide, Prod.ext_iff] using hleaf _ he' hg.flip
  have hW : ∀ a, P.relWeight D a = P.weight a := fun a => by simp [relWeight, h1]
  obtain ⟨u, hu⟩ : ∃ u, P.word iL ~r u ++ [e] := by
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem he
    exact ⟨l₂ ++ l₁, by rw [h]; simpa using (List.isRotated_append (l := l₁ ++ [e]) (l' := l₂))⟩
  obtain ⟨v, hv⟩ : ∃ v, P.word iM ~r flipSide e :: v := by
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem he'
    exact ⟨l₂ ++ l₁, by rw [h]; simpa using (List.isRotated_append (l := l₁) (l' := _ :: l₂))⟩
  have hu0 : u ≠ [] := fun h => by
    have := hP.two_le iL
    rw [hu.perm.length_eq, h] at this
    simp at this
  have hv0 : v ≠ [] := fun h => by
    have := hP.two_le iM
    rw [hv.perm.length_eq, h] at this
    simp at this
  have hnL := hu.perm.nodup_iff.1 (hP.nodup iL)
  have hnM := hv.perm.nodup_iff.1 (hP.nodup iM)
  -- where the sides of the label of `e` are
  have hlab : ∀ i, ∀ a ∈ P.word i, a.1 = e.1 →
      (a = e ∧ i = iL) ∨ (a = flipSide e ∧ i = iM) := by
    rintro i ⟨y, t⟩ ha rfl
    obtain ⟨y', s⟩ := e
    by_cases hts : t = s
    · exact Or.inl ⟨by simp [hts], hP.eq_of_mem _ _ _ (by simpa [hts] using ha) he⟩
    · have : t = !s := by cases s <;> cases t <;> simp at hts ⊢
      exact Or.inr ⟨by simp [this, flipSide],
        hP.eq_of_mem _ _ _ (by simpa [this, flipSide] using ha) he'⟩
  have hune : ∀ a ∈ u, a.1 ≠ e.1 := fun a ha h => by
    rcases hlab iL a (hu.perm.mem_iff.2 (List.mem_append_left _ ha)) h with ⟨rfl, -⟩ | ⟨-, h'⟩
    · exact (List.nodup_append.1 hnL).2.2 _ ha _ (by simp) rfl
    · exact hLM h'.symm
  have hvne : ∀ a ∈ v, a.1 ≠ e.1 := fun a ha h => by
    rcases hlab iM a (hv.perm.mem_iff.2 (List.mem_cons_of_mem _ ha)) h with ⟨-, h'⟩ | ⟨rfl, -⟩
    · exact hLM h'
    · exact (List.nodup_cons.1 hnM).1 ha
  have hone : ∀ i, i ≠ iL → i ≠ iM → ∀ a ∈ P.word i, a.1 ≠ e.1 := fun i h₁ h₂ a ha h =>
    (hlab i a ha h).elim (fun h' => h₁ h'.2) fun h' => h₂ h'.2
  let τ : {y // y ≠ e.1} × Bool → α × Bool := fun a => (a.1.1, a.2)
  have hτi : Injective τ := fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (congrArg Prod.snd h :)
  let res : ∀ a : α × Bool, a.1 ≠ e.1 → {y // y ≠ e.1} × Bool := fun a h => (⟨a.1, h⟩, a.2)
  have hmap : ∀ (l : List (α × Bool)) (hl : ∀ a ∈ l, a.1 ≠ e.1),
      (l.pmap res hl).map τ = l := fun l hl => by
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    simp [τ, res]
  set u' := u.pmap res hune
  set v' := v.pmap res hvne
  have hu' : u'.map τ = u := hmap u hune
  have hv' : v'.map τ = v := hmap v hvne
  have hu'0 : u' ≠ [] := by simpa [u'] using hu0
  have hv'0 : v' ≠ [] := by simpa [v'] using hv0
  let Q : PolygonScheme {i // i ≠ iL} {y // y ≠ e.1} G :=
    ⟨fun i => if h : i.1 = iM then u' ++ v' else (P.word i.1).pmap res (hone i.1 i.2 h),
      fun y => P.shift y.1⟩
  have hpc : ∀ b, (D.piece b).1 ≠ e.1 := fun b h => by
    refine hP.not_occurs_flip_piece b ?_
    have := hg.of_fst_eq (b := flipSide (D.piece b)) h
    exact this.1
  let D' : Sheeting {y // y ≠ e.1} B G K :=
    ⟨fun b => res (D.piece b) (hpc b), fun _ => 1, D.start ∘ τ, D.fin ∘ τ⟩
  have hQM : Q.word ⟨iM, hLM⟩ = u' ++ v' := dif_pos rfl
  have hQr : ∀ (i : {i // i ≠ iL}) (h : i.1 ≠ iM),
      (Q.word i).map τ = P.word i.1 := fun i h => by
    simp only [Q, dif_neg h]
    exact hmap _ _
  -- membership
  have hmem : ∀ (i : {i // i ≠ iL}) a, a ∈ Q.word i ↔
      (τ a ∈ P.word i.1 ∨ i.1 = iM ∧ τ a ∈ P.word iL) := by
    intro i a
    rcases eq_or_ne i.1 iM with h | h
    · obtain rfl : i = ⟨iM, hLM⟩ := Subtype.ext h
      rw [hQM, List.mem_append, ← List.mem_map_of_injective hτi (l := u'), hu',
        ← List.mem_map_of_injective hτi (l := v'), hv', hu.perm.mem_iff, hv.perm.mem_iff]
      have : τ a ≠ e ∧ τ a ≠ flipSide e :=
        ⟨fun h => a.1.2 (congrArg Prod.fst h), fun h => a.1.2 (congrArg Prod.fst h)⟩
      simp [this]
      tauto
    · rw [← List.mem_map_of_injective hτi, hQr i h]
      simp [h]
  have hocc : ∀ a, Q.Occurs a ↔ P.Occurs (τ a) := by
    refine fun a => ⟨fun ⟨i, hi⟩ => ((hmem i a).1 hi).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.2⟩, ?_⟩
    rintro ⟨i, hi⟩
    rcases eq_or_ne i iL with rfl | h
    · exact ⟨⟨iM, hLM⟩, (hmem _ a).2 (Or.inr ⟨rfl, hi⟩)⟩
    · exact ⟨⟨i, h⟩, (hmem _ a).2 (Or.inl hi)⟩
  have hWQ : ∀ a, Q.relWeight D' a = P.relWeight D (τ a) := fun a => by
    rw [hW]; simp [relWeight, D', weight, Q, τ]
  have hgate : ∀ a, Q.IsGate D' a ↔ P.IsGate D (τ a) := fun a => by
    simp only [IsGate, hocc, hWQ]; rfl
  have hchord : ∀ a, Q.IsChord D' a ↔ P.IsChord D (τ a) := fun a => by
    simp only [IsChord, hocc, hWQ]; rfl
  have hnojump : ∀ a, ¬ Q.IsJump D' a := fun a ⟨_, _, _, h⟩ => h rfl
  have hnext : ∀ i a b, (a, b) ∈ (P.word i).zip ((P.word i).rotate 1) →
      D.fin a = D.start b := fun i a b h => by
    rcases hP.step i a b h with h' | h'
    · exact h'.2
    · exact absurd h'.1 (by simpa [h1] using hP.one_notMem)
  refine ⟨Q, D', ?_, ?_, fun _ => rfl, fun b => ⟨rfl, rfl⟩, ?_⟩
  · exact
    { one_notMem := hP.one_notMem
      inv_mem := hP.inv_mem
      two_le := fun i => by
        rcases eq_or_ne i.1 iM with h | h
        · obtain rfl : i = ⟨iM, hLM⟩ := Subtype.ext h
          have := List.length_pos_iff.2 hu'0
          have := List.length_pos_iff.2 hv'0
          rw [hQM, List.length_append]; omega
        · simpa [← hQr i h] using hP.two_le i.1
      nodup := fun i => by
        rcases eq_or_ne i.1 iM with h | h
        · obtain rfl : i = ⟨iM, hLM⟩ := Subtype.ext h
          rw [hQM]
          refine List.Nodup.of_map τ ?_
          rw [List.map_append, hu', hv', List.nodup_append]
          refine ⟨(List.nodup_append.1 hnL).1, (List.nodup_cons.1 hnM).2, fun a ha b hb hab => ?_⟩
          subst hab
          exact hLM (hP.eq_of_mem _ _ a (hv.perm.mem_iff.2 (List.mem_cons_of_mem _ hb))
            (hu.perm.mem_iff.2 (List.mem_append_left _ ha)))
        · exact List.Nodup.of_map τ (by rw [hQr i h]; exact hP.nodup i.1)
      eq_of_mem := fun i j a ha hb => by
        rcases (hmem i a).1 ha with h | ⟨hi, h⟩ <;> rcases (hmem j a).1 hb with h' | ⟨hj, h'⟩
        · exact Subtype.ext (hP.eq_of_mem _ _ _ h h')
        · exact absurd (hP.eq_of_mem _ _ _ h h') i.2
        · exact absurd (hP.eq_of_mem _ _ _ h' h) j.2
        · exact Subtype.ext (hi.trans hj.symm)
      piece_injective := fun b c h => hP.piece_injective (congrArg τ h :)
      occurs_piece := fun b => (hocc _).2 (hP.occurs_piece b)
      not_occurs_flip_piece := fun b h => hP.not_occurs_flip_piece b ((hocc _).1 h)
      occurs_flip := fun a ha hn => (hocc _).2 (hP.occurs_flip _ ((hocc _).1 ha) fun ⟨b, hb⟩ =>
        hn ⟨b, hτi hb⟩)
      step := fun i a b hab => Or.inl ⟨rfl, by
        rcases eq_or_ne i.1 iM with h | h
        · obtain rfl : i = ⟨iM, hLM⟩ := Subtype.ext h
          have hzu : ∀ x, x ∈ (u ++ [e]).zip ((u ++ [e]).rotate 1) → D.fin x.1 = D.start x.2 :=
            fun x hx => hnext iL _ _ ((perm_zip_rotate_one hu).mem_iff.2 hx)
          have hzv : ∀ x, x ∈ ([flipSide e] ++ v).zip (([flipSide e] ++ v).rotate 1) →
              D.fin x.1 = D.start x.2 :=
            fun x hx => hnext iM _ _ ((perm_zip_rotate_one hv).mem_iff.2 hx)
          have hτz : (τ a, τ b) ∈ (u ++ v).zip ((u ++ v).rotate 1) := by
            rw [← hu', ← hv', ← List.map_append, ← List.map_rotate, List.zip_map]
            exact List.mem_map.2 ⟨(a, b), hQM ▸ hab, rfl⟩
          change D.fin (τ a) = D.start (τ b)
          rcases (mem_zip_rotate_one_append hu0 hv0).1 hτz with h' | h' | h' | h'
          · exact hzu _ ((mem_zip_rotate_one_append hu0 (List.cons_ne_nil e [])).2 (Or.inl h'))
          · exact hzv _ ((mem_zip_rotate_one_append (List.cons_ne_nil _ []) hv0).2
              (Or.inr (Or.inl h')))
          · rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2]
            refine ((hzu (u.getLast hu0, e) ((mem_zip_rotate_one_append hu0
              (List.cons_ne_nil e [])).2 (by simp))).trans ?_).trans
              (hzv (flipSide e, v.head hv0) ((mem_zip_rotate_one_append
                (List.cons_ne_nil _ []) hv0).2 (by simp)))
            simpa using hP.gate _ hg.flip
          · rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2]
            refine ((hzv (v.getLast hv0, flipSide e) ((mem_zip_rotate_one_append
              (List.cons_ne_nil _ []) hv0).2 (by simp))).trans ?_).trans
              (hzu (e, u.head hu0) ((mem_zip_rotate_one_append hu0
                (List.cons_ne_nil e [])).2 (by simp)))
            exact hP.gate _ hg
        · refine hnext i.1 _ _ ?_
          rw [← hQr i h, ← List.map_rotate, List.zip_map]
          exact List.mem_map.2 ⟨(a, b), hab, rfl⟩⟩
      gate := fun a ha => hP.gate _ ((hgate a).1 ha)
      chord := fun a ha => by rw [hWQ]; exact hP.chord _ ((hchord a).1 ha)
      start_injOn := fun a ha b hb h =>
        hτi (hP.start_injOn ((hchord a).1 ha) ((hchord b).1 hb) h)
      fin_injOn := fun a ha => absurd ha (hnojump a)
      start_ne_fin := fun a a' _ ha' => absurd ha' (hnojump a')
      start_ne_piece := fun b a hb ha => hP.start_ne_piece b _ hb ((hchord a).1 ha)
      fin_ne_piece := fun b a _ ha => absurd ha (hnojump a)
      connected := fun T hT hcl => by
        let φ : ι → {i // i ≠ iL} := fun i => if h : i = iL then ⟨iM, hLM⟩ else ⟨i, h⟩
        have hφ : ∀ i a, τ a ∈ P.word i → a ∈ Q.word (φ i) := fun i a ha => by
          by_cases h : i = iL
          · subst h; simpa [φ, hmem] using Or.inr ha
          · simp only [φ, dif_neg h]; exact (hmem _ a).2 (Or.inl ha)
        have hT' : φ ⁻¹' T = univ := hP.connected _ (by
          obtain ⟨i, hi⟩ := hT
          exact ⟨i.1, by simpa [φ, i.2] using hi⟩) fun i j a hi ha hb => by
            by_cases hlab' : a.1 = e.1
            · have hM : φ iM = ⟨iM, hLM⟩ := dif_neg hLM
              have hL : φ iL = ⟨iM, hLM⟩ := dif_pos rfl
              rcases hlab i a ha hlab' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
                rcases hlab j _ hb hlab' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
                simp_all [mem_preimage]
            · exact hcl (φ i) (φ j) (res a hlab') hi (hφ i (res a hlab') ha)
                (hφ j (flipSide (res a hlab')) hb)
        refine eq_univ_of_forall fun i => ?_
        simpa [φ, i.2] using hT'.ge (mem_univ i.1) }
  · intro S hS hgS
    obtain ⟨i, a, ha, haS, huniq⟩ := hF (Subtype.val '' S) (hS.image _) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hgate (y, true)).1 (hgS y hy))
    obtain ⟨y, hy, hya⟩ := haS
    have hga : P.IsGate D a := ((hgate (y, true)).1 (hgS y hy)).of_fst_eq hya.symm
    have hne : a.1 ≠ e.1 := hya ▸ y.2
    have hiL : i ≠ iL := fun h => hne (congrArg Prod.fst (hleaf a (h ▸ ha) hga))
    refine ⟨⟨i, hiL⟩, res a hne, (hmem _ _).2 (Or.inl ha),
      (Subtype.ext hya : y = (res a hne).1) ▸ hy, fun a' ha' haS' => hτi ?_⟩
    rcases (hmem _ a').1 ha' with h | ⟨-, h⟩
    · exact huniq _ h ⟨a'.1, haS', rfl⟩
    · have := hleaf _ h (((hgate (a'.1, true)).1 (hgS _ haS')).of_fst_eq rfl)
      exact absurd (congrArg Prod.fst this) a'.1.2
  · let P₁ : PolygonScheme ι α G :=
      ⟨update (update P.word iL (u ++ [e])) iM (flipSide e :: v), P.shift⟩
    have hrot : ∀ i, P.word i ~r P₁.word i := fun i => by
      rcases eq_or_ne i iM with rfl | h
      · simpa [P₁] using hv
      · rcases eq_or_ne i iL with rfl | h'
        · simpa [P₁, update_of_ne h] using hu
        · simp [P₁, update_of_ne h, update_of_ne h', List.IsRotated.refl]
    obtain ⟨E₁, hE₁⟩ := exists_iso_carriesPieces_of_isRotated (Q := P₁)
      (fun i => List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le two_pos (hP.two_le i))) hrot rfl
      D.piece
    obtain ⟨E₂, hE₂⟩ := exists_iso_split (P := Q) (Q := P₁) (Equiv.optionSubtypeNe iL) τ
      (fun _ => rfl) hτi e
      (fun a => ⟨fun h => a.1.2 (congrArg Prod.fst h), fun h => a.1.2 (congrArg Prod.fst h)⟩)
      ⟨iM, hLM⟩ u' v' hu'0 hv'0 hQM (by simp [P₁, update_of_ne hLM.symm, hu'])
      (by simp [P₁, hv'])
      (fun i hi => by
        have h : i.1 ≠ iM := fun h => hi (Subtype.ext h)
        simp [P₁, update_of_ne h, update_of_ne i.2, hQr i h])
      (fun a => rfl) ((hW e).symm.trans hg.2.2)
    refine ⟨E₁.trans E₂.symm, fun b i k hk => ?_⟩
    obtain ⟨i₁, k₁, hk₁, c₁⟩ := hE₁ b i k hk
    obtain ⟨i', hi'⟩ : Q.Occurs (D'.piece b) := (hocc _).2 (hP.occurs_piece b)
    obtain ⟨k', hk'⟩ := List.getElem?_of_mem hi'
    obtain ⟨i₂, k₂, hk₂, c₂⟩ := hE₂ i' k' _ hk'
    have hnd₁ : ∀ i, (P₁.word i).Nodup := fun i => (hrot i).perm.nodup_iff.1 (hP.nodup i)
    obtain rfl : i₂ = i₁ := hP.eq_of_mem _ _ (D.piece b)
      ((hrot _).perm.mem_iff.2 (List.mem_of_getElem? hk₂))
      ((hrot _).perm.mem_iff.2 (List.mem_of_getElem? hk₁))
    obtain rfl : k₂ = k₁ := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk₂).1 (hnd₁ _)).1
      (hk₂.trans hk₁.symm)
    refine ⟨i', k', hk', fun s hs => ?_⟩
    change E₂.toHomeomorph.symm (E₁.toHomeomorph _) = _
    rw [c₁ s hs]
    exact E₂.toHomeomorph.symm_apply_eq.2 (c₂ s hs).symm

/-- A sheeted scheme without closed walks through gates is isomorphic to one without gates in the
first sheet. -/
theorem exists_iso_noGate {B G K : Type*} [Group G] {C : KeySpace G K} {L : Set G}
    (N : G → ℕ) (hN : ∀ g, ∀ c ∈ L, ∀ c' ∈ L, N (g * c) ≤ N g → N (g * c') ≤ N g → c = c')
    {ι α : Type u} [Finite ι] [Finite α] (P : PolygonScheme ι α G) (D : Sheeting α B G K)
    (hP : P.IsSheeted C L D) (hloop : P.IsLoopFree D) :
    ∃ (ι' α' : Type u) (_ : Finite ι') (_ : Finite α') (Q : PolygonScheme ι' α' G)
      (D' : Sheeting α' B G K),
      Q.IsSheeted C L D' ∧ (∀ a, D'.sheet a = 1) ∧ (∀ a, ¬ Q.IsGate D' a) ∧
      (∀ b, D'.start (D'.piece b) = D.start (D.piece b) ∧
        D'.fin (D'.piece b) = D.fin (D.piece b)) ∧
      ∃ E : Iso P Q, CarriesPieces E D.piece D'.piece fun b => D.sheet (D.piece b) := by
  classical
  obtain ⟨ι₁, α₁, _, _, P₁, D₁, h₁, hl₁, hmono, hmk, E₁, hE₁⟩ :=
    exists_iso_monochrome N hN P D hP hloop
  have hne : ∀ i, P₁.word i ≠ [] := fun i =>
    List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le two_pos (h₁.two_le i))
  let h : ι₁ → G := fun i => D₁.sheet ((P₁.word i).head (hne i))
  have hh : ∀ i, ∀ a ∈ P₁.word i, D₁.sheet a = h i := fun i a ha => by
    by_contra hne'
    obtain ⟨p, q, hr, hp, hq, hσ, -, hlast⟩ :=
      exists_isRotated_run D₁.sheet ha (List.head_mem (hne i)) (Ne.symm hne')
    exact hlast ((hmono i _ _ ((perm_zip_rotate_one hr).mem_iff.2
      ((mem_zip_rotate_one_append hp hq).2 (Or.inr (Or.inr (Or.inr rfl)))))).trans
        (hσ _ (List.head_mem hp)))
  let P₂ : PolygonScheme ι₁ α₁ G := ⟨P₁.word, fun y => P₁.relWeight D₁ (y, true)⟩
  let D₂ : Sheeting α₁ B G K := ⟨D₁.piece, fun _ => 1, D₁.start, D₁.fin⟩
  have hw₂ : ∀ a, P₂.weight a = P₁.relWeight D₁ a := by
    rintro ⟨y, _ | _⟩
    · simp only [weight, P₂, Bool.false_eq_true, ↓reduceIte]
      rw [← relWeight_flipSide]
      rfl
    · rfl
  have hrel : ∀ a, P₂.relWeight D₂ a = P₁.relWeight D₁ a := fun a => by
    rw [← hw₂]; simp [relWeight, D₂]
  have hgate : ∀ a, P₂.IsGate D₂ a ↔ P₁.IsGate D₁ a := fun a => by
    simp [IsGate, hrel, Occurs, P₂]
  have hchord : ∀ a, P₂.IsChord D₂ a ↔ P₁.IsChord D₁ a := fun a => by
    simp [IsChord, hrel, Occurs, P₂]
  have hnojump : ∀ a, ¬ P₂.IsJump D₂ a := fun a ⟨_, _, _, h⟩ => h rfl
  have h₂ : P₂.IsSheeted C L D₂ :=
    { one_notMem := h₁.one_notMem
      inv_mem := h₁.inv_mem
      two_le := h₁.two_le
      nodup := h₁.nodup
      eq_of_mem := h₁.eq_of_mem
      piece_injective := h₁.piece_injective
      occurs_piece := h₁.occurs_piece
      not_occurs_flip_piece := h₁.not_occurs_flip_piece
      occurs_flip := h₁.occurs_flip
      step := fun i a b hab => Or.inl ⟨rfl, ((h₁.step i a b hab).resolve_right fun e =>
        h₁.one_notMem (by simpa [hmono i a b hab] using e.1)).2⟩
      gate := fun a ha => h₁.gate a ((hgate a).1 ha)
      chord := fun a ha => by rw [hrel]; exact h₁.chord a ((hchord a).1 ha)
      start_injOn := fun a ha b hb => h₁.start_injOn ((hchord a).1 ha) ((hchord b).1 hb)
      fin_injOn := fun a ha => absurd ha (hnojump a)
      start_ne_fin := fun a a' _ ha' => absurd ha' (hnojump a')
      start_ne_piece := fun b a hb ha => h₁.start_ne_piece b a hb ((hchord a).1 ha)
      fin_ne_piece := fun b a _ ha => absurd ha (hnojump a)
      connected := h₁.connected }
  obtain ⟨E₂, hE₂⟩ := exists_iso_of_sides (P := P₁) (Q := P₂) (Equiv.refl ι₁) id (fun _ => rfl)
    injective_id h (fun _ => 0) (fun _ => id) hne (fun i => by simp [P₂])
    (fun _ => ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun i j k l a hk hl => by
      rw [id_eq, hw₂, ← hh i a (List.mem_of_getElem? hk), ← hh j _ (List.mem_of_getElem? hl),
        relWeight]
      group)
  have hE₂' : CarriesPieces E₂ D₁.piece D₂.piece fun b => D₁.sheet (D₁.piece b) :=
    fun b i k hk => by
      obtain ⟨k', hk', c⟩ := hE₂ i k _ hk
      exact ⟨i, k', hk', by simpa [hh i _ (List.mem_of_getElem? hk)] using c⟩
  have hF : P₂.IsForest D₂ := fun S hS hgS =>
    hl₁.isForest h hh S hS fun y hy => (hgate _).1 (hgS y hy)
  -- merging
  suffices H : ∀ n, ∀ (ι' α' : Type u) [Finite ι'] [Finite α'] (Q : PolygonScheme ι' α' G)
      (D' : Sheeting α' B G K), Nat.card α' ≤ n → Q.IsSheeted C L D' → Q.IsForest D' →
      (∀ a, D'.sheet a = 1) →
      ∃ (ι'' α'' : Type u) (_ : Finite ι'') (_ : Finite α'') (R : PolygonScheme ι'' α'' G)
        (D'' : Sheeting α'' B G K),
        R.IsSheeted C L D'' ∧ (∀ a, D''.sheet a = 1) ∧ (∀ a, ¬ R.IsGate D'' a) ∧
        (∀ b, D''.start (D''.piece b) = D'.start (D'.piece b) ∧
          D''.fin (D''.piece b) = D'.fin (D'.piece b)) ∧
        ∃ E : Iso Q R, CarriesPieces E D'.piece D''.piece 1 by
    obtain ⟨ι', α', _, _, R, D', hR, hR1, hRg, hRk, E₃, hE₃⟩ :=
      H _ ι₁ α₁ P₂ D₂ le_rfl h₂ hF fun _ => rfl
    refine ⟨ι', α', inferInstance, inferInstance, R, D', hR, hR1, hRg,
      fun b => ⟨(hRk b).1.trans (hmk.start b), (hRk b).2.trans (hmk.fin b)⟩,
      (E₁.trans E₂).trans E₃, fun b i k hk => ?_⟩
    obtain ⟨i', k', hk', c⟩ := (hE₁.trans hE₂').trans hE₃ b i k hk
    exact ⟨i', k', hk', by simpa [hmk.sheet b] using c⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι' α' _ _ Q D' hn hQ hQF hQ1
    by_cases hno : ∀ a, ¬ Q.IsGate D' a
    · exact ⟨ι', α', inferInstance, inferInstance, Q, D', hQ, hQ1, hno, fun _ => ⟨rfl, rfl⟩,
        Iso.refl Q, fun b i k hk => ⟨i, k, hk, fun s _ => rfl⟩⟩
    obtain ⟨a₀, ha₀⟩ := not_forall_not.1 hno
    obtain ⟨iL, e, he, heS, huniq⟩ := hQF {y | Q.IsGate D' (y, true)}
      ⟨a₀.1, ha₀.of_fst_eq rfl⟩ fun y hy => hy
    have hge : Q.IsGate D' e := (heS : Q.IsGate D' (e.1, true)).of_fst_eq rfl
    obtain ⟨iM, he'⟩ := hge.2.1
    obtain ⟨R, D'', hR, hRF, hR1, hRk, E, hE⟩ := exists_merge hQ hQ1 hQF he he' hge
      fun a ha hga => huniq a ha (hga.of_fst_eq rfl)
    have hlt : Nat.card {y // y ≠ e.1} < Nat.card α' :=
      Finite.card_subtype_lt (p := fun y => y ≠ e.1) (x := e.1) (by simp)
    obtain ⟨ι'', α'', _, _, R', D₃, hR', hR'1, hR'g, hR'k, E', hE'⟩ :=
      ih _ (hlt.trans_le hn) _ _ R D'' le_rfl hR hRF hR1
    exact ⟨ι'', α'', inferInstance, inferInstance, R', D₃, hR', hR'1, hR'g,
      fun b => ⟨(hR'k b).1.trans (hRk b).1, (hR'k b).2.trans (hRk b).2⟩, E.trans E',
      by simpa using hE.trans hE'⟩

end PolygonScheme

end Canon
