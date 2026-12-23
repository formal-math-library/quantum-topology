import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separation

/-!
# Merging the polygons along a spanning tree

In a separated scheme two polygons with a side between them merge into one, and it stays
separated. When the space is connected this ends with one polygon, the glued sides of which are
disjoint arcs and whose other sides make up the boundary.

## Main results

* `Canon.PolygonScheme.IsPresentation.exists_polygon`: one separated polygon;
* `Canon.PolygonScheme.IsPresentation.mem_boundary_iff`: its rim in the boundary.
-/

noncomputable section

open Set Metric

namespace Canon.PolygonScheme

variable {ι ι' α α' X : Type*} [TopologicalSpace X] {P : PolygonScheme ι α PUnit.{1}}
  {Q : PolygonScheme ι' α' PUnit.{1}} {Φ : P.Realisation ≃ₜ X} {B Y : Set X}

omit [TopologicalSpace X] in
/-- A scheme with the polygons of a simple one turned and renamed is simple. -/
theorem IsSimple.of_isRotated (hP : P.IsSimple) (e : ι ≃ ι') {τ : α × Bool → α' × Bool}
    (hτ : Function.Injective τ) (hword : ∀ i, (P.word i).map τ ~r Q.word (e i)) : Q.IsSimple where
  nodup x := by
    obtain ⟨i, rfl⟩ := e.surjective x
    exact (hword i).perm.nodup_iff.1 ((hP.nodup i).map hτ)
  eq_of_mem x x' y hx hx' := by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective x'
    rw [← (hword i).mem_iff, List.mem_map] at hx
    rw [← (hword j).mem_iff, List.mem_map] at hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, he⟩ := hx'
    rw [hP.eq_of_mem ha (hτ he ▸ hb)]
  two_le x := by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [← (hword i).perm.length_eq, List.length_map]
    exact hP.two_le i

omit [TopologicalSpace X] in
/-- If no side lies between different polygons and the space is connected, there is one polygon. -/
theorem subsingleton_of_connected [ConnectedSpace P.Realisation]
    (h : ∀ ⦃i j a⦄, a ∈ P.word i → flipSide a ∈ P.word j → i = j) : Subsingleton ι := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let f : P.Realisation → ι := Quot.lift (fun x => x.1.2) fun x y hxy => by
    obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := hxy
    exact h (List.mem_of_getElem? hk) (List.mem_of_getElem? hl)
  have hf : Continuous f := P.continuous_iff.2 fun g i => continuous_const
  refine ⟨fun i j => ?_⟩
  have := PreconnectedSpace.constant (α := P.Realisation) inferInstance hf
    (x := P.pt 1 i ⟨0, by simp⟩) (y := P.pt 1 j ⟨0, by simp⟩)
  exact this

/-- A scheme with the same sides has a presentation of the same space. -/
theorem IsPresentation.of_keeps (h : IsPresentation P Φ B Y) (hQ : Q.IsSimple) (E : Iso P Q)
    (τ : α × Bool → α' × Bool)
    (hk : ∀ x, P.IsGlued x ∧ Q.IsGlued (τ x) ∨ ¬P.IsGlued x → Keeps E x (τ x) id)
    (hfree : ∀ x, P.HasSide x → ¬P.IsGlued x → ¬Q.IsGlued (τ x))
    (hback : ∀ y, Q.HasSide y → ∃ x, P.HasSide x ∧ τ x = y ∧ (Q.IsGlued y ↔ P.IsGlued x)) :
    IsPresentation Q (E.toHomeomorph.symm.trans Φ) B Y where
  simple := hQ
  boundary q := by
    rw [Homeomorph.trans_apply, h.boundary]
    constructor
    · rintro ⟨x, s, hx, hs, hp⟩
      refine ⟨τ x, s, hfree x hp.hasSide hx, hs, ?_⟩
      have := hk x (.inr hx) s hs _ hp
      rwa [id, Homeomorph.apply_symm_apply] at this
    · rintro ⟨y, s, hy, hs, hq⟩
      obtain ⟨x, hx, rfl, hg⟩ := hback y hq.hasSide
      exact ⟨x, s, fun g => hy (hg.2 g), hs,
        (hk x (.inr fun g => hy (hg.2 g))).symm_apply hQ hx hs hq⟩
  avoid y s q hy hs hq := by
    obtain ⟨x, hx, rfl, hg⟩ := hback y hq.hasSide
    have hsI : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    exact h.avoid x s _ (hg.1 hy) hs ((hk x (.inl ⟨hg.1 hy, hy⟩)).symm_apply hQ hx hsI hq)

/-- One merge. -/
theorem IsPresentation.exists_merge [Finite ι] (h : IsPresentation P Φ B Y)
    (hsep : ∀ a b, P.Follows a b → P.IsGlued a → ¬P.IsGlued b) {i j : ι} (hij : i ≠ j)
    {a : α × Bool} (hai : a ∈ P.word i) (haj : flipSide a ∈ P.word j) :
    ∃ (Q : PolygonScheme {x // x ≠ j} α PUnit.{1}) (Ψ : Q.Realisation ≃ₜ X),
      IsPresentation Q Ψ B Y ∧ ∀ a b, Q.Follows a b → Q.IsGlued a → ¬Q.IsGlued b := by
  classical
  have hP := h.simple
  have hga : P.IsGlued a := ⟨⟨i, hai⟩, ⟨j, haj⟩⟩
  obtain ⟨A, hA⟩ : ∃ A, P.word i ~r A ++ [a] := by
    obtain ⟨C, hC⟩ := exists_isRotated_cons hai
    exact ⟨C, hC.trans (List.isRotated_append (l := [a]) (l' := C))⟩
  obtain ⟨C, hC⟩ := exists_isRotated_cons haj
  have hAne : A ≠ [] := fun e => by
    have := hA.perm.length_eq
    have := hP.two_le i
    simp_all
  have hCne : C ≠ [] := fun e => by
    have := hC.perm.length_eq
    have := hP.two_le j
    simp_all
  have hAa : ∀ y ∈ A, y ≠ a ∧ y ≠ flipSide a := fun y hy => by
    refine ⟨fun e => ?_, fun e => hij (hP.eq_of_mem (hA.mem_iff.2 (List.mem_append_left _ hy))
      (e ▸ haj))⟩
    have := hA.perm.nodup_iff.1 (hP.nodup i)
    exact (List.nodup_append.1 this).2.2 y hy a (by simp) e
  have hCa : ∀ y ∈ C, y ≠ a ∧ y ≠ flipSide a := fun y hy =>
    ⟨fun e => hij (hP.eq_of_mem (e ▸ hai) (hC.mem_iff.2 (List.mem_cons_of_mem _ hy))),
      fun e => (List.nodup_cons.1 (hC.perm.nodup_iff.1 (hP.nodup j))).1 (e ▸ hy)⟩
  have hoth : ∀ x, x ≠ i → x ≠ j → ∀ y ∈ P.word x, y ≠ a ∧ y ≠ flipSide a := fun x hi hj y hy =>
    ⟨fun e => hi (hP.eq_of_mem (e ▸ hy) hai), fun e => hj (hP.eq_of_mem (e ▸ hy) haj)⟩
  have hfa : flipSide a ≠ a := fun e => by simp [flipSide, Prod.ext_iff] at e
  -- the side between the polygons gets a name of its own
  let ρ : α × Bool → Option α × Bool := fun y =>
    if y = a then (none, true) else if y = flipSide a then (none, false) else liftSide y
  have hρ : ∀ y, y ≠ a → y ≠ flipSide a → ρ y = liftSide y := fun y h₁ h₂ => by simp [ρ, h₁, h₂]
  have hρa : ρ a = (none, true) := if_pos rfl
  have hρb : ρ (flipSide a) = (none, false) := by simp [ρ, hfa]
  have hρflip : ∀ y, ρ (flipSide y) = flipSide (ρ y) := fun y => by
    rcases eq_or_ne y a with rfl | h₁
    · rw [hρa, hρb]; rfl
    rcases eq_or_ne y (flipSide a) with rfl | h₂
    · rw [flipSide_flipSide, hρa, hρb]; rfl
    rw [hρ y h₁ h₂, hρ, liftSide_flipSide]
    · exact fun e => h₂ (by rw [← e, flipSide_flipSide])
    · exact fun e => h₁ (by rw [← flipSide_flipSide y, e, flipSide_flipSide])
  have hρi : Function.Injective ρ := fun y z e => by
    simp only [ρ] at e
    split_ifs at e <;>
      first
        | (subst_vars; rfl)
        | exact injective_liftSide e
        | simp [liftSide] at e
  let P₂ : PolygonScheme ι (Option α) PUnit.{1} :=
    ⟨fun x => if x = i then A.map liftSide ++ [(none, true)]
      else if x = j then (none, false) :: C.map liftSide else (P.word x).map liftSide, 1⟩
  have hword₂ : ∀ x, (P.word x).map ρ ~r P₂.word x := fun x => by
    rcases eq_or_ne x i with rfl | hxi
    · refine (hA.map ρ).trans ?_
      simp [P₂, hρa, List.map_congr_left fun y hy => hρ y (hAa y hy).1 (hAa y hy).2,
        List.IsRotated.refl]
    rcases eq_or_ne x j with rfl | hxj
    · refine (hC.map ρ).trans ?_
      simp [P₂, hxi, hρb, List.map_congr_left fun y hy => hρ y (hCa y hy).1 (hCa y hy).2,
        List.IsRotated.refl]
    · simp [P₂, hxi, hxj, List.IsRotated.refl,
        List.map_congr_left fun y hy => hρ y (hoth x hxi hxj y hy).1 (hoth x hxi hxj y hy).2]
  have hP₂ : P₂.IsSimple := hP.of_isRotated (Equiv.refl ι) hρi hword₂
  obtain ⟨E₁, hE₁⟩ := exists_iso_of_isRotated (P := P) (Q := P₂) (Equiv.refl ι) ρ hρflip hρi
    hP.word_ne_nil hword₂
  -- the merged scheme
  let i₀ : {x // x ≠ j} := ⟨i, hij⟩
  let Q : PolygonScheme {x // x ≠ j} α PUnit.{1} :=
    ⟨fun x => if x = i₀ then A ++ C else P.word x, 1⟩
  let ε : Option {x // x ≠ j} ≃ ι := (Equiv.optionSubtypeNe j).trans (Equiv.swap i j)
  have hε0 : ε none = i := by simp [ε]
  have hεi : ε (some i₀) = j := by simp [ε, i₀]
  have hεx : ∀ x : {x // x ≠ j}, x ≠ i₀ → ε (some x) = x.1 := fun x hx => by
    have hxi : x.1 ≠ i := fun e => hx (Subtype.ext e)
    simp [ε, Equiv.swap_apply_of_ne_of_ne hxi x.2]
  obtain ⟨E₂, hE₂⟩ := exists_iso_split (P := Q) (Q := P₂) ε liftSide liftSide_flipSide
    injective_liftSide (none, true) (fun y => ⟨liftSide_ne y _, liftSide_ne y _⟩) i₀ A C hAne hCne
    (by simp [Q]) (by simp [hε0, P₂]) (by simp [hεi, P₂, hij.symm, flipSide])
    (fun x hx => by
      have hxi : x.1 ≠ i := fun e => hx (Subtype.ext e)
      simp [hεx x hx, P₂, Q, hx, hxi, x.2])
    (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hmem : ∀ {y : α × Bool}, Q.HasSide y ↔ P.HasSide y ∧ y ≠ a ∧ y ≠ flipSide a := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      rcases eq_or_ne x i₀ with rfl | hxi
      · simp only [Q, if_true, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ⟨⟨i, hA.mem_iff.2 (List.mem_append_left _ hx)⟩, hAa y hx⟩
        · exact ⟨⟨j, hC.mem_iff.2 (List.mem_cons_of_mem _ hx)⟩, hCa y hx⟩
      · simp only [Q, hxi, if_false] at hx
        exact ⟨⟨x.1, hx⟩, hoth x.1 (fun e => hxi (Subtype.ext e)) x.2 y hx⟩
    · rintro ⟨⟨x, hx⟩, h₁, h₂⟩
      rcases eq_or_ne x i with rfl | hxi
      · refine ⟨i₀, ?_⟩
        rcases List.mem_append.1 (hA.mem_iff.1 hx) with h | h
        · simp [Q, h]
        · exact absurd (List.mem_singleton.1 h) h₁
      rcases eq_or_ne x j with rfl | hxj
      · refine ⟨i₀, ?_⟩
        rcases List.mem_cons.1 (hC.mem_iff.1 hx) with h | h
        · exact absurd h h₂
        · simp [Q, h]
      · exact ⟨⟨x, hxj⟩, by simpa [Q, i₀, hxi] using hx⟩
  have hflipne : ∀ {y : α × Bool}, y ≠ a → y ≠ flipSide a →
      flipSide y ≠ a ∧ flipSide y ≠ flipSide a := fun {y} h₁ h₂ =>
    ⟨fun e => h₂ (by rw [← e, flipSide_flipSide]),
      fun e => h₁ (by rw [← flipSide_flipSide y, e, flipSide_flipSide])⟩
  have hglue : ∀ {y : α × Bool}, Q.IsGlued y ↔ P.IsGlued y ∧ y ≠ a ∧ y ≠ flipSide a := by
    intro y
    simp only [IsGlued, hmem]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, hflipne h.2.1 h.2.2⟩⟩
  have hQs : Q.IsSimple := by
    refine ⟨fun x => ?_, fun x x' y hx hx' => ?_, fun x => ?_⟩
    · rcases eq_or_ne x i₀ with rfl | hxi
      · simp only [Q, if_true]
        refine List.nodup_append.2 ⟨(List.nodup_append.1 (hA.perm.nodup_iff.1 (hP.nodup i))).1,
          (List.nodup_cons.1 (hC.perm.nodup_iff.1 (hP.nodup j))).2, fun y hy z hz e => ?_⟩
        exact hij (hP.eq_of_mem (hA.mem_iff.2 (List.mem_append_left _ hy))
          (e ▸ hC.mem_iff.2 (List.mem_cons_of_mem _ hz)))
      · simpa [Q, hxi] using hP.nodup x.1
    · have key : ∀ {x : {x // x ≠ j}}, y ∈ Q.word x → ∃ z, y ∈ P.word z ∧
          (if z = j then i else z) = x.1 := fun {x} hx => by
        rcases eq_or_ne x i₀ with rfl | hxi
        · simp only [Q, if_true, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ⟨i, hA.mem_iff.2 (List.mem_append_left _ hx), by simp [hij, i₀]⟩
          · exact ⟨j, hC.mem_iff.2 (List.mem_cons_of_mem _ hx), by simp [i₀]⟩
        · exact ⟨x.1, by simpa [Q, hxi] using hx, by simp [x.2]⟩
      obtain ⟨z, hz, ez⟩ := key hx
      obtain ⟨z', hz', ez'⟩ := key hx'
      exact Subtype.ext (by rw [← ez, ← ez', hP.eq_of_mem hz hz'])
    · rcases eq_or_ne x i₀ with rfl | hxi
      · have := List.length_pos_iff.2 hAne
        have := List.length_pos_iff.2 hCne
        simp [Q]
        omega
      · simpa [Q, hxi] using hP.two_le x.1
  have hk : ∀ y, y ≠ a → y ≠ flipSide a → Keeps (E₁.trans E₂.symm) y y id := by
    intro y h₁ h₂ s hs p hp
    have k1 := hE₁ y s hs p hp
    rw [hρ y h₁ h₂] at k1
    have k2 : Keeps E₂ y (liftSide y) id := keeps_of_carries fun x k hk =>
      let ⟨x', k', e₁, e₂⟩ := hE₂ x k y hk
      ⟨x', k', _, e₁, e₂⟩
    exact k2.symm_apply hP₂ (hmem.2 ⟨hp.hasSide, h₁, h₂⟩) hs k1
  refine ⟨Q, _, h.of_keeps hQs (E₁.trans E₂.symm) id (fun y hy => ?_)
    (fun y _ hy g => hy (hglue.1 g).1)
    (fun y hy => ⟨y, (hmem.1 hy).1, rfl, hglue.trans (and_iff_left (hmem.1 hy).2)⟩),
    fun y z hyz hy hz => ?_⟩
  · rcases hy with ⟨-, g⟩ | hy
    · exact hk y (hglue.1 g).2.1 (hglue.1 g).2.2
    · exact hk y (fun e => hy (e ▸ hga)) (fun e => hy (e ▸ hga.flip))
  · obtain ⟨gy, -⟩ := hglue.1 hy
    obtain ⟨gz, -⟩ := hglue.1 hz
    obtain ⟨x, v, hv⟩ := hyz
    rcases eq_or_ne x i₀ with rfl | hxi
    swap
    · exact hsep y z ⟨x.1, v, by simpa [Q, hxi] using hv⟩ gy gz
    simp only [Q, if_true] at hv
    rcases infix_or_of_isRotated hv with ⟨s, t, hst⟩ | ⟨s, hs⟩
    · rcases List.append_eq_append_iff.1 hst with ⟨L, e₁, e₂⟩ | ⟨L, e₁, e₂⟩
      · -- within the second part
        exact hsep y z ⟨j, t ++ flipSide a :: L, hC.trans (by
          rw [e₂]
          simpa using List.isRotated_append (l := flipSide a :: L) (l' := y :: z :: t))⟩ gy gz
      · match L, e₂ with
        | [], e₂ =>
          exact hsep y z ⟨j, t ++ [flipSide a], hC.trans (by
            rw [show C = y :: z :: t from e₂.symm]
            simpa using List.isRotated_append (l := [flipSide a]) (l' := y :: z :: t))⟩ gy gz
        | [w], e₂ =>
          obtain ⟨rfl, -⟩ := List.cons.inj e₂.symm
          exact hsep w a ⟨i, s, hA.trans (by
            rw [e₁]
            simpa using List.isRotated_append (l := s) (l' := [w, a]))⟩ gy hga
        | w :: w' :: L, e₂ =>
          obtain ⟨rfl, e₃⟩ := List.cons.inj e₂.symm
          obtain ⟨rfl, -⟩ := List.cons.inj e₃
          exact hsep w w' ⟨i, L ++ [a] ++ s, hA.trans (by
            rw [e₁]
            simpa using List.isRotated_append (l := s) (l' := w :: w' :: (L ++ [a])))⟩ gy gz
    · -- the last side and the first
      obtain ⟨C', rfl⟩ : ∃ C', C = C' ++ [y] := by
        obtain rfl | ⟨C', c, rfl⟩ := C.eq_nil_or_concat'
        · exact absurd rfl hCne
        · have := congrArg List.getLast? hs
          rw [← List.append_assoc, List.getLast?_concat, ← List.cons_append,
            List.getLast?_concat] at this
          exact ⟨C', by rw [Option.some.inj this]⟩
      exact hsep y (flipSide a) ⟨j, C', hC.trans
        (by simpa using List.isRotated_append (l := flipSide a :: C') (l' := [y]))⟩ gy hga.flip

/-- **One polygon.** A connected space with a separated presentation has one with one polygon. -/
theorem IsPresentation.exists_polygon [ConnectedSpace X] :
    ∀ {ι : Type} [Finite ι] {α : Type} {P : PolygonScheme ι α PUnit.{1}}
      {Φ : P.Realisation ≃ₜ X}, IsPresentation P Φ B Y →
      (∀ a b, P.Follows a b → P.IsGlued a → ¬P.IsGlued b) →
      ∃ (Q : PolygonScheme Unit α PUnit.{1}) (Ψ : Q.Realisation ≃ₜ X),
        IsPresentation Q Ψ B Y ∧ Q.IsSeparated := by
  intro ι _ α P Φ h hsep
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    by_cases hex : ∃ i j a, i ≠ j ∧ a ∈ P.word i ∧ flipSide a ∈ P.word j
    · obtain ⟨i, j, a, hij, hai, haj⟩ := hex
      obtain ⟨Q, Ψ, hQ, hQs⟩ := h.exists_merge hsep hij hai haj
      refine ih _ ?_ hQ hQs rfl
      rw [← hn]
      exact Finite.card_subtype_lt (x := j) (by simp)
    have : ConnectedSpace P.Realisation :=
      Φ.symm.surjective.connectedSpace Φ.symm.continuous
    have hsub : Subsingleton ι := subsingleton_of_connected fun i j a ha hb =>
      by_contra fun hne => hex ⟨i, j, a, hne, ha, hb⟩
    obtain ⟨i⟩ : Nonempty ι := by
      obtain ⟨q⟩ := (inferInstance : Nonempty P.Realisation)
      obtain ⟨-, i, -, -⟩ := P.exists_pt_eq q
      exact ⟨i⟩
    let e : ι ≃ Unit := { toFun := fun _ => (), invFun := fun _ => i,
                          left_inv := fun x => Subsingleton.elim _ _, right_inv := fun _ => rfl }
    let Q : PolygonScheme Unit α PUnit.{1} := ⟨fun _ => P.word i, 1⟩
    have hword : ∀ x, (P.word x).map id ~r Q.word (e x) := fun x => by
      rw [List.map_id, Subsingleton.elim x i]
    have hQ : Q.IsSimple := h.simple.of_isRotated e Function.injective_id hword
    obtain ⟨E, hE⟩ := exists_iso_of_isRotated (P := P) (Q := Q) e id (fun _ => rfl)
      Function.injective_id h.simple.word_ne_nil hword
    have hside : ∀ y, Q.HasSide y ↔ P.HasSide y := fun y =>
      ⟨fun ⟨_, hy⟩ => ⟨i, hy⟩, fun ⟨x, hy⟩ =>
        ⟨(), show y ∈ P.word i by rwa [Subsingleton.elim x i] at hy⟩⟩
    have hg : ∀ y, Q.IsGlued y ↔ P.IsGlued y := fun y => and_congr (hside y) (hside _)
    refine ⟨Q, _, h.of_keeps hQ E id (fun x _ => hE x) (fun x _ hx g => hx ((hg x).1 g))
      fun y hy => ⟨y, (hside y).1 hy, rfl, hg y⟩,
      hQ.nodup (), hQ.two_le (), fun k a b hk hb ha hb' => ?_⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.1 hb
    set w := Q.word () with hw
    obtain ⟨c, d, v, hcd⟩ : ∃ c d v, w.rotate k = c :: d :: v := by
      match he : w.rotate k with
      | [] => simp [List.rotate_eq_nil_iff] at he; simp [he] at hlt
      | [c] =>
        have h1 := congrArg List.length he
        rw [List.length_rotate] at h1
        have := hQ.two_le ()
        rw [← hw, h1] at this
        simp at this
      | c :: d :: v => exact ⟨c, d, v, rfl⟩
    have h0 := List.getElem_of_eq hcd (i := 0) (by simpa using (by omega : 0 < w.length))
    have h1 := List.getElem_of_eq hcd (i := 1) (by
      have := hQ.two_le (); rw [List.length_rotate]; rw [← hw] at this; omega)
    simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hlt] at h0
    simp only [List.getElem_rotate, Nat.add_comm 1 k] at h1
    simp only [List.getElem_cons_zero] at h0
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    subst h0 h1
    exact hsep _ _ ⟨i, v, ⟨k, hcd⟩⟩ ((hg _).1 ⟨⟨(), List.getElem_mem _⟩, (), ha⟩)
      ((hg _).1 ⟨⟨(), List.getElem_mem _⟩, (), hb'⟩)

/-- The rim of a separated polygon meets the boundary in its corners and its free sides. -/
theorem IsPresentation.mem_boundary_iff {α : Type*} {P : PolygonScheme Unit α PUnit.{1}}
    {Φ : P.Realisation ≃ₜ X} (h : IsPresentation P Φ B Y) (hs : P.IsSeparated) {k : ℕ}
    {a : α × Bool} (hk : P.IsSide () k a) {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) :
    Φ (P.pt 1 () (polygonPoint (P.word ()).length (k + s))) ∈ B ↔
      flipSide a ∉ P.word () ∨ s = 0 ∨ s = 1 := by
  have hP := h.simple
  have hp : P.IsSidePoint a s (P.pt 1 () (polygonPoint (P.word ()).length (k + s))) :=
    ⟨(), k, hk, rfl⟩
  have hg : ∀ {b}, P.IsGlued b → flipSide b ∈ P.word () := fun ⟨_, _, hb⟩ => hb
  have hfree : ∀ {b}, b ∈ P.word () → flipSide b ∉ P.word () → ¬P.IsGlued b :=
    fun _ hb g => hb (hg g)
  rw [h.boundary]
  constructor
  · rintro ⟨b, t, hb, ht, j, l, hl, he⟩
    obtain rfl : j = () := rfl
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hs0, hs1⟩ := hcon
    have hn : (P.word ()).length ≠ 0 := by have := hP.two_le (); omega
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨hsI.1.lt_of_ne (Ne.symm hs0), hsI.2.lt_of_ne hs1⟩
    -- an inner point of a side is on no other side
    have key : ∀ {l' : ℕ} {b' : α × Bool} {k' : ℕ} {a' : α × Bool} {u v : ℝ}, P.IsSide () k' a' →
        P.IsSide () l' b' → u ∈ Ioo (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
        polygonPoint (P.word ()).length (k' + u) = polygonPoint (P.word ()).length (l' + v) →
          a' = b' := by
      intro l' b' k' a' u v hk' hl' hu hv he
      have hk'' := (List.getElem?_eq_some_iff.1 hk').1
      have hl'' := (List.getElem?_eq_some_iff.1 hl').1
      obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff hn).1 he
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (l' : ℤ) - k' + m * (P.word ()).length := ⟨_, rfl⟩
      have hcu : (c : ℝ) = u - v := by rw [hc]; push_cast; linarith
      have h1 : (c : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu.2, hv.1]
      have h2 : ((-1 : ℤ) : ℝ) < (c : ℝ) := by push_cast; linarith [hu.1, hv.2]
      have h1' := Int.cast_lt.1 h1
      have h2' := Int.cast_lt.1 h2
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hm' | hm' | hm'
        · nlinarith
        · exact hm'
        · nlinarith
      subst hm0
      obtain rfl : k' = l' := by omega
      exact Option.some.inj (hk'.symm.trans hl')
    rcases hs.pt_eq_pt_iff.1 he with ⟨-, e⟩ | hgl
    · obtain rfl := key hk hl hsIoo ht e.symm
      exact hb ⟨⟨(), List.mem_of_getElem? hk⟩, (), ha⟩
    · obtain ⟨g, ⟨⟩, ⟨⟩, k₁, l₁, c, u, hk₁, hl₁, hu, hx, hy⟩ := hgl
      obtain rfl := key hk hl₁ hsIoo ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (congrArg (fun p => p.2) hy)
      have hu' : u ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨-, -, e⟩ := hs.side_eq hk hl₁ ha
          (by rw [flipSide_flipSide]; exact List.mem_of_getElem? hk₁)
          hsI ⟨by linarith [hu.2], by linarith [hu.1]⟩ (congrArg (fun p => p.2) hy)
        exact ⟨by linarith [hsIoo.2], by linarith [hsIoo.1]⟩
      obtain rfl := key hk₁ hl hu' ht (congrArg (fun p => p.2) hx).symm
      exact hb ⟨⟨(), List.mem_of_getElem? hk₁⟩, (), List.mem_of_getElem? hl₁⟩
  · rintro (ha | hs01)
    · exact ⟨a, s, hfree (List.mem_of_getElem? hk) ha, hsI, hp⟩
    by_cases ha : flipSide a ∈ P.word ()
    swap
    · exact ⟨a, s, hfree (List.mem_of_getElem? hk) ha, hsI, hp⟩
    have hsep : ∀ {b c}, P.Follows b c → b ∈ P.word () → flipSide b ∈ P.word () →
        flipSide c ∉ P.word () := by
      rintro b c ⟨x, v, n, hn⟩ - hb hc
      obtain rfl : x = () := rfl
      have hlen : 0 < (P.word ()).length := by have := hP.two_le (); omega
      have h0 := List.getElem_of_eq hn (i := 0) (by rw [List.length_rotate]; omega)
      have h1 := List.getElem_of_eq hn (i := 1) (by
        have := hP.two_le (); rw [List.length_rotate]; omega)
      simp only [List.getElem_rotate, zero_add, List.getElem_cons_zero] at h0
      simp only [List.getElem_rotate, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      refine hs.separated (k := n % (P.word ()).length) (a := b) (b := c) ?_ ?_ hb hc
      · rw [IsSide, List.getElem?_eq_getElem (Nat.mod_lt _ hlen), h0]
      · rw [IsSide, List.getElem?_eq_getElem (Nat.mod_lt _ hlen)]
        simp only [Nat.mod_add_mod, Nat.add_comm n 1, h1]
    have haw : P.HasSide a := hp.hasSide
    rcases hs01 with rfl | rfl
    · obtain ⟨r, hr⟩ := hP.exists_follows haw
      obtain ⟨q, hq⟩ := hr.hasSide.1.exists_isSidePoint 1
      obtain ⟨⟨⟩, hrm⟩ := hr.hasSide.1
      refine ⟨r, 1, hfree hrm fun hr' => hsep hr hrm hr' ha, right_mem_Icc.2 zero_le_one, ?_⟩
      rwa [← hP.sidePoint_follows hr hq hp]
    · obtain ⟨r, hr⟩ := hP.exists_follows_right haw
      obtain ⟨q, hq⟩ := hr.hasSide.2.exists_isSidePoint 0
      obtain ⟨⟨⟩, hrm⟩ := hr.hasSide.2
      exact ⟨r, 0, hfree hrm (hsep hr (List.mem_of_getElem? hk) ha),
        left_mem_Icc.2 zero_le_one, hP.sidePoint_follows hr hp hq ▸ hq⟩

end Canon.PolygonScheme
