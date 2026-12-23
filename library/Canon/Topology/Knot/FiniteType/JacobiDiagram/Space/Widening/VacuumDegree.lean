import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space


namespace JacobiDiagram.Sanity

open JacobiDiagram

theorem even_card_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    Even D.ends.card := by
  classical
  have hmem : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
    by_contra hn
    exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he
  suffices h : ∀ n, ∀ s : Finset (HalfEdge X Y), s.card = n → s ⊆ D.ends →
      (∀ e ∈ s, D.pair e ∈ s) → Even s.card from
    h _ _ rfl subset_rfl hmem
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hsub hcl
    rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨0, rfl⟩
    have hne : D.pair e ≠ e := fun h => (D.pair_eq_self e).1 h (hsub he)
    have hpe : D.pair e ∈ s.erase e := Finset.mem_erase.2 ⟨hne, hcl e he⟩
    have h1 := Finset.card_erase_add_one he
    have h2 := Finset.card_erase_add_one hpe
    have ht : Even ((s.erase e).erase (D.pair e)).card := by
      refine ih _ (by omega) _ rfl (fun f hf => hsub (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hf))) fun f hf => ?_
      obtain ⟨hf1, hf2⟩ := Finset.mem_erase.1 hf
      obtain ⟨hf3, hf4⟩ := Finset.mem_erase.1 hf2
      refine Finset.mem_erase.2 ⟨fun h => hf3 ?_, Finset.mem_erase.2 ⟨fun h => hf1 ?_, hcl f hf4⟩⟩
      · rw [← D.pair_pair f, h, D.pair_pair]
      · rw [← D.pair_pair f, h]
    obtain ⟨k, hk⟩ := ht
    exact ⟨k + 1, by omega⟩

theorem vacuum_isInner (e : HalfEdge (.twist 0) Empty) : e.isInner = true := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · rcases j with i | i
    · exact i.elim0
    · exact i.elim0

theorem vacuum_six_dvd_card_ends (V : JacobiDiagram (.twist 0) Empty) : 6 ∣ V.ends.card := by
  classical
  have hinj : Set.InjOn (fun v : ℕ => (HalfEdge.inner v 0 : HalfEdge (.twist 0) Empty))
      ((fun v : ℕ => (HalfEdge.inner v 0 : HalfEdge (.twist 0) Empty)) ⁻¹' V.ends) :=
    fun a _ b _ h => (HalfEdge.inner.inj h).1
  have hV : V.ends = ((V.ends.preimage _ hinj) ×ˢ (Finset.univ : Finset (Fin 3))).map
      ⟨fun p => HalfEdge.inner p.1 p.2, fun a b h => by
        obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h
        exact Prod.ext h1 h2⟩ := by
    ext e
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [Finset.mem_map]
      constructor
      · intro h
        exact ⟨(v, k), Finset.mem_product.2 ⟨Finset.mem_preimage.2 (V.inner_mem v k 0 h),
          Finset.mem_univ _⟩, rfl⟩
      · rintro ⟨⟨w, l⟩, hp, heq⟩
        obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj heq
        have hw : w ∈ V.ends.preimage _ hinj := (Finset.mem_product.1 hp).1
        rw [Finset.mem_preimage] at hw
        exact V.inner_mem w 0 l hw
    · exact y.elim
    · rcases j with i | i
      · exact i.elim0
      · exact i.elim0
  have h3 : 3 ∣ V.ends.card := by
    rw [hV, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Dvd.intro_left _ rfl
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (even_iff_two_dvd.1 (even_card_ends V))
    h3

theorem vacuumUnion_degree {X : TangleSkeleton} {Y : Type*}
    (V : JacobiDiagram (.twist 0) Empty) (D : JacobiDiagram X Y) :
    (vacuumUnion V D).degree = V.degree + D.degree := by
  classical
  obtain ⟨m, hm⟩ := vacuum_six_dvd_card_ends V
  have hVi : V.ends.filter (·.isInner) = V.ends :=
    Finset.filter_true_of_mem fun e _ => vacuum_isInner e
  have hVn : V.ends.filter (!·.isInner) = ∅ :=
    Finset.filter_false_of_mem fun e _ => by rw [vacuum_isInner e]; decide
  have hl : ∀ e : HalfEdge X Y, (vacuumSplit.symm (Sum.inl e)).isInner = e.isInner := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  have hr : ∀ e : HalfEdge (.twist 0) Empty,
      (vacuumSplit.symm (Sum.inr e) : HalfEdge X Y).isInner = true := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · rfl
    · exact y.elim
    · rcases j with i | i
      · exact i.elim0
      · exact i.elim0
  have hW : ∀ p : Bool → Bool, ((vacuumUnion V D).ends.filter fun e => p e.isInner).card =
      (D.ends.filter fun e => p e.isInner).card + (V.ends.filter fun _ => p true).card := by
    intro p
    change (((D.ends.disjSum V.ends).map vacuumSplit.symm.toEmbedding).filter _).card = _
    rw [Finset.filter_map, Finset.card_map, ← Finset.card_disjSum]
    congr 1
    ext (e | e)
    · simp only [Finset.mem_filter, Finset.inl_mem_disjSum, Function.comp_apply,
        Equiv.coe_toEmbedding, hl]
    · simp only [Finset.mem_filter, Finset.inr_mem_disjSum, Function.comp_apply,
        Equiv.coe_toEmbedding, hr]
  have hWi := hW id
  have hWn := hW not
  simp only [id, Bool.not_true, Bool.false_eq_true, Finset.filter_true, Finset.filter_false,
    Finset.card_empty, add_zero] at hWi hWn
  simp only [degree]
  rw [hWi, hWn, hVi, hVn, Finset.card_empty, hm]
  omega

end JacobiDiagram.Sanity
