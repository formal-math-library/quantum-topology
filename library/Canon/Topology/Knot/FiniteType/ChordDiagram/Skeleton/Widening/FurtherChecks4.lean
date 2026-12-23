import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton


noncomputable section

namespace UniTrivalentGraph

variable {R : Type*} [CommRing R] {Y : Type*}

open Classical in
theorem boundaryConnected_relations (x : JacobiDiagram (.twist 0) Y →₀ R)
    (hx : x ∈ Finsupp.supported R R {D | D.IsBoundaryConnected})
    (h : x ∈ Submodule.span R {r | JacobiDiagram.Relator R true r}) :
    x ∈ Submodule.span R {r | JacobiDiagram.Relator R true r ∧
      r ∈ Finsupp.supported R R {D | D.IsBoundaryConnected}} := by
  let keep : ∀ X : TangleSkeleton,
      (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R) := fun X =>
    Finsupp.linearCombination R fun D => if D.IsBoundaryConnected then Finsupp.single D 1 else 0
  have kept : ∀ (X : TangleSkeleton) (r : JacobiDiagram X Y →₀ R),
      JacobiDiagram.Relator R true r → keep X r = r ∨ keep X r = 0 := by
    intro X
    have hrel : ∀ {σ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)} {D D' : JacobiDiagram X Y},
        JacobiDiagram.IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) →
        (∀ v k k', Relation.ReflTransGen (fun a b => b = D'.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (σ (.inner v k)) (σ (.inner v k'))) →
        D.IsBoundaryConnected → D'.IsBoundaryConnected := by
      intro σ D D' h hin hv hD e he
      have hm : σ.symm e ∈ D.ends := by
        by_contra hn
        refine (D'.pair_eq_self e).1 ?_ he
        have := h (σ.symm e)
        rwa [(D.pair_eq_self _).2 hn, Equiv.apply_symm_apply] at this
      obtain ⟨u, hu, hp⟩ := hD _ hm
      refine ⟨σ u, by rw [hin]; exact hu, ?_⟩
      rw [← Equiv.apply_symm_apply σ e]
      clear hu
      induction hp with
      | refl => exact .refl
      | tail _ hbc ih =>
        rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
        · exact ih.tail (Or.inl (h _).symm)
        · exact ih.trans (hv v k k')
    have hiso : ∀ {D D' : JacobiDiagram X Y}, JacobiDiagram.IsIso D D' →
        D.IsBoundaryConnected → D'.IsBoundaryConnected := by
      intro D D' h hD
      obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
      refine hrel hσ ?_ (fun v k k' => ?_) hD
      · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
        · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
        · obtain ⟨m, hm⟩ := hl y n; rw [hm]; rfl
        · rw [hf]; rfl
      · obtain ⟨w, r, hw⟩ := hv v
        rw [hw, hw]
        exact .single (Or.inr ⟨w, _, _, rfl, rfl⟩)
    have mv_swap : ∀ {u w x x' : ℕ} (k k' : Fin 3), (x = u ∨ x = w) → (x' = u ∨ x' = w) →
        ∀ e, Equiv.swap (JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e =
            e ∨
          ∃ y l y' l', e = .inner y l ∧
            Equiv.swap (JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e =
              .inner y' l' ∧ (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
      intro u w x x' k k' hx hx' e
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact Or.inr ⟨x, k, x', k', h1, rfl, hx, hx'⟩
      · exact Or.inr ⟨x', k', x, k, h2, rfl, hx', hx⟩
      · exact Or.inl rfl
    have mv_mul : ∀ {u w : ℕ} {σ τ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)},
        (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
          (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
        (∀ e, τ e = e ∨ ∃ y l y' l', e = .inner y l ∧ τ e = .inner y' l' ∧
          (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
        ∀ e, (σ * τ) e = e ∨ ∃ y l y' l', e = .inner y l ∧ (σ * τ) e = .inner y' l' ∧
          (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
      intro u w σ τ hσ hτ e
      rw [Equiv.Perm.mul_apply]
      rcases hτ e with h | ⟨x, k, x', k', rfl, h, hx, hx'⟩
      · rw [h]; exact hσ e
      · rw [h]
        rcases hσ (.inner x' k') with h' | ⟨y, l, y', l', he, h', -, hy'⟩
        · exact Or.inr ⟨x, k, x', k', rfl, h', hx, hx'⟩
        · exact Or.inr ⟨x, k, y', l', rfl, h', hx, hy'⟩
    have hmv : ∀ {σ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)} {D D' : JacobiDiagram X Y}
        {u w : ℕ}, JacobiDiagram.IsRelabel σ D D' → (∀ e, σ e = e ∨ ∃ y l y' l',
          e = .inner y l ∧ σ e = .inner y' l' ∧ (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
        (u ≠ w → D'.pair (.inner u 0) = .inner w 0) → D.IsBoundaryConnected →
        D'.IsBoundaryConnected := by
      intro σ D D' u w h hσ huw hD
      have s1 : ∀ x k k', Relation.ReflTransGen (fun a b => b = D'.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) (.inner x k') :=
        fun x k k' => .single (Or.inr ⟨x, k, k', rfl, rfl⟩)
      have hc : ∀ x x' k k', (x = u ∨ x = w) → (x' = u ∨ x' = w) →
          Relation.ReflTransGen (fun a b => b = D'.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) (.inner x' k') := by
        intro x x' k k' hx hx'
        by_cases hxx : x = x'
        · subst hxx; exact s1 _ _ _
        have hne : u ≠ w := by rintro rfl; omega
        have e1 := huw hne
        have e2 : D'.pair (.inner w 0) = .inner u 0 := by rw [← e1, D'.pair_pair]
        rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
        · exact absurd rfl hxx
        · exact ((s1 _ k 0).tail (Or.inl e1.symm)).trans (s1 _ _ _)
        · exact ((s1 _ k 0).tail (Or.inl e2.symm)).trans (s1 _ _ _)
        · exact absurd rfl hxx
      refine hrel h (fun e => ?_) (fun v k k' => ?_) hD
      · rcases hσ e with he | ⟨x, k, x', k', rfl, he, -⟩
        · rw [he]
        · rw [he]; rfl
      · rcases hσ (.inner v k) with h1 | ⟨x, k1, x1, k1', he1, h1, hx, hx1⟩ <;>
          rcases hσ (.inner v k') with h2 | ⟨y, k2, x2, k2', he2, h2, hy, hx2⟩
        · rw [h1, h2]; exact s1 _ _ _
        · obtain ⟨rfl, -⟩ := JacobiDiagram.HalfEdge.inner.inj he2
          rw [h1, h2]; exact hc _ _ _ _ hy hx2
        · obtain ⟨rfl, -⟩ := JacobiDiagram.HalfEdge.inner.inj he1
          rw [h1, h2]; exact hc _ _ _ _ hx1 hx
        · rw [h1, h2]; exact hc _ _ _ _ hx1 hx2
    have hsymm : ∀ {σ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)} {D D' : JacobiDiagram X Y},
        JacobiDiagram.IsRelabel σ D D' → JacobiDiagram.IsRelabel σ⁻¹ D' D :=
      fun {σ D D'} h e => by
        have := h (σ⁻¹ e)
        rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
        rw [this]; exact (σ.symm_apply_apply _).symm
    have has : ∀ {D D' : JacobiDiagram X Y}, JacobiDiagram.IsAS D D' →
        (D.IsBoundaryConnected ↔ D'.IsBoundaryConnected) := by
      intro D D' h
      obtain ⟨v, -, hσ⟩ := h
      have hm := mv_swap (u := v) (w := v) 1 2 (Or.inl rfl) (Or.inl rfl)
      have hσ' := hsymm hσ
      rw [Equiv.swap_inv] at hσ'
      exact ⟨hmv hσ hm (fun h => absurd rfl h), hmv hσ' hm (fun h => absurd rfl h)⟩
    have hihx : ∀ {D₁ D₂ D₃ : JacobiDiagram X Y}, JacobiDiagram.IsIHX D₁ D₂ D₃ →
        (D₁.IsBoundaryConnected ↔ D₂.IsBoundaryConnected) ∧
          (D₂.IsBoundaryConnected ↔ D₃.IsBoundaryConnected) := by
      intro D₁ D₂ D₃ h
      obtain ⟨u, w, huw, hp, h12, h23⟩ := h
      have hm := mv_mul (mv_swap (u := u) (w := w) 1 2 (Or.inl rfl) (Or.inl rfl))
        (mv_swap 2 1 (Or.inl rfl) (Or.inr rfl))
      have hm' := mv_mul (mv_swap (u := u) (w := w) 2 1 (Or.inl rfl) (Or.inr rfl))
        (mv_swap 1 2 (Or.inl rfl) (Or.inl rfl))
      have hinv : (Equiv.swap (JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) u 1)
          (JacobiDiagram.HalfEdge.inner u 2) *
          Equiv.swap (JacobiDiagram.HalfEdge.inner u 2) (JacobiDiagram.HalfEdge.inner w 1))⁻¹ =
          Equiv.swap (JacobiDiagram.HalfEdge.inner u 2) (JacobiDiagram.HalfEdge.inner w 1) *
            Equiv.swap (JacobiDiagram.HalfEdge.inner u 1) (JacobiDiagram.HalfEdge.inner u 2) := by
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      have h21 := hsymm h12
      have h32 := hsymm h23
      rw [hinv] at h21 h32
      have hfix : ∀ x, x = u ∨ x = w →
          (Equiv.swap (JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) u 1)
            (JacobiDiagram.HalfEdge.inner u 2) *
            Equiv.swap (JacobiDiagram.HalfEdge.inner u 2) (JacobiDiagram.HalfEdge.inner w 1) :
              Equiv.Perm (JacobiDiagram.HalfEdge X Y))
              (JacobiDiagram.HalfEdge.inner x 0) = JacobiDiagram.HalfEdge.inner x 0 := by
        intro x _
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def,
          JacobiDiagram.HalfEdge.inner.injEq, Fin.reduceEq, and_false, if_false]
      have hp2 : D₂.pair (.inner u 0) = .inner w 0 := by
        rw [← hfix u (Or.inl rfl), h12, hp, hfix w (Or.inr rfl)]
      have hp3 : D₃.pair (.inner u 0) = .inner w 0 := by
        rw [← hfix u (Or.inl rfl), h23, hp2, hfix w (Or.inr rfl)]
      exact ⟨⟨hmv h12 hm (fun _ => hp2), hmv h21 hm' (fun _ => hp)⟩,
        ⟨hmv h23 hm (fun _ => hp3), hmv h32 hm' (fun _ => hp2)⟩⟩
    have hstu : ∀ {S T U : JacobiDiagram X Y}, JacobiDiagram.IsSTU S T U →
        (S.IsBoundaryConnected ↔ T.IsBoundaryConnected) ∧
          (T.IsBoundaryConnected ↔ U.IsBoundaryConnected) := by
      intro S T U h
      obtain ⟨v, j, t, t', htt, hS0, hgap, hTU, hT⟩ := h
      have hif : ∀ x k, JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t ∧
          JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t' :=
        fun _ _ => ⟨nofun, nofun⟩
      have hin : ∀ e, (Equiv.swap (JacobiDiagram.HalfEdge.foot (Y := Y) j t) (.foot j t')
          e).isInner = e.isInner := fun e => by
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rfl
      have hv : ∀ (E : JacobiDiagram X Y) x k k', Relation.ReflTransGen (fun a b =>
          b = E.pair a ∨ ∃ x l l', a = .inner x l ∧ b = .inner x l')
          (Equiv.swap (JacobiDiagram.HalfEdge.foot (Y := Y) j t) (.foot j t') (.inner x k))
          (Equiv.swap (JacobiDiagram.HalfEdge.foot (Y := Y) j t) (.foot j t') (.inner x k')) :=
        fun E x k k' => by
          rw [Equiv.swap_apply_of_ne_of_ne (hif x k).1 (hif x k).2,
            Equiv.swap_apply_of_ne_of_ne (hif x k').1 (hif x k').2]
          exact .single (Or.inr ⟨x, k, k', rfl, rfl⟩)
      have hUT := hsymm hTU
      rw [Equiv.swap_inv] at hUT
      refine ⟨?_, hrel hTU hin (hv U), hrel hUT hin (hv T)⟩
      have hSf : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
      have hpne : ∀ e ∈ S.ends, S.pair e ≠ e := fun e he h => (S.pair_eq_self e).1 h he
      have hpm : ∀ e ∈ S.ends, S.pair e ∈ S.ends := fun e he => by
        by_contra hn
        exact (S.pair_eq_self e).1 (by rw [← (S.pair_eq_self _).2 hn, S.pair_pair]) he
      have hmemk : ∀ k, JacobiDiagram.HalfEdge.inner v k ∈ S.ends := fun k =>
        S.inner_mem v 0 k (by
          by_contra hn
          have := (S.pair_eq_self _).2 hn
          rw [hS0] at this
          cases this)
      have hf'S : JacobiDiagram.HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
      have hvf : ∀ k, S.pair (.inner v k) = .foot j t → k = 0 := fun k hk => by
        have := congrArg S.pair hk
        rw [S.pair_pair, hSf] at this
        exact (JacobiDiagram.HalfEdge.inner.inj this).2
      have hp1v : S.pair (.inner v 1) ≠ .inner v 2 →
          ∀ k, S.pair (.inner v 1) ≠ .inner v k := by
        intro h12 k hk
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
        · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
        · exact hpne _ (hmemk 1) hk
        · exact h12 hk
      have hp2v : S.pair (.inner v 1) ≠ .inner v 2 →
          ∀ k, S.pair (.inner v 2) ≠ .inner v k := by
        intro h12 k hk
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
        · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
        · exact h12 (by rw [← hk, S.pair_pair])
        · exact hpne _ (hmemk 2) hk
      have hp1f : S.pair (.inner v 1) ≠ .foot j t := fun h => absurd (hvf 1 h) (by decide)
      have hp2f : S.pair (.inner v 2) ≠ .foot j t := fun h => absurd (hvf 2 h) (by decide)
      have hp1f' : S.pair (.inner v 1) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 1))
      have hp2f' : S.pair (.inner v 2) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 2))
      have hp12 : S.pair (.inner v 1) ≠ S.pair (.inner v 2) := fun h => by
        have := congrArg S.pair h
        rw [S.pair_pair, S.pair_pair] at this
        exact absurd (JacobiDiagram.HalfEdge.inner.inj this).2 (by decide)
      have hTp1 : S.pair (.inner v 1) ≠ .inner v 2 →
          T.pair (S.pair (.inner v 1)) = .foot j t' := fun h12 => by
        rw [hT, if_neg hp1f, if_neg hp1f', if_neg (fun ⟨k, hk⟩ => hp1v h12 k hk), if_pos rfl]
      have hTp2 : S.pair (.inner v 1) ≠ .inner v 2 →
          T.pair (S.pair (.inner v 2)) = .foot j t := fun h12 => by
        rw [hT, if_neg hp2f, if_neg hp2f', if_neg (fun ⟨k, hk⟩ => hp2v h12 k hk),
          if_neg hp12.symm, if_pos rfl]
      have hTv : ∀ k, T.pair (.inner v k) = .inner v k := fun k => by
        rw [hT, if_neg (hif v k).1, if_neg (hif v k).2, if_pos ⟨k, rfl⟩]
      have hTo : ∀ e, e ≠ .foot j t → e ≠ .foot j t' → e ≠ S.pair (.inner v 1) →
          e ≠ S.pair (.inner v 2) → (∀ k, e ≠ .inner v k) → T.pair e = S.pair e :=
        fun e h1 h2 h3 h4 h5 => by
          rw [hT, if_neg h1, if_neg h2, if_neg (fun ⟨k, hk⟩ => h5 k hk), if_neg h3, if_neg h4]
      have hSv : ∀ b, b ≠ .foot j t → b ≠ S.pair (.inner v 1) → b ≠ S.pair (.inner v 2) →
          ∀ k, S.pair b ≠ .inner v k := by
        intro b h1 h2 h3 k hk
        have hb := congrArg S.pair hk
        rw [S.pair_pair] at hb
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb
        · exact h1 (hb.trans hS0)
        · exact h2 hb
        · exact h3 hb
      have hfi : ∀ b : JacobiDiagram.HalfEdge X Y, b.isInner = true →
          b ≠ .foot j t ∧ b ≠ .foot j t' :=
        fun b hb => ⟨(by rintro rfl; cases hb), (by rintro rfl; cases hb)⟩
      have hl1 : ∀ b, (∀ l, b ≠ .inner v l) → b = S.pair (.inner v 1) →
          S.pair (.inner v 1) ≠ .inner v 2 := fun b hbv h1 h12 => hbv 2 (h1.trans h12)
      have hl2 : ∀ b, (∀ l, b ≠ .inner v l) → b = S.pair (.inner v 2) →
          S.pair (.inner v 1) ≠ .inner v 2 := fun b hbv h2 h12 =>
        hbv 1 (by rw [h2, ← h12, S.pair_pair])
      constructor
      · intro hS e he
        rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨jj, tt⟩
        rotate_left
        · exact ⟨_, rfl, .refl⟩
        · exact ⟨_, rfl, .refl⟩
        have hxv : x ≠ v := by
          rintro rfl
          exact (T.pair_eq_self _).1 (hTv k) he
        have hxv' : ∀ l, JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k ≠ .inner v l :=
          fun l h => hxv (JacobiDiagram.HalfEdge.inner.inj h).1
        have heS : JacobiDiagram.HalfEdge.inner x k ∈ S.ends := by
          by_cases h1 : JacobiDiagram.HalfEdge.inner x k = S.pair (.inner v 1)
          · rw [h1]; exact hpm _ (hmemk 1)
          by_cases h2 : JacobiDiagram.HalfEdge.inner x k = S.pair (.inner v 2)
          · rw [h2]; exact hpm _ (hmemk 2)
          by_contra hn
          have := (S.pair_eq_self _).2 hn
          rw [← hTo _ (hif x k).1 (hif x k).2 h1 h2 hxv'] at this
          exact (T.pair_eq_self _).1 this he
        obtain ⟨u, hu, hp⟩ := hS _ heS
        have key : ∀ b, Relation.ReflTransGen (fun a b => b = S.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b →
            (∃ u', u'.isInner = false ∧ Relation.ReflTransGen (fun a b => b = T.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) u') ∨
            (Relation.ReflTransGen (fun a b => b = T.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b ∧
              ∀ l, b ≠ .inner v l) := by
          intro b hb
          induction hb with
          | refl => exact Or.inr ⟨.refl, hxv'⟩
          | @tail b c _ hbc ih =>
            rcases ih with hd | ⟨pb, hbv⟩
            · exact Or.inl hd
            cases hbi : b.isInner
            · exact Or.inl ⟨b, hbi, pb⟩
            obtain ⟨hbf, hbf'⟩ := hfi b hbi
            rcases hbc with rfl | ⟨y, l, l', rfl, rfl⟩
            · by_cases h1 : b = S.pair (.inner v 1)
              · exact Or.inl ⟨.foot j t', rfl,
                  pb.tail (Or.inl (by rw [h1, hTp1 (hl1 b hbv h1)]))⟩
              by_cases h2 : b = S.pair (.inner v 2)
              · exact Or.inl ⟨.foot j t, rfl,
                  pb.tail (Or.inl (by rw [h2, hTp2 (hl2 b hbv h2)]))⟩
              exact Or.inr ⟨pb.tail (Or.inl (hTo b hbf hbf' h1 h2 hbv).symm),
                hSv b hbf h1 h2⟩
            · exact Or.inr ⟨pb.tail (Or.inr ⟨y, l, l', rfl, rfl⟩),
                fun l'' h => hbv l (by rw [(JacobiDiagram.HalfEdge.inner.inj h).1])⟩
        rcases key u hp with ⟨u', hu', p⟩ | ⟨p, -⟩
        · exact ⟨u', hu', p⟩
        · exact ⟨u, hu, p⟩
      · intro hT' e he
        rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨jj, tt⟩
        rotate_left
        · exact ⟨_, rfl, .refl⟩
        · exact ⟨_, rfl, .refl⟩
        by_cases hxv : x = v
        · subst hxv
          exact ⟨.foot j t, rfl, (Relation.ReflTransGen.single (r := fun a b => b = S.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (Or.inr ⟨x, k, 0, rfl, rfl⟩)).tail
              (Or.inl hS0.symm)⟩
        have hxv' : ∀ l, JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) x k ≠ .inner v l :=
          fun l h => hxv (JacobiDiagram.HalfEdge.inner.inj h).1
        have heT : JacobiDiagram.HalfEdge.inner x k ∈ T.ends := by
          by_contra hn
          have hTe := (T.pair_eq_self _).2 hn
          by_cases h1 : JacobiDiagram.HalfEdge.inner x k = S.pair (.inner v 1)
          · rw [h1, hTp1 (hl1 _ hxv' h1)] at hTe; exact hp1f' hTe.symm
          by_cases h2 : JacobiDiagram.HalfEdge.inner x k = S.pair (.inner v 2)
          · rw [h2, hTp2 (hl2 _ hxv' h2)] at hTe; exact hp2f hTe.symm
          rw [hTo _ (hif x k).1 (hif x k).2 h1 h2 hxv'] at hTe
          exact hpne _ he hTe
        obtain ⟨u, hu, hp⟩ := hT' _ heT
        have key : ∀ b, Relation.ReflTransGen (fun a b => b = T.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b →
            (∃ u', u'.isInner = false ∧ Relation.ReflTransGen (fun a b => b = S.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) u') ∨
            (Relation.ReflTransGen (fun a b => b = S.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b ∧
              ∀ l, b ≠ .inner v l) := by
          intro b hb
          induction hb with
          | refl => exact Or.inr ⟨.refl, hxv'⟩
          | @tail b c _ hbc ih =>
            rcases ih with hd | ⟨pb, hbv⟩
            · exact Or.inl hd
            cases hbi : b.isInner
            · exact Or.inl ⟨b, hbi, pb⟩
            obtain ⟨hbf, hbf'⟩ := hfi b hbi
            rcases hbc with rfl | ⟨y, l, l', rfl, rfl⟩
            · by_cases h1 : b = S.pair (.inner v 1)
              · exact Or.inl ⟨.foot j t, rfl, ((pb.tail (Or.inl (by rw [h1, S.pair_pair]))).tail
                  (Or.inr ⟨v, 1, 0, rfl, rfl⟩)).tail (Or.inl hS0.symm)⟩
              by_cases h2 : b = S.pair (.inner v 2)
              · exact Or.inl ⟨.foot j t, rfl, ((pb.tail (Or.inl (by rw [h2, S.pair_pair]))).tail
                  (Or.inr ⟨v, 2, 0, rfl, rfl⟩)).tail (Or.inl hS0.symm)⟩
              rw [hTo b hbf hbf' h1 h2 hbv]
              exact Or.inr ⟨pb.tail (Or.inl rfl), hSv b hbf h1 h2⟩
            · exact Or.inr ⟨pb.tail (Or.inr ⟨y, l, l', rfl, rfl⟩),
                fun l'' h => hbv l (by rw [(JacobiDiagram.HalfEdge.inner.inj h).1])⟩
        rcases key u hp with ⟨u', hu', p⟩ | ⟨p, -⟩
        · exact ⟨u', hu', p⟩
        · exact ⟨u, hu, p⟩
    intro r hr
    cases hr with
    | @iso D D' h =>
      have hD' := fun hD => hiso h hD
      have hD := fun hD' => hiso ((JacobiDiagram.isoSetoid X Y).iseqv.symm h) hD'
      simp only [keep, map_sub, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D.IsBoundaryConnected
      · simp only [h1, hD' h1, ↓reduceIte, true_or]
      · simp only [h1, mt hD h1, ↓reduceIte, sub_self, or_true]
    | @as D D' _ h =>
      have hi := has h
      simp only [keep, map_add, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D.IsBoundaryConnected
      · simp only [h1, hi.1 h1, ↓reduceIte, true_or]
      · simp only [h1, mt hi.2 h1, ↓reduceIte, add_zero, or_true]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨i1, i2⟩ := hihx h
      simp only [keep, map_add, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D₁.IsBoundaryConnected
      · simp only [h1, i1.1 h1, i2.1 (i1.1 h1), ↓reduceIte, true_or]
      · simp only [h1, mt i1.2 h1, mt (i1.2 ∘ i2.2) h1, ↓reduceIte, add_zero, or_true]
    | @stu S T U h =>
      obtain ⟨i1, i2⟩ := hstu h
      simp only [keep, map_add, map_sub,
        Finsupp.linearCombination_single, one_smul]
      by_cases h1 : S.IsBoundaryConnected
      · simp only [h1, i1.1 h1, i2.1 (i1.1 h1), ↓reduceIte, true_or]
      · simp only [h1, mt i1.2 h1, mt (i1.2 ∘ i2.2) h1, ↓reduceIte, sub_self, add_zero,
          or_true]
  have hsupp : ∀ y : JacobiDiagram (.twist 0) Y →₀ R,
      keep (.twist 0) y ∈ Finsupp.supported R R {D | D.IsBoundaryConnected} := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single D c =>
      simp only [keep]
      rw [Finsupp.linearCombination_single]
      split_ifs with hD
      · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 hD)
      · rw [smul_zero]; exact zero_mem _
  have main : ∀ y : JacobiDiagram (.twist 0) Y →₀ R,
      y ∈ Submodule.span R {r | JacobiDiagram.Relator R true r} →
      keep (.twist 0) y ∈ Submodule.span R {r | JacobiDiagram.Relator R true r ∧
        r ∈ Finsupp.supported R R {D | D.IsBoundaryConnected}} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem r hr =>
      rcases kept _ r hr with e | e
      · rw [e]
        exact Submodule.subset_span ⟨hr, by rw [← e]; exact hsupp r⟩
      · rw [e]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hfix : keep (.twist 0) x = x := by
    rw [Finsupp.mem_supported] at hx
    simp only [keep]
    rw [Finsupp.linearCombination_apply]
    conv_rhs => rw [← Finsupp.sum_single x]
    refine Finsupp.sum_congr fun D hD => ?_
    rw [if_pos (show D.IsBoundaryConnected from hx hD), Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [← hfix]
  exact main x h

end UniTrivalentGraph
