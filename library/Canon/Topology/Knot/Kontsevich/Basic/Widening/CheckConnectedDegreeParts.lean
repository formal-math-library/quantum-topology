import Canon.Topology.Knot.Kontsevich.Basic

noncomputable section

namespace KontsevichConnectedDegreeParts

open JacobiDiagram (HalfEdge)

/-- For every set `s` of degrees, the part of the connected span `connectedPart` that lies in the
sum of the degree parts `gradedPart n`, `n ∈ s`, is the span of the classes of the connected
diagrams whose degree is in `s`. The proof projects `A(X ∪ Y)` onto the diagrams with degree in
`s`; the projection is well defined because the two or three diagrams of each renaming, AS, IHX
and STU relator have one degree.
Catalogue: qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem connectedPart_inf_iSup_gradedPart (R : Type*) [CommRing R] (X : TangleSkeleton)
    (Y : Type*) (s : Set ℕ) :
    JacobiSpace.connectedPart R X Y ⊓ (⨆ n ∈ s, JacobiSpace.gradedPart R X Y n) =
      Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) ''
        {D : JacobiDiagram X Y | D.IsConnected ∧ D.degree ∈ s}) := by
  classical
  have hrel : ∀ {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y},
      JacobiDiagram.IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) →
        D.degree = D'.degree := by
    intro σ D D' h hin
    have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
      rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
    have hcard : ∀ p : Bool → Bool, (D'.ends.filter fun e => p e.isInner).card =
        (D.ends.filter fun e => p e.isInner).card := by
      intro p
      have : D'.ends.filter (fun e => p e.isInner) =
          (D.ends.filter fun e => p e.isInner).map σ.toEmbedding := by
        ext x
        rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter, ← hmem,
          Equiv.apply_symm_apply, ← hin (σ.symm x), Equiv.apply_symm_apply]
      rw [this, Finset.card_map]
    unfold JacobiDiagram.degree
    exact (congrArg₂ (fun a b => (a / 3 + b) / 2) (hcard id) (hcard (!·))).symm
  have hswap : ∀ [DecidableEq (HalfEdge X Y)] (a b : HalfEdge X Y), a.isInner = b.isInner →
      ∀ e, (Equiv.swap a b e).isInner = e.isInner := by
    intro _ a b hab e
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hab]
    · rw [h2, hab]
    · rfl
  have hiso : ∀ {D D' : JacobiDiagram X Y}, JacobiDiagram.IsIso D D' →
      D.degree = D'.degree := by
    intro D D' h
    obtain ⟨σ, hσ, hv, hl, φ, hf, -⟩ := h
    refine hrel hσ fun e => ?_
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw]; rfl
    · obtain ⟨m, hm⟩ := hl y n
      rw [hm]; rfl
    · rw [hf]; rfl
  have hstu : ∀ {S T U : JacobiDiagram X Y}, JacobiDiagram.IsSTU S T U →
      S.degree = T.degree ∧ T.degree = U.degree := by
    intro S T U h
    obtain ⟨v, j, t, t', htt, hS, hgap, hTU, hT⟩ := h
    refine ⟨?_, hrel hTU (hswap (.foot j t) (.foot j t') rfl)⟩
    have iI : ∀ w k, (HalfEdge.inner w k : HalfEdge X Y).isInner = true := fun _ _ => rfl
    have iL : ∀ y n, (HalfEdge.leg y n : HalfEdge X Y).isInner = false := fun _ _ => rfl
    have iF : ∀ i s, (HalfEdge.foot i s : HalfEdge X Y).isInner = false := fun _ _ => rfl
    have memS : ∀ e, e ∈ S.ends ↔ S.pair e ≠ e := fun e => by
      rw [Ne, S.pair_eq_self, not_not]
    have memT : ∀ e, e ∈ T.ends ↔ T.pair e ≠ e := fun e => by
      rw [Ne, T.pair_eq_self, not_not]
    have hpm : ∀ e ∈ S.ends, S.pair e ∈ S.ends := fun e he => by
      rw [memS, S.pair_pair]; exact fun h => (memS e).1 he h.symm
    have hft : S.pair (.foot j t) = .inner v 0 := by rw [← hS, S.pair_pair]
    have hv0 : HalfEdge.inner v 0 ∈ S.ends := (memS _).2 (by rw [hS]; simp)
    have hvk : ∀ k, HalfEdge.inner v k ∈ S.ends := fun k => S.inner_mem v 0 k hv0
    have hfS : HalfEdge.foot j t ∈ S.ends := (memS _).2 (by rw [hft]; simp)
    have hf'S : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
    have hV : ∀ e, e ∈ ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)) ↔
        ∃ k, e = .inner v k := fun e => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h) <;> exact ⟨_, h⟩
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp
    have Tends : T.ends =
        insert (.foot j t') (S.ends \ {.inner v 0, .inner v 1, .inner v 2}) := by
      ext e
      rw [memT, hT e, Finset.mem_insert, Finset.mem_sdiff, hV]
      by_cases h1 : e = .foot j t
      · subst h1
        rw [if_pos rfl]
        refine iff_of_true ?_ (Or.inr ⟨hfS, by rintro ⟨k, hk⟩; cases hk⟩)
        split_ifs with hl
        · exact fun h => by simp at h; omega
        · intro hb
          have := congrArg S.pair hb
          rw [S.pair_pair, hft] at this
          simp at this
      rw [if_neg h1]
      by_cases h2 : e = .foot j t'
      · subst h2
        rw [if_pos rfl]
        refine iff_of_true ?_ (Or.inl rfl)
        split_ifs with hl
        · exact fun h => by simp at h; omega
        · intro ha
          exact hf'S (by rw [← ha]; exact hpm _ (hvk 1))
      rw [if_neg h2]
      by_cases h3 : ∃ k, e = .inner v k
      · rw [if_pos h3]
        refine iff_of_false (fun h => h rfl) ?_
        rintro (h | ⟨-, h⟩)
        · exact h2 h
        · exact h h3
      rw [if_neg h3]
      have hR : (e = .foot j t' ∨ e ∈ S.ends ∧ ¬ ∃ k, e = .inner v k) ↔ e ∈ S.ends :=
        ⟨fun h => h.elim (fun h' => absurd h' h2) And.left, fun h => Or.inr ⟨h, h3⟩⟩
      rw [hR]
      by_cases h4 : e = S.pair (.inner v 1)
      · rw [if_pos h4]
        exact iff_of_true (fun h => h2 h.symm) (by rw [h4]; exact hpm _ (hvk 1))
      rw [if_neg h4]
      by_cases h5 : e = S.pair (.inner v 2)
      · rw [if_pos h5]
        exact iff_of_true (fun h => h1 h.symm) (by rw [h5]; exact hpm _ (hvk 2))
      rw [if_neg h5, memS]
    have hV3 : ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp
    have hIsub : ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)) ⊆
        S.ends.filter (·.isInner) := by
      intro e he
      obtain ⟨k, rfl⟩ := (hV e).1 he
      exact Finset.mem_filter.2 ⟨hvk k, rfl⟩
    have hI : T.ends.filter (·.isInner) =
        S.ends.filter (·.isInner) \ {.inner v 0, .inner v 1, .inner v 2} := by
      ext e
      simp only [Finset.mem_filter, Tends, Finset.mem_insert, Finset.mem_sdiff, hV]
      rcases e with ⟨w, k⟩ | ⟨y, n⟩ | ⟨i, s⟩ <;> simp [iI, iL, iF]
    have hN : T.ends.filter (!·.isInner) =
        insert (.foot j t') (S.ends.filter (!·.isInner)) := by
      ext e
      simp only [Finset.mem_filter, Tends, Finset.mem_insert, Finset.mem_sdiff, hV]
      rcases e with ⟨w, k⟩ | ⟨y, n⟩ | ⟨i, s⟩ <;> simp [iI, iL, iF]
    have hIle := Finset.card_le_card hIsub
    rw [hV3] at hIle
    unfold JacobiDiagram.degree
    rw [hI, hN, Finset.card_sdiff_of_subset hIsub, hV3,
      Finset.card_insert_of_notMem (by simp [hf'S])]
    omega
  obtain ⟨P, hP⟩ : ∃ P : (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R),
      ∀ D, P (.single D 1) = if D.degree ∈ s then .single D 1 else 0 :=
    ⟨Finsupp.linearCombination R fun D => if D.degree ∈ s then .single D 1 else 0,
      fun D => by rw [Finsupp.linearCombination_single, one_smul]⟩
  have key : ∀ r, JacobiDiagram.Relator R true r → ∃ d, P r = if d ∈ s then r else 0 := by
    intro r hr
    cases hr with
    | @iso D D' h =>
      refine ⟨D.degree, ?_⟩
      rw [map_sub, hP, hP, ← hiso h]
      split_ifs <;> simp
    | @as D D' _ h =>
      obtain ⟨v, -, hσ⟩ := h
      refine ⟨D.degree, ?_⟩
      rw [map_add, hP, hP, ← hrel hσ (hswap _ _ rfl)]
      split_ifs <;> simp
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨u, w, -, -, h12, h23⟩ := h
      have hin : ∀ e, (Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2)
          (Equiv.swap (.inner u 2) (.inner w 1) e)).isInner = e.isInner := fun e => by
        rw [hswap (.inner u 1) (.inner u 2) rfl, hswap (.inner u 2) (.inner w 1) rfl]
      have e1 := hrel h12 fun e => by rw [Equiv.Perm.mul_apply]; exact hin e
      have e2 := hrel h23 fun e => by rw [Equiv.Perm.mul_apply]; exact hin e
      refine ⟨D₁.degree, ?_⟩
      rw [map_add, map_add, hP, hP, hP, ← e2, ← e1]
      split_ifs <;> simp
    | @stu S T U h =>
      obtain ⟨e1, e2⟩ := hstu h
      refine ⟨S.degree, ?_⟩
      rw [map_add, map_sub, hP, hP, hP, ← e2, ← e1]
      split_ifs <;> simp
  obtain ⟨Q, hQ⟩ : ∃ Q : JacobiSpace R X Y →ₗ[R] JacobiSpace R X Y,
      ∀ D, Q (Submodule.Quotient.mk (.single D 1)) =
        if D.degree ∈ s then Submodule.Quotient.mk (.single D 1) else 0 := by
    refine ⟨Submodule.mapQ _ _ P (Submodule.span_le.2 fun r hr => ?_), fun D => ?_⟩
    · obtain ⟨d, hd⟩ := key r hr
      rw [SetLike.mem_coe, Submodule.mem_comap, hd]
      split_ifs
      · exact Submodule.subset_span hr
      · exact Submodule.zero_mem _
    · rw [Submodule.mapQ_apply, hP]
      split_ifs <;> simp
  have hfix : (⨆ n ∈ s, JacobiSpace.gradedPart R X Y n) ≤ LinearMap.ker (Q - LinearMap.id) :=
    iSup₂_le fun n hn => Submodule.span_le.2 (by
      rintro _ ⟨D, hD, rfl⟩
      have hDs : D.degree ∈ s := by rw [show D.degree = n from hD]; exact hn
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, hQ, if_pos hDs,
        LinearMap.id_apply, sub_self])
  have hcon : JacobiSpace.connectedPart R X Y ≤ (Submodule.span R
      ((fun D => Submodule.Quotient.mk (.single D 1)) ''
        {D : JacobiDiagram X Y | D.IsConnected ∧ D.degree ∈ s})).comap Q :=
    Submodule.span_le.2 (by
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hQ]
      split_ifs with h
      · exact Submodule.subset_span ⟨D, ⟨hD, h⟩, rfl⟩
      · exact Submodule.zero_mem _)
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨hxc, hxs⟩ := Submodule.mem_inf.1 hx
    have h1 : Q x = x := by
      have := hfix hxs
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
    rw [← h1]
    exact hcon hxc
  · rintro _ ⟨D, ⟨hD, hs⟩, rfl⟩
    exact Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨D, hD, rfl⟩,
      (le_iSup₂ (f := fun n (_ : n ∈ s) => JacobiSpace.gradedPart R X Y n) D.degree hs)
        (Submodule.subset_span ⟨D, rfl, rfl⟩)⟩

/-- The part of degree at most `d` of the connected span: the elements of `connectedPart` that
lie in the sum of the degree parts `gradedPart n`, `n ≤ d`, form the span of the classes of the
connected diagrams of degree at most `d`, `A^{(≤d)}_conn`.
Catalogue: qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem connectedPart_inf_degreeLE (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)
    (d : ℕ) :
    JacobiSpace.connectedPart R X Y ⊓ (⨆ (n : ℕ) (_ : n ≤ d), JacobiSpace.gradedPart R X Y n) =
      Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) ''
        {D : JacobiDiagram X Y | D.IsConnected ∧ D.degree ≤ d}) :=
  connectedPart_inf_iSup_gradedPart R X Y {n | n ≤ d}

/-- The completed connected part, degree by degree: an element `x` of the degree completion
`JacobiSpace.Completion R X Y` has each degree part `x n` in `connectedPart` exactly when each
truncation `Σ_{n ≤ d} x n` lies in `A^{(≤d)}_conn`, the span of the connected diagrams of degree
at most `d`. So the completed connected part is the limit, over `d`, of the parts
`A^{(≤d)}_conn`. The degree-wise closure `JacobiAlgebra.completedSpan` of the module is built on
the completion of the algebra of diagrams on the empty skeleton, not on `A(S¹)`; no statement
here compares the two.
Catalogue: qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem forall_mem_connectedPart_iff (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)
    (x : JacobiSpace.Completion R X Y) :
    (∀ n, (x n : JacobiSpace R X Y) ∈ JacobiSpace.connectedPart R X Y) ↔
      ∀ d, ∑ n ∈ Finset.range (d + 1), (x n : JacobiSpace R X Y) ∈
        Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) ''
          {D : JacobiDiagram X Y | D.IsConnected ∧ D.degree ≤ d}) := by
  have hle : ∀ d, Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) ''
      {D : JacobiDiagram X Y | D.IsConnected ∧ D.degree ≤ d}) ≤
        JacobiSpace.connectedPart R X Y := fun d =>
    Submodule.span_mono (Set.image_mono fun D hD => hD.1)
  constructor
  · intro h d
    rw [← connectedPart_inf_degreeLE]
    refine Submodule.sum_mem _ fun n hn => Submodule.mem_inf.2 ⟨h n, ?_⟩
    exact (le_iSup₂ (f := fun m (_ : m ≤ d) => JacobiSpace.gradedPart R X Y m) n
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) (x n).2
  · intro h n
    cases n with
    | zero =>
      have := hle 0 (h 0)
      rwa [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    | succ k =>
      have := Submodule.sub_mem _ (hle _ (h (k + 1))) (hle _ (h k))
      rwa [Finset.sum_range_succ, add_sub_cancel_left] at this

/-- The rational case on one circle with no legs: `A(S¹)_conn` over `ℚ` is the span of the classes
of the connected diagrams, and its part of degree at most `d` is the span of the classes of the
connected diagrams of degree at most `d`.
Catalogue: qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem connectedPart_rat_circle (d : ℕ) :
    JacobiSpace.connectedPart ℚ ((TangleSkeleton.twist 0).withCircles 1) Empty =
        Submodule.span ℚ ((fun D => Submodule.Quotient.mk (.single D 1)) ''
          {D : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty | D.IsConnected}) ∧
      JacobiSpace.connectedPart ℚ ((TangleSkeleton.twist 0).withCircles 1) Empty ⊓
          (⨆ (n : ℕ) (_ : n ≤ d),
            JacobiSpace.gradedPart ℚ ((TangleSkeleton.twist 0).withCircles 1) Empty n) =
        Submodule.span ℚ ((fun D => Submodule.Quotient.mk (.single D 1)) ''
          {D : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty |
            D.IsConnected ∧ D.degree ≤ d}) :=
  ⟨rfl, connectedPart_inf_degreeLE ℚ _ _ d⟩

end KontsevichConnectedDegreeParts
