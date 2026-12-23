import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Published2.Bistellar.Move.Sanity
import Canon.Published2.Bistellar.Oriented

/-!
# Tests for bistellar moves of oriented complexes

* An oriented move is a bistellar move; it can be undone by one.
* The parts that are exchanged induce the same orientation on their common boundary; the
  orientation after a move is determined by that before it.
* In the boundary of a simplex some facets, with the boundary orientation, are exchanged for the
  others with the opposite orientation, and not with the boundary orientation.
-/

namespace Published2.Bistellar.OrientedSanity

open PreAbstractSimplicialComplex DefectTQFT Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V] {n : ℕ} {K L : PreAbstractSimplicialComplex V}
  {ω : K.realization.Orientation n} {ω' : L.realization.Orientation n}

/-- An oriented bistellar move is a bistellar move. -/
theorem isBistellarMoveOfDim (h : IsOrientedMove ω ω') : K.IsBistellarMoveOfDim n L := by
  obtain ⟨p, S, hS, hL, -⟩ := h
  exact isBistellarMoveOfDim_iff.2 ⟨_, _, hS.1, hS.2, hL⟩

/-- The sign of a facet with its vertices in any order, from its sign with the vertices in the
order of the simplex. -/
theorem toFun_perm (ω : K.realization.Orientation n) {p : Fin (n + 2) ↪ V} {ε : ℤ}
    {σ : Equiv.Perm (Fin (n + 2))}
    (h : ω.toFun (fun k => Finsupp.single (p ((σ 0).succAbove k)) 1) = ε * (-1) ^ (σ 0 : ℕ)) :
    ω.toFun (fun k => Finsupp.single (p (σ k.succ)) 1) = ε * Equiv.Perm.sign σ := by
  obtain ⟨⟨j, π⟩, hπ⟩ := Equiv.Perm.decomposeFin.symm.surjective ((σ 0).cycleRange * σ)
  have hj : j = 0 := by
    have := congrArg (fun τ : Equiv.Perm (Fin (n + 2)) => τ 0) hπ
    simpa using this
  subst hj
  have hσ : σ = (σ 0).cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, π) := by
    rw [hπ, ← mul_assoc]
    simp [← Equiv.Perm.inv_def]
  have hk : ∀ k : Fin (n + 1), σ k.succ = (σ 0).succAbove (π k) := fun k => by
    conv_lhs => rw [hσ]
    simp
  have hs : (Equiv.Perm.sign σ : ℤ) = (-1) ^ (σ 0 : ℕ) * Equiv.Perm.sign π := by
    conv_lhs => rw [hσ]
    simp
  simp only [hk]
  have := ω.toFun_comp_perm (fun k => Finsupp.single (p ((σ 0).succAbove k)) 1) π
  simp only [Function.comp_def] at this
  rw [this, h, hs]
  ring

/-- The flip along a pair that supports a move is undone by the flip along the pair in the other
order. -/
private theorem bistellarFlip_bistellarFlip {A B : Finset V} (h : Supports K n A B) :
    (K.bistellarFlip A B).bistellarFlip B A = K := by
  have hmem := fun {t : Finset V} (ht : A ⊆ t) => MoveSanity.mem_faces_iff_of_subset h ht
  have hL := MoveSanity.supports_bistellarFlip h
  have hmem' := fun {t : Finset V} (ht : B ⊆ t) => MoveSanity.mem_faces_iff_of_subset hL ht
  obtain ⟨⟨hA, hB, hd, hBK, hlk⟩, hc⟩ := h
  have hAn := (K.isRelLowerSet_faces hA).1
  have hBt : ∀ {t}, t ∈ K.faces → ¬ B ⊆ t := fun ht hBt => hBK ((K.isRelLowerSet_faces ht).2 hBt hB)
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, fun ht => ?_⟩)
  · rintro (⟨⟨h1, -⟩ | ⟨h1, h2, h3⟩, h4⟩ | ⟨h1, h2, h3⟩)
    · exact h1
    · by_contra htK
      refine h4 fun b hb => by_contra fun hbt => htK ?_
      have hu : t ∪ A ∈ K.faces := (hmem Finset.subset_union_right).2
        ((Finset.ssubset_iff_of_subset (Finset.union_subset h2 Finset.subset_union_left)).2
          ⟨b, Finset.mem_union_right _ hb, fun h => (Finset.mem_union.1 h).elim hbt
            (Finset.disjoint_right.1 hd hb)⟩)
      exact (K.isRelLowerSet_faces hu).2 Finset.subset_union_left h1
    · obtain ⟨b, hb, hbt⟩ := Finset.not_subset.1 h3
      have hu : t ∪ A ∈ K.faces := (hmem Finset.subset_union_right).2
        ((Finset.ssubset_iff_of_subset (Finset.union_subset (Finset.union_comm A B ▸ h2)
          Finset.subset_union_left)).2
          ⟨b, Finset.mem_union_right _ hb, fun h => (Finset.mem_union.1 h).elim hbt
            (Finset.disjoint_right.1 hd hb)⟩)
      exact (K.isRelLowerSet_faces hu).2 Finset.subset_union_left h1
  · by_cases hAt : A ⊆ t
    · exact Or.inr ⟨(K.isRelLowerSet_faces ht).1, Finset.union_comm B A ▸ ((hmem hAt).1 ht).1,
        hBt ht⟩
    · exact Or.inl ⟨Or.inl ⟨ht, hAt⟩, hBt ht⟩

/-- An oriented bistellar move can be undone by one. -/
theorem symm (h : IsOrientedMove ω ω') : IsOrientedMove ω' ω := by
  obtain ⟨p, S, hS, hL, hK, hK', hsame⟩ := h
  subst hL
  have hττ : ∀ i, Equiv.swap (0 : Fin (n + 2)) 1 (Equiv.swap 0 1 i) = i := Equiv.swap_apply_self 0 1
  have hmap : ∀ T : Finset (Fin (n + 2)),
      (T.map (Equiv.swap 0 1).toEmbedding).map ((Equiv.swap 0 1).toEmbedding.trans p) = T.map p := by
    intro T
    rw [Finset.map_map]
    congr 1
    ext i
    simp
  have hcompl : (Sᶜ.map (Equiv.swap (0 : Fin (n + 2)) 1).toEmbedding)ᶜ =
      S.map (Equiv.swap 0 1).toEmbedding := by
    ext i
    simp [Finset.mem_map_equiv]
  refine ⟨(Equiv.swap 0 1).toEmbedding.trans p, Sᶜ.map (Equiv.swap 0 1).toEmbedding, ?_, ?_,
    fun i hi => ?_, fun i hi => ?_, fun v h h' => (hsame v h' h).symm⟩
  · rw [hcompl, hmap, hmap]
    exact MoveSanity.supports_bistellarFlip hS
  · rw [hcompl, hmap, hmap]
    exact (bistellarFlip_bistellarFlip hS).symm
  · have hi' : Equiv.swap 0 1 i ∉ S := by simpa [Finset.mem_map_equiv] using hi
    have := toFun_perm ω' (p := p) (ε := -1)
      (σ := Equiv.swap 0 1 * i.cycleRange.symm) (by
        simpa using hK' _ hi')
    simpa [Fin.cycleRange_symm_succ] using this
  · have hi' : Equiv.swap 0 1 i ∈ S := by simpa [Finset.mem_map_equiv] using hi
    have := toFun_perm ω (p := p) (ε := 1)
      (σ := Equiv.swap 0 1 * i.cycleRange.symm) (by
        simpa using hK _ hi')
    simpa [Fin.cycleRange_symm_succ] using this

/-- The permutations that list `j, i, γ` and `i, j, γ`. -/
private theorem exists_perm_cons {i j : Fin (n + 2)} {γ : Fin n → Fin (n + 2)}
    (hγ : Function.Injective γ) (hi : i ∉ Set.range γ) (hj : j ∉ Set.range γ) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = j ∧
      (∀ k : Fin (n + 1), σ k.succ = (Fin.cons i γ : Fin (n + 1) → Fin (n + 2)) k) ∧
      (σ * Equiv.swap 0 1 : Equiv.Perm (Fin (n + 2))) 0 = i ∧
      ∀ k : Fin (n + 1), (σ * Equiv.swap 0 1 : Equiv.Perm (Fin (n + 2))) k.succ =
        (Fin.cons j γ : Fin (n + 1) → Fin (n + 2)) k := by
  have hinj : Function.Injective (Fin.cons j (Fin.cons i γ : Fin (n + 1) → Fin (n + 2)) :
      Fin (n + 2) → Fin (n + 2)) := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨hi, hγ⟩⟩
    rintro ⟨k, hk⟩
    revert hk
    exact Fin.cases (fun hk => hij hk) (fun k hk => hj ⟨k, hk⟩) k
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, fun k => rfl, ?_,
    fun k => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rfl
  · refine Fin.cases ?_ (fun k => ?_) k
    · rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right]
      rfl
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        rw [← Fin.succ_zero_eq_one]
        exact fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      rfl

/-- The removed part and the new part induce the same orientation on their common boundary: a
simplex `g` of dimension `n - 1` there has on the one side the vertex `a`, on the other `b`, and
`a, g` has the sign before the move that `b, g` has after it. -/
theorem toFun_cons_eq (h : IsOrientedMove ω ω') :
    ∃ A B, Supports K n A B ∧ L = K.bistellarFlip A B ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ g : Fin n → V,
      Function.Injective g → Finset.univ.image g = (A ∪ B) \ {a, b} →
        ω'.toFun (fun k => Finsupp.single ((Fin.cons b g : Fin (n + 1) → V) k) 1) =
          ω.toFun (fun k => Finsupp.single ((Fin.cons a g : Fin (n + 1) → V) k) 1) := by
  obtain ⟨p, S, hS, hL, hK, hK', -⟩ := h
  refine ⟨_, _, hS, hL, fun a ha b hb g hg hgim => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
  have hmem : ∀ k, g k ∈ (Sᶜ.map p ∪ S.map p) \ {p i, p j} := fun k =>
    hgim ▸ Finset.mem_image_of_mem g (Finset.mem_univ k)
  have hγ : ∀ k, ∃ l, p l = g k ∧ l ≠ i ∧ l ≠ j := fun k => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hmem k)
    rw [← Finset.map_union, Finset.mem_map] at h1
    obtain ⟨l, -, hl⟩ := h1
    refine ⟨l, hl, ?_, ?_⟩ <;> rintro rfl <;> exact h2 (by simp [← hl])
  choose γ hγ hγi hγj using hγ
  obtain rfl : g = fun k => p (γ k) := funext fun k => (hγ k).symm
  have hγinj : Function.Injective γ := fun k l hkl => hg (congrArg p hkl)
  have hij : i ≠ j := fun h => Finset.mem_compl.1 hi (h ▸ hj)
  obtain ⟨σ, hσ0, hσ, hσ0', hσ'⟩ := exists_perm_cons hγinj (i := i) (j := j)
    (fun ⟨k, hk⟩ => hγi k hk) (fun ⟨k, hk⟩ => hγj k hk) hij
  have h1 := toFun_perm ω (p := p) (ε := 1) (σ := σ) (by simpa [hσ0] using hK j hj)
  have h2 := toFun_perm ω' (p := p) (ε := -1) (σ := σ * Equiv.swap 0 1) (by
    rw [hσ0']
    simpa using hK' i (Finset.mem_compl.1 hi))
  have e1 : (fun k : Fin (n + 1) => Finsupp.single (p (σ k.succ)) (1 : ℝ)) =
      fun k => Finsupp.single ((Fin.cons (p i) (fun k => p (γ k)) : Fin (n + 1) → V) k) 1 := by
    funext k
    rw [hσ]
    refine Fin.cases rfl (fun k => rfl) k
  have e2 : (fun k : Fin (n + 1) => Finsupp.single
      (p ((σ * Equiv.swap 0 1 : Equiv.Perm (Fin (n + 2))) k.succ)) (1 : ℝ)) =
      fun k => Finsupp.single ((Fin.cons (p j) (fun k => p (γ k)) : Fin (n + 1) → V) k) 1 := by
    funext k
    rw [hσ']
    refine Fin.cases rfl (fun k => rfl) k
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap Fin.zero_ne_one]
  simp

/-- The sets `A` and `B` of a move are determined by the complexes before and after it: `A` is the
least simplex that the move removes, `B` the least that it puts in. -/
private theorem eq_of_bistellarFlip_eq {A B A' B' : Finset V} (h : Supports K n A B)
    (h' : Supports K n A' B') (he : K.bistellarFlip A B = K.bistellarFlip A' B') :
    A = A' ∧ B = B' := by
  have key : ∀ {A B A' B' : Finset V}, Supports K n A B → Supports K n A' B' →
      K.bistellarFlip A B = K.bistellarFlip A' B' → A' ⊆ A ∧ B' ⊆ B := by
    intro A B A' B' h h' he
    have hA : A ∉ (K.bistellarFlip A' B').faces := he ▸ by
      rintro (⟨-, h⟩ | ⟨-, -, h⟩) <;> exact h subset_rfl
    have hB : B ∈ (K.bistellarFlip A' B').faces :=
      he ▸ (MoveSanity.supports_bistellarFlip h).1.1
    refine ⟨by_contra fun hn => hA (Or.inl ⟨h.1.1, hn⟩), by_contra fun hn => h.1.2.2.2.1 ?_⟩
    rw [← bistellarFlip_bistellarFlip h']
    exact Or.inl ⟨hB, hn⟩
  exact ⟨(key h' h he.symm).1.antisymm (key h h' he).1, (key h' h he.symm).2.antisymm (key h h' he).2⟩

/-- The orientation after an oriented bistellar move is determined by that before it. -/
theorem eq_of_isOrientedMove {ω'' : L.realization.Orientation n} (h : IsOrientedMove ω ω')
    (h' : IsOrientedMove ω ω'') : ω' = ω'' := by
  obtain ⟨A, B, hAB, hL, hs⟩ := toFun_cons_eq h
  obtain ⟨A', B', hAB', hL', hs'⟩ := toFun_cons_eq h'
  obtain ⟨rfl, rfl⟩ := eq_of_bistellarFlip_eq hAB hAB' (hL.symm.trans hL')
  obtain ⟨-, -, -, -, -, -, hsame⟩ := h
  obtain ⟨-, -, -, -, -, -, hsame'⟩ := h'
  refine Orientation.ext (funext fun v => ?_)
  by_cases hv : L.realization.IsOrderedFace v
  swap
  · rw [ω'.toFun_eq_zero v hv, ω''.toFun_eq_zero v hv]
  by_cases hvK : K.realization.IsOrderedFace v
  · rw [← hsame v hvK hv, ← hsame' v hvK hv]
  obtain ⟨t, ht, htv⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv.2
  have htK : t ∉ K.faces := fun h => hvK
    ⟨hv.1, htv ▸ (image_single_mem_faces_onFinsupp K t).2 h⟩
  have hu : ∀ k, ∃ x ∈ t, Finsupp.single x (1 : ℝ) = v k := fun k => by
    have := htv ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)
    exact Finset.mem_image.1 this
  choose u hut hu using hu
  obtain rfl : v = fun k => Finsupp.single (u k) 1 := funext fun k => (hu k).symm
  have huinj : Function.Injective u := fun k l h => hv.1 (congrArg (Finsupp.single · 1) h)
  have hcard : t.card = n + 1 := by
    rw [← Finset.card_image_of_injective t (single_one_injective (ι := V)), htv,
      Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
  have hut' : Finset.univ.image u = t := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun k _ => hut k)
    (by rw [Finset.card_image_of_injective _ huinj, hcard, Finset.card_univ, Fintype.card_fin])
  obtain ⟨a, ha, hta⟩ := (MoveSanity.mem_bistellarFlip_iff_exists_erase hAB hcard).1
    ⟨hL ▸ ht, htK⟩
  obtain ⟨b, hb⟩ := hAB.1.2.1
  have hbt : b ∈ t := hta ▸ Finset.mem_erase.2
    ⟨fun h => Finset.disjoint_left.1 hAB.1.2.2.1 ha (h ▸ hb), Finset.mem_union_right _ hb⟩
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hut' ▸ hbt)
  have hperm : (fun k => Finsupp.single (u k) (1 : ℝ)) ∘ k.cycleRange.symm =
      fun l => Finsupp.single ((Fin.cons b (u ∘ k.succAbove) : Fin (n + 1) → V) l) 1 := by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [hk]
    · simp
  have him : Finset.univ.image (u ∘ k.succAbove) = (A ∪ B) \ {a, b} := by
    ext x
    have hx : x ∈ t ↔ x ≠ a ∧ x ∈ A ∪ B := by rw [hta, Finset.mem_erase]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨l, rfl⟩
      have := hx.1 (hut _)
      exact ⟨this.2, this.1, fun h => Fin.succAbove_ne k l (huinj (h.trans hk.symm))⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hut' ▸ hx.2 ⟨h2, h1⟩)
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (show l ≠ k from fun h => h3 (h ▸ hk))
      exact ⟨m, rfl⟩
  have h1 := hs a ha b hb _ (huinj.comp Fin.succAbove_right_injective) him
  have h2 := hs' a ha b hb _ (huinj.comp Fin.succAbove_right_injective) him
  rw [← hperm, Orientation.toFun_comp_perm] at h1 h2
  exact mul_left_cancel₀ (Units.ne_zero _) (h1.trans h2.symm)

/-- A list of distinct vertices that span an `n`-simplex lists it on the realisation. -/
private theorem isOrderedFace_single {v : Fin (n + 1) → V} (hv : Function.Injective v)
    (h : Finset.univ.image v ∈ K.faces) :
    K.realization.IsOrderedFace fun k => Finsupp.single (v k) (1 : ℝ) := by
  refine ⟨single_one_injective.comp hv, ?_⟩
  have : Finset.univ.image (fun k => Finsupp.single (v k) (1 : ℝ)) =
      (Finset.univ.image v).image fun k => Finsupp.single k (1 : ℝ) := by
    rw [Finset.image_image]
    rfl
  rw [this]
  exact (image_single_mem_faces_onFinsupp _ _).2 h

/-- The facets that omit a vertex in `S`, in the two ways in which the library writes them. -/
private theorem omittingFaces_univ (S : Finset (Fin (n + 2))) :
    omittingFaces Finset.univ S = simplexBoundaryBall n S :=
  PreAbstractSimplicialComplex.ext (Set.ext fun t =>
    ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.subset_univ t, h.2⟩⟩)

/-- The facet opposite to `i`. -/
private theorem image_succAbove (i : Fin (n + 2)) :
    Finset.univ.image i.succAbove = Finset.univ.erase i := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ Fin.succAbove_ne i k, fun h => Fin.exists_succAbove_eq h⟩

private theorem restrict_toFun_succAbove {S : Finset (Fin (n + 2))} {i : Fin (n + 2)}
    (hi : i ∈ S) :
    ((stdSimplexBoundary.orientation n).restrict (faces_onFinsupp_omittingFaces_subset S)).toFun
      (fun k => Finsupp.single (i.succAbove k) 1) = (-1) ^ (i : ℕ) := by
  refine (Orientation.restrict_toFun _ _ (isOrderedFace_single Fin.succAbove_right_injective ?_)).trans
    (stdSimplexBoundary.orientation_toFun_succAbove i)
  rw [image_succAbove]
  exact ⟨⟨i.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne i 0, Finset.mem_univ _⟩⟩,
    Finset.subset_univ _, i, hi,
    Finset.notMem_erase i _⟩

/-- Some, but not all, of the facets of the boundary of the `(n + 1)`-simplex, with the boundary
orientation, are exchanged for the others with the opposite orientation. -/
theorem isOrientedMove_omittingFaces {S : Finset (Fin (n + 2))} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) :
    IsOrientedMove (K := omittingFaces Finset.univ S) (L := omittingFaces Finset.univ Sᶜ)
      ((stdSimplexBoundary.orientation n).restrict (faces_onFinsupp_omittingFaces_subset S))
      ((stdSimplexBoundary.orientation n).restrict
        (faces_onFinsupp_omittingFaces_subset Sᶜ)).reverse := by
  refine ⟨Function.Embedding.refl _, S, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun v hv hv' => ?_⟩
  · rw [Finset.map_refl, Finset.map_refl]
    exact omittingFaces_univ S ▸ MoveSanity.supports_simplexBoundaryBall hS hS'
  · rw [Finset.map_refl, Finset.map_refl]
    rw [omittingFaces_univ, omittingFaces_univ]
    refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨ht, x, hx, hx'⟩
      exact Or.inr ⟨ht, fun y _ => by by_cases hy : y ∈ S <;> simp [hy], fun h => hx' (h hx)⟩
    · rintro (⟨⟨ht, -⟩, h⟩ | ⟨ht, -, h⟩) <;> exact ⟨ht, Finset.not_subset.1 h⟩
  · exact restrict_toFun_succAbove hi
  · exact congrArg Neg.neg (restrict_toFun_succAbove (Finset.mem_compl.2 hi))
  · obtain ⟨u, ⟨-, -, i, hi, hiu⟩, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv.2
    obtain ⟨u', ⟨-, -, j, hj, hju⟩, hu'⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv'.2
    obtain rfl := Finset.image_injective single_one_injective (hu.trans hu'.symm)
    have hc : u.card = n + 1 := by
      rw [← Finset.card_image_of_injective u (single_one_injective (ι := Fin (n + 2))), hu,
        Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
    have hij : i ≠ j := fun h => Finset.mem_compl.1 hj (h ▸ hi)
    have hle := Finset.card_le_card (show u ⊆ (Finset.univ.erase i).erase j from fun x hx =>
      Finset.mem_erase.2 ⟨fun h => hju (h ▸ hx), Finset.mem_erase.2
        ⟨fun h => hiu (h ▸ hx), Finset.mem_univ x⟩⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- With the boundary orientation on both parts the exchange is no oriented move. -/
theorem not_isOrientedMove_omittingFaces (S : Finset (Fin (n + 2))) :
    ¬ IsOrientedMove (K := omittingFaces Finset.univ S) (L := omittingFaces Finset.univ Sᶜ)
      ((stdSimplexBoundary.orientation n).restrict (faces_onFinsupp_omittingFaces_subset S))
      ((stdSimplexBoundary.orientation n).restrict (faces_onFinsupp_omittingFaces_subset Sᶜ)) := by
  intro hm
  obtain ⟨A, B, hAB, hL, hs⟩ := toFun_cons_eq hm
  have hd := hAB.1.2.2.1
  obtain ⟨a, ha⟩ := ((omittingFaces Finset.univ S).isRelLowerSet_faces hAB.1.1).1
  obtain ⟨b, hb⟩ := hAB.1.2.1
  have hab : a ≠ b := fun h => Finset.disjoint_left.1 hd ha (h ▸ hb)
  have hcard : (A ∪ B).card = n + 2 := by rw [Finset.card_union_of_disjoint hd, hAB.2]
  have hc : ((A ∪ B) \ {a, b}).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset (Finset.mem_union_left _ ha)
      (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hb))), hcard,
      Finset.card_pair hab]
    omega
  let g : Fin n → Fin (n + 2) := ((A ∪ B) \ {a, b}).orderEmbOfFin hc
  have hg : Function.Injective g := (((A ∪ B) \ {a, b}).orderEmbOfFin hc).injective
  have hgim : Finset.univ.image g = (A ∪ B) \ {a, b} := by
    rw [← Finset.map_orderEmbOfFin_univ _ hc, Finset.map_eq_image]
    rfl
  have hga : a ∉ Set.range g := by
    rintro ⟨k, hk⟩
    have : g k ∈ (A ∪ B) \ {a, b} := hgim ▸ Finset.mem_image_of_mem g (Finset.mem_univ k)
    simp [hk] at this
  have hgb : b ∉ Set.range g := by
    rintro ⟨k, hk⟩
    have : g k ∈ (A ∪ B) \ {a, b} := hgim ▸ Finset.mem_image_of_mem g (Finset.mem_univ k)
    simp [hk] at this
  have him : ∀ c, Finset.univ.image (Fin.cons c g : Fin (n + 1) → Fin (n + 2)) =
      insert c ((A ∪ B) \ {a, b}) := fun c => by
    rw [← hgim]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      exact Fin.cases (fun hk => Or.inl hk.symm) (fun k hk => Or.inr ⟨k, hk⟩) k
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨0, rfl⟩, ⟨k.succ, rfl⟩]
  have hfa : insert a ((A ∪ B) \ {a, b}) = (A ∪ B).erase b := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hab, Finset.mem_union_left _ ha⟩
      · exact ⟨fun h => h2 (Or.inr h), h1⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = a
      · exact Or.inl hx
      · exact Or.inr ⟨h2, by tauto⟩
  have hfb : insert b ((A ∪ B) \ {a, b}) = (A ∪ B).erase a := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hab.symm, Finset.mem_union_right _ hb⟩
      · exact ⟨fun h => h2 (Or.inl h), h1⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = b
      · exact Or.inl hx
      · exact Or.inr ⟨h2, by tauto⟩
  have hA : (omittingFaces Finset.univ S).realization.IsOrderedFace
      fun k => Finsupp.single ((Fin.cons a g : Fin (n + 1) → Fin (n + 2)) k) (1 : ℝ) := by
    refine isOrderedFace_single (Fin.cons_injective_iff.2 ⟨hga, hg⟩) ?_
    rw [him, hfa]
    refine (MoveSanity.mem_faces_iff_exists_erase hAB ?_ (Finset.subset_erase.2
      ⟨Finset.subset_union_left, Finset.disjoint_right.1 hd hb⟩)).2 ⟨b, hb, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hb), hcard]
    omega
  have hB : (omittingFaces Finset.univ Sᶜ).realization.IsOrderedFace
      fun k => Finsupp.single ((Fin.cons b g : Fin (n + 1) → Fin (n + 2)) k) (1 : ℝ) := by
    refine isOrderedFace_single (Fin.cons_injective_iff.2 ⟨hgb, hg⟩) ?_
    rw [him, hfb, hL]
    refine ((MoveSanity.mem_bistellarFlip_iff_exists_erase hAB ?_).2 ⟨a, ha, rfl⟩).1
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ ha), hcard]
    omega
  have key := hs a ha b hb g hg hgim
  rw [Orientation.restrict_toFun _ _ hB, Orientation.restrict_toFun _ _ hA] at key
  obtain ⟨σ, -, hσ, -, hσ'⟩ := exists_perm_cons hg hga hgb hab
  have h1 := stdSimplexBoundary.orientation_toFun_perm σ
  have h2 := stdSimplexBoundary.orientation_toFun_perm (σ * Equiv.swap 0 1)
  simp only [hσ] at h1
  simp only [hσ'] at h2
  rw [h1, h2, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap Fin.zero_ne_one] at key
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] at key

end Published2.Bistellar.OrientedSanity
