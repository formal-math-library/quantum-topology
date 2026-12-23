/-
Tests for the pentagon and hexagon maps of a commutation.
-/
import Canon.Published3.Grid.CommutationMaps
import Canon.Grid.Moves
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Grid.Swap
import Canon.Published3.Grid.ElementaryMoves

/-!
# Tests for the pentagon and hexagon maps of a commutation

* Commutations: the commuted diagram arises by a commutation of the library, and every commutation
  of two columns is of this form.
* The two identities of the source, for every sign assignment: the pentagon map anticommutes with
  the differentials, and its composite with the one of the opposite direction is chain homotopic, by
  the hexagon map, to minus the identity.
* Values of both maps on grid states of a diagram of the unlink.
-/

namespace Published3

namespace GridCommutation

open _root_.Grid _root_.Grid.Diagram Equiv

variable {n : ℕ} {G : Grid.Diagram n} {k : Type*} [CommRing k]

/-! ### Commutations -/

/-- The column `left` stands to the left of the column `right`. -/
theorem left_lt_right (c : GridCommutation G) : c.left < c.right :=
  Fin.lt_def.2 (by rw [c.right_eq]; omega)

/-- The decorations of the two columns lie on different arcs of the vertical circle. -/
theorem onOneArc (c : GridCommutation G) :
    OnOneArc (G.O c.left) (G.X c.left) (G.O c.right) (G.X c.right) := by
  have h1 := c.O_right
  have h2 := c.X_right
  have h3 := c.O_left
  have h4 := c.X_left
  have h5 := G.O_ne_X c.left
  have h6 := G.O_ne_X c.right
  simp only [OnOneArc, InOpenArc, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
  omega

/-- The commuted diagram arises by a commutation of the library. -/
theorem isCommutation_swapColumns (c : GridCommutation G) :
    G.IsCommutation (Grid.swapColumns G c.left c.right) :=
  Or.inl ⟨c.left, c.right, c.left_lt_right, c.right_eq.le, c.onOneArc, rfl, rfl⟩

/-- Every commutation of two columns can be drawn on the torus with two circles that meet in two
points. -/
theorem exists_swapColumns_eq {G' : Grid.Diagram n} (h : G.IsColumnCommutation G') :
    ∃ c : GridCommutation G, Grid.swapColumns G c.left c.right = G' := by
  obtain ⟨i, j, hij, hji, harc, hO, hX⟩ := h
  obtain ⟨a, b, -, h1, h2, h3, h4⟩ := harc.exists_cut
  exact ⟨⟨i, j, le_antisymm hji (Nat.succ_le_of_lt hij), a, b, h1, h2, h3, h4⟩,
    Grid.Diagram.ext hO.symm hX.symm⟩

/-! ### The identities -/

/-- The pentagon map on a multiple of a grid state. -/
theorem pentagonMap_single (c : GridCommutation G) (T : SignAssignment n) (x : State n)
    (p : MvPolynomial (Fin n) k) :
    c.pentagonMap k T (Finsupp.single x p) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ c.IsPentagon r),
        Finsupp.single r.tgt (MvPolynomial.rename (swap c.left c.right)
          (p * ((((if r.rect.right = c.right then T.sign r else -T.sign r : ℤˣ) : ℤ) :
              MvPolynomial (Fin n) k) *
            ∏ m : Fin n, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
              (pentChain c.right c.left c.a r.rect (m, G.O m)).toNat))) := by
  have h (r : EmptyRectB n) (m : Fin n) : pentChain c.right c.left c.a r.rect (m, G.O m) =
      if m = c.left then if InArc c.a r.rect.top (G.O m) then 1 else 0
      else if m = c.right then if InArc r.rect.bottom c.a (G.O m) then 1 else 0
      else r.rect.chain (m, G.O m) := by
    have hlr : c.left ≠ c.right := fun h => by simpa [h] using c.right_eq
    unfold pentChain arcInd
    grind
  unfold pentagonMap
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, Finset.smul_sum, map_sum, h,
    Finsupp.smul_single, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => Finsupp.mapRange_single (hf := map_zero _)

/-- Over the field with two elements every pentagon counts with the coefficient `1`, whichever sign
assignment is taken. -/
theorem pentagonMap_zmod_two (c : GridCommutation G) (T T' : SignAssignment n) :
    c.pentagonMap (ZMod 2) T = c.pentagonMap (ZMod 2) T' := by
  have hu (u : ℤˣ) : ((u : ℤ) : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [CharTwo.neg_eq]
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | single x p => simp only [pentagonMap_single, hu]

/-- The pentagon map, written on the monomial multiples of the grid states, is the map
`Grid.Diagram.commPent` of the lemma files. -/
theorem pentagonMap_monomialEquiv (c : GridCommutation G) (T : SignAssignment n)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    c.pentagonMap k T (monomialEquiv n k v) =
      monomialEquiv n k (G.commPent k T.sign ∅ c.left c.right c.a v) := by
  have hlr : c.left ≠ c.right := fun h => by
    have := c.right_eq
    rw [← h] at this
    omega
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    have ht : (Finsupp.single (x, m) t : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
        t • Finsupp.single (x, m) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [monomialEquiv_single, pentagonMap_single, ht, map_smul, map_smul, commPent_single,
      map_sum, Finset.smul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r.src = x
    swap
    · rw [if_neg fun h : r.src = x ∧ c.IsPentagon r => h1 h.1, if_neg h1]
    rw [if_pos h1]
    by_cases h2 : c.IsPentagon r
    swap
    · have h3 : ¬ (PentCond c.right c.a r.rect ∧
          ∀ i ∈ (∅ : Finset (Fin n)), pentChain c.right c.left c.a r.rect (i, G.X i) = 0) :=
        fun h => h2 ⟨h.1.1.symm, h.1.2⟩
      rw [if_neg fun h : r.src = x ∧ c.IsPentagon r => h2 h.2, if_neg h3, map_zero, smul_zero]
    have h3 : PentCond c.right c.a r.rect ∧
        ∀ i ∈ (∅ : Finset (Fin n)), pentChain c.right c.left c.a r.rect (i, G.X i) = 0 :=
      ⟨⟨h2.1.symm, h2.2⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    have hsign : ((if r.rect.right = c.right then T.sign r else -T.sign r : ℤˣ) : ℤ) =
        -(sideSign c.right r.rect * ((T.sign r : ℤˣ) : ℤ)) := by
      unfold sideSign
      split_ifs <;> simp
    have hexp : ∀ i, (pentChain c.right c.left c.a r.rect (i, G.O i)).toNat =
        G.chainExponent (pentChain c.right c.left c.a r.rect) i := fun _ => rfl
    rw [if_pos (show r.src = x ∧ c.IsPentagon r from ⟨h1, h2⟩), if_pos h3, monomialEquiv_single,
      Finsupp.smul_single, hsign]
    congr 1
    simp only [hexp]
    rw [prod_X_pow_eq_monomial_fun, ← map_intCast (MvPolynomial.C (σ := Fin n) (R := k)),
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, MvPolynomial.rename_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul]
    congr 2
    ext i
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply, symm_swap]
    rfl

/-- The commutation that leads back from the commuted diagram: the circles `β` and `γ` change
places. -/
def symm (c : GridCommutation G) : GridCommutation (Grid.swapColumns G c.left c.right) where
  left := c.left
  right := c.right
  right_eq := c.right_eq
  a := c.b
  b := c.a
  O_right := by simpa [Grid.swapColumns] using c.O_left
  X_right := by simpa [Grid.swapColumns] using c.X_left
  O_left := by simpa [Grid.swapColumns] using c.O_right
  X_left := by simpa [Grid.swapColumns] using c.X_right

/-- The pentagon map anticommutes with the differentials of the two grid complexes. -/
theorem gridDifferential_pentagonMap (c : GridCommutation G) (T : SignAssignment n)
    (v : State n →₀ MvPolynomial (Fin n) k) :
    (Grid.swapColumns G c.left c.right).gridDifferential k T.sign (c.pentagonMap k T v) +
      c.pentagonMap k T (G.gridDifferential k T.sign v) = 0 := by
  have hS : IsSignFunction k T.sign := Or.inr ⟨T, rfl⟩
  obtain ⟨w, rfl⟩ := (monomialEquiv n k).surjective v
  have h := LinearMap.congr_fun (rectOp_comp_commPent (G' := Grid.swapColumns G c.left c.right)
    (B := ∅) hS c.right_eq.symm rfl rfl c.a) w
  rw [Finset.map_empty] at h
  unfold gridDifferential
  rw [if_pos hS, if_pos hS, pentagonMap_monomialEquiv, ← monomialEquiv_rectOp,
    ← monomialEquiv_rectOp, pentagonMap_monomialEquiv, ← map_add]
  exact (congrArg _ h).trans (map_zero _)

/-- The two points at which the circles `β` and `γ` meet lie in different rows. -/
theorem a_ne_b (c : GridCommutation G) : c.a ≠ c.b := by
  intro h
  have := c.O_right
  rw [h] at this
  simp only [InArc, Fin.lt_def, Fin.le_def] at this
  omega

/-- The 2-chain of a hexagon at the `O`s: it contains neither of the two `O`s that are exchanged,
and the others as the rectangle does. -/
theorem hexChain_apply (c : GridCommutation G) (r : EmptyRectB n) (h : c.IsHexagon r) (i : Fin n) :
    hexChain c.left c.right c.a c.b r.rect (i, G.O i) =
      if i = c.left ∨ i = c.right then 0 else r.rect.chain (i, G.O i) := by
  have hO := c.O_right
  have hO' := c.O_left
  have hr := c.right_eq
  have hlt := c.right.isLt
  have hne := r.rect.left_ne_right
  have hlr : c.left ≠ c.right := fun h => by rw [← h] at hr; omega
  by_cases hi : i = c.left ∨ i = c.right
  · rw [if_pos hi]
    rcases h with ⟨hs, h3, h4⟩ | ⟨hs, h3, h4⟩
    · have hs' : r.rect.right ≠ c.right := fun h => hne (hs.trans h.symm)
      unfold hexChain
      rw [if_neg hs']
      rcases hi with rfl | rfl
      · have e1 : arcInd c.a c.b (G.O c.left) = 0 := if_neg (by
          simp only [InArc, Fin.lt_def, Fin.le_def] at *; omega)
        have e2 : r.rect.chain (c.left, G.O c.left) = 0 := if_neg (by
          simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *; omega)
        simp [colShift, e1, e2]
      · have e1 : arcInd c.a c.b (G.O c.right) = 1 := if_pos hO
        have e2 : r.rect.chain (c.right, G.O c.right) = 1 := if_pos (by
          simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *; omega)
        simp [colShift, e1, e2, hlr.symm]
    · unfold hexChain
      rw [if_pos hs]
      rcases hi with rfl | rfl
      · have e1 : arcInd c.b c.a (G.O c.left) = 1 := if_pos hO'
        have e2 : r.rect.chain (c.left, G.O c.left) = 1 := if_pos (by
          simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *; omega)
        simp [colShift, e1, e2, hlr]
      · have e1 : arcInd c.b c.a (G.O c.right) = 0 := if_neg (by
          simp only [InArc, Fin.lt_def, Fin.le_def] at *; omega)
        have e2 : r.rect.chain (c.right, G.O c.right) = 0 := if_neg (by
          simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *; omega)
        simp [colShift, e1, e2]
  · rw [if_neg hi]
    push Not at hi
    unfold hexChain
    split_ifs <;> simp [colShift, hi.1, hi.2]

/-- The hexagon map, written on the monomial multiples of the grid states, is the map
`Grid.Diagram.hexOp` of the lemma files. -/
theorem hexagonMap_monomialEquiv (c : GridCommutation G) (T : SignAssignment n)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    c.hexagonMap k T (monomialEquiv n k v) =
      monomialEquiv n k (G.hexOp k T.sign ∅ c.left c.right c.a c.b v) := by
  have hlr : c.left ≠ c.right := fun h => by
    have := c.right_eq
    rw [← h] at this
    omega
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    have ht : (Finsupp.single (x, m) t : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
        t • Finsupp.single (x, m) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    unfold hexagonMap hexOp
    rw [monomialEquiv_single, Finsupp.linearCombination_single, ht, map_smul, map_smul,
      weightedChainOp_single, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.sum_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r.src = x
    swap
    · rw [if_neg fun h : r.src = x ∧ c.IsHexagon r => h1 h.1, if_neg h1]
    rw [if_pos h1]
    have hcond : c.IsHexagon r ↔ HexCond c.right c.a c.b r.rect := by
      have hab := c.a_ne_b
      simp only [IsHexagon, HexCond, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hab ⊢
      omega
    by_cases h2 : c.IsHexagon r
    swap
    · rw [if_neg fun h : r.src = x ∧ c.IsHexagon r => h2 h.2, if_neg fun h => h2 (hcond.2 h),
        map_zero, smul_zero]
    rw [if_pos (show r.src = x ∧ c.IsHexagon r from ⟨h1, h2⟩), if_pos (hcond.1 h2)]
    unfold chainTermOn
    rw [if_pos fun i hi => absurd hi (Finset.notMem_empty i)]
    have hexp : ∀ i, G.chainExponent (hexChain c.left c.right c.a c.b r.rect) i =
        if i ∈ ({c.left, c.right}ᶜ : Finset (Fin n)) then (r.rect.chain (i, G.O i)).toNat
          else 0 := by
      intro i
      have hval := c.hexChain_apply r h2 i
      unfold chainExponent
      rw [hval]
      by_cases hi : i = c.left ∨ i = c.right
      · rw [if_pos hi, if_neg (by simpa [or_iff_not_imp_left] using hi)]
        rfl
      · rw [if_neg hi, if_pos (by simpa using hi)]
    have hprod : ∏ m ∈ {c.left, c.right}ᶜ, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
          (r.rect.chain (m, G.O m)).toNat =
        ∏ m, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
          G.chainExponent (hexChain c.left c.right c.a c.b r.rect) m := by
      rw [← Finset.prod_subset (Finset.subset_univ ({c.left, c.right}ᶜ : Finset (Fin n)))
        fun i _ hi => by rw [hexp, if_neg hi, pow_zero]]
      exact Finset.prod_congr rfl fun i hi => by rw [hexp, if_pos hi]
    rw [hprod, prod_X_pow_eq_monomial_fun, ← map_intCast (MvPolynomial.C (σ := Fin n) (R := k)),
      MvPolynomial.C_mul_monomial, mul_one, map_smul, monomialEquiv_single, Finsupp.smul_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, MvPolynomial.monomial_mul,
      MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, smul_eq_mul, mul_one]
    congr 3
    ext i
    rfl

/-- The composite of the pentagon maps from `G` to the commuted diagram and back is chain homotopic
to minus the identity, by the hexagon map: `I + Φ_γβ Φ_βγ + ∂ H + H ∂ = 0`. -/
theorem add_pentagonMap_pentagonMap (c : GridCommutation G) (T : SignAssignment n)
    (v : State n →₀ MvPolynomial (Fin n) k) :
    v + c.symm.pentagonMap k T (c.pentagonMap k T v) +
      G.gridDifferential k T.sign (c.hexagonMap k T v) +
      c.hexagonMap k T (G.gridDifferential k T.sign v) = 0 := by
  have hS : IsSignFunction k T.sign := Or.inr ⟨T, rfl⟩
  obtain ⟨w, rfl⟩ := (monomialEquiv n k).surjective v
  have h := LinearMap.congr_fun (commPent'_comp_commPent (B := ∅) hS c.right_eq.symm c.a_ne_b
    c.O_right c.X_right c.O_left c.X_left) w
  have h' := LinearMap.congr_fun (commPent_of_mul_swap (k := k) (G := G)
    (G' := Grid.swapColumns G c.left c.right) c.right_eq.symm rfl rfl T.sign ∅ c.b)
    (G.commPent k T.sign ∅ c.left c.right c.a w)
  rw [Finset.map_empty] at h'
  unfold gridDifferential
  rw [if_pos hS, pentagonMap_monomialEquiv, pentagonMap_monomialEquiv, hexagonMap_monomialEquiv,
    ← monomialEquiv_rectOp, ← monomialEquiv_rectOp, hexagonMap_monomialEquiv, ← map_add,
    ← map_add, ← map_add]
  refine (congrArg _ ?_).trans (map_zero _)
  change w + (Grid.swapColumns G c.left c.right).commPent k T.sign ∅ c.left c.right c.b
    (G.commPent k T.sign ∅ c.left c.right c.a w) + _ + _ = 0
  rw [h', LinearMap.neg_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
  rw [h]
  abel

/-! ### An example -/

/-- A diagram of the two-component unlink of grid number `4`, with the `X`s on the diagonal and the
components in the columns `0, 1` and `2, 3`. -/
def unlink : Grid.Diagram 4 := ⟨swap 0 1 * swap 2 3, 1, by decide⟩

/-- The commutation of the columns `1` and `2` of the unlink. -/
def unlinkCommutation : GridCommutation unlink where
  left := 1
  right := 2
  right_eq := rfl
  a := 2
  b := 0
  O_right := by decide
  X_right := by decide
  O_left := by decide
  X_left := by decide

/-- Two pentagons of the unlink start at the state that exchanges the circles `1` and `2`. -/
theorem isPentagon_unlink (r : EmptyRectB 4) (h : r.src = swap 1 2) :
    unlinkCommutation.IsPentagon r ↔
      r.rect.left = 1 ∧ r.rect.right = 2 ∨ r.rect.left = 2 ∧ r.rect.right = 3 := by
  have hP : ∀ a b : Fin 4, a ≠ b → (∀ i, InOpenArc a b i → ¬ InOpenArc
      ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b) ((swap 1 2 : Perm (Fin 4)) i)) →
      ((a = 2 ∨ b = 2) ∧ InArc ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b) 2 ↔
        a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 3) := by
    decide
  have he := r.empty
  change (r.rect.left = 2 ∨ r.rect.right = 2) ∧ InArc r.rect.bottom r.rect.top 2 ↔ _
  rw [← r.src_left, ← r.src_right, h] at he ⊢
  exact hP _ _ r.rect.left_ne_right he

/-- The rectangle of the pentagon of the unlink that lies to the left of its side along `β` and `γ`,
between the circles `1` and `2`. -/
def leftRect : EmptyRectB 4 :=
  EmptyRectB.ofCols (swap 1 2) 1 2 (by decide) (by unfold EmptyAt; decide)

/-- The rectangle of the pentagon of the unlink that lies to the right of its side along `β` and
`γ`, between the circles `2` and `3`. -/
def rightRect : EmptyRectB 4 :=
  EmptyRectB.ofCols (swap 1 2) 2 3 (by decide) (by unfold EmptyAt; decide)

/-- Two pentagons of the unlink start at the state that exchanges the circles `1` and `2`.  One lies
to the left of its side along `β` and `γ`, contains the `O` of the column `1`, which stands in the
column `2` of the commuted diagram, and leads to the identity state.  The other one lies to the
right, contains no `O` and leads to a cycle of length three. -/
theorem pentagonMap_unlink (T : SignAssignment 4) :
    unlinkCommutation.pentagonMap ℤ T (Finsupp.single (swap 1 2) 1) =
      Finsupp.single 1 (((T.sign leftRect : ℤ) : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 2) -
        Finsupp.single (swap 1 2 * swap 2 3)
          ((T.sign rightRect : ℤ) : MvPolynomial (Fin 4) ℤ) := by
  -- the numbers of times that the `O`s appear in the pentagon with vertical sides `a` and `b`
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin 4 → Fin 4 → ℕ, ∀ a b m, e a b m =
      (if m = 1 ∧ InArc 0 2 ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then
        if InArc 2 ((swap 1 2 : Perm (Fin 4)) b) ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then
          (1 : ℤ)
        else 0
      else if m = 2 ∧ InArc 2 0 ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then
        if InArc ((swap 1 2 : Perm (Fin 4)) a) 2 ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then 1
        else 0
      else if InArc a b m ∧ InArc ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b)
        ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then 1 else 0).toNat := ⟨_, fun _ _ _ => rfl⟩
  have h1 : ∀ m, e 1 2 m = if m = 1 then 1 else 0 := by simp only [he]; decide
  have h2 : ∀ m, e 2 3 m = 0 := by simp only [he]; decide
  have hP : ∀ a b : Fin 4, (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc
      ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b) ((swap 1 2 : Perm (Fin 4)) i)) ∧
      (a = 2 ∨ b = 2) ∧
        InArc ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b) 2) ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by
    decide
  rw [pentagonMap_single, EmptyRectB.sum_filter_src (swap 1 2) unlinkCommutation.IsPentagon _
    (fun a b => (a = 2 ∨ b = 2) ∧
      InArc ((swap 1 2 : Perm (Fin 4)) a) ((swap 1 2 : Perm (Fin 4)) b) 2)
    (fun a b => Finsupp.single (swap 1 2 * swap a b)
      (MvPolynomial.rename (swap 1 2) (1 * ((if b = 2 then
          colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) a b
        else -colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) a b) *
          ∏ m : Fin 4, (MvPolynomial.X m : MvPolynomial (Fin 4) ℤ) ^ e a b m))))
    (fun _ _ _ _ => Iff.rfl) (fun a b hab h => by
      have hs : (((if b = 2 then T.sign (EmptyRectB.ofCols (swap 1 2) a b hab h) else
          -T.sign (EmptyRectB.ofCols (swap 1 2) a b hab h) : ℤˣ) : ℤ) : MvPolynomial (Fin 4) ℤ) =
          if b = 2 then colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) a b
          else -colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) a b := by
        rw [colSign_ofCols _ _ _ _ _ hab h]
        split_ifs
        · rfl
        · rw [Units.val_neg, Int.cast_neg]
      rw [← hs]
      simp only [he]
      rfl)]
  have e1 : colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) 1 2 =
      ((T.sign leftRect : ℤ) : MvPolynomial (Fin 4) ℤ) := colSign_ofCols _ _ _ _ _ _ _
  have e2 : colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 2) 2 3 =
      ((T.sign rightRect : ℤ) : MvPolynomial (Fin 4) ℤ) := colSign_ofCols _ _ _ _ _ _ _
  simp only [hP, Fin.sum_univ_four]
  simp [h1, h2, e1, e2, sub_eq_add_neg]

/-- The hexagon map on a grid state. -/
theorem hexagonMap_single (c : GridCommutation G) (T : SignAssignment n) (x : State n) :
    c.hexagonMap k T (Finsupp.single x 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ c.IsHexagon r),
        Finsupp.single r.tgt ((((T.sign r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ m ∈ {c.left, c.right}ᶜ, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
            (r.rect.chain (m, G.O m)).toNat) := by
  unfold hexagonMap
  rw [Finsupp.linearCombination_single, one_smul]

/-- The rectangle of the hexagon of the unlink that starts at the state that exchanges the circles
`1` and `3`. -/
def hexagonRect : EmptyRectB 4 :=
  EmptyRectB.ofCols (swap 1 3) 2 3 (by decide) (by unfold EmptyAt; decide)

/-- A single hexagon of the unlink starts at the state that exchanges the circles `1` and `3`.  It
lies to the right of its side along `β` and `γ`, between the circles `2` and `3`. -/
theorem hexagonMap_unlink (T : SignAssignment 4) :
    unlinkCommutation.hexagonMap ℤ T (Finsupp.single (swap 1 3) 1) =
      Finsupp.single (swap 1 3 * swap 2 3)
        ((T.sign hexagonRect : ℤ) : MvPolynomial (Fin 4) ℤ) := by
  have hP : ∀ a b : Fin 4, (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc
      ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b) ((swap 1 3 : Perm (Fin 4)) i)) ∧
      ((a = 2 ∧ InArc ((swap 1 3 : Perm (Fin 4)) a) 0 2 ∧
          InArc ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b) 0) ∨
        b = 2 ∧ InArc ((swap 1 3 : Perm (Fin 4)) a) 2 0 ∧
          InArc ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b) 2)) ↔
      a = 2 ∧ b = 3 := by
    decide
  -- the numbers of times that the `O`s appear in the rectangle with vertical sides `a` and `b`
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin 4 → Fin 4 → ℕ, ∀ a b m, e a b m =
      (if InArc a b m ∧ InArc ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b)
        ((swap 0 1 * swap 2 3 : Perm (Fin 4)) m) then (1 : ℤ) else 0).toNat :=
    ⟨_, fun _ _ _ => rfl⟩
  have h1 : ∀ m ∈ ({1, 2}ᶜ : Finset (Fin 4)), e 2 3 m = 0 := by simp only [he]; decide
  rw [hexagonMap_single, EmptyRectB.sum_filter_src (swap 1 3) unlinkCommutation.IsHexagon _
    (fun a b => (a = 2 ∧ InArc ((swap 1 3 : Perm (Fin 4)) a) 0 2 ∧
          InArc ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b) 0) ∨
        b = 2 ∧ InArc ((swap 1 3 : Perm (Fin 4)) a) 2 0 ∧
          InArc ((swap 1 3 : Perm (Fin 4)) a) ((swap 1 3 : Perm (Fin 4)) b) 2)
    (fun a b => Finsupp.single (swap 1 3 * swap a b)
      (colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 3) a b *
        ∏ m ∈ {1, 2}ᶜ, (MvPolynomial.X m : MvPolynomial (Fin 4) ℤ) ^ e a b m))
    (fun _ _ _ _ => Iff.rfl)
    (fun _ _ hab h => by simp only [he]; rw [colSign_ofCols _ _ _ _ _ hab h]; rfl)]
  have e1 : colSign (MvPolynomial (Fin 4) ℤ) T.sign (swap 1 3) 2 3 =
      ((T.sign hexagonRect : ℤ) : MvPolynomial (Fin 4) ℤ) := colSign_ofCols _ _ _ _ _ _ _
  simp only [hP, Fin.sum_univ_four]
  have h2 : ∏ m ∈ ({1, 2}ᶜ : Finset (Fin 4)),
      (MvPolynomial.X m : MvPolynomial (Fin 4) ℤ) ^ e 2 3 m = 1 :=
    Finset.prod_eq_one fun m hm => by rw [h1 m hm, pow_zero]
  rw [Finset.compl_insert] at h2
  simp [h2, e1]

end GridCommutation

end Published3
