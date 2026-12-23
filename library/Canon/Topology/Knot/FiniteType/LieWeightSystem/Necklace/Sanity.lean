import Canon.Topology.Knot.FiniteType.LieWeightSystem.Necklace

noncomputable section

open JacobiDiagram (HalfEdge)

namespace NecklaceSanity

open JacobiDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X X' : TangleSkeleton} {Y Y' : Type*}

theorem ofPairing_eq (R : Type*) [CommRing R] (E : Finset (HalfEdge X Y))
    (p : HalfEdge X Y → HalfEdge X Y) (D : JacobiDiagram X Y) (hE : D.ends = E)
    (hp : ∀ e ∈ E, D.pair e = p e) : ofPairing R E p = .single D 1 := by
  have h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e := ⟨D, hE, hp⟩
  unfold ofPairing
  rw [dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := h.choose_spec
  apply JacobiDiagram.ext
  · rw [h1, hE]
  · funext e
    by_cases he : e ∈ E
    · rw [h2 e he, hp e he]
    · rw [(h.choose.pair_eq_self e).2 (by rw [h1]; exact he),
        (D.pair_eq_self e).2 (by rw [hE]; exact he)]

theorem transport_eq (R : Type*) [CommRing R] (f : HalfEdge X Y → HalfEdge X' Y')
    (D : JacobiDiagram X Y) (D' : JacobiDiagram X' Y') (hf : Set.InjOn f D.ends)
    (hE : ∀ e, e ∈ D'.ends ↔ ∃ a ∈ D.ends, f a = e)
    (hp : ∀ e ∈ D.ends, D'.pair (f e) = f (D.pair e)) : transport R f D = .single D' 1 := by
  classical
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  unfold transport
  refine ofPairing_eq R _ _ D' (Finset.ext fun e => by rw [Finset.mem_image]; exact hE e)
    fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  have h := Function.invFunOn_pos (f := f) (s := (D.ends : Set (HalfEdge X Y))) ⟨a, ha, rfl⟩
  rw [hf h.1 ha h.2]
  exact hp a ha

/-- Two univalent half-edges `a ≠ b` joined by an edge. -/
def edge [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair e := Equiv.swap_apply_self a b e
  pair_eq_self e := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases h1 : e = a
    · subst h1; simp only [Equiv.swap_apply_left, Ne.symm hab, not_true_eq_false, false_and]
    · by_cases h2 : e = b
      · subst h2; simp only [Equiv.swap_apply_right, hab, not_true_eq_false, and_false]
      · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, not_false_eq_true, h2, and_self]
  inner_mem v k k' h := by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← h] at ha; simp only [HalfEdge.isInner, Bool.true_eq_false] at ha
    · rw [← h] at hb; simp only [HalfEdge.isInner, Bool.true_eq_false] at hb

theorem edge_comm [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : edge a b hab ha hb = edge b a hab.symm hb ha := by
  apply JacobiDiagram.ext
  · exact Finset.pair_comm a b
  · show ⇑(Equiv.swap a b) = ⇑(Equiv.swap b a)
    rw [Equiv.swap_comm]

theorem transport_edge [DecidableEq Y] [DecidableEq Y'] (f : HalfEdge X Y → HalfEdge X' Y')
    (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false) (hb : b.isInner = false)
    (hf : f a ≠ f b) (hfa : (f a).isInner = false) (hfb : (f b).isInner = false) :
    transport ℚ f (edge a b hab ha hb) = .single (edge (f a) (f b) hf hfa hfb) 1 := by
  apply transport_eq
  · intro x hx y hy hxy
    simp only [edge, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact absurd hxy hf | exact absurd hxy.symm hf
  · intro e
    simp only [edge, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    constructor <;> rintro (rfl | rfl) <;> simp
  · intro e he
    simp only [edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp only [edge, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The empty diagram. -/
def emptyDiagram : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self e := by simp only [id_eq, Finset.notMem_empty, not_false_eq_true]
  inner_mem _ _ _ h := by simp only [Finset.notMem_empty] at h

/-- The strut with legs `(a, 0)` and `(b, 1)`. -/
abbrev cstrut {n : ℕ} (a b : Fin n) : JacobiDiagram (.twist 0) (Fin n) :=
  edge (.leg a 0) (.leg b 1) (by simp) rfl rfl

/-- The chord between the feet `(a, s)` and `(b, t)` on `n` strands. -/
abbrev cchord {n : ℕ} (a b : Fin n) (s t : ℕ) (h : (a, s) ≠ (b, t)) :
    JacobiDiagram (.linesCircles n 0) Empty :=
  edge (.foot (.inr a) s) (.foot (.inr b) t) (fun e => h (by cases e; rfl)) rfl rfl

theorem edge_congr [DecidableEq Y] {a a' b b' : HalfEdge X Y} (h1 : a = a') (h2 : b = b')
    (hab : a ≠ b) (ha : a.isInner = false) (hb : b.isInner = false) (hab' : a' ≠ b')
    (ha' : a'.isInner = false) (hb' : b'.isInner = false) :
    edge a b hab ha hb = edge a' b' hab' ha' hb' := by
  subst h1 h2; rfl

/-- Degenerate: with no colours a coloured open diagram has no half-edges (every component must
reach a leg), so `B(0)` is spanned by the empty diagram. Catches a carrier admitting vacuum
components (the boundary-connectedness condition dropped).
Catalogue: qt-def-coloured-open-jacobi-diagrams-string-link-setting. -/
theorem colouredOpenJacobiDiagram_zero_ends (D : ColouredOpenJacobiDiagram 0) :
    D.1.ends = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨e', h1, -⟩ := D.2 e he
  rcases e' with ⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩
  · simp [HalfEdge.isInner] at h1
  · exact y.elim0
  · exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- Characterisation: the AS relation holds in `B(n)`: reversing the cyclic order at a vertex
changes the sign. Catches `B(n)` presented by renaming alone (AS and IHX dropped).
Catalogue: qt-def-coloured-open-jacobi-diagrams-string-link-setting. -/
theorem colouredOpenJacobiSpace_as {n : ℕ} (D D' : ColouredOpenJacobiDiagram n)
    (h : IsAS D.1 D'.1) :
    (Submodule.Quotient.mk (Finsupp.single D 1) : ColouredOpenJacobiSpace ℚ n) =
      -Submodule.Quotient.mk (Finsupp.single D' 1) := by
  rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ?_
  show Relator ℚ true (Finsupp.mapDomain Subtype.val (Finsupp.single D 1 + Finsupp.single D' 1))
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact .as rfl h

/-- A single edge between univalent ends is boundary connected. -/
theorem edge_isBoundaryConnected [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b)
    (ha : a.isInner = false) (hb : b.isInner = false) :
    (edge a b hab ha hb).IsBoundaryConnected := fun e he => by
  refine ⟨e, ?_, .refl⟩
  simp only [edge, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> assumption

/-- The empty diagram is boundary connected. -/
theorem emptyDiagram_isBoundaryConnected :
    (emptyDiagram : JacobiDiagram X Y).IsBoundaryConnected :=
  fun e he => absurd he (Finset.notMem_empty e)

/-- `colouredSymmetrization` of the strut with both legs of colour `1` is the chord on the
strand. -/
theorem colouredSymmetrization_strut_one_colour :
    colouredSymmetrization ℚ 1 (.single (cstrut 0 0) 1) = .single (cchord 0 0 0 1 (by simp)) 1 := by
  have h0 : (cstrut (0 : Fin 1) 0).legIndices 0 = {0, 1} := by
    ext m; simp [legIndices, cstrut, edge]
  have hτ : ∀ τ : ∀ c, Equiv.Perm ((cstrut (0 : Fin 1) 0).legIndices c),
      transport ℚ (attachColoured (cstrut 0 0) τ) (cstrut 0 0) =
        .single (cchord 0 0 0 1 (by simp)) 1 := fun τ => by
    have m0 : 0 ∈ (cstrut (0 : Fin 1) 0).legIndices 0 := by rw [h0]; simp
    have m1 : 1 ∈ (cstrut (0 : Fin 1) 0).legIndices 0 := by rw [h0]; simp
    have hmem : ∀ t ∈ (cstrut (0 : Fin 1) 0).legIndices 0, t = 0 ∨ t = 1 := fun t ht => by
      rw [h0, Finset.mem_insert, Finset.mem_singleton] at ht; exact ht
    have ha : attachColoured (cstrut 0 0) τ (.leg 0 0) =
        .foot (.inr (0 : Fin 1)) (τ 0 ⟨0, m0⟩).1 := by
      simp only [attachColoured, m0, ↓reduceDIte]
    have hb : attachColoured (cstrut 0 0) τ (.leg 0 1) =
        .foot (.inr (0 : Fin 1)) (τ 0 ⟨1, m1⟩).1 := by
      simp only [attachColoured, m1, ↓reduceDIte]
    have hne : (τ 0 ⟨0, m0⟩).1 ≠ (τ 0 ⟨1, m1⟩).1 := fun h => by
      have := (τ 0).injective (Subtype.ext h); simp at this
    have hs := hmem _ (τ 0 ⟨0, m0⟩).2
    have ht := hmem _ (τ 0 ⟨1, m1⟩).2
    refine (transport_edge (attachColoured (cstrut 0 0) τ) (.leg 0 0) (.leg 0 1) _ rfl rfl
      (by rw [ha, hb]; simp [hne]) (by rw [ha]; rfl) (by rw [hb]; rfl)).trans ?_
    congr 1
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] at hne <;>
      simp only [ne_eq, not_true_eq_false] at hne <;> rw [hs] at ha <;> rw [ht] at hb
    · exact edge_congr ha hb _ _ _ _ _ _
    · exact (edge_congr ha hb _ _ _ (by simp) rfl rfl).trans (edge_comm _ _ _ _ _)
  rw [colouredSymmetrization, Finsupp.linearCombination_single, one_smul,
    Finset.sum_congr rfl fun τ _ => hτ τ, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_pi, Fintype.card_perm, Fintype.card_coe, Finset.univ_unique,
    Finset.prod_singleton]
  rw [show ((cstrut (0 : Fin 1) 0).legIndices default).card = 2 by
      rw [show (default : Fin 1) = 0 from rfl, h0]; decide,
    ← Nat.cast_smul_eq_nsmul (R := ℚ), smul_smul]
  norm_num

section Gl

variable (K : Type*) [Field K]

/-- A state of a diagram with two ends `a, c` is a pair of indices. -/
def twoEndsEquiv {κ : Type*} {Z : Type*} [DecidableEq Z] (D : JacobiDiagram (.twist 0) Z)
    (a c : HalfEdge (.twist 0) Z) (hends : D.ends = {a, c}) (hac : a ≠ c) :
    (D.ends → κ) ≃ κ × κ where
  toFun f := (f ⟨a, by simp [hends]⟩, f ⟨c, by simp [hends]⟩)
  invFun p h := if h.1 = a then p.1 else p.2
  left_inv f := funext fun h => by
    have hh : (h : HalfEdge (.twist 0) Z) ∈ ({a, c} : Finset _) := by rw [← hends]; exact h.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hh
    dsimp only
    rcases hh with h1 | h1
    · rw [if_pos h1]; exact congrArg f (Subtype.ext h1.symm)
    · rw [if_neg fun e : (h : HalfEdge (.twist 0) Z) = a => hac (e.symm.trans h1)]
      exact congrArg f (Subtype.ext h1.symm)
  right_inv p := Prod.ext (if_pos rfl) (if_neg hac.symm)

variable {L κ : Type*} [LieRing L] [LieAlgebra K L] [Fintype κ] [DecidableEq κ]

/-- The weight of a state on one edge between two univalent ends. -/
theorem stateWeight_twoEnds {Z : Type*} [DecidableEq Z]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis κ K L) (D : JacobiDiagram (.twist 0) Z) (a c : HalfEdge (.twist 0) Z)
    (hends : D.ends = {a, c}) (hpair : D.pair a = c) (ha : a.isInner = false)
    (hc : c.isInner = false) (f : D.ends → κ) :
    D.stateWeight B hB hBs b f = B (B.dualBasis hB b (f ⟨a, by simp [hends]⟩))
      (B.dualBasis hB b (f ⟨c, by simp [hends]⟩)) := by
  have hca : D.pair c = a := by rw [← hpair, D.pair_pair]
  have hE : D.ends.image (fun h => s(h, D.pair h)) = {s(a, c)} := by
    rw [hends, Finset.image_insert, Finset.image_singleton, hpair, hca, Sym2.eq_swap,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  have hV : D.ends.filter (·.isInner) = ∅ := by
    rw [hends]; simp [Finset.filter_insert, ha, hc]
  dsimp only [JacobiDiagram.stateWeight]
  rw [hE, hV, Finset.image_empty, Finset.prod_empty, mul_one, Finset.prod_singleton,
    Sym2.lift_mk]
  simp only [JacobiDiagram.stateVector, dif_pos (show a ∈ D.ends by simp [hends]),
    dif_pos (show c ∈ D.ends by simp [hends]), Module.Basis.equiv_apply, Equiv.refl_apply]

/-- `ρ_𝔤^{(2)}(strut) = ∑_{x,y} ⟨bˣ, bʸ⟩ b_x ⊗ b_y`. -/
theorem colouredOpenLieWeight_strut (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBs : B.IsSymm) (b : Module.Basis κ K L) :
    (cstrut (0 : Fin 2) 1).colouredOpenLieWeight B hB hBs b = ∑ x, ∑ y,
      B (B.dualBasis hB b x) (B.dualBasis hB b y) •
        PiTensorProduct.tprod K ![SymmetricAlgebra.ι K L (b x), SymmetricAlgebra.ι K L (b y)] := by
  have h0 : (cstrut (0 : Fin 2) 1).legIndices 0 = {0} := by
    ext m; simp [legIndices, cstrut, edge]
  have h1 : (cstrut (0 : Fin 2) 1).legIndices 1 = {1} := by
    ext m; simp [legIndices, cstrut, edge]
  rw [colouredOpenLieWeight, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (twoEndsEquiv (cstrut (0 : Fin 2) 1) _ _ rfl (by simp)) _ _
    fun f => ?_
  rw [stateWeight_twoEnds K B hB hBs b (cstrut (0 : Fin 2) 1) (.leg 0 0) (.leg 1 1) rfl
    (Equiv.swap_apply_left _ _) rfl rfl]
  simp only [twoEndsEquiv, Equiv.coe_fn_mk]
  congr 2
  funext c
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1,
    Finset.prod_singleton] <;> simp [stateVector, cstrut, edge]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The trace form of `𝔤𝔩_N`. -/
abbrev glForm : LinearMap.BilinForm K (Matrix ι ι K) :=
  LieModule.traceForm K (Matrix ι ι K) (ι → K)

theorem glForm_apply (x y : Matrix ι ι K) : glForm K ι x y = Matrix.trace (x * y) := by
  simp [glForm, LieModule.traceForm_apply_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

theorem glForm_nondegenerate : (glForm K ι).Nondegenerate :=
  ⟨fun x hx => Matrix.ext fun i j => by
      simpa [glForm_apply, Matrix.trace_mul_single] using hx (Matrix.single j i 1),
    fun y hy => Matrix.ext fun i j => by
      simpa [glForm_apply, Matrix.trace_single_mul] using hy (Matrix.single j i 1)⟩

theorem glForm_single (i j k l : ι) :
    glForm K ι (Matrix.single i j 1) (Matrix.single k l 1) = if k = j ∧ l = i then 1 else 0 := by
  rw [glForm_apply, Matrix.trace_single_mul]; simp [Matrix.single_apply]

theorem glForm_dualBasis (i j : ι) : (glForm K ι).dualBasis (glForm_nondegenerate K ι)
    (Matrix.stdBasis K ι ι) (i, j) = Matrix.single j i 1 := by
  apply ((glForm K ι).dualBasis (glForm_nondegenerate K ι) (Matrix.stdBasis K ι ι)).repr.injective
  ext ⟨k, l⟩
  rw [Module.Basis.repr_self, LinearMap.BilinForm.dualBasis_repr_apply, Matrix.stdBasis_eq_single,
    glForm_single, Finsupp.single_apply]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]

theorem glForm_pair_sum {M : Type*} [AddCommMonoid M] [Module K M]
    (F : Matrix ι ι K → Matrix ι ι K → M) :
    ∑ x : ι × ι, ∑ y : ι × ι, glForm K ι
        ((glForm K ι).dualBasis (glForm_nondegenerate K ι) (Matrix.stdBasis K ι ι) x)
        ((glForm K ι).dualBasis (glForm_nondegenerate K ι) (Matrix.stdBasis K ι ι) y) •
          F (Matrix.stdBasis K ι ι x) (Matrix.stdBasis K ι ι y) =
      ∑ i, ∑ j, F (Matrix.single i j 1) (Matrix.single j i 1) := by
  simp [Fintype.sum_prod_type, glForm_dualBasis, Matrix.stdBasis_eq_single, glForm_single,
    ite_and, ite_smul]

/-- Test (CDM's recipe on one edge): `ρ_{𝔤𝔩_N}^{(2)}` of the strut with colours `1, 2` is
`∑_{i,j} e_ij ⊗ e_ji`, the Casimir split over the two factors. Catches the legs of every colour
multiplied into every factor (the uncoloured `ρ_{𝔤𝔩_N}` in each factor).
Catalogue: qt-con-the-n-coloured-gln-weight-system-rho-gln-n-b-n-s-gln-n. -/
theorem glColouredOpenLieWeight_strut :
    glColouredOpenLieWeight ι K (cstrut (0 : Fin 2) 1) = ∑ i, ∑ j, PiTensorProduct.tprod K
      ![SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.single i j 1),
        SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.single j i 1)] :=
  (colouredOpenLieWeight_strut K (glForm K ι) (glForm_nondegenerate K ι)
    ⟨LieModule.traceForm_comm K (Matrix ι ι K) (ι → K)⟩ (Matrix.stdBasis K ι ι)).trans
    (glForm_pair_sum K ι fun u v => PiTensorProduct.tprod K
      ![SymmetricAlgebra.ι K (Matrix ι ι K) u, SymmetricAlgebra.ι K (Matrix ι ι K) v])

/-- Degenerate: `ρ_{𝔤𝔩_N}^{(n)}` of the empty diagram is `1 = 1 ⊗ ⋯ ⊗ 1`. Catches an empty
contraction read as `0`.
Catalogue: qt-con-the-n-coloured-gln-weight-system-rho-gln-n-b-n-s-gln-n. -/
theorem glColouredOpenLieWeight_empty (n : ℕ) :
    glColouredOpenLieWeight ι K (emptyDiagram : JacobiDiagram (.twist 0) (Fin n)) = 1 := by
  have : IsEmpty (emptyDiagram : JacobiDiagram (.twist 0) (Fin n)).ends :=
    ⟨fun x => Finset.notMem_empty _ x.2⟩
  simp only [glColouredOpenLieWeight, colouredOpenLieWeight]
  rw [Fintype.sum_unique]
  simp [stateWeight, legIndices, emptyDiagram, PiTensorProduct.one_def]
  rfl

end Gl

/-- Characterisation: a necklace is a word up to rotation: `x_{213} = x_{132}`. Catches words
kept as lists (no rotation).
Catalogue: qt-def-necklace-invariant-theory-of-gln. -/
theorem necklace_rotate :
    (([1, 0, 2] : List (Fin 3)) : Necklace 3) = (([0, 2, 1] : List (Fin 3)) : Necklace 3) := by
  decide

/-- `x_{123} ≠ x_{132}`: the circle is oriented, and a necklace is not a multiset of
beads. Catches necklaces as multisets (or up to reflection).
Catalogue: qt-def-necklace-invariant-theory-of-gln. -/
theorem necklace_orientation :
    (([0, 1, 2] : List (Fin 3)) : Necklace 3) ≠ (([0, 2, 1] : List (Fin 3)) : Necklace 3) := by
  decide

/-- Degenerate (the bead-less necklace is a necklace): with no colours the
bead-less necklace is the only necklace. Catches a carrier with no bead-less necklace or with
necklaces not built from beads.
Catalogue: qt-def-necklace-invariant-theory-of-gln. -/
theorem necklace_zero (x : Necklace 0) : x = Cycle.nil :=
  Cycle.induction_on x rfl fun a _ _ => a.elim0

section Element

variable (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K]

/-- Degenerate: the necklace without beads (CDM's `x`) gives `N = tr 1`. Catches the empty
necklace sent to `1`.
Catalogue: qt-con-necklace-element. -/
theorem element_nil (n : ℕ) : Necklace.element ι K (↑([] : List (Fin n))) =
    (Fintype.card ι : PiTensorProduct K fun _ : Fin n => SymmetricAlgebra K (Matrix ι ι K)) := by
  show Matrix.trace ((([] : List (Fin n)).map (Necklace.colourMatrix ι K)).prod) = _
  simp [Matrix.trace_one]

end Element

/-- `S(𝔤𝔩₂)^{⊗3} → ℚ`, the entry `(a c, b c)` of the matrix in the factor `c`. -/
def evalEntry (a b : Fin 3 → Fin 2) :
    (PiTensorProduct ℚ fun _ : Fin 3 => SymmetricAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) →+* ℚ :=
  (PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap fun c =>
      (SymmetricAlgebra.lift (Matrix.entryLinearMap ℚ ℚ (a c) (b c))).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])).toRingHom

theorem evalEntry_colourMatrix (a b : Fin 3 → Fin 2) (c : Fin 3) (i j : Fin 2) :
    evalEntry a b (Necklace.colourMatrix (Fin 2) ℚ c i j) = Matrix.single (a c) (b c) 1 i j := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap fun c =>
      (SymmetricAlgebra.lift (Matrix.entryLinearMap ℚ ℚ (a c) (b c))).toLinearMap)
    (PiTensorProduct.tprod ℚ (MonoidHom.mulSingle _ c
      (SymmetricAlgebra.ι ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.single i j 1)))) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_eq_single c fun d hd => by
      simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hd]]
  simp [MonoidHom.mulSingle_apply, SymmetricAlgebra.lift_ι_apply, Matrix.single_apply, eq_comm]

theorem evalEntry_element (a b : Fin 3 → Fin 2) (l : List (Fin 3)) :
    evalEntry a b (Necklace.element (Fin 2) ℚ (l : Cycle (Fin 3))) =
      ((l.map fun c => Matrix.single (a c) (b c) (1 : ℚ)).prod).trace := by
  have hmap : ((l.map (Necklace.colourMatrix (Fin 2) ℚ)).prod).map (evalEntry a b) =
      (l.map fun c => Matrix.single (a c) (b c) (1 : ℚ)).prod := by
    induction l with
    | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      ext i j
      exact evalEntry_colourMatrix a b c i j
  rw [← hmap]
  exact AddMonoidHom.map_trace (evalEntry a b) _

/-- Test (CDM p. 197): `x_{123} = ∑ e_ij ⊗ e_jk ⊗ e_ki` evaluated at the entries
`(1,2), (2,1), (1,1)` of the three factors is `tr(e₁₂ e₂₁ e₁₁) = 1`. Catches the transposed
matrix units `e_ji` on the beads.
Catalogue: qt-con-necklace-element. -/
theorem element_123_eval :
    evalEntry ![0, 1, 0] ![1, 0, 0] (Necklace.element (Fin 2) ℚ (Cycle.ofList [0, 1, 2])) = 1 := by
  rw [evalEntry_element]
  simp [Matrix.single_mul_single_same, Matrix.trace_single_eq_same]

/-- Test (CDM p. 197): `x_{132} = ∑ e_jk ⊗ e_ij ⊗ e_ki` at the same entries is
`tr(e₁₂ e₁₁ e₂₁) = 0`. Catches the reading of the beads against the orientation.
Catalogue: qt-con-necklace-element. -/
theorem element_132_eval :
    evalEntry ![0, 1, 0] ![1, 0, 0] (Necklace.element (Fin 2) ℚ (Cycle.ofList [0, 2, 1])) = 0 := by
  rw [evalEntry_element]
  simp [Matrix.single_mul_single_of_ne]

/-- `x_{123}` and `x_{132}` are distinct necklace elements of
`S(𝔤𝔩₂)^{⊗3}`. Catches necklace elements invariant under reversing the necklace.
Catalogue: qt-con-necklace-element. -/
theorem element_123_ne_132 :
    Necklace.element (Fin 2) ℚ (Cycle.ofList [0, 1, 2] : Cycle (Fin 3)) ≠
      Necklace.element (Fin 2) ℚ (Cycle.ofList [0, 2, 1]) :=
  fun h => one_ne_zero ((element_123_eval.symm.trans (congrArg _ h)).trans element_132_eval)

/-- The tripod with legs coloured `1, 2, 3` in the order of its slots. -/
abbrev tripod3 : JacobiDiagram (.twist 0) (Fin 3) := JacobiDiagram.tripod id

theorem tripod3_innerVertices : tripod3.innerVertices = {0} := by decide +kernel

theorem tripod3_curves_pos :
    (tripod3.resolutionCurves ∅).card = 1 ∧
      (tripod3.resolutionCurves ∅).image Prod.snd = {Cycle.ofList [0, 1, 2]} := by decide +kernel

theorem tripod3_curves_neg :
    (tripod3.resolutionCurves {0}).card = 1 ∧
      (tripod3.resolutionCurves {0}).image Prod.snd = {Cycle.ofList [0, 2, 1]} := by decide +kernel

theorem prod_X_of_card_one {α : Type*} {n : ℕ} [DecidableEq α] {s : Finset (α × Necklace n)}
    {x : Necklace n} (h : s.card = 1 ∧ s.image Prod.snd = {x}) :
    ∏ c ∈ s, (MvPolynomial.X c.2 : MvPolynomial (Necklace n) ℚ) = MvPolynomial.X x := by
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h.1
  have h2 := h.2
  rw [Finset.image_singleton, Finset.singleton_inj] at h2
  rw [Finset.prod_singleton, h2]

/-- Test (CDM's recipe on the tripod): `ρ^{(3)}` of the tripod coloured `1, 2, 3` is
`x_{123} - x_{132}`: the positive resolution is one curve meeting the legs in the cyclic order of
the slots, the negative one in the reverse order. Catches the two resolutions interchanged and the
sign `(-1)^{|S|}` dropped.
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem necklaceWeight_tripod :
    tripod3.necklaceWeight ℚ =
      MvPolynomial.X (Cycle.ofList [0, 1, 2]) - MvPolynomial.X (Cycle.ofList [0, 2, 1]) := by
  rw [necklaceWeight, tripod3_innerVertices,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
    prod_X_of_card_one tripod3_curves_pos, prod_X_of_card_one tripod3_curves_neg]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one, neg_one_mul]
  ring

/-- Degenerate: `ρ^{(n)}` of the empty diagram is `1` (one resolution, no curve). Catches a
weight counting the empty resolution as a circle `x`.
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem necklaceWeight_empty (n : ℕ) :
    (emptyDiagram : JacobiDiagram (.twist 0) (Fin n)).necklaceWeight ℚ = 1 := by
  simp [necklaceWeight, innerVertices, resolutionCurves, emptyDiagram]

/-- The slots of the tripod are half-edges of it. -/
theorem tripod3_mem_inner (k : Fin 3) : HalfEdge.inner 0 k ∈ tripod3.ends := by
  fin_cases k <;> decide +kernel

/-- The legs of the tripod are half-edges of it. -/
theorem tripod3_mem_leg (k : Fin 3) : HalfEdge.leg k (k : ℕ) ∈ tripod3.ends := by
  fin_cases k <;> decide +kernel

/-- The half-edges of the tripod, three slots and three legs. -/
def tripod3EndsEquiv : tripod3.ends ≃ Fin 3 ⊕ Fin 3 where
  toFun h := match h.1 with
    | .inner _ k => .inl k
    | .leg c _ => .inr c
    | _ => .inl 0
  invFun := Sum.elim (fun k => ⟨_, tripod3_mem_inner k⟩) fun k => ⟨_, tripod3_mem_leg k⟩
  left_inv := by
    intro h
    revert h
    decide +kernel
  right_inv := by
    intro s
    revert s
    decide +kernel

/-- The three edges of the tripod, slot `k` to leg `k`. -/
theorem tripod3_edges :
    tripod3.ends.image (fun h => s(h, tripod3.pair h)) =
      {s(.inner 0 0, .leg 0 0), s(.inner 0 1, .leg 1 1), s(.inner 0 2, .leg 2 2)} := by
  decide +kernel

/-- The trivalent half-edges of the tripod. -/
theorem tripod3_filter_inner :
    tripod3.ends.filter (·.isInner) = {.inner 0 0, .inner 0 1, .inner 0 2} := by
  decide +kernel

/-- The tripod has one leg of each colour, leg `c` of colour `c`. -/
theorem tripod3_legIndices (c : Fin 3) : tripod3.legIndices c = {(c : ℕ)} := by
  ext m
  fin_cases c <;> simp only [legIndices, JacobiDiagram.tripod, Fin.isValue, id_eq, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Finset.mem_preimage, Finset.mem_insert, eq_comm, reduceCtorEq,
    HalfEdge.leg.injEq, true_and, zero_ne_one, one_ne_zero, false_and, Finset.mem_singleton,
    Fin.reduceEq, or_self, or_false, false_or]

section Tri

variable (K : Type*) [Field K] {L κ : Type*} [LieRing L] [LieAlgebra K L] [Fintype κ]
  [DecidableEq κ]

/-- The states of `tripod3`, the indices on its three slots and on its three legs. -/
def tripod3StateEquiv : (tripod3.ends → κ) ≃ (Fin 3 → κ) × (Fin 3 → κ) :=
  (Equiv.arrowCongr tripod3EndsEquiv (Equiv.refl κ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- `ρ_𝔤^{(3)}` of the tripod as a sum over the indices on the slots and on the legs. -/
theorem colouredOpenLieWeight_tripod (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBs : B.IsSymm) (b : Module.Basis κ K L) :
    tripod3.colouredOpenLieWeight B hB hBs b = ∑ y : Fin 3 → κ, ∑ z : Fin 3 → κ,
      ((∏ k, B (B.dualBasis hB b (y k)) (B.dualBasis hB b (z k))) *
        -B ⁅b (y 0), b (y 1)⁆ (b (y 2))) •
        PiTensorProduct.tprod K fun c => SymmetricAlgebra.ι K L (b (z c)) := by
  rw [colouredOpenLieWeight, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv tripod3StateEquiv _ _ fun f => ?_
  congr 1
  · dsimp only [JacobiDiagram.stateWeight]
    rw [tripod3_edges, tripod3_filter_inner, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.image_insert,
      Finset.image_insert, Finset.image_singleton, Fin.prod_univ_three]
    have h0 : HalfEdge.leg (0 : Fin 3) 0 ∈ tripod3.ends := tripod3_mem_leg 0
    have h1 : HalfEdge.leg (1 : Fin 3) 1 ∈ tripod3.ends := tripod3_mem_leg 1
    have h2 : HalfEdge.leg (2 : Fin 3) 2 ∈ tripod3.ends := tripod3_mem_leg 2
    simp only [Sym2.lift_mk, stateVector, dif_pos (tripod3_mem_inner _), dif_pos h0, dif_pos h1,
      dif_pos h2, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.prod_singleton,
      dif_pos (tripod3_mem_inner 0), dif_pos (tripod3_mem_inner 1), dif_pos (tripod3_mem_inner 2),
      ← mul_assoc]
    rfl
  · congr 1
    funext c
    rw [tripod3_legIndices, Finset.prod_singleton, stateVector, dif_pos (tripod3_mem_leg c)]
    rfl

end Tri

section GlTri

variable (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The trace form on the dual matrix units, `⟨e_ji, e_lk⟩ = δ_{(k,l),(j,i)}`. -/
theorem glForm_dualBasis_dualBasis (x y : ι × ι) :
    glForm K ι ((glForm K ι).dualBasis (glForm_nondegenerate K ι) (Matrix.stdBasis K ι ι) x)
      ((glForm K ι).dualBasis (glForm_nondegenerate K ι) (Matrix.stdBasis K ι ι) y) =
      if y = x.swap then 1 else 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  rw [glForm_dualBasis, glForm_dualBasis, glForm_single, Prod.swap_prod_mk]
  exact if_congr (by rw [Prod.mk.injEq]; exact and_comm) rfl rfl

/-- A sum against a product of Kronecker deltas. -/
theorem sum_prod_delta {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M] [Module K M]
    (w : Fin 3 → κ) (c : K) (F : (Fin 3 → κ) → M) :
    ∑ z : Fin 3 → κ, ((∏ k, if z k = w k then (1 : K) else 0) * c) • F z = c • F w := by
  rw [Fintype.sum_eq_single w fun z hz => ?_]
  · simp only [if_true, Finset.prod_const_one, one_mul]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk), zero_mul, zero_smul]

/-- A triple as a function on `Fin 3`. -/
def fin3Equiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun y := (y 0, y 1, y 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv y := funext fun k => by fin_cases k <;> rfl
  right_inv _ := rfl

/-- A sum over `Fin 3 → α` as a triple sum. -/
theorem sum_fin3 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ y, F y = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [← (fin3Equiv α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- A family on `Fin 3` written as a vector. -/
theorem tprod_fin3 {A : Type*} [AddCommMonoid A] [Module K A] (f : Fin 3 → A) :
    PiTensorProduct.tprod K f = PiTensorProduct.tprod K ![f 0, f 1, f 2] :=
  congrArg _ (funext fun k => by fin_cases k <;> rfl)

/-- The product of three single factors in the order `1, 2, 3`. -/
theorem singleAlgHom_012 {A : Type*} [CommSemiring A] [Algebra K A] (x y z : A) :
    PiTensorProduct.singleAlgHom (R := K) (A := fun _ : Fin 3 => A) 0 x *
      (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 3 => A) 1 y *
        PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 3 => A) 2 z) =
      PiTensorProduct.tprod K ![x, y, z] := by
  simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext c
  fin_cases c <;> simp only [Fin.isValue, MonoidHom.mulSingle_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Pi.mul_apply, Pi.mulSingle_eq_same, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Pi.mulSingle_eq_of_ne, Fin.reduceEq, mul_one, one_mul, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The product of three single factors in the order `1, 3, 2`. -/
theorem singleAlgHom_021 {A : Type*} [CommSemiring A] [Algebra K A] (x y z : A) :
    PiTensorProduct.singleAlgHom (R := K) (A := fun _ : Fin 3 => A) 0 x *
      (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 3 => A) 2 y *
        PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 3 => A) 1 z) =
      PiTensorProduct.tprod K ![x, z, y] := by
  simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext c
  fin_cases c <;> simp only [Fin.isValue, MonoidHom.mulSingle_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Pi.mul_apply, Pi.mulSingle_eq_same, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Pi.mulSingle_eq_of_ne, Fin.reduceEq, mul_one, one_mul, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- `tr(e_ab e_cd e_ef) = δ_bc δ_de δ_fa`. -/
theorem trace_single_three (a b c d e f : ι) :
    Matrix.trace (Matrix.single a b (1 : K) * Matrix.single c d 1 * Matrix.single e f 1) =
      if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  by_cases hbc : b = c
  · subst hbc
    by_cases hde : d = e
    · subst hde
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, one_mul]
      by_cases hfa : f = a
      · subst hfa
        rw [Matrix.trace_single_eq_same, if_pos ⟨rfl, rfl, rfl⟩]
      · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hfa), if_neg fun h => hfa h.2.2]
    · rw [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne (h := hde),
        Matrix.trace_zero, if_neg fun h => hde h.2.1]
  · rw [Matrix.single_mul_single_of_ne (h := hbc), zero_mul, Matrix.trace_zero,
      if_neg fun h => hbc h.1]

/-- `ρ_{𝔤𝔩_N}^{(3)}` of the tripod, each leg carrying the transpose of its slot's unit. -/
theorem glColouredOpenLieWeight_tripod_sum :
    glColouredOpenLieWeight ι K tripod3 = ∑ y : Fin 3 → ι × ι,
      (-glForm K ι ⁅Matrix.stdBasis K ι ι (y 0), Matrix.stdBasis K ι ι (y 1)⁆
        (Matrix.stdBasis K ι ι (y 2))) •
        PiTensorProduct.tprod K fun c =>
          SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y c).swap) := by
  refine (colouredOpenLieWeight_tripod K (glForm K ι) (glForm_nondegenerate K ι)
    ⟨LieModule.traceForm_comm K (Matrix ι ι K) (ι → K)⟩ (Matrix.stdBasis K ι ι)).trans
    (Finset.sum_congr rfl fun y _ => ?_)
  simp only [glForm_dualBasis_dualBasis]
  exact sum_prod_delta K (fun k => (y k).swap) _ fun z => PiTensorProduct.tprod K fun c =>
    SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (z c))

/-- The necklace element of a word is the trace of its product of matrices. -/
theorem element_ofList {n : ℕ} (l : List (Fin n)) :
    Necklace.element ι K (l : Cycle (Fin n)) =
      ((l.map (Necklace.colourMatrix ι K)).prod).trace := rfl

/-- The `tr(x₀ x₁ x₂)` part of the tripod's state sum is `x_{132}`. -/
theorem sum_trace_x132 :
    ∑ y : Fin 3 → ι × ι, Matrix.trace (Matrix.stdBasis K ι ι (y 0) * Matrix.stdBasis K ι ι (y 1) *
        Matrix.stdBasis K ι ι (y 2)) •
        PiTensorProduct.tprod K (fun c =>
          SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y c).swap)) =
      Necklace.element ι K (Cycle.ofList [0, 2, 1]) := by
  rw [sum_fin3]
  simp_rw [show ∀ y : Fin 3 → ι × ι, (PiTensorProduct.tprod K fun c =>
      SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y c).swap)) =
      PiTensorProduct.tprod K
        ![SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 0).swap),
        SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 1).swap),
        SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 2).swap)] from
    fun y => tprod_fin3 K _]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.swap_prod_mk,
    Matrix.stdBasis_eq_single, trace_single_three]
  simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [element_ofList]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Necklace.colourMatrix, Matrix.of_apply,
    singleAlgHom_021]
  exact Finset.sum_comm

/-- The `tr(x₁ x₀ x₂)` part of the tripod's state sum is `x_{123}`. -/
theorem sum_trace_x123 :
    ∑ y : Fin 3 → ι × ι, Matrix.trace (Matrix.stdBasis K ι ι (y 1) * Matrix.stdBasis K ι ι (y 0) *
        Matrix.stdBasis K ι ι (y 2)) •
        PiTensorProduct.tprod K (fun c =>
          SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y c).swap)) =
      Necklace.element ι K (Cycle.ofList [0, 1, 2]) := by
  rw [sum_fin3]
  simp_rw [show ∀ y : Fin 3 → ι × ι, (PiTensorProduct.tprod K fun c =>
      SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y c).swap)) =
      PiTensorProduct.tprod K
        ![SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 0).swap),
        SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 1).swap),
        SymmetricAlgebra.ι K (Matrix ι ι K) (Matrix.stdBasis K ι ι (y 2).swap)] from
    fun y => tprod_fin3 K _]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.swap_prod_mk,
    Matrix.stdBasis_eq_single, trace_single_three]
  simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [element_ofList]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Necklace.colourMatrix, Matrix.of_apply,
    singleAlgHom_012]
  exact Finset.sum_comm

/-- `−tr([A, B] C) = tr(BAC) − tr(ABC)`. -/
theorem neg_glForm_lie (A B C : Matrix ι ι K) :
    -glForm K ι ⁅A, B⁆ C = Matrix.trace (B * A * C) - Matrix.trace (A * B * C) := by
  rw [glForm_apply, Ring.lie_def, sub_mul, Matrix.trace_sub, neg_sub]

/-- `prod_X_of_card_one` over any commutative ring. -/
theorem prod_X_of_card_one_ring (R : Type*) [CommRing R] {α : Type*} {n : ℕ} [DecidableEq α]
    {s : Finset (α × Necklace n)} {x : Necklace n} (h : s.card = 1 ∧ s.image Prod.snd = {x}) :
    ∏ c ∈ s, (MvPolynomial.X c.2 : MvPolynomial (Necklace n) R) = MvPolynomial.X x := by
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h.1
  have h2 := h.2
  rw [Finset.image_singleton, Finset.singleton_inj] at h2
  rw [Finset.prod_singleton, h2]

/-- `necklaceWeight_tripod` over any commutative ring. -/
theorem necklaceWeight_tripod_ring (R : Type*) [CommRing R] :
    tripod3.necklaceWeight R =
      MvPolynomial.X (Cycle.ofList [0, 1, 2]) - MvPolynomial.X (Cycle.ofList [0, 2, 1]) := by
  rw [necklaceWeight, tripod3_innerVertices,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
    prod_X_of_card_one_ring R tripod3_curves_pos, prod_X_of_card_one_ring R tripod3_curves_neg,
    Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one, neg_one_mul,
    sub_eq_add_neg]

/-- Test (the characterisation at the tripod; CDM p. 197): under `X c ↦` the necklace
element of `c`, `ρ^{(3)}` of the tripod coloured `1, 2, 3` is `ρ_{𝔤𝔩_N}^{(3)}` of it, for every `N`:
both are `x_{123} - x_{132}`. Ties the direction of the curves and the sign of the resolutions to
the vertex tensor `−⟨[x₀, x₁], x₂⟩`. Catches the two resolutions interchanged, the sign `(-1)^{|S|}`
dropped and the beads read against the direction of travel.
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem necklaceWeight_tripod_aeval_element :
    MvPolynomial.aeval (Necklace.element ι K)
        ((JacobiDiagram.tripod (id : Fin 3 → Fin 3)).necklaceWeight K) =
      glColouredOpenLieWeight ι K (JacobiDiagram.tripod (id : Fin 3 → Fin 3)) := by
  rw [necklaceWeight_tripod_ring, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    glColouredOpenLieWeight_tripod_sum, ← sum_trace_x123, ← sum_trace_x132,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [neg_glForm_lie, sub_smul]

end GlTri

/-- Characterisation: every step of a resolution curve flips the half-point's flag,
arriving after leaving and leaving after arriving; so `resolutionStep` has no fixed point.
Catches a step that stays at a leg (no turning back) or runs on along an edge.
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem resolutionStep_snd {n : ℕ} (D : JacobiDiagram (.twist 0) (Fin n)) (S : Finset ℕ)
    (p : HalfEdge (.twist 0) (Fin n) × Bool) : (D.resolutionStep S p).2 = !p.2 := by
  obtain ⟨h, b⟩ := p
  cases b
  · cases h <;> rfl
  · rfl

/-- Characterisation: `resolutionStep D S` is injective, so (with
`resolutionStep_mem`) it permutes the half-points `D.ends × Bool` and the curves of
`resolutionCurves` are its cycles. Catches a turn at a trivalent vertex by a slot depending on the
slot of arrival (two arrivals leaving by one slot).
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem resolutionStep_injective {n : ℕ} (D : JacobiDiagram (.twist 0) (Fin n)) (S : Finset ℕ) :
    Function.Injective (D.resolutionStep S) := by
  rintro ⟨h, b⟩ ⟨h', b'⟩ e
  have hb : b = b' := by
    have := congrArg Prod.snd e
    rw [resolutionStep_snd, resolutionStep_snd] at this
    exact Bool.not_inj this
  subst hb
  cases b
  · rcases h with ⟨v, k⟩ | ⟨c, m⟩ | ⟨j, t⟩ <;> rcases h' with ⟨v', k'⟩ | ⟨c', m'⟩ | ⟨j', t'⟩ <;>
      simp only [resolutionStep, Fin.isValue, Prod.mk.injEq, HalfEdge.inner.injEq,
        HalfEdge.leg.injEq, HalfEdge.foot.injEq, reduceCtorEq, and_true] at e ⊢
    all_goals first
      | exact e
      | (obtain ⟨rfl, h2⟩ := e; exact ⟨rfl, add_right_cancel h2⟩)
  · have := congrArg Prod.fst e
    simp only [resolutionStep] at this
    rw [← D.pair_pair h, this, D.pair_pair]

/-- Characterisation: `resolutionStep D S` sends the half-points of `D` to
half-points of `D`. Catches a step leaving the diagram (a slot of a vertex not in it).
Catalogue: qt-con-the-necklace-weight-system-rho-n-for-a-coloured-b-diagram-di. -/
theorem resolutionStep_mem {n : ℕ} (D : JacobiDiagram (.twist 0) (Fin n)) (S : Finset ℕ)
    (p : HalfEdge (.twist 0) (Fin n) × Bool) (hp : p.1 ∈ D.ends) :
    (D.resolutionStep S p).1 ∈ D.ends := by
  obtain ⟨h, b⟩ := p
  cases b
  · rcases h with ⟨v, k⟩ | ⟨c, m⟩ | ⟨j, t⟩
    · exact D.inner_mem v k _ hp
    · exact hp
    · exact hp
  · by_contra hc
    have h1 := (D.pair_eq_self (D.pair h)).2 hc
    rw [D.pair_pair] at h1
    exact (D.pair_eq_self h).1 h1.symm hp

/-! ### The space `B(n)`: diagrams without legs, and the antisymmetry relation -/

/-- The theta graph: the trivalent vertices `0` and `1` joined by three edges. It has no leg. -/
def thetaDiagram : JacobiDiagram (.twist 0) (Fin 0) where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair := fun e => match e with
    | .inner 0 k => .inner 1 k
    | .inner 1 k => .inner 0 k
    | e => e
  pair_pair := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp
    · fin_cases k <;> simp
    · simp
    · exact y.elim0
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  inner_mem := by
    rintro (_ | _ | v) k k' hk
    · fin_cases k' <;> simp
    · fin_cases k' <;> simp
    · simp at hk

/-- A diagram with a component that reaches no leg is not a coloured open Jacobi diagram: none
of them is the theta graph. -/
theorem colouredOpenJacobiDiagram_ne_thetaDiagram :
    ∀ D : ColouredOpenJacobiDiagram 0, D.1 ≠ thetaDiagram := by
  intro D h
  have h0 := colouredOpenJacobiDiagram_zero_ends D
  rw [h] at h0
  exact Finset.insert_ne_empty _ _ h0

/-- The lollipop with one colour: a trivalent vertex which carries a loop and is joined by an edge
to a leg. The half-edge `inner 0 0` is paired with the leg, and `inner 0 1` with `inner 0 2`. -/
def lollipopDiagram : JacobiDiagram (.twist 0) (Fin 1) where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .leg 0 0}
  pair := fun e => match e with
    | .inner 0 k => if k = 0 then .leg 0 0 else .inner 0 (-k)
    | .leg _ 0 => .inner 0 0
    | e => e
  pair_pair := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | m⟩ | ⟨j, t⟩)
    · fin_cases k <;> rfl
    · rfl
    · fin_cases y
      rfl
    · rfl
    · rfl
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | m⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp <;> decide
    · simp
    · fin_cases y
      simp
    · simp
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  inner_mem := by
    rintro (_ | v) k k' hk
    · fin_cases k' <;> simp
    · simp at hk

/-- Every half-edge of the lollipop is joined to its leg. -/
theorem lollipopDiagram_isBoundaryConnected : lollipopDiagram.IsBoundaryConnected := by
  intro e he
  refine ⟨.leg 0 0, rfl, ?_⟩
  have hstep : ∀ k : Fin 3, Relation.ReflTransGen (fun a b => b = lollipopDiagram.pair a ∨
      ∃ v k k', a = HalfEdge.inner v k ∧ b = .inner v k') (.inner 0 k) (.leg 0 0) := fun k =>
    Relation.ReflTransGen.head (Or.inr ⟨0, k, 0, rfl, rfl⟩)
      (Relation.ReflTransGen.single (Or.inl rfl))
  change e ∈ ({.inner 0 0, .inner 0 1, .inner 0 2, .leg 0 0} :
    Finset (HalfEdge (.twist 0) (Fin 1))) at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hstep 0
  · exact hstep 1
  · exact hstep 2
  · exact .refl

/-- Reversing the cyclic order at the vertex of the lollipop exchanges the two ends of its loop,
and gives the lollipop again. -/
theorem isAS_lollipopDiagram : IsAS lollipopDiagram lollipopDiagram := by
  have e1 : lollipopDiagram.pair (.inner 0 1) = .inner 0 2 := rfl
  have e2 : lollipopDiagram.pair (.inner 0 2) = .inner 0 1 := rfl
  have hrel : ∀ inst : DecidableEq (HalfEdge (.twist 0) (Fin 1)),
      IsRelabel (@Equiv.swap _ inst (.inner 0 1) (.inner 0 2)) lollipopDiagram
        lollipopDiagram := by
    intro inst e
    by_cases h1 : e = .inner 0 1
    · subst h1
      rw [Equiv.swap_apply_left, e1, e2, Equiv.swap_apply_right]
    by_cases h2 : e = .inner 0 2
    · subst h2
      rw [Equiv.swap_apply_right, e1, e2, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have q1 : lollipopDiagram.pair e ≠ .inner 0 1 := fun h =>
      h2 ((lollipopDiagram.pair_pair e).symm.trans ((congrArg lollipopDiagram.pair h).trans e1))
    have q2 : lollipopDiagram.pair e ≠ .inner 0 2 := fun h =>
      h1 ((lollipopDiagram.pair_pair e).symm.trans ((congrArg lollipopDiagram.pair h).trans e2))
    rw [Equiv.swap_apply_of_ne_of_ne q1 q2]
  exact ⟨0, Finset.mem_insert_self _ _, hrel _⟩

/-- The lollipop as a coloured open Jacobi diagram with one colour. -/
def lollipop : ColouredOpenJacobiDiagram 1 :=
  ⟨lollipopDiagram, lollipopDiagram_isBoundaryConnected⟩

/-- The class of the lollipop in `B(1)`. -/
def lollipopClass : ColouredOpenJacobiSpace ℚ 1 :=
  Submodule.Quotient.mk (Finsupp.single lollipop 1)

/-- Twice the lollipop is a combination of the relations of `B(1)`: it is the antisymmetry
relation at its vertex. -/
theorem colouredOpenJacobiSpace_two_lollipop :
    (Submodule.Quotient.mk (Finsupp.single lollipop 2) : ColouredOpenJacobiSpace ℚ 1) =
      (0 : ColouredOpenJacobiSpace ℚ 1) := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ?_
  show Relator ℚ true (Finsupp.mapDomain Subtype.val (Finsupp.single lollipop 2))
  have h2 : Finsupp.single lollipop (2 : ℚ) =
      Finsupp.single lollipop 1 + Finsupp.single lollipop 1 := by
    rw [← Finsupp.single_add]
    norm_num
  rw [h2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  exact .as rfl isAS_lollipopDiagram

/-- In `B(1)` twice the class of the lollipop is zero. -/
theorem two_smul_lollipopClass : (2 : ℚ) • lollipopClass = 0 := by
  have h := colouredOpenJacobiSpace_two_lollipop
  rw [← h]
  change (2 : ℚ) • Submodule.Quotient.mk (Finsupp.single lollipop 1) = _
  rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The antisymmetry relation does not follow from the relabelling of diagrams alone: in the
span of the differences of isomorphic coloured open diagrams the coefficients add up to zero,
so twice the lollipop is not in that span. -/
@[simp]
theorem single_lollipop_two_notMem_span_iso :
    Finsupp.single lollipop (2 : ℚ) ∉ Submodule.span ℚ {r : ColouredOpenJacobiDiagram 1 →₀ ℚ |
      Relator ℚ false (r.mapDomain Subtype.val)} := by
  intro hmem
  have hle : Submodule.span ℚ {r : ColouredOpenJacobiDiagram 1 →₀ ℚ |
      Relator ℚ false (r.mapDomain Subtype.val)} ≤ LinearMap.ker
      ((Finsupp.linearCombination ℚ fun _ : JacobiDiagram (.twist 0) (Fin 1) => (1 : ℚ)) ∘ₗ
        Finsupp.lmapDomain ℚ ℚ Subtype.val) := by
    rw [Submodule.span_le]
    intro r hr
    change Relator ℚ false (r.mapDomain Subtype.val) at hr
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    generalize r.mapDomain Subtype.val = s at hr ⊢
    cases hr with
    | iso _ =>
      rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_self]
    | as h _ => exact absurd h Bool.false_ne_true
    | ihx h _ => exact absurd h Bool.false_ne_true
    | stu hS =>
      obtain ⟨_, j, -⟩ := hS
      exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  have h3 := hle hmem
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h3
  norm_num at h3

/-! ### Classes of `B(n)`: struts are not zero, and an instance of the IHX relation -/

/-- The class in `B(n)` of a coloured open diagram. -/
def diagramClass {n : ℕ} (D : ColouredOpenJacobiDiagram n) : ColouredOpenJacobiSpace ℚ n :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The strut whose two legs have the colours `a` and `b`, as a coloured open diagram. -/
def strut {n : ℕ} (a b : Fin n) : ColouredOpenJacobiDiagram n :=
  ⟨cstrut a b, edge_isBoundaryConnected _ _ _ _ _⟩

/-- A renaming of half-edges carries the half-edges in use onto those in use. -/
theorem isRelabel_mem_iff {n : ℕ} {σ : Equiv.Perm (HalfEdge (.twist 0) (Fin n))}
    {D D' : JacobiDiagram (.twist 0) (Fin n)} (h : IsRelabel σ D D')
    (e : HalfEdge (.twist 0) (Fin n)) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- The legs of the colour `c` in use. -/
theorem mem_legIndices_iff {n : ℕ} (D : JacobiDiagram (.twist 0) (Fin n)) (c : Fin n) (x : ℕ) :
    x ∈ D.legIndices c ↔ HalfEdge.leg c x ∈ D.ends :=
  Finset.mem_preimage

/-- Exchanging the slots `1` and `2` of a vertex fixes its slot `0`. -/
theorem swap_inner_zero {n : ℕ} (inst : DecidableEq (HalfEdge (.twist 0) (Fin n))) (v : ℕ) :
    @Equiv.swap _ inst (.inner v 1) (.inner v 2) (.inner v 0) = .inner v 0 :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- The renaming of the IHX relation at the vertices `u ≠ w` fixes the slot `0` of
`u`. -/
theorem ihxPerm_inner_zero {n : ℕ} (inst : DecidableEq (HalfEdge (.twist 0) (Fin n)))
    (u w : ℕ) : (@Equiv.swap _ inst (.inner u 1) (.inner u 2) *
      @Equiv.swap _ inst (.inner u 2) (.inner w 1)) (.inner u 0) = .inner u 0 := by
  rw [Equiv.Perm.mul_apply, @Equiv.swap_apply_of_ne_of_ne _ inst (.inner u 2) (.inner w 1)
    (.inner u 0) (by simp) (by simp)]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

open Classical in
/-- The number of legs of the colour `c` of a diagram without trivalent vertices; a
diagram with a trivalent vertex has the weight `0`. -/
def strutWeight {n : ℕ} (c : Fin n) (D : JacobiDiagram (.twist 0) (Fin n)) : ℚ :=
  if ∀ e ∈ D.ends, e.isInner = false then ((D.legIndices c).card : ℚ) else 0

/-- A diagram with a trivalent vertex has the weight `0`. -/
theorem strutWeight_of_inner_mem {n : ℕ} (c : Fin n) {D : JacobiDiagram (.twist 0) (Fin n)}
    {v : ℕ} {k : Fin 3} (h : HalfEdge.inner v k ∈ D.ends) : strutWeight c D = 0 :=
  if_neg fun hD => by simpa [HalfEdge.isInner] using hD _ h

/-- One half of the invariance of the weight under isomorphisms. -/
theorem strutWeight_iso_aux {n : ℕ} (c : Fin n) {D D' : JacobiDiagram (.twist 0) (Fin n)}
    (h : IsIso D D') : ((∀ e ∈ D'.ends, e.isInner = false) → ∀ e ∈ D.ends, e.isInner = false) ∧
      (D.legIndices c).card ≤ (D'.legIndices c).card := by
  obtain ⟨σ, hσ, hv, hl, -⟩ := h
  refine ⟨fun h' e he => ?_, ?_⟩
  · rcases e with ⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩
    · obtain ⟨w, r, hw⟩ := hv v
      have := h' _ ((isRelabel_mem_iff hσ _).2 he)
      rw [hw] at this
      exact this
    · rfl
    · rfl
  · choose m hm using hl
    refine Finset.card_le_card_of_injOn (m c) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    · rw [Finset.mem_coe, mem_legIndices_iff] at hx ⊢
      rw [← hm]
      exact (isRelabel_mem_iff hσ _).2 hx
    · have := congrArg (HalfEdge.leg (X := .twist 0) c) hxy
      rw [← hm, ← hm] at this
      exact (HalfEdge.leg.inj (σ.injective this)).2

/-- Isomorphic diagrams have the same weight. -/
theorem strutWeight_iso {n : ℕ} (c : Fin n) {D D' : JacobiDiagram (.twist 0) (Fin n)}
    (h : IsIso D D') : strutWeight c D = strutWeight c D' := by
  have h1 := strutWeight_iso_aux c h
  have h2 := strutWeight_iso_aux c (isIso_equivalence.symm h)
  unfold strutWeight
  rw [le_antisymm h1.2 h2.2]
  by_cases hD : ∀ e ∈ D.ends, e.isInner = false
  · rw [if_pos hD, if_pos (h2.1 hD)]
  · rw [if_neg hD, if_neg fun h' => hD (h1.1 h')]

/-- The weight vanishes on every relation of `B(n)`, with or without the relations AS and
IHX, so it is defined on `B(n)`. -/
theorem strutWeight_relator {n : ℕ} (c : Fin n) (b : Bool)
    (s : JacobiDiagram (.twist 0) (Fin n) →₀ ℚ) (hs : Relator ℚ b s) :
    Finsupp.linearCombination ℚ (strutWeight c) s = 0 := by
  cases hs with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      strutWeight_iso c h, sub_self]
  | @as D D' _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hv' : HalfEdge.inner v 0 ∈ D'.ends := by
      rw [← isRelabel_mem_iff hσ, swap_inner_zero] at hv
      exact hv
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      strutWeight_of_inner_mem c hv, strutWeight_of_inner_mem c hv', smul_zero, add_zero]
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have h1 : HalfEdge.inner u 0 ∈ D₁.ends := by
      by_contra hn
      rw [(D₁.pair_eq_self _).2 hn] at hp
      exact huw (HalfEdge.inner.inj hp).1
    have h2 : HalfEdge.inner u 0 ∈ D₂.ends := by
      rw [← isRelabel_mem_iff h12, ihxPerm_inner_zero] at h1
      exact h1
    have h3 : HalfEdge.inner u 0 ∈ D₃.ends := by
      rw [← isRelabel_mem_iff h23, ihxPerm_inner_zero] at h2
      exact h2
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, strutWeight_of_inner_mem c h1,
      strutWeight_of_inner_mem c h2, strutWeight_of_inner_mem c h3, smul_zero, add_zero,
      add_zero]
  | stu hS =>
    obtain ⟨_, j, -⟩ := hS
    exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- The linear form on `B(n)` which counts the legs of the colour `c` of the diagrams without
trivalent vertices, and is zero on the diagrams with a trivalent vertex. -/
def legCount {n : ℕ} (c : Fin n) : ColouredOpenJacobiSpace ℚ n →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (Finsupp.linearCombination ℚ (strutWeight c) ∘ₗ
    Finsupp.lmapDomain ℚ ℚ Subtype.val) <| by
    rw [Submodule.span_le]
    intro r hr
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    exact strutWeight_relator c _ _ hr

/-- The value of the leg count on the class of a diagram. -/
theorem legCount_diagramClass {n : ℕ} (c : Fin n) (D : ColouredOpenJacobiDiagram n) :
    legCount c (diagramClass D) = strutWeight c D.1 := by
  unfold legCount diagramClass
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]

/-- The strut with the colours `a` and `b` has one leg of the colour `b`, or two when
`a = b`. -/
theorem legCount_strut {n : ℕ} (a b : Fin n) :
    legCount b (diagramClass (strut a b)) = if a = b then 2 else 1 := by
  rw [legCount_diagramClass]
  unfold strutWeight
  rw [if_pos]
  · have : (strut a b).1.legIndices b = if a = b then {0, 1} else {1} := by
      ext x
      simp only [strut, cstrut, edge, legIndices, Finset.mem_preimage, Finset.mem_insert,
        Finset.mem_singleton, HalfEdge.leg.injEq, true_and]
      split_ifs with hab
      · simp [hab]
      · simp [Ne.symm hab]
    rw [this]
    split_ifs <;> simp
  · intro e he
    simp only [strut, cstrut, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl

/-- A strut whose legs have the same colour `a` has no leg of another colour `b`. -/
theorem legCount_strut_self {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    legCount b (diagramClass (strut a a)) = 0 := by
  rw [legCount_diagramClass]
  unfold strutWeight
  have : (strut a a).1.legIndices b = ∅ := by
    ext x
    simp [strut, cstrut, edge, legIndices, Ne.symm hab]
  rw [this]
  simp

/-- The class of a strut in `B(n)` is not zero. -/
theorem diagramClass_strut_ne_zero {n : ℕ} (a b : Fin n) : diagramClass (strut a b) ≠ 0 := by
  intro h
  have h1 := legCount_strut a b
  rw [h, map_zero] at h1
  split_ifs at h1 <;> norm_num at h1

/-- The colours of the legs are seen in `B(n)`: a strut with two legs of one colour and a strut
with legs of two colours have different classes. -/
theorem diagramClass_strut_ne {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    diagramClass (strut a a) ≠ diagramClass (strut a b) := by
  intro h
  have h1 := legCount_strut a b
  rw [← h, legCount_strut_self a b hab, if_neg hab] at h1
  norm_num at h1

/-- The pairing of a tree with the trivalent vertices `0` and `1`, joined through their
slots `0`, in which the leg of the colour `0, 1, 2, 3` ends at the half-edge `a, b, c, d`. -/
def treePair (a b c d e : HalfEdge (.twist 0) (Fin 4)) : HalfEdge (.twist 0) (Fin 4) :=
  if e = .inner 0 0 then .inner 1 0 else if e = .inner 1 0 then .inner 0 0 else
  if e = a then .leg 0 0 else if e = .leg 0 0 then a else
  if e = b then .leg 1 0 else if e = .leg 1 0 then b else
  if e = c then .leg 2 0 else if e = .leg 2 0 then c else
  if e = d then .leg 3 0 else if e = .leg 3 0 then d else e

/-- The half-edges of a tree with two trivalent vertices and one leg of each of the four
colours. -/
def treeEnds : Finset (HalfEdge (.twist 0) (Fin 4)) :=
  {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2,
    .leg 0 0, .leg 1 0, .leg 2 0, .leg 3 0}

/-- The tree in which the vertex `0` carries the legs of the colours `0` and `1` (in its slots
`1` and `2`), and the vertex `1` the legs of the colours `2` and `3`. -/
def treeDiagramI : JacobiDiagram (.twist 0) (Fin 4) where
  ends := treeEnds
  pair := treePair (.inner 0 1) (.inner 0 2) (.inner 1 1) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair, treeEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [treeEnds]

/-- The tree in which the vertex `0` carries the legs of the colours `2` and `0`, and the vertex
`1` the legs of the colours `1` and `3`. -/
def treeDiagramX : JacobiDiagram (.twist 0) (Fin 4) where
  ends := treeEnds
  pair := treePair (.inner 0 2) (.inner 1 1) (.inner 0 1) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair, treeEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [treeEnds]

/-- The tree in which the vertex `0` carries the legs of the colours `1` and `2`, and the vertex
`1` the legs of the colours `0` and `3`. -/
def treeDiagramY : JacobiDiagram (.twist 0) (Fin 4) where
  ends := treeEnds
  pair := treePair (.inner 1 1) (.inner 0 1) (.inner 0 2) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;> simp [treePair, treeEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [treeEnds]

/-- A tree on `treeEnds` in which the slot `1` of the vertex `0` and the slot `2` of the
vertex `1` carry legs is boundary connected. -/
theorem tree_isBoundaryConnected (D : JacobiDiagram (.twist 0) (Fin 4)) (hE : D.ends = treeEnds)
    (h0 : (D.pair (.inner 0 1)).isInner = false) (h1 : (D.pair (.inner 1 2)).isInner = false) :
    D.IsBoundaryConnected := by
  intro e he
  rw [hE] at he
  have hstep : ∀ (v : ℕ) (k k' : Fin 3), (D.pair (.inner v k')).isInner = false →
      ∃ e' : HalfEdge (.twist 0) (Fin 4), e'.isInner = false ∧ Relation.ReflTransGen
        (fun a b => b = D.pair a ∨ ∃ v k k', a = HalfEdge.inner v k ∧ b = .inner v k')
        (.inner v k) e' := fun v k k' h =>
    ⟨_, h, Relation.ReflTransGen.head (Or.inr ⟨v, k, k', rfl, rfl⟩)
      (Relation.ReflTransGen.single (Or.inl rfl))⟩
  simp only [treeEnds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hstep 0 0 1 h0
  · exact hstep 0 1 1 h0
  · exact hstep 0 2 1 h0
  · exact hstep 1 0 2 h1
  · exact hstep 1 1 2 h1
  · exact hstep 1 2 2 h1
  all_goals exact ⟨_, rfl, .refl⟩

/-- The tree `treeDiagramI` as a coloured open diagram with four colours. -/
def treeI : ColouredOpenJacobiDiagram 4 :=
  ⟨treeDiagramI, tree_isBoundaryConnected _ rfl
    (by simp [treeDiagramI, treePair, HalfEdge.isInner])
    (by simp [treeDiagramI, treePair, HalfEdge.isInner])⟩

/-- The tree `treeDiagramX` as a coloured open diagram with four colours. -/
def treeX : ColouredOpenJacobiDiagram 4 :=
  ⟨treeDiagramX, tree_isBoundaryConnected _ rfl
    (by simp [treeDiagramX, treePair, HalfEdge.isInner])
    (by simp [treeDiagramX, treePair, HalfEdge.isInner])⟩

/-- The tree `treeDiagramY` as a coloured open diagram with four colours. -/
def treeY : ColouredOpenJacobiDiagram 4 :=
  ⟨treeDiagramY, tree_isBoundaryConnected _ rfl
    (by simp [treeDiagramY, treePair, HalfEdge.isInner])
    (by simp [treeDiagramY, treePair, HalfEdge.isInner])⟩

/-- The three trees are the three terms of an IHX relation at the vertices `0` and `1`: the
legs of the colours `0`, `1`, `2` are moved cyclically, the leg of the colour `3` stays. -/
theorem isIHX_tree : IsIHX treeI.1 treeX.1 treeY.1 := by
  refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
  · simp [treeI, treeDiagramI, treePair]
  all_goals
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      (try fin_cases y) <;>
      simp [treeI, treeX, treeY, treeDiagramI, treeDiagramX, treeDiagramY, treePair,
        Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- The IHX relation holds in `B(n)`: the classes of the three diagrams of an IHX relation add
up to zero. -/
theorem diagramClass_ihx {n : ℕ} (D₁ D₂ D₃ : ColouredOpenJacobiDiagram n)
    (h : IsIHX D₁.1 D₂.1 D₃.1) : diagramClass D₁ + diagramClass D₂ + diagramClass D₃ = 0 := by
  unfold diagramClass
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ?_
  show Relator ℚ true (Finsupp.mapDomain Subtype.val
    (Finsupp.single D₁ 1 + Finsupp.single D₂ 1 + Finsupp.single D₃ 1))
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact .ihx rfl h

/-- The Jacobi identity for trees in `B(4)`: the classes of the three trees with one leg of each
colour, obtained from one another by moving the legs of the colours `0`, `1`, `2` cyclically,
add up to zero. -/
theorem diagramClass_tree_jacobi :
    diagramClass treeI + diagramClass treeX + diagramClass treeY = 0 :=
  diagramClass_ihx _ _ _ isIHX_tree

/-- The antisymmetry relation in `B(n)` on classes of diagrams. -/
theorem diagramClass_as {n : ℕ} (D D' : ColouredOpenJacobiDiagram n) (h : IsAS D.1 D'.1) :
    diagramClass D = -diagramClass D' :=
  colouredOpenJacobiSpace_as D D' h

/-- The three trees are different diagrams. -/
theorem treeI_ne_treeX : treeI ≠ treeX := fun h => by
  have h' := congrArg (fun D : ColouredOpenJacobiDiagram 4 => D.1.pair (.leg 0 0)) h
  simp [treeI, treeX, treeDiagramI, treeDiagramX, treePair] at h'

/-- The empty diagram as a coloured open diagram. -/
def emptyOpen {n : ℕ} : ColouredOpenJacobiDiagram n :=
  ⟨emptyDiagram, emptyDiagram_isBoundaryConnected⟩

/-- Every component of a coloured open diagram reaches a leg. So a coloured open diagram
without legs is the empty diagram, and its class in `B(n)` is the class of the empty diagram. -/
theorem diagramClass_eq_empty_of_legless {n : ℕ} (D : ColouredOpenJacobiDiagram n)
    (h : ∀ c, D.1.legIndices c = ∅) : diagramClass D = diagramClass emptyOpen := by
  have hpm : ∀ e ∈ D.1.ends, D.1.pair e ∈ D.1.ends := fun e he => by
    by_contra hn
    exact (D.1.pair_eq_self e).1 (by rw [← (D.1.pair_eq_self _).2 hn, D.1.pair_pair]) he
  have hE : D.1.ends = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨e', h1, h2⟩ := D.2 e he
    have he' : e' ∈ D.1.ends := by
      clear h1
      induction h2 with
      | refl => exact he
      | tail _ hbc ih =>
        rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
        · exact hpm _ ih
        · exact D.1.inner_mem v k k' ih
    rcases e' with ⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩
    · simp [HalfEdge.isInner] at h1
    · have : m ∈ D.1.legIndices y := (mem_legIndices_iff D.1 y m).2 he'
      rw [h y] at this
      exact Finset.notMem_empty _ this
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  have hD : D = emptyOpen := by
    apply Subtype.ext
    apply JacobiDiagram.ext
    · exact hE
    · funext e
      exact (D.1.pair_eq_self e).2 (by rw [hE]; exact Finset.notMem_empty e)
  rw [hD]

/-- Without colours the empty diagram is the one coloured open diagram: all generators of
`B(0)` have the same class, and none of them is the theta graph. -/
theorem diagramClass_eq_of_zero_colours :
    (∀ D D' : ColouredOpenJacobiDiagram 0, diagramClass D = diagramClass D') ∧
      ∀ D : ColouredOpenJacobiDiagram 0, D.1 ≠ thetaDiagram :=
  ⟨fun D D' => by
    rw [diagramClass_eq_empty_of_legless D fun c => c.elim0,
      diagramClass_eq_empty_of_legless D' fun c => c.elim0],
    colouredOpenJacobiDiagram_ne_thetaDiagram⟩

/-! ### A diagram with two components -/

/-- The pairing of two struts side by side, each of which joins a leg of the colour `0`
to a leg of the colour `1`. -/
def twoStrutsPair (e : HalfEdge (.twist 0) (Fin 2)) : HalfEdge (.twist 0) (Fin 2) :=
  if e = .leg 0 0 then .leg 1 0 else if e = .leg 1 0 then .leg 0 0 else
  if e = .leg 0 1 then .leg 1 1 else if e = .leg 1 1 then .leg 0 1 else e

/-- Two struts side by side: the legs `(0, 0)` and `(1, 0)` are joined, and so are the
legs `(0, 1)` and `(1, 1)`. -/
def twoStrutsDiagram : JacobiDiagram (.twist 0) (Fin 2) where
  ends := {.leg 0 0, .leg 1 0, .leg 0 1, .leg 1 1}
  pair := twoStrutsPair
  pair_pair := by
    intro e
    rcases e with ⟨v, k⟩ | ⟨y, _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases y) <;>
      simp [twoStrutsPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨v, k⟩ | ⟨y, _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases y) <;>
      simp [twoStrutsPair]
  inner_mem := by intro v k k' h; simp at h

/-- The union of two struts is a coloured open diagram with two colours: each of its two
components has a leg. -/
def twoStruts : ColouredOpenJacobiDiagram 2 :=
  ⟨twoStrutsDiagram, fun e he => by
    refine ⟨e, ?_, .refl⟩
    simp only [twoStrutsDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl⟩

/-- A coloured open diagram need not be connected: in the union of two struts no path of edges
leads from the leg `(0, 0)` of the first strut to the leg `(0, 1)` of the second. -/
theorem twoStruts_not_connected :
    ¬ Relation.ReflTransGen
      (fun a b => b = twoStruts.1.pair a ∨ ∃ v k k', a = HalfEdge.inner v k ∧ b = .inner v k')
      (.leg 0 0) (.leg 0 1) := by
  intro h
  have key : ∀ e, Relation.ReflTransGen
      (fun a b => b = twoStruts.1.pair a ∨ ∃ v k k', a = HalfEdge.inner v k ∧ b = .inner v k')
      (.leg 0 0) e → e = .leg 0 0 ∨ e = .leg 1 0 := by
    intro e he
    induction he with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl <;> simp [twoStruts, twoStrutsDiagram, twoStrutsPair]
      · rcases ih with h | h <;> cases h
  rcases key _ h with h | h <;> simp at h

/-- The union of two struts has two legs of each of its two colours. -/
theorem legCount_twoStruts (c : Fin 2) : legCount c (diagramClass twoStruts) = 2 := by
  rw [legCount_diagramClass]
  unfold strutWeight
  rw [if_pos]
  · have : twoStruts.1.legIndices c = {0, 1} := by
      ext x
      fin_cases c <;>
        simp [twoStruts, twoStrutsDiagram, legIndices, Finset.mem_preimage]
    rw [this]
    simp
  · intro e he
    simp only [twoStruts, twoStrutsDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

/-- Diagrams with several components are not lost in `B(n)`: the class of the union of two
struts is not zero, and it is the class of no strut. -/
theorem diagramClass_twoStruts_ne :
    diagramClass twoStruts ≠ 0 ∧
      ∀ a b : Fin 2, diagramClass twoStruts ≠ diagramClass (strut a b) := by
  refine ⟨fun h => ?_, fun a b h => ?_⟩
  · have h1 := legCount_twoStruts 0
    rw [h, map_zero] at h1
    norm_num at h1
  · by_cases hab : a = b
    · subst hab
      have h1 := legCount_twoStruts (1 - a)
      have hne : a ≠ 1 - a := by fin_cases a <;> decide
      rw [h, legCount_strut_self a _ hne] at h1
      norm_num at h1
    · have h1 := legCount_twoStruts b
      rw [h, legCount_strut, if_neg hab] at h1
      norm_num at h1

/-! ### A functional that sees the tripod -/

/-- The colour of a leg; a half-edge that is not a leg has none. -/
def legColour : HalfEdge (.twist 0) (Fin 3) → Option (Fin 3)
  | .leg y _ => some y
  | _ => none

/-- The sign of the cyclic order of three colours: `1` for `0, 1, 2` and its two
rotations, `-1` for `0, 2, 1` and its two rotations, and `0` when a colour is missing or
repeated. -/
def cyclicSign : Option (Fin 3) → Option (Fin 3) → Option (Fin 3) → ℤ
  | some a, some b, some c =>
    if b = a + 1 ∧ c = a + 2 then 1 else if b = a + 2 ∧ c = a + 1 then -1 else 0
  | _, _, _ => 0

/-- The sign does not change when the three colours are moved cyclically. -/
theorem cyclicSign_rotate : ∀ a b c, cyclicSign b c a = cyclicSign a b c := by decide

/-- The sign changes when two colours are exchanged. -/
theorem cyclicSign_swap : ∀ a b c, cyclicSign a c b = -cyclicSign a b c := by decide

/-- The sign of the trivalent vertex `v` of a diagram with three colours: the sign of
the cyclic order of the colours of the legs joined to its slots `0, 1, 2`, and `0` when one of
its slots is not joined to a leg. -/
def vertexSign (D : JacobiDiagram (.twist 0) (Fin 3)) (v : ℕ) : ℤ :=
  cyclicSign (legColour (D.pair (.inner v 0))) (legColour (D.pair (.inner v 1)))
    (legColour (D.pair (.inner v 2)))

/-- The sign of the vertex of a trivalent half-edge, and `0` for a leg. -/
def halfEdgeSign (D : JacobiDiagram (.twist 0) (Fin 3)) : HalfEdge (.twist 0) (Fin 3) → ℤ
  | .inner v _ => vertexSign D v
  | _ => 0

/-- The weight of a diagram with three colours: for a diagram with one trivalent
vertex, the sum of the signs of its half-edges, which is three times the sign of the vertex;
`0` for a diagram with no or with several trivalent vertices. -/
def tripodWeight (D : JacobiDiagram (.twist 0) (Fin 3)) : ℚ :=
  if (D.ends.filter (·.isInner)).card = 3 then ((∑ e ∈ D.ends, halfEdgeSign D e : ℤ) : ℚ) else 0

/-- A renaming carries the half-edges in use onto the half-edges in use. -/
theorem ends_eq_map_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) (Fin 3))}
    {D D' : JacobiDiagram (.twist 0) (Fin 3)} (h : IsRelabel σ D D') :
    D'.ends = D.ends.map σ.toEmbedding := by
  ext e
  rw [Finset.mem_map]
  constructor
  · intro he
    refine ⟨σ.symm e, ?_, σ.apply_symm_apply e⟩
    rw [← isRelabel_mem_iff h, σ.apply_symm_apply]
    exact he
  · rintro ⟨a, ha, rfl⟩
    exact (isRelabel_mem_iff h a).2 ha

/-- A renaming that keeps trivalent half-edges trivalent keeps their number. -/
theorem card_filter_isInner_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) (Fin 3))}
    {D D' : JacobiDiagram (.twist 0) (Fin 3)} (h : IsRelabel σ D D')
    (hσ : ∀ e, (σ e).isInner = e.isInner) :
    (D'.ends.filter (·.isInner)).card = (D.ends.filter (·.isInner)).card := by
  rw [ends_eq_map_of_isRelabel h, Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  show (σ e).isInner = true ↔ e.isInner = true
  rw [hσ]

/-- A sum over the half-edges of a renamed diagram. -/
theorem sum_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) (Fin 3))}
    {D D' : JacobiDiagram (.twist 0) (Fin 3)} (h : IsRelabel σ D D')
    (f : HalfEdge (.twist 0) (Fin 3) → ℤ) : ∑ e ∈ D'.ends, f e = ∑ e ∈ D.ends, f (σ e) := by
  rw [ends_eq_map_of_isRelabel h, Finset.sum_map]
  rfl

/-- Exchanging two trivalent half-edges changes no colour of a leg. -/
theorem legColour_swap (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (u w : ℕ)
    (i j : Fin 3) (e : HalfEdge (.twist 0) (Fin 3)) :
    legColour (@Equiv.swap _ inst (.inner u i) (.inner w j) e) = legColour e := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> (try subst h1) <;> (try subst h2) <;> rfl

/-- Exchanging two trivalent half-edges keeps trivalent half-edges trivalent. -/
theorem isInner_swap (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (u w : ℕ)
    (i j : Fin 3) (e : HalfEdge (.twist 0) (Fin 3)) :
    (@Equiv.swap _ inst (.inner u i) (.inner w j) e).isInner = e.isInner := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> (try subst h1) <;> (try subst h2) <;> rfl

/-- Exchanging the slots `1` and `2` of a vertex moves its slot `1` to its slot `2`. -/
theorem swap_inner_one (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (v : ℕ) :
    @Equiv.swap _ inst (.inner v 1) (.inner v 2) (.inner v 1) = .inner v 2 :=
  Equiv.swap_apply_left _ _

/-- Exchanging the slots `1` and `2` of a vertex moves its slot `2` to its slot `1`. -/
theorem swap_inner_two (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (v : ℕ) :
    @Equiv.swap _ inst (.inner v 1) (.inner v 2) (.inner v 2) = .inner v 1 :=
  Equiv.swap_apply_right _ _

/-- Exchanging the slots `1` and `2` of a vertex fixes the legs. -/
theorem swap_inner_leg (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (v : ℕ) (y : Fin 3)
    (n : ℕ) : @Equiv.swap _ inst (.inner v 1) (.inner v 2) (.leg y n) = .leg y n :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- A diagram with a trivalent vertex `v` and a half-edge at another trivalent vertex
has at least four trivalent half-edges. -/
theorem four_le_card_filter_isInner {D : JacobiDiagram (.twist 0) (Fin 3)} {v w : ℕ} {k : Fin 3}
    (hv : HalfEdge.inner v 0 ∈ D.ends) (hw : HalfEdge.inner w k ∈ D.ends) (hwv : w ≠ v) :
    4 ≤ (D.ends.filter (·.isInner)).card := by
  have hsub : ({.inner v 0, .inner v 1, .inner v 2, .inner w k} :
      Finset (HalfEdge (.twist 0) (Fin 3))) ⊆ D.ends.filter (·.isInner) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hv, rfl⟩
    · exact ⟨D.inner_mem v 0 1 hv, rfl⟩
    · exact ⟨D.inner_mem v 0 2 hv, rfl⟩
    · exact ⟨hw, rfl⟩
  have hcard : ({.inner v 0, .inner v 1, .inner v 2, .inner w k} :
      Finset (HalfEdge (.twist 0) (Fin 3))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hwv]
    · simp [Ne.symm hwv]
    · simp [Ne.symm hwv]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Isomorphic diagrams have the same weight. -/
theorem tripodWeight_iso {D D' : JacobiDiagram (.twist 0) (Fin 3)} (h : IsIso D D') :
    tripodWeight D = tripodWeight D' := by
  obtain ⟨σ, hσ, hv, hl, -⟩ := h
  have hin : ∀ e, (σ e).isInner = e.isInner := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw]
      rfl
    · obtain ⟨m, hm⟩ := hl y n
      rw [hm]
      rfl
    · exact j.elim Fin.elim0 Fin.elim0
  have hcol : ∀ e, legColour (σ e) = legColour e := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw]
      rfl
    · obtain ⟨m, hm⟩ := hl y n
      rw [hm]
      rfl
    · exact j.elim Fin.elim0 Fin.elim0
  have hsign : ∀ e, halfEdgeSign D' (σ e) = halfEdgeSign D e := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw]
      show vertexSign D' w = vertexSign D v
      have key : ∀ j : Fin 3, legColour (D'.pair (.inner w j)) =
          legColour (D.pair (.inner v (j - r))) := fun j => by
        have h1 := hw (j - r)
        rw [sub_add_cancel] at h1
        rw [← h1, hσ, hcol]
      unfold vertexSign
      rw [key 0, key 1, key 2]
      generalize hc : (fun j : Fin 3 => legColour (D.pair (.inner v j))) = c
      have hc' : ∀ j, legColour (D.pair (.inner v j)) = c j := fun j => congrFun hc j
      simp only [hc']
      fin_cases r
      · rfl
      · exact (cyclicSign_rotate _ _ _).trans (cyclicSign_rotate (c 0) (c 1) (c 2))
      · exact cyclicSign_rotate (c 0) (c 1) (c 2)
    · obtain ⟨m, hm⟩ := hl y n
      rw [hm]
      rfl
    · exact j.elim Fin.elim0 Fin.elim0
  unfold tripodWeight
  rw [card_filter_isInner_of_isRelabel hσ hin, sum_ends_of_isRelabel hσ]
  simp only [hsign]

/-- The weights of the two diagrams of an antisymmetry relation add up to zero. -/
theorem tripodWeight_as {D D' : JacobiDiagram (.twist 0) (Fin 3)} (h : IsAS D D') :
    tripodWeight D + tripodWeight D' = 0 := by
  obtain ⟨v, hv, hσ⟩ := h
  unfold tripodWeight
  rw [card_filter_isInner_of_isRelabel hσ (isInner_swap _ v v 1 2), sum_ends_of_isRelabel hσ]
  split_ifs with hc
  · rw [← Int.cast_add, ← Finset.sum_add_distrib, Finset.sum_eq_zero, Int.cast_zero]
    have hvs : vertexSign D' v = -vertexSign D v := by
      have h0 := hσ (.inner v 0)
      have h1 := hσ (.inner v 1)
      have h2 := hσ (.inner v 2)
      rw [swap_inner_zero] at h0
      rw [swap_inner_one] at h1
      rw [swap_inner_two] at h2
      unfold vertexSign
      rw [h0, h1, h2, legColour_swap, legColour_swap, legColour_swap]
      exact cyclicSign_swap _ _ _
    rintro (⟨w, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) he
    · by_cases hwv : w = v
      · subst hwv
        have hk : ∀ (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3))) (k : Fin 3),
            ∃ k', @Equiv.swap _ inst (HalfEdge.inner w 1) (.inner w 2) (.inner w k) =
              (.inner w k' : HalfEdge (.twist 0) (Fin 3)) := by
          intro inst k
          fin_cases k
          · exact ⟨0, swap_inner_zero _ w⟩
          · exact ⟨2, swap_inner_one _ w⟩
          · exact ⟨1, swap_inner_two _ w⟩
        obtain ⟨k', hk'⟩ := hk _ k
        rw [hk']
        show vertexSign D w + vertexSign D' w = 0
        rw [hvs, add_neg_cancel]
      · have := four_le_card_filter_isInner hv he hwv
        omega
    · rw [swap_inner_leg]
      rfl
    · exact j.elim Fin.elim0 Fin.elim0
  · rw [add_zero]

/-- The three diagrams of an IHX relation have two trivalent vertices, so their
weights are zero. -/
theorem tripodWeight_ihx {D₁ D₂ D₃ : JacobiDiagram (.twist 0) (Fin 3)} (h : IsIHX D₁ D₂ D₃) :
    tripodWeight D₁ = 0 ∧ tripodWeight D₂ = 0 ∧ tripodWeight D₃ = 0 := by
  obtain ⟨u, w, huw, hp, h12, h23⟩ := h
  have h1 : HalfEdge.inner u 0 ∈ D₁.ends := by
    by_contra hn
    rw [(D₁.pair_eq_self _).2 hn] at hp
    exact huw (HalfEdge.inner.inj hp).1
  have hw : HalfEdge.inner w 0 ∈ D₁.ends := by
    rw [← hp]
    by_contra hn
    exact (D₁.pair_eq_self _).1 (by rw [← (D₁.pair_eq_self _).2 hn, D₁.pair_pair]) h1
  have h4 := four_le_card_filter_isInner h1 hw (Ne.symm huw)
  have hi : ∀ (inst : DecidableEq (HalfEdge (.twist 0) (Fin 3)))
      (e : HalfEdge (.twist 0) (Fin 3)),
      ((@Equiv.swap _ inst (HalfEdge.inner u 1) (.inner u 2) *
        @Equiv.swap _ inst (HalfEdge.inner u 2) (.inner w 1) :
          Equiv.Perm (HalfEdge (.twist 0) (Fin 3))) e).isInner = e.isInner := fun inst e => by
    rw [Equiv.Perm.mul_apply, isInner_swap, isInner_swap]
  have c2 := card_filter_isInner_of_isRelabel h12 (hi _)
  have c3 := card_filter_isInner_of_isRelabel h23 (hi _)
  unfold tripodWeight
  refine ⟨if_neg ?_, if_neg ?_, if_neg ?_⟩ <;> omega

/-- The weight vanishes on every relation of `B(3)`, so it is defined on `B(3)`. -/
theorem tripodWeight_relator (b : Bool) (s : JacobiDiagram (.twist 0) (Fin 3) →₀ ℚ)
    (hs : Relator ℚ b s) : Finsupp.linearCombination ℚ tripodWeight s = 0 := by
  cases hs with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      tripodWeight_iso h, sub_self]
  | @as D D' _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
    exact tripodWeight_as h
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨h1, h2, h3⟩ := tripodWeight_ihx h
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, h1, h2, h3, smul_zero, add_zero, add_zero]
  | stu hS =>
    obtain ⟨_, j, -⟩ := hS
    exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- The linear form on `B(3)` whose value at a diagram with one trivalent vertex is three
times the sign of the cyclic order in which the vertex meets legs of the colours `0, 1, 2`,
zero if it does not meet one leg of each colour, and which is zero at the diagrams with no or
with several trivalent vertices. -/
def tripodCount : ColouredOpenJacobiSpace ℚ 3 →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (Finsupp.linearCombination ℚ tripodWeight ∘ₗ
    Finsupp.lmapDomain ℚ ℚ Subtype.val) <| by
    rw [Submodule.span_le]
    intro r hr
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    exact tripodWeight_relator _ _ hr

/-- The value of the form on the class of a diagram. -/
theorem tripodCount_diagramClass (D : ColouredOpenJacobiDiagram 3) :
    tripodCount (diagramClass D) = tripodWeight D.1 := by
  unfold tripodCount diagramClass
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]

/-- In a tripod every half-edge is a leg or is joined to a leg. -/
theorem tripod_isBoundaryConnected (ℓ : Fin 3 → Fin 3) :
    (JacobiDiagram.tripod ℓ).IsBoundaryConnected := fun e he => by
  rcases e with ⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩
  · refine ⟨(JacobiDiagram.tripod ℓ).pair (.inner v k), ?_,
      Relation.ReflTransGen.single (Or.inl rfl)⟩
    have hv : v = 0 := by
      simp only [JacobiDiagram.tripod, Finset.mem_insert, Finset.mem_singleton,
        HalfEdge.inner.injEq, reduceCtorEq, or_false] at he
      rcases he with h | h | h <;> exact h.1
    subst hv
    rfl
  · exact ⟨_, rfl, .refl⟩
  · exact j.elim Fin.elim0 Fin.elim0

/-- The tripod whose slots `0, 1, 2` carry the legs of the colours `0, 1, 2`, as a coloured
open diagram. -/
def tripodOpen : ColouredOpenJacobiDiagram 3 :=
  ⟨tripod3, tripod_isBoundaryConnected id⟩

/-- The mirror image of the tripod: its slots `0, 1, 2` carry the legs of the colours
`0, 2, 1`. -/
def tripodMirror : ColouredOpenJacobiDiagram 3 :=
  ⟨JacobiDiagram.tripod ![0, 2, 1], tripod_isBoundaryConnected _⟩

/-- The form has the value `3` at the tripod: its vertex meets the colours in the order
`0, 1, 2`. -/
theorem tripodCount_tripod : tripodCount (diagramClass tripodOpen) = 3 := by
  rw [tripodCount_diagramClass]
  unfold tripodWeight
  rw [if_pos (by rw [show tripodOpen.1 = tripod3 from rfl, tripod3_filter_inner]; rfl),
    show (∑ e ∈ tripodOpen.1.ends, halfEdgeSign tripodOpen.1 e) = 3 by decide +kernel]
  norm_num

/-- The form has the value `-3` at the mirror image of the tripod: its vertex meets the
colours in the order `0, 2, 1`. -/
theorem tripodCount_tripodMirror : tripodCount (diagramClass tripodMirror) = -3 := by
  rw [tripodCount_diagramClass]
  unfold tripodWeight
  rw [if_pos (by decide +kernel),
    show (∑ e ∈ tripodMirror.1.ends, halfEdgeSign tripodMirror.1 e) = -3 by decide +kernel]
  norm_num

/-- The form is zero at a strut, which has no trivalent vertex. -/
theorem tripodCount_strut (a b : Fin 3) : tripodCount (diagramClass (strut a b)) = 0 := by
  rw [tripodCount_diagramClass]
  refine if_neg ?_
  have : (strut a b).1.ends.filter (·.isInner) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun e he => ?_
    simp only [strut, cstrut, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [HalfEdge.isInner]
  rw [this]
  decide

/-- A diagram with a trivalent vertex is not lost in `B(n)`: the class of the tripod with legs
of three different colours is not zero. -/
theorem diagramClass_tripod_ne_zero : diagramClass tripodOpen ≠ 0 := by
  intro h
  have h1 := tripodCount_tripod
  rw [h, map_zero] at h1
  norm_num at h1

/-- The cyclic order at a trivalent vertex is seen in `B(n)`: the tripod and its mirror image
have different classes, and neither is the class of a strut. -/
theorem diagramClass_tripod_ne_mirror :
    diagramClass tripodOpen ≠ diagramClass tripodMirror ∧
      ∀ a b : Fin 3, diagramClass tripodOpen ≠ diagramClass (strut a b) ∧
        diagramClass tripodMirror ≠ diagramClass (strut a b) := by
  refine ⟨fun h => ?_, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := tripodCount_tripod
    rw [h, tripodCount_tripodMirror] at h1
    norm_num at h1
  · have h1 := tripodCount_tripod
    rw [h, tripodCount_strut] at h1
    norm_num at h1
  · have h1 := tripodCount_tripodMirror
    rw [h, tripodCount_strut] at h1
    norm_num at h1

/-! ### Identifications made by renaming -/

/-- Isomorphic diagrams have the same class in `B(n)`. -/
theorem colouredOpenJacobiSpace_iso {n : ℕ} (D D' : ColouredOpenJacobiDiagram n)
    (h : IsIso D.1 D'.1) :
    (Submodule.Quotient.mk (Finsupp.single D 1) : ColouredOpenJacobiSpace ℚ n) =
      Submodule.Quotient.mk (Finsupp.single D' 1) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span ?_
  show Relator ℚ true (Finsupp.mapDomain Subtype.val (Finsupp.single D 1 - Finsupp.single D' 1))
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact .iso h

/-- The renaming that exchanges the numbers `0` and `1` of the legs of every colour. -/
def legFlip {n : ℕ} : Equiv.Perm (HalfEdge (.twist 0) (Fin n)) where
  toFun
    | .leg y m => .leg y (Equiv.swap 0 1 m)
    | e => e
  invFun
    | .leg y m => .leg y (Equiv.swap 0 1 m)
    | e => e
  left_inv := by rintro (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩) <;> simp
  right_inv := by rintro (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩) <;> simp

/-- A strut has no first end: `strut a b` and `strut b a`, which differ in the numbers that
their legs carry, have the same class in `B(n)`. -/
theorem diagramClass_strut_comm {n : ℕ} (a b : Fin n) :
    diagramClass (strut a b) = diagramClass (strut b a) := by
  refine colouredOpenJacobiSpace_iso _ _ ⟨legFlip, fun e => ?_, fun v => ⟨v, 0, fun k => ?_⟩,
    fun y m => ⟨_, rfl⟩, fun _ t => t, fun _ _ => rfl, fun a => a.elim0, fun j => ?_⟩
  · simp only [strut, cstrut, edge]
    have h := legFlip.injective.map_swap (HalfEdge.leg a 0) (HalfEdge.leg b 1) e
    rw [show legFlip (HalfEdge.leg a 0 : HalfEdge (.twist 0) (Fin n)) = .leg a 1 from
        congrArg _ (Equiv.swap_apply_left 0 1),
      show legFlip (HalfEdge.leg b 1 : HalfEdge (.twist 0) (Fin n)) = .leg b 0 from
        congrArg _ (Equiv.swap_apply_right 0 1)] at h
    rw [h, Equiv.swap_comm]
  · simp [legFlip]
  · exact j.elim Fin.elim0 Fin.elim0

/-- The tripod with the slots turned cyclically: its slots `0, 1, 2` carry the legs of the
colours `1, 2, 0`. -/
def tripodTurned : ColouredOpenJacobiDiagram 3 :=
  ⟨JacobiDiagram.tripod ![1, 2, 0], tripod_isBoundaryConnected _⟩

/-- The renaming that turns every vertex and the first three legs of every colour. -/
def cyclicTurn : Equiv.Perm (HalfEdge (.twist 0) (Fin 3)) where
  toFun
    | .inner v k => .inner v (k + 2)
    | .leg y m => .leg y (if m < 3 then (m + 2) % 3 else m)
    | e => e
  invFun
    | .inner v k => .inner v (k + 1)
    | .leg y m => .leg y (if m < 3 then (m + 1) % 3 else m)
    | e => e
  left_inv := by
    rintro (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩)
    · fin_cases k <;> rfl
    · simp only [HalfEdge.leg.injEq, true_and]
      split_ifs <;> omega
    · rfl
  right_inv := by
    rintro (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩)
    · fin_cases k <;> rfl
    · simp only [HalfEdge.leg.injEq, true_and]
      split_ifs <;> omega
    · rfl

/-- Only the cyclic order at a vertex is kept: the tripod has the class of the tripod with
turned slots, while `diagramClass_tripod_ne_mirror` separates it from its mirror image. -/
theorem diagramClass_tripod_turned : diagramClass tripodOpen = diagramClass tripodTurned := by
  refine colouredOpenJacobiSpace_iso _ _ ⟨cyclicTurn, ?_, fun v => ⟨v, 2, fun k => rfl⟩,
    fun y m => ⟨_, rfl⟩, fun _ t => t, fun _ _ => rfl, fun a => a.elim0,
    fun j => j.elim Fin.elim0 Fin.elim0⟩
  rintro (⟨_ | v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩)
  · fin_cases k <;> rfl
  · rfl
  · rcases m with _ | _ | _ | m <;> fin_cases y <;> rfl
  · exact j.elim Fin.elim0 Fin.elim0

end NecklaceSanity
